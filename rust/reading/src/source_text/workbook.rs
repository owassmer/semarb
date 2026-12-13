//! Address the values published in an OOXML workbook. A cell can point
//! into a shared string table. Its address retains both compressed byte
//! intervals, the sheet relationship and index, and the archive version.
//! Text from adjacent cells is never concatenated to make a quotation.

use super::{text_digest, Digest};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Cursor;
use std::ops::Range;
use std::sync::Arc;
use xml::attribute::OwnedAttribute;
use xml::reader::{EventReader, XmlEvent};
use zip::ZipArchive;

#[derive(Clone, PartialEq, Eq)]
pub struct Part {
    pub name: String,
    pub compressed: Range<usize>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct Address {
    pub sheet: Arc<str>,
    pub coordinate: String,
    pub worksheet: Arc<Part>,
    pub shared: Option<(Arc<Part>, usize)>,
}

pub(super) struct Cell {
    pub address: Address,
    pub text: String,
    pub digest: Digest,
}

struct Node {
    tag: String,
    attributes: Vec<OwnedAttribute>,
    children: Vec<Node>,
    text: String,
}

impl Node {
    fn attr(&self, key: &str) -> Result<Option<&str>, String> {
        let mut found = self.attributes.iter().filter(|a| a.name.local_name == key);
        let value = found.next().map(|a| a.value.as_str());
        if found.next().is_some() {
            return Err(format!("ambiguous attribute {key} on {}", self.tag));
        }
        Ok(value)
    }

    fn required(&self, key: &str) -> Result<&str, String> {
        self.attr(key)?
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("missing {key} on {}", self.tag))
    }

    fn elements<'a>(&'a self, tag: &'a str) -> impl Iterator<Item = &'a Node> {
        self.children.iter().filter(move |n| n.tag == tag)
    }

    fn one(&self, tag: &str) -> Result<&Node, String> {
        let mut items = self.children.iter().filter(|n| n.tag == tag);
        let item = items
            .next()
            .ok_or_else(|| format!("missing {tag} in {}", self.tag))?;
        if items.next().is_some() {
            return Err(format!("duplicate {tag} in {}", self.tag));
        }
        Ok(item)
    }

    /// Rich text runs have independent formatting. Phonetic guides
    /// and run properties are not characters of the displayed string.
    fn string(&self) -> Result<String, String> {
        let mut value = String::new();
        for part in &self.children {
            if part.tag == "t" {
                value.push_str(&part.text);
            } else if part.tag == "r" {
                value.push_str(&part.one("t")?.text);
            }
        }
        Ok(value)
    }
}

type Book<'a> = ZipArchive<Cursor<&'a [u8]>>;

fn read(book: &mut Book<'_>, path: &str, tag: &str) -> Result<(Arc<Part>, Node), String> {
    let file = book.by_name(path).map_err(|e| format!("{path}: {e}"))?;
    let start = usize::try_from(file.data_start()).map_err(|_| "invalid part start")?;
    let len = usize::try_from(file.compressed_size()).map_err(|_| "invalid part size")?;
    let end = start.checked_add(len).ok_or("overflowing part address")?;
    let part = Arc::new(Part {
        name: path.to_owned(),
        compressed: start..end,
    });
    let mut stack: Vec<Node> = Vec::new();
    let mut root = None;
    for event in EventReader::new(file) {
        match event.map_err(|e| format!("{path}: {e}"))? {
            XmlEvent::StartElement {
                name, attributes, ..
            } => {
                stack.push(Node {
                    tag: name.local_name,
                    attributes,
                    children: Vec::new(),
                    text: String::new(),
                });
            }
            XmlEvent::Characters(s) | XmlEvent::CData(s) | XmlEvent::Whitespace(s) => {
                if let Some(node) = stack.last_mut() {
                    node.text.push_str(&s);
                }
            }
            XmlEvent::EndElement { .. } => {
                let node = stack.pop().ok_or("unpaired XML end")?;
                if let Some(parent) = stack.last_mut() {
                    parent.children.push(node);
                } else if root.replace(node).is_some() {
                    return Err(format!("multiple document roots in {path}"));
                }
            }
            XmlEvent::StartDocument { .. }
            | XmlEvent::EndDocument
            | XmlEvent::Comment(_)
            | XmlEvent::ProcessingInstruction { .. } => {}
        }
    }
    let root = root
        .filter(|r| r.tag == tag)
        .ok_or_else(|| format!("expected {tag} in {path}"))?;
    Ok((part, root))
}

fn target(base: &str, relationship: &Node) -> Result<String, String> {
    if relationship
        .attr("TargetMode")?
        .is_some_and(|s| s != "Internal")
    {
        return Err("external workbook part".to_owned());
    }
    let path = relationship.required("Target")?;
    let mut components = Vec::new();
    if path.as_bytes().first() != Some(&b'/') {
        components.extend(base.split('/').filter(|s| !s.is_empty()));
    }
    for component in path.split('/') {
        match component {
            "" | "." => {}
            ".." => {
                components.pop().ok_or("invalid part traversal")?;
            }
            name => components.push(name),
        }
    }
    Ok(components.join("/"))
}

fn relationship_kind(node: &Node) -> Result<Option<&str>, String> {
    match node.required("Type")?.rsplit_once('/') {
        Some((
            "http://schemas.openxmlformats.org/officeDocument/2006/relationships"
            | "http://purl.oclc.org/ooxml/officeDocument/relationships",
            name,
        )) => Ok(Some(name)),
        Some(_) => Ok(None),
        None => Err("invalid relationship type URI".to_owned()),
    }
}

fn positions(sheet: &Node) -> Result<impl Iterator<Item = &Node>, String> {
    Ok(sheet
        .one("sheetData")?
        .elements("row")
        .flat_map(|row| row.elements("c")))
}

pub(super) fn cells(bytes: &[u8]) -> Result<Vec<Cell>, String> {
    let mut archive = ZipArchive::new(Cursor::new(bytes)).map_err(|e| e.to_string())?;
    let mut names = BTreeSet::new();
    for index in 0..archive.len() {
        let part = archive.by_index_raw(index).map_err(|e| e.to_string())?;
        if !names.insert(part.name().to_owned()) {
            return Err("duplicate workbook archive part".to_owned());
        }
    }
    let (_, package) = read(&mut archive, "_rels/.rels", "Relationships")?;
    let mut document = None;
    for item in package.elements("Relationship") {
        if relationship_kind(item)? == Some("officeDocument")
            && document.replace(target("", item)?).is_some()
        {
            return Err("competing office documents".to_owned());
        }
    }
    let path = document.ok_or("no office document")?;
    let (_, workbook) = read(&mut archive, &path, "workbook")?;
    let (base, file) = match path.rsplit_once('/') {
        Some((dir, name)) => (format!("{dir}/"), name),
        None => (String::new(), path.as_str()),
    };
    let (_, rels) = read(
        &mut archive,
        &format!("{base}_rels/{file}.rels"),
        "Relationships",
    )?;
    let mut sheets = BTreeMap::new();
    let mut shared = None;
    for link in rels.elements("Relationship") {
        let kind = relationship_kind(link)?;
        if kind == Some("worksheet") {
            let id = link.required("Id")?;
            if sheets.insert(id, target(&base, link)?).is_some() {
                return Err("duplicate worksheet relationship".to_owned());
            }
        } else if kind == Some("sharedStrings") {
            let (part, table) = read(&mut archive, &target(&base, link)?, "sst")?;
            let values = table
                .elements("si")
                .map(Node::string)
                .collect::<Result<Vec<_>, _>>()?;
            if shared.replace((part, values)).is_some() {
                return Err("duplicate shared strings table".to_owned());
            }
        }
    }
    let mut seen = BTreeSet::new();
    let mut cells = Vec::new();
    for item in workbook.one("sheets")?.elements("sheet") {
        let title: Arc<str> = Arc::from(item.required("name")?);
        let path = sheets
            .get(item.required("id")?)
            .ok_or("missing worksheet relationship")?;
        let (worksheet, sheet) = read(&mut archive, path, "worksheet")?;
        for cell in positions(&sheet)? {
            let coordinate = cell.required("r")?.to_owned();
            if !seen.insert((title.clone(), coordinate.clone())) {
                return Err(format!("duplicate cell {title}!{coordinate}"));
            }
            let mut address = Address {
                sheet: title.clone(),
                coordinate,
                worksheet: worksheet.clone(),
                shared: None,
            };
            let text = match cell.attr("t")? {
                Some("inlineStr") => cell.one("is")?.string()?,
                Some("s") => {
                    let index = cell
                        .one("v")?
                        .text
                        .parse::<usize>()
                        .map_err(|e| e.to_string())?;
                    let (part, values) = shared.as_ref().ok_or("missing shared strings")?;
                    address.shared = Some((part.clone(), index));
                    values
                        .get(index)
                        .ok_or("invalid shared string index")?
                        .clone()
                }
                None | Some("str" | "n" | "b" | "d" | "e") => {
                    if cell.elements("v").next().is_none() && cell.elements("f").next().is_none() {
                        continue;
                    }
                    cell.one("v")?.text.clone()
                }
                Some(other) => return Err(format!("unknown cell type {other}")),
            };
            if !text.is_empty() {
                cells.push(Cell {
                    address,
                    digest: text_digest(&text),
                    text,
                });
            }
        }
    }
    if cells.is_empty() {
        return Err("empty workbook".to_owned());
    }
    Ok(cells)
}
