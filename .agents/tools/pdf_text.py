"""Print the whole text of a PDF, page by page, read-only.

Usage: pdf_text.py FILE.pdf

Uses pdftotext (poppler) with layout kept; falls back to PyMuPDF when poppler is absent.
"""

from __future__ import annotations

import shutil
import subprocess
import sys


def main() -> None:
    path = sys.argv[1]
    if shutil.which("pdftotext"):
        text = subprocess.run(("pdftotext", "-layout", path, "-"), check=True, capture_output=True, text=True).stdout
        pages = text.split("\f")
    else:
        import fitz  # PyMuPDF

        pages = [page.get_text() for page in fitz.open(path)]
    for number, page in enumerate(pages, 1):
        if page.strip():
            print(f"--- page {number}")
            print(page.rstrip())


if __name__ == "__main__":
    main()
