"""The conversation of a Pi session after one instant, as a typed projection of its log. Deterministic; nothing is cut.

usage: python session_since.py <since ISO timestamp> <session.jsonl>

Printed for every entry later than <since>, in file order, with its id and its parent's (a rewind shows as a parent
that is not the entry before):
  user and assistant text, and assistant thinking: in full
  tool calls: name and arguments in full, except the file content of write and edit calls, given by its size
              (the file itself is on disk under the path the call names)
  tool results: tool, error flag and size; the text in full for errors and for the tools whose result is conversation
              or an answer (reader, ask, tell, files, process). Output of read, run and git is the object the call
              names: a file, or the stored stdout and stderr of the run.
  other entry types: the type, and a context edit's target.
"""
import json
import sys

since, path = sys.argv[1], sys.argv[2]
FULL_RESULT = {"reader", "ask", "tell", "files", "process"}


def text_of(content):
    if isinstance(content, str):
        return content
    if isinstance(content, list):
        return "\n".join(str(b.get("text", "")) if isinstance(b, dict) and b.get("type") == "text" else f"<{b.get('type')} block>" if isinstance(b, dict) else str(b) for b in content)
    return json.dumps(content, ensure_ascii=False)


def arguments(name, args):
    args = dict(args or {})
    if name == "write" and isinstance(args.get("content"), str):
        args["content"] = f"<{len(args['content'])} characters>"
    if name == "edit" and isinstance(args.get("edits"), list):
        args["edits"] = [f"<replace {len(str(e.get('oldText', '')))} characters with {len(str(e.get('newText', '')))}>" for e in args["edits"]]
    return json.dumps(args, ensure_ascii=False)


shown = 0
with open(path, encoding="utf-8") as handle:
    for line in handle:
        entry = json.loads(line)
        stamp = entry.get("timestamp")
        if not isinstance(stamp, str) or stamp <= since:
            continue
        shown += 1
        head = f"\n## {stamp} {entry.get('id')}<-{entry.get('parentId')}"
        if entry.get("type") != "message":
            extra = f" target {entry.get('targetId')}" if entry.get("type") == "context_edit" else f" {entry.get('customType')}" if entry.get("customType") else ""
            print(f"{head} [{entry.get('type')}{extra}]")
            continue
        message = entry["message"]
        role = message.get("role")
        if role == "toolResult":
            text = text_of(message.get("content"))
            name = message.get("toolName")
            print(f"{head} result of {name}: {len(text)} characters{', error' if message.get('isError') else ''}, {message.get('durationMs')} ms")
            if message.get("isError") or name in FULL_RESULT:
                print(text)
            continue
        content = message.get("content")
        if isinstance(content, str):
            print(f"{head} {role}\n{content}")
            continue
        for block in content or []:
            kind = block.get("type")
            if kind == "text":
                print(f"{head} {role}\n{block.get('text', '')}")
            elif kind == "thinking":
                print(f"{head} {role} thinking\n{block.get('thinking', '')}")
            elif kind == "toolCall":
                print(f"{head} {role} calls {block.get('name')} {arguments(block.get('name'), block.get('arguments'))}")
        if message.get("stopReason") in ("aborted", "error"):
            print(f"{head} [{message.get('stopReason')}] {message.get('errorMessage', '')}")
        usage = message.get("usage") or {}
        if role == "assistant" and usage:
            print(f"   context {(usage.get('input') or 0) + (usage.get('cacheRead') or 0) + (usage.get('cacheWrite') or 0):,} tokens")
print(f"\n({shown} entries after {since})")
