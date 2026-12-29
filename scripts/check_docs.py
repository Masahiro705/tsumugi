#!/usr/bin/env python3
"""Compile each top-level Lean Markdown example in its own file.

Line numbers in the generated file match the Markdown source. A snippet is
not allowed to rely on declarations, imports, or options in other snippets.
Only standard-library Python is required; Lean is resolved by Lake.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OPEN_FENCE = re.compile(r"^( {0,3})(`{3,}|~{3,})(.*)$")
LEAN_LANGUAGES = {"lean", "lean4"}


def lean_blocks(path):
    """Yield (opening fence line, Lean source), skipping non-Lean fences."""
    fence = None
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if fence is None:
            match = OPEN_FENCE.match(line)
            if match is None:
                continue
            indent, marker, info = match.groups()
            # A backtick fence's info string cannot contain a backtick.
            if marker[0] == "`" and "`" in info:
                continue
            words = info.split()
            is_lean = bool(words and words[0] in LEAN_LANGUAGES)
            fence = (number, len(indent), marker, is_lean)
            body = []
            continue
        start, indent, marker, is_lean = fence
        if re.fullmatch(r" {0,3}" + marker[0] + "{" + str(len(marker)) + r",}[ \t]*", line):
            if is_lean:
                # The first code line is one line after the opening fence.
                yield start, "\n" * start + "\n".join(body) + "\n"
            fence = None
        elif is_lean:
            # CommonMark removes at most the indentation of the opening fence.
            body.append(line[min(indent, len(line) - len(line.lstrip(" "))):])
    if fence is not None and fence[3]:
        raise ValueError(f"{path}:{fence[0]}: unclosed Lean code fence")


def documents():
    return [ROOT / "README.md", ROOT / "CONTRIBUTING.md", *sorted((ROOT / "docs").rglob("*.md"))]


def main():
    checked = 0
    failed = 0
    with tempfile.TemporaryDirectory(prefix="tsumugi-docs-") as temp:
        for path in documents():
            location = path.relative_to(ROOT)
            try:
                for start, source in lean_blocks(path):
                    checked += 1
                    # Unique filenames avoid accidental reuse of state or artifacts.
                    snippet = Path(temp) / f"Example{checked}.lean"
                    snippet.write_text(source, encoding="utf-8")
                    result = subprocess.run(
                        ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true", str(snippet)],
                        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                        text=True, encoding="utf-8", check=False,
                    )
                    if result.returncode:
                        failed += 1
                        print(f"FAIL {location}:{start}", file=sys.stderr)
                        print(result.stdout.replace(str(snippet), str(location)), file=sys.stderr, end="")
                    else:
                        print(f"OK   {location}:{start}", flush=True)
            except (OSError, ValueError) as error:
                failed += 1
                print(error, file=sys.stderr)
    if checked == 0:
        print("No Lean examples found; refusing a vacuous documentation check.", file=sys.stderr)
        return 1
    print(f"Documentation: {checked} Lean examples checked, {failed} failures.")
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
