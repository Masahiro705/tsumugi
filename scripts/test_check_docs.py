"""Regression tests for the Markdown fence reader (no Lean needed)."""

import tempfile
import unittest
from pathlib import Path

from check_docs import lean_blocks


class FenceTests(unittest.TestCase):
    def blocks(self, source):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "Example.md"
            path.write_text(source, encoding="utf-8")
            return list(lean_blocks(path))

    def test_line_numbers_and_independence(self):
        self.assertEqual(self.blocks("text\n```lean\n#check Nat\n```\n```lean4\n#check Int\n```\n"),
                         [(2, "\n\n#check Nat\n"), (5, "\n" * 5 + "#check Int\n")])

    def test_non_lean_fence_is_not_reinterpreted(self):
        self.assertEqual(self.blocks("````text\n```lean\nnot Lean\n```\n````\n"), [])

    def test_fence_indent_and_length(self):
        self.assertEqual(self.blocks("  ~~~~lean\n  #check Nat\n  ~~~\n  ~~~~~\n"),
                         [(1, "\n#check Nat\n~~~\n")])

    def test_unclosed_lean_fence_fails(self):
        with self.assertRaisesRegex(ValueError, "unclosed Lean code fence"):
            self.blocks("```lean\n#check Nat\n")


if __name__ == "__main__":
    unittest.main()
