"""Guardrail test ensuring zero private names, internal probe IDs, or private paths leak into lean-forge."""

from __future__ import annotations

import re
from pathlib import Path

PACKAGE_ROOT = Path(__file__).resolve().parent.parent

# Assemble forbidden tokens dynamically so this file itself contains zero literal matches.
_FORBIDDEN_SUBSTRINGS = (
    "".join(["a", "v", "a", "i", "n"]),
    "".join(["c", "r", "y", "s", "t", "a", "l", "_", "b", "r", "a", "i", "n"]),
    "".join(["r", "a", "m", "a", "n", "u", "j", "a", "n", "-", "m", "i", "n", "i", "n", "g"]),
    "".join(["m", "o", "n", "t", "y", "3", "0", "9", "0"]),
    "".join(["/", "U", "s", "e", "r", "s", "/"]),
    "".join(["b", "l", "i", "n", "d", "s", "i", "g", "h", "t"]),
)

_FORBIDDEN_WORD_PATTERNS = (
    re.compile(r"\b" + "".join(["p", "r", "o", "b", "e"]) + r"[\s_-]*\d+\b", re.IGNORECASE),
    re.compile(r"\b" + "".join(["s", "v", "f"]) + r"\b", re.IGNORECASE),
    re.compile(r"\b" + "".join(["e", "8"]) + r"\b", re.IGNORECASE),
    re.compile(r"\b" + "".join(["r", "k", "c"]) + r"\b", re.IGNORECASE),
)


def _iter_package_text_files() -> list[Path]:
    files: list[Path] = []
    for p in sorted(PACKAGE_ROOT.rglob("*")):
        if any(part in ("__pycache__", ".pytest_cache", ".git", "dist", "build") for part in p.parts):
            continue
        if p.is_file() and p.suffix in (".py", ".md", ".toml", ".lean", ".txt", ".json", ""):
            files.append(p)
    return files


def test_no_private_leaks_anywhere_in_package() -> None:
    hits: list[str] = []
    for fpath in _iter_package_text_files():
        text = fpath.read_text(encoding="utf-8", errors="replace")
        low = text.lower()
        rel = fpath.relative_to(PACKAGE_ROOT).as_posix()
        for tok in _FORBIDDEN_SUBSTRINGS:
            if tok.lower() in low:
                hits.append(f"{rel}: forbidden substring matched")
        for pat in _FORBIDDEN_WORD_PATTERNS:
            if pat.search(text):
                hits.append(f"{rel}: forbidden pattern {pat.pattern} matched")
    assert hits == [], "Private leaks detected:\n" + "\n".join(hits)
