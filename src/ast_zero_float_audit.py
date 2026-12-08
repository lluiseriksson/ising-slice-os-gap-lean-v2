#!/usr/bin/env python3
"""AST-level zero-float audit for exact verification modules.

Rejects any floating-point literal, float() call, complex literal, or import
of floating-point numerical libraries (math, cmath, numpy, scipy, mpmath) in
the audited verification and test scripts.

Record: ARR-2026-1PEAQQ7JWA8X19W4 (v2)
License: MIT
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_MODULES = {"math", "cmath", "numpy", "scipy", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}
AUDITED_REL_PATHS = [
    pathlib.Path("src/exact_verify.py"),
    pathlib.Path("tests/test_ising_os_gap.py"),
]


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, (float, complex)):
                violations.append(
                    f"{path}:{node.lineno}: forbidden literal {node.value!r} ({type(node.value).__name__})"
                )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_MODULES:
                    violations.append(f"{path}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                top = node.module.split(".")[0]
                if top in FORBIDDEN_MODULES:
                    violations.append(f"{path}:{node.lineno}: forbidden from-import '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path}:{node.lineno}: forbidden call '{node.func.id}()'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "n"}:
                violations.append(f"{path}:{node.lineno}: forbidden floating evaluation '.{node.func.attr}()'")
    return violations


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    all_violations: list[str] = []
    for rel in AUDITED_REL_PATHS:
        target = root / rel
        if not target.is_file():
            all_violations.append(f"Missing audited file: {target}")
            continue
        all_violations.extend(audit_file(target))

    if all_violations:
        for v in all_violations:
            print(f"ZERO-FLOAT VIOLATION: {v}", file=sys.stderr)
        return 1

    print(
        f"AST zero-float audit PASSED ({len(AUDITED_REL_PATHS)} files audited: "
        + ", ".join(str(p) for p in AUDITED_REL_PATHS)
        + ")."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
