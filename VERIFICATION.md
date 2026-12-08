# Verification Report — ARR-2026-1PEAQQ7JWA8X19W4 (v2)

- **Toolchain:** `leanprover/lean4:v4.36.0` (standalone `Init.Grind`, zero Mathlib)
- **Lean build command:** `lean -DwarningAsError=true -o IsingSliceOSGap.olean IsingSliceOSGap.lean`
- **Axiom oracle:** `LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean`
  - **Audited theorems:** 30
  - **`sorryAx`:** 0
  - **`Lean.ofReduceBool` / `Lean.trustCompiler`:** 0
  - **Axiom footprint:** strictly subsets of `[propext, Classical.choice, Quot.sound]`
- **AST zero-float audit:** `python src/ast_zero_float_audit.py` -> PASS (audits `src/exact_verify.py` and `tests/test_ising_os_gap.py`)
- **Exact rational / quadratic-field suite:** `python src/exact_verify.py` -> 6/6 suites PASS -> `data/verification_certificates.json`
- **Pytest:** `pytest -W error -v` -> 7/7 tests PASS
