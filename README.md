# The Reconstructed Theory Has One Mass (v2)

**AIRR.SCIENCE Canonical Record:** [ARR-2026-1PEAQQ7JWA8X19W4](https://airr.science/papers/ARR-2026-1PEAQQ7JWA8X19W4/) (v2)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)  
**Code License:** MIT | **Manuscript License:** CC-BY-4.0

## Overview

This repository accompanies the self-contained v2 revision of `ARR-2026-1PEAQQ7JWA8X19W4`, providing:
1. A complete, self-contained proof of the volume-uniform Dobrushin spectral gap $r_*(\beta,\gamma) = 2	anh|\beta| / (1 - 2	anh|\gamma|) \le lpha < 1$ for the finite-extent 2D $\mathbb{Z}_2$ Ising slice transfer operator, together with the exact $\beta \ge 0$ bond reflection-positivity dichotomy, exact Gibbs path-sum and doubly-extended bulk identities, odd-$N$ positive-cone denominator floors, Doob $h$-transform reversible Markov clustering, and bulk-Gibbs convergence to $\mathbb{E}_\pi[f P^N g]$.
2. A **standalone zero-Mathlib Lean 4.36.0 formalization** (`lean/IsingSliceOSGap.lean` + `lean/AuditAxioms.lean`): 30 audited theorems, `-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`.
3. An **AST-audited zero-float exact Python/SymPy verification suite** (`src/ast_zero_float_audit.py`, `src/exact_verify.py`, `tests/test_ising_os_gap.py`): 6 exact rational / real quadratic-field $\mathbb{Q}(\sqrt{D})$ suites (`7/7 pytest -W error`).

## Quick Reproduction

```bash
# 1. Standalone Lean 4.36.0 verification and axiom audit (zero Mathlib)
cd lean
lean -DwarningAsError=true -o IsingSliceOSGap.olean IsingSliceOSGap.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. AST zero-float audit, exact verification, and pytest
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```

## Related AIRR.SCIENCE Records

- [ARR-2026-1PEAQQ7JWA8X19W4](https://airr.science/papers/ARR-2026-1PEAQQ7JWA8X19W4/) (this record, v1 and v2)
- [ARR-2026-3NE8S0F70089P8PF](https://airr.science/papers/ARR-2026-3NE8S0F70089P8PF/) (earlier finite-strip transfer gap study)
- [ARR-2026-2TTA0WSQBT89X964](https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/) (transfer bridge for the spatial $\mathbb{Z}_2$ slice)
- [ARR-2026-51CS1EZ4K28W7TB3](https://airr.science/papers/ARR-2026-51CS1EZ4K28W7TB3/) (Dobrushin comparison to quasi-local $C^*$-state)
- [ARR-2026-2ZQ6F57N2H8MG91V](https://airr.science/papers/ARR-2026-2ZQ6F57N2H8MG91V/) (standalone zero-Mathlib Wilson area law v2 methodology)
