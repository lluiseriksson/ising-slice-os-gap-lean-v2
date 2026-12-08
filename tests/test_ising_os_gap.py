"""Pytest suite for zero-float exact verification of ARR-2026-1PEAQQ7JWA8X19W4 (v2)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit  # noqa: E402
import exact_verify  # noqa: E402


def test_ast_zero_float_audit_passes() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite_1_unitary_and_exact_gibbs_identities() -> None:
    res = exact_verify.suite_1_unitary_and_gibbs_identities()
    assert len(res) == 4
    for entry in res.values():
        assert entry["A1_A2_force_selfadj_exact"] is True
        assert entry["B1_B2_exact_N012"] is True


def test_suite_2_reflection_positivity_dichotomy() -> None:
    res = exact_verify.suite_2_reflection_positivity_dichotomy()
    assert set(res.keys()) == {"L1", "L2", "L3"}
    assert res["L1"]["rayleigh_u_minus_beta_neg"] == "-21/55"


def test_suite_3_spectra_doob_markov_and_sharp_dobrushin() -> None:
    res = exact_verify.suite_3_spectra_and_doob_markov()
    assert len(res["points"]) == 5
    for row in res["points"]:
        assert row["rho_L2_exact_lt_r_star"] is True
        assert row["doob_stochastic_reversible"] is True


def test_suite_4_cone_floors_and_odd_N_obstruction() -> None:
    res = exact_verify.suite_4_cone_floors_and_odd_N()
    assert res["odd_N_negative_spectral_correction_witnessed"] is True
    assert res["cone_floor_holds_all_N0_to_5"] is True
    assert res["one_sided_limit_bound_holds_N0_to_4"] is True


def test_suite_5_bulk_gibbs_convergence_to_stationary_state() -> None:
    res = exact_verify.suite_5_bulk_gibbs_convergence()
    assert len(res["bulk_convergence_checks"]) == 5
    assert all(c["theorem27_bound_holds"] for c in res["bulk_convergence_checks"])
    assert res["stationary_clustering_verified_N0_to_5"] is True


def test_suite_6_nonvacuity_rational_certificates() -> None:
    res = exact_verify.suite_6_nonvacuity_and_rational_certificates()
    assert res["tanh_tenth_upper"] == "1/9"
    assert res["dobrushin_sum_upper"] == "4/9"
    assert res["r_star_upper"] == "2/7"
    assert res["susceptibility_upper"] == "7/5"
    assert res["symbolic_tanh_interdependence_identity"] is True
