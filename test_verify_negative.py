"""Adversarial negative-test and ambient-context isolation suite for `verify.py`.

Runs 21 checks under `python3 -B -O` (zero bare `assert` statements):
  - 20 adversarial fault-injection tests that MUST trigger `VerificationError`
    (covering constants, comb floor/contact, primal witness domination/excess/Poisson,
    Corollary 4.3 convexity, inward/loose Table 1 perturbations across L-env LB,
    Proposition 4.2 parametric Witness LB, Pure-comb UB, padded U-env UB, Global 2/3 UB,
    and HSSW UB, and Lean/THEOREM_MAP static hygiene);
  - 1 positive full-suite ambient-context isolation regression verifying EXACT full-dict
    equality of `verify.run_all()` across default context, `prec = 6` with `Rounded`
    trapping, `ROUND_FLOOR`, `ROUND_CEILING`, and combined `prec = 6` + `ROUND_FLOOR`/`ROUND_CEILING`.
"""

from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, Rounded, getcontext
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify  # noqa: E402


def expect_fail(name, fn, expected_substr):
    try:
        fn()
    except verify.VerificationError as exc:
        msg = str(exc)
        if expected_substr not in msg:
            raise RuntimeError(
                f"[FAIL] {name}: raised VerificationError with unexpected message: {msg!r} "
                f"(expected substring {expected_substr!r})"
            )
        return f"PASS ({name})"
    raise RuntimeError(f"[FAIL] {name}: did NOT raise VerificationError!")


def run_negative_tests():
    results = []

    # 1. Upper bound on 4/(pi*e) set strictly below true value must be rejected
    results.append(expect_fail(
        "four_over_pi_e_ub_too_low",
        lambda: verify.suite_1_constants_and_c_eta(override_four_over_pi_e_hi="0.468398"),
        "4/(pi*e) UB failed",
    ))

    # 2. Wrong boundary-atom normalization factor (2/pi instead of 4/pi) must be rejected
    results.append(expect_fail(
        "boundary_atom_wrong_factor_2_over_pi",
        lambda: verify.suite_1_constants_and_c_eta(override_boundary_factor="2"),
        "Boundary-atom integral mismatch",
    ))

    # 3. Corrupted c(eta) scaling (factor 0.5) must be rejected
    results.append(expect_fail(
        "c_eta_wrong_factor",
        lambda: verify.suite_1_constants_and_c_eta(override_c_eta_scale="0.5"),
        "c(eta) != 2*(K*w)(eta)",
    ))

    # 4. Raising Jacobi-dn floor above B*theta_4(q)^2 violates h_comb >= 0
    results.append(expect_fail(
        "partA_floor_too_high",
        lambda: verify.suite_2_partA_jacobi_comb(override_theta4_shift="1e-6"),
        "h_comb",
    ))

    # 5. Lowering Jacobi-dn floor below B*theta_4(q)^2 breaks half-period contact h_comb(pi/B) = 0
    results.append(expect_fail(
        "partA_floor_too_low",
        lambda: verify.suite_2_partA_jacobi_comb(override_theta4_shift="-1e-6"),
        "half-period pi/B must vanish",
    ))

    # 6. Increasing primal witness amplitude eps by +1% breaks |Re phi(xi + i pi/2)| <= w(xi)
    results.append(expect_fail(
        "partB_eps_too_large_breaks_nonneg",
        lambda: verify.suite_3_partB_primal_witness(override_eps_scale="1.01"),
        "|Re phi(xi + i pi/2)| > w(xi)",
    ))

    # 7. Inflating L(B) by 4x violates strict inequality excess > L(B)
    results.append(expect_fail(
        "partB_L_inflated_above_excess",
        lambda: verify.suite_3_partB_primal_witness(override_L_scale="4.0"),
        "Primal excess <= L(B)",
    ))

    # 8. Negative Poisson convolution shift breaks (K * dtau)(eta) >= 0 / = phi(eta)
    results.append(expect_fail(
        "partB_poisson_domination_shift",
        lambda: verify.suite_3_partB_primal_witness(override_poisson_shift="-0.05"),
        "Poisson domination failed",
    ))

    # 9. Testing g''(B) at B < 4/pi = 1.273239... must fail strict convexity check
    results.append(expect_fail(
        "cor43_convexity_below_4_over_pi",
        lambda: verify.suite_4_two_term_asymptotics(override_B_convexity="1.27"),
        "g''(B) not strictly positive",
    ))

    # 10. Inward-rounded Table 1 Thm. LB (+1e-5 too high) must be caught by global inf_L branch-and-bound
    bad_table_lb = list(verify.TABLE1_SELF_CERTIFIED_BOUNDS)
    row = list(bad_table_lb[-1])
    row[4] = Decimal("0.011955")
    bad_table_lb[-1] = tuple(row)
    results.append(expect_fail(
        "suite5_inward_table_thm_lb",
        lambda: verify.suite_5_table1_global_certification(override_table=bad_table_lb),
        "Global inf_L < target_lb",
    ))

    # 11. Inward-rounded Table 1 Proposition 4.2 Witness LB (0.013716 > true 0.013715839...) must be caught
    bad_table_wit = list(verify.TABLE1_SELF_CERTIFIED_BOUNDS)
    row = list(bad_table_wit[-1])
    row[5] = Decimal("0.013716")
    bad_table_wit[-1] = tuple(row)
    results.append(expect_fail(
        "suite5_inward_table_witness_lb",
        lambda: verify.suite_5_table1_global_certification(override_table=bad_table_wit),
        "Displayed Witness LB violated",
    ))

    # 12. Inward-rounded Table 1 Pure-comb UB (-1e-5 too low) must be caught by upper witness check
    bad_table_pure_low = list(verify.TABLE1_SELF_CERTIFIED_BOUNDS)
    row = list(bad_table_pure_low[-1])
    row[7] = Decimal("0.014833")
    bad_table_pure_low[-1] = tuple(row)
    results.append(expect_fail(
        "suite5_inward_table_pure_comb_ub",
        lambda: verify.suite_5_table1_global_certification(override_table=bad_table_pure_low),
        "Displayed Pure-comb UB violated",
    ))

    # 13. Loose Table 1 Pure-comb UB (+1e-5 too high) must be caught by global inf_U_pure branch-and-bound
    bad_table_pure_high = list(verify.TABLE1_SELF_CERTIFIED_BOUNDS)
    row = list(bad_table_pure_high[-1])
    row[7] = Decimal("0.014853")
    bad_table_pure_high[-1] = tuple(row)
    results.append(expect_fail(
        "suite5_loose_table_pure_comb_ub_global_inf_U_pure",
        lambda: verify.suite_5_table1_global_certification(override_table=bad_table_pure_high),
        "Global inf_U_pure < target_lb",
    ))

    # 14. Inward-rounded Table 1 Thm. UB (-1e-5 too low) must be caught by upper witness check
    bad_table_ub_low = list(verify.TABLE1_SELF_CERTIFIED_BOUNDS)
    row = list(bad_table_ub_low[-1])
    row[8] = Decimal("0.014834")
    bad_table_ub_low[-1] = tuple(row)
    results.append(expect_fail(
        "suite5_inward_table_thm_ub",
        lambda: verify.suite_5_table1_global_certification(override_table=bad_table_ub_low),
        "Displayed Thm UB violated",
    ))

    # 15. Loose Table 1 Thm. UB (+1e-5 too high) must be caught by global inf_U branch-and-bound
    bad_table_ub_high = list(verify.TABLE1_SELF_CERTIFIED_BOUNDS)
    row = list(bad_table_ub_high[-1])
    row[8] = Decimal("0.014854")
    bad_table_ub_high[-1] = tuple(row)
    results.append(expect_fail(
        "suite5_loose_table_thm_ub_global_inf_U",
        lambda: verify.suite_5_table1_global_certification(override_table=bad_table_ub_high),
        "Global inf_U < target_lb",
    ))

    # 16. Inward-rounded Table 1 Global (1-c_s)^(2/3) UB must be caught
    bad_table_g23 = list(verify.TABLE1_SELF_CERTIFIED_BOUNDS)
    row = list(bad_table_g23[-1])
    row[9] = Decimal("0.062254")
    bad_table_g23[-1] = tuple(row)
    results.append(expect_fail(
        "suite5_inward_table_global23_ub",
        lambda: verify.suite_5_table1_global_certification(override_table=bad_table_g23),
        "Displayed Global (1-c_s)^(2/3) UB mismatch",
    ))

    # 17. Inward-rounded Table 1 HSSW UB must be caught
    bad_table_hssw = list(verify.TABLE1_SELF_CERTIFIED_BOUNDS)
    row = list(bad_table_hssw[0])
    row[10] = Decimal("2.609907")
    bad_table_hssw[0] = tuple(row)
    results.append(expect_fail(
        "suite5_inward_table_hssw_ub",
        lambda: verify.suite_5_table1_global_certification(override_table=bad_table_hssw),
        "Displayed HSSW UB mismatch",
    ))

    # 18. Injected `sorry` in Lean source must be caught
    results.append(expect_fail(
        "suite6_lean_sorry_injected",
        lambda: verify.suite_6_lean_and_bundle_hygiene(lean_text_override="theorem bad : True := by sorry\n"),
        "Forbidden Lean token",
    ))

    # 19. Injected `native_decide` in Lean source must be caught
    results.append(expect_fail(
        "suite6_lean_native_decide_injected",
        lambda: verify.suite_6_lean_and_bundle_hygiene(lean_text_override="theorem bad : 1 = 1 := by native_decide\n"),
        "Forbidden Lean token",
    ))

    # 20. Missing Lean declaration referenced by THEOREM_MAP.json must be caught
    results.append(expect_fail(
        "suite6_missing_theorem_map_decl",
        lambda: verify.suite_6_lean_and_bundle_hygiene(
            theorem_map_override={"results": [{"lean_declarations": ["StiffSoundHydrohedron.nonexistent_thm"]}]}
        ),
        "missing Lean declaration",
    ))

    # 21. Positive full-dict ambient-context isolation regression: verify EXACT dictionary equality
    #     of verify.run_all() across baseline, prec=6 + Rounded trap, ROUND_FLOOR, ROUND_CEILING,
    #     and combined prec=6 + ROUND_FLOOR / ROUND_CEILING!
    baseline = verify.run_all()
    verify.require(len(baseline) == 6, "Expected all 6 suites in baseline run_all()")
    ctx_amb = getcontext()
    old_prec = ctx_amb.prec
    old_rounding = ctx_amb.rounding
    old_trap = ctx_amb.traps[Rounded]
    try:
        modes = [
            ("prec6_rounded_trap", 6, old_rounding, True),
            ("round_floor", old_prec, ROUND_FLOOR, False),
            ("round_ceiling", old_prec, ROUND_CEILING, False),
            ("prec6_floor_trap", 6, ROUND_FLOOR, True),
            ("prec6_ceiling_trap", 6, ROUND_CEILING, True),
        ]
        for mode_name, prec_val, round_val, trap_val in modes:
            ctx_amb.prec = prec_val
            ctx_amb.rounding = round_val
            ctx_amb.traps[Rounded] = trap_val
            s3_dn = verify._dec_sqrt_dn(Decimal(3))
            s3_up = verify._dec_sqrt_up(Decimal(3))
            verify.require(
                verify._CTX_UP.multiply(s3_dn, s3_dn) <= Decimal(3)
                and verify._CTX_DN.multiply(s3_up, s3_up) >= Decimal(3)
                and verify._CTX_UP.subtract(s3_up, s3_dn) < Decimal("1e-50"),
                f"Ambient context ({mode_name}) leaked into _dec_sqrt_dn/_dec_sqrt_up!",
            )
            out = verify.run_all()
            verify.require(
                out == baseline,
                f"verify.run_all() output differed under ambient mode {mode_name}:\n"
                f"  baseline={baseline}\n  got={out}",
            )
        results.append("PASS (positive_full_dict_equality_prec6_floor_ceiling_isolated)")
    finally:
        ctx_amb.prec = old_prec
        ctx_amb.rounding = old_rounding
        ctx_amb.traps[Rounded] = old_trap

    return results


if __name__ == "__main__":
    out = run_negative_tests()
    for line in out:
        print(line)
    print(f"ALL {len(out)} TESTS PASSED (20 expected VerificationError faults + 1 positive full-dict ambient-context isolation regression).")
