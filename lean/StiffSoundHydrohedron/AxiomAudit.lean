import Lean
import StiffSoundHydrohedron

/-!
# StiffSoundHydrohedron.AxiomAudit — Build-Time Transitive Axiom Gate

Verifies at compile time via `#print axioms` and `Lean.collectAxioms` that every one
of the 26 audited theorems in `StiffSoundHydrohedron` and every non-internal declaration
in the `StiffSoundHydrohedron` namespace depends strictly on standard Lean 4
foundational axioms `[propext, Classical.choice, Quot.sound]` — with **0 `sorryAx`**,
**0 `Lean.ofReduceBool`** (no `native_decide`), and **0 custom `axiom`s** — and that
all 7 zero-axiom declarations (`sq_pos` plus the 6 integer rational-constant certificates)
depend on **zero axioms**.
-/

#print axioms StiffSoundHydrohedron.sq_nonneg
#print axioms StiffSoundHydrohedron.sq_pos
#print axioms StiffSoundHydrohedron.inv_pos_of_pos
#print axioms StiffSoundHydrohedron.div_pos_of_pos
#print axioms StiffSoundHydrohedron.div_le_div_of_pos
#print axioms StiffSoundHydrohedron.div_lt_div_of_pos
#print axioms StiffSoundHydrohedron.poisson_to_stieltjes_denom
#print axioms StiffSoundHydrohedron.stieltjes_complement_identity
#print axioms StiffSoundHydrohedron.sound_attenuation_affine_rewrite
#print axioms StiffSoundHydrohedron.fenchel_supergradient_strict_pos
#print axioms StiffSoundHydrohedron.strict_monotonicity_from_jensen
#print axioms StiffSoundHydrohedron.hyperbolic_kernel_identity
#print axioms StiffSoundHydrohedron.boundary_atom_factor_four_over_pi
#print axioms StiffSoundHydrohedron.weak_duality_algebraic_rearrangement
#print axioms StiffSoundHydrohedron.primal_witness_envelope_algebra
#print axioms StiffSoundHydrohedron.primal_excess_lower_algebra
#print axioms StiffSoundHydrohedron.global_minorant_factor_algebra
#print axioms StiffSoundHydrohedron.legendre_convexity_second_deriv_pos
#print axioms StiffSoundHydrohedron.legendre_optimal_value_rewrite
#print axioms StiffSoundHydrohedron.legendre_small_B_floor_gap
#print axioms StiffSoundHydrohedron.cert_four_over_pi_e_bracket
#print axioms StiffSoundHydrohedron.cert_sharpened_prefactor_bracket
#print axioms StiffSoundHydrohedron.cert_minorant_and_threshold_brackets
#print axioms StiffSoundHydrohedron.cert_cosh_3_2_gap_rational
#print axioms StiffSoundHydrohedron.cert_hssw_stiff_gap_bracket
#print axioms StiffSoundHydrohedron.cert_global_23_constant_bracket

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [
    `StiffSoundHydrohedron.sq_nonneg,
    `StiffSoundHydrohedron.sq_pos,
    `StiffSoundHydrohedron.inv_pos_of_pos,
    `StiffSoundHydrohedron.div_pos_of_pos,
    `StiffSoundHydrohedron.div_le_div_of_pos,
    `StiffSoundHydrohedron.div_lt_div_of_pos,
    `StiffSoundHydrohedron.poisson_to_stieltjes_denom,
    `StiffSoundHydrohedron.stieltjes_complement_identity,
    `StiffSoundHydrohedron.sound_attenuation_affine_rewrite,
    `StiffSoundHydrohedron.fenchel_supergradient_strict_pos,
    `StiffSoundHydrohedron.strict_monotonicity_from_jensen,
    `StiffSoundHydrohedron.hyperbolic_kernel_identity,
    `StiffSoundHydrohedron.boundary_atom_factor_four_over_pi,
    `StiffSoundHydrohedron.weak_duality_algebraic_rearrangement,
    `StiffSoundHydrohedron.primal_witness_envelope_algebra,
    `StiffSoundHydrohedron.primal_excess_lower_algebra,
    `StiffSoundHydrohedron.global_minorant_factor_algebra,
    `StiffSoundHydrohedron.legendre_convexity_second_deriv_pos,
    `StiffSoundHydrohedron.legendre_optimal_value_rewrite,
    `StiffSoundHydrohedron.legendre_small_B_floor_gap,
    `StiffSoundHydrohedron.cert_four_over_pi_e_bracket,
    `StiffSoundHydrohedron.cert_sharpened_prefactor_bracket,
    `StiffSoundHydrohedron.cert_minorant_and_threshold_brackets,
    `StiffSoundHydrohedron.cert_cosh_3_2_gap_rational,
    `StiffSoundHydrohedron.cert_hssw_stiff_gap_bracket,
    `StiffSoundHydrohedron.cert_global_23_constant_bracket
  ]
  let zeroAxiomTargets : List Name := [
    `StiffSoundHydrohedron.sq_pos,
    `StiffSoundHydrohedron.cert_four_over_pi_e_bracket,
    `StiffSoundHydrohedron.cert_sharpened_prefactor_bracket,
    `StiffSoundHydrohedron.cert_minorant_and_threshold_brackets,
    `StiffSoundHydrohedron.cert_cosh_3_2_gap_rational,
    `StiffSoundHydrohedron.cert_hssw_stiff_gap_bracket,
    `StiffSoundHydrohedron.cert_global_23_constant_bracket
  ]
  for n in targets do
    let axs := (← Lean.collectAxioms n).toList
    for ax in axs do
      if !(allowed.contains ax) then
        throwError s!"FORBIDDEN AXIOM {ax} in audited theorem {n}!"
  for n in zeroAxiomTargets do
    let axs := (← Lean.collectAxioms n).toList
    if !axs.isEmpty then
      throwError s!"EXPECTED ZERO AXIOMS in {n}, found {axs}!"
  let mut count := 0
  for (n, _) in env.constants.map₁.toList do
    if n.getRoot == `StiffSoundHydrohedron && !n.isInternal then
      count := count + 1
      let axs := (← Lean.collectAxioms n).toList
      for ax in axs do
        if !(allowed.contains ax) then
          throwError s!"FORBIDDEN AXIOM {ax} in StiffSoundHydrohedron declaration {n}!"
  if count != 26 then
    throwError s!"EXPECTED 26 StiffSoundHydrohedron declarations, found {count}!"
  IO.println s!"[AXIOM GATE PASSED] All {targets.length} designated theorems + ALL {count} StiffSoundHydrohedron.* declarations verified: 0 sorry, 0 native_decide, strictly [propext, Classical.choice, Quot.sound] ({zeroAxiomTargets.length} zero-axiom declarations: sq_pos + 6 integer certificates)."
