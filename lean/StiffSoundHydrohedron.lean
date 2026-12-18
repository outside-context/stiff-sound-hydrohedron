/-
  StiffSoundHydrohedron.lean
  Zero-dependency, zero-`sorry`, zero-`native_decide`, standard-axiom Lean 4 (v4.36.0)
  formalization of the algebraic and exact-rational core of
  "Two-Term Logarithmic Asymptotics of the Stiff-Fluid Sound Hydrohedron".

  Toolchain: leanprover/lean4:v4.36.0 (pure Init, zero external imports)

  Scope Delimitation (Honest Boundary):
    This Lean package certifies strictly inside Lean's kernel selected ordered-field
    implications, algebraic identities, Fenchel-Legendre weak-duality and Jensen
    supergradient steps, hyperbolic strip-dictionary identities, global minorant
    algebra, Legendre convexity/stationarity/floor-gap algebra, and 6 zero-axiom
    integer rational-constant brackets conditional on the 7-digit rational enclosures
    pi in [31415926/10^7, 31415927/10^7] and e in [27182818/10^7, 27182819/10^7]
    (including 0.4683985 < 4/(pi*e) < 0.468399 and
    1.7769485 < (4/pi)*e^(1/3) < 1.7769495).
    All complex-analytic, measure-theoretic, and transcendental steps (Riesz-Herglotz
    representation, half-disc minimum principle, Fenchel-Moreau biconjugation, Poisson
    summation, Jacobi-dn identity, strip Cauchy-residue evaluations, Dirichlet integral,
    exact closed-form witness integral evaluation, and the real bounds on pi and e) are established
    classically in paper/main.pdf; selected displayed constants, global Legendre envelope
    optimizations at tabulated speeds, parametric primal witness Table 1 bounds, and numerical
    consistency checks are verified in verify.py (55-digit Decimal).
-/

set_option linter.unusedSectionVars false

namespace StiffSoundHydrohedron

open Lean.Grind

/-! ## Section 0: Ordered-Field Helpers -/

section Helpers

variable {K : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  cases Std.IsLinearOrder.le_total 0 a with
  | inl h => exact OrderedRing.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by grind
    have hsq : 0 ≤ (-a) * (-a) := OrderedRing.mul_nonneg hn hn
    have heq : (-a) * (-a) = a * a := by grind
    rw [heq] at hsq
    exact hsq

theorem sq_pos {a : K} (ha : 0 < a) : 0 < a * a :=
  OrderedRing.mul_pos ha ha

theorem inv_pos_of_pos {a : K} (ha : 0 < a) : 0 < a⁻¹ := by
  have hne : a ≠ 0 := by grind
  cases Std.IsLinearOrder.le_total a⁻¹ 0 with
  | inl hle =>
    have hneg : 0 ≤ -a⁻¹ := by grind
    have ha_le : 0 ≤ a := by grind
    have hmul : 0 ≤ a * (-a⁻¹) := OrderedRing.mul_nonneg ha_le hneg
    have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel hne
    have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind
  | inr hge =>
    have hne_inv : a⁻¹ ≠ 0 := by
      intro h0
      have h1 : a * a⁻¹ = 1 := Field.mul_inv_cancel hne
      rw [h0] at h1
      have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
      grind
    grind

theorem div_pos_of_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos ha (inv_pos_of_pos hb)

theorem div_le_div_of_pos {a b c : K} (hab : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have hcinv : 0 < c⁻¹ := inv_pos_of_pos hc
  have hdiff : 0 ≤ b - a := by grind
  have hmul : 0 ≤ (b - a) * c⁻¹ := OrderedRing.mul_nonneg hdiff (by grind)
  grind

theorem div_lt_div_of_pos {a b c : K} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  have hcinv : 0 < c⁻¹ := inv_pos_of_pos hc
  have hdiff : 0 < b - a := by grind
  have hmul : 0 < (b - a) * c⁻¹ := OrderedRing.mul_pos hdiff hcinv
  grind

end Helpers

/-! ## Section 1: Physical Reduction (Proposition 2.1) & Fenchel-Legendre Bridge (Lemma 3.1) -/

section ReductionAndLegendre

variable {K : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Exact Poisson-to-Stieltjes kernel equivalence on `s = r^2 in (0, 1)` with `v = (1 - s)/(2 r)`:
    `((1 - s)^2 + 4 s u^2) = 4 s (v^2 + u^2)`. -/
theorem poisson_to_stieltjes_denom (r u : K) (hr : r ≠ 0) :
    let s := r * r
    let v := (1 - s) / (2 * r)
    (1 - s) * (1 - s) + 4 * s * (u * u) = 4 * s * (v * v + u * u) := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h2r : 2 * r ≠ 0 := by grind
  dsimp only
  grind

/-- Exact Stieltjes complement identity:
    `1 / (v^2 + u^2) = (1 / v^2) * (1 - u^2 / (v^2 + u^2))` for `v ≠ 0` and `v^2 + u^2 ≠ 0`. -/
theorem stieltjes_complement_identity (u v : K) (hv : v ≠ 0) (hd : v * v + u * u ≠ 0) :
    1 / (v * v + u * u) = (1 / (v * v)) * (1 - (u * u) / (v * v + u * u)) := by
  grind

/-- Exact affine rewrite of normalized sound attenuation:
    `8/(3 pi) + (8/pi)(1 - 2 u^2) = (16/pi)(2/3 - u^2)`. -/
theorem sound_attenuation_affine_rewrite (pi u : K) (hpi : pi ≠ 0) :
    8 / (3 * pi) + (8 / pi) * (1 - 2 * (u * u)) = (16 / pi) * (2 / 3 - u * u) := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h3 : (3 : K) ≠ 0 := by grind
  grind

/-- Lemma 3.1 (strict positivity of dual multiplier `B = -s` for negative supergradient `s`):
    If `f(c_s) <= f(0) - (pi/2) c_s^2` (from Jensen `int u^2 dsigma >= (int u dsigma)^2`)
    and `s` is any supergradient of `f` at `c_s > 0` (so `f(0) <= f(c_s) + s (0 - c_s)`),
    then `B = -s >= (pi/2) c_s > 0`. -/
theorem fenchel_supergradient_strict_pos
    (pi c_s f0 fc s : K)
    (hpi : 0 < pi) (hcs : 0 < c_s)
    (hjensen : fc ≤ f0 - (pi / 2) * (c_s * c_s))
    (hsup : f0 ≤ fc + s * (0 - c_s)) :
    (pi / 2) * c_s ≤ -s ∧ 0 < -s := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h2 : (0 : K) < 2 := by grind
  have hpi2 : 0 < pi / 2 := div_pos_of_pos hpi h2
  have hmul_ineq : (pi / 2) * (c_s * c_s) ≤ (-s) * c_s := by grind
  have hdiv := div_le_div_of_pos hmul_ineq hcs
  have hcs_ne : c_s ≠ 0 := by grind
  have hl : ((pi / 2) * (c_s * c_s)) / c_s = (pi / 2) * c_s := by grind
  have hr : ((-s) * c_s) / c_s = -s := by grind
  rw [hl, hr] at hdiv
  have hpos : 0 < (pi / 2) * c_s := OrderedRing.mul_pos hpi2 hcs
  exact ⟨hdiv, by grind⟩

/-- Strict monotonicity of `f(c) = (1/2) R Gamma_s^max(c)` via convex combination
    `sigma_theta = (1 - c1/c2) delta_0 + (c1/c2) sigma_2` and Jensen `m2 >= (pi/4)^2 c2^2`:
    gives `f(c1) - f(c2) >= (pi/2) c2 (c2 - c1) > 0` for `0 <= c1 < c2`. -/
theorem strict_monotonicity_from_jensen
    (pi c1 c2 m2 f1 f2 : K)
    (hpi : 0 < pi) (hc1 : 0 ≤ c1) (hc12 : c1 < c2)
    (hjensen : (pi / 4) * (pi / 4) * (c2 * c2) ≤ m2)
    (hf2 : f2 = 16 / (3 * pi) - (8 / pi) * m2)
    (hf1 : (1 - c1 / c2) * (16 / (3 * pi)) + (c1 / c2) * f2 ≤ f1) :
    (pi / 2) * c2 * (c2 - c1) ≤ f1 - f2 ∧ f2 < f1 := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hc2 : 0 < c2 := by grind
  have h2 : (0 : K) < 2 := by grind
  have h4 : (4 : K) ≠ 0 := by grind
  have h2ne : (2 : K) ≠ 0 := by grind
  have hstep1 : ((c2 - c1) / c2) * ((8 / pi) * m2) ≤ f1 - f2 := by
    have hrew : (1 - c1 / c2) * (16 / (3 * pi)) + (c1 / c2) * f2 - f2 =
        ((c2 - c1) / c2) * ((8 / pi) * m2) := by
      rw [hf2]; grind
    grind
  have hcoeff_pos : 0 < (c2 - c1) / c2 := div_pos_of_pos (by grind) hc2
  have h8pi_pos : 0 < 8 / pi := div_pos_of_pos (by grind) hpi
  have hprod_pos : 0 < ((c2 - c1) / c2) * (8 / pi) := OrderedRing.mul_pos hcoeff_pos h8pi_pos
  have hstep2 : ((c2 - c1) / c2) * ((8 / pi) * ((pi / 4) * (pi / 4) * (c2 * c2))) ≤
      ((c2 - c1) / c2) * ((8 / pi) * m2) := by
    have hdiff : 0 ≤ m2 - (pi / 4) * (pi / 4) * (c2 * c2) := by grind
    have hmul : 0 ≤ (((c2 - c1) / c2) * (8 / pi)) * (m2 - (pi / 4) * (pi / 4) * (c2 * c2)) :=
      OrderedRing.mul_nonneg (by grind) hdiff
    grind
  have hsimp : ((c2 - c1) / c2) * ((8 / pi) * ((pi / 4) * (pi / 4) * (c2 * c2))) =
      (pi / 2) * c2 * (c2 - c1) := by
    have h8 : (8 / pi) * ((pi / 4) * (pi / 4)) = pi / 2 := by
      have hmul : ((8 / pi) * ((pi / 4) * (pi / 4))) * (2 * 4 * 4 * pi) =
          (pi / 2) * (2 * 4 * 4 * pi) := by grind
      have hne : (2 * 4 * 4 * pi : K) ≠ 0 := by
        have hp : 0 < 2 * 4 * 4 * pi :=
          OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos h2 (by grind)) (by grind)) hpi
        grind
      have := congrArg (fun z => z * (2 * 4 * 4 * pi)⁻¹) hmul
      grind
    calc ((c2 - c1) / c2) * ((8 / pi) * ((pi / 4) * (pi / 4) * (c2 * c2)))
        = ((c2 - c1) / c2) * (((8 / pi) * ((pi / 4) * (pi / 4))) * (c2 * c2)) := by grind
      _ = ((c2 - c1) / c2) * ((pi / 2) * (c2 * c2)) := by rw [h8]
      _ = (pi / 2) * c2 * (c2 - c1) := by grind
  rw [hsimp] at hstep2
  have hge : (pi / 2) * c2 * (c2 - c1) ≤ f1 - f2 := by grind
  have hpos : 0 < (pi / 2) * c2 * (c2 - c1) :=
    OrderedRing.mul_pos (OrderedRing.mul_pos (div_pos_of_pos hpi h2) hc2) (by grind)
  exact ⟨hge, by grind⟩

end ReductionAndLegendre

/-! ## Section 2: Conformal Strip Coordinates & Weak Duality Algebra -/

section StripAndDuality

variable {K : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Exact hyperbolic identity of the strip dictionary:
    For `c_xi^2 - s_xi^2 = 1`, `c_eta^2 - s_eta^2 = 1`, `u = 1/c_xi`, `v = 1/s_eta`,
    `u / (v^2 + u^2) = (s_eta^2 / (2 c_eta)) * (1/(c_xi c_eta - s_xi s_eta) + 1/(c_xi c_eta + s_xi s_eta))`. -/
theorem hyperbolic_kernel_identity
    (c_xi s_xi c_eta s_eta : K)
    (hxi : c_xi * c_xi - s_xi * s_xi = 1)
    (heta : c_eta * c_eta - s_eta * s_eta = 1)
    (hcxi : 0 < c_xi) (hceta : 0 < c_eta) (hseta : 0 < s_eta)
    (hdm : c_xi * c_eta - s_xi * s_eta ≠ 0)
    (hdp : c_xi * c_eta + s_xi * s_eta ≠ 0) :
    let u := 1 / c_xi
    let v := 1 / s_eta
    u / (v * v + u * u) =
      (s_eta * s_eta) / (2 * c_eta) *
        (1 / (c_xi * c_eta - s_xi * s_eta) + 1 / (c_xi * c_eta + s_xi * s_eta)) := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hden_id : (c_xi * c_eta - s_xi * s_eta) * (c_xi * c_eta + s_xi * s_eta) =
      c_xi * c_xi + s_eta * s_eta := by
    have hce : c_eta * c_eta = 1 + s_eta * s_eta := by grind
    have hsx : s_xi * s_xi = c_xi * c_xi - 1 := by grind
    calc (c_xi * c_eta - s_xi * s_eta) * (c_xi * c_eta + s_xi * s_eta)
        = (c_xi * c_xi) * (c_eta * c_eta) - (s_xi * s_xi) * (s_eta * s_eta) := by grind
      _ = (c_xi * c_xi) * (1 + s_eta * s_eta) - (c_xi * c_xi - 1) * (s_eta * s_eta) := by
            rw [hce, hsx]
      _ = c_xi * c_xi + s_eta * s_eta := by grind
  have hsum_pos : 0 < c_xi * c_xi + s_eta * s_eta := by
    have h1 := sq_pos hcxi
    have h2p := sq_pos hseta
    grind
  have hvu_pos : 0 < (1 / s_eta) * (1 / s_eta) + (1 / c_xi) * (1 / c_xi) := by
    have h1 := sq_pos (div_pos_of_pos h01 hseta)
    have h2p := sq_pos (div_pos_of_pos h01 hcxi)
    grind
  have hlhs : (1 / c_xi) / ((1 / s_eta) * (1 / s_eta) + (1 / c_xi) * (1 / c_xi)) =
      (c_xi * (s_eta * s_eta)) / (c_xi * c_xi + s_eta * s_eta) := by
    clear hxi heta hceta hdm hdp hden_id
    have hcross : (1 / c_xi) * (c_xi * c_xi + s_eta * s_eta) =
        (c_xi * (s_eta * s_eta)) * ((1 / s_eta) * (1 / s_eta) + (1 / c_xi) * (1 / c_xi)) := by
      have hc_ne : c_xi ≠ 0 := by grind
      have hs_ne : s_eta ≠ 0 := by grind
      clear hvu_pos hsum_pos hcxi hseta
      grind
    have hne1 : (1 / s_eta) * (1 / s_eta) + (1 / c_xi) * (1 / c_xi) ≠ 0 := by grind
    have hne2 : c_xi * c_xi + s_eta * s_eta ≠ 0 := by grind
    have hmul := congrArg (fun z => z * ((1 / s_eta) * (1 / s_eta) + (1 / c_xi) * (1 / c_xi))⁻¹ *
      (c_xi * c_xi + s_eta * s_eta)⁻¹) hcross
    have hi1 : ((1 / s_eta) * (1 / s_eta) + (1 / c_xi) * (1 / c_xi)) *
        ((1 / s_eta) * (1 / s_eta) + (1 / c_xi) * (1 / c_xi))⁻¹ = 1 := Field.mul_inv_cancel hne1
    have hi2 : (c_xi * c_xi + s_eta * s_eta) * (c_xi * c_xi + s_eta * s_eta)⁻¹ = 1 :=
      Field.mul_inv_cancel hne2
    rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
    clear hcross hvu_pos hsum_pos hcxi hseta hne1 hne2
    grind
  have hsum_frac : 1 / (c_xi * c_eta - s_xi * s_eta) + 1 / (c_xi * c_eta + s_xi * s_eta) =
      (2 * c_xi * c_eta) / (c_xi * c_xi + s_eta * s_eta) := by
    have hne2 : c_xi * c_xi + s_eta * s_eta ≠ 0 := by grind
    have hstep : 1 / (c_xi * c_eta - s_xi * s_eta) + 1 / (c_xi * c_eta + s_xi * s_eta) =
        (2 * c_xi * c_eta) / ((c_xi * c_eta - s_xi * s_eta) * (c_xi * c_eta + s_xi * s_eta)) := by
      grind
    rw [hstep, hden_id]
  dsimp only
  rw [hlhs, hsum_frac]
  clear hxi heta hdm hdp hden_id hvu_pos hlhs hsum_frac
  have hne2 : c_xi * c_xi + s_eta * s_eta ≠ 0 := by grind
  have h2ce : 2 * c_eta ≠ 0 := by grind
  grind

/-- Boundary-atom normalization identity in strip coordinates:
    `int cosh(xi) dtau = 4/pi - (4/pi)(1 - p0) = (4/pi) p0`,
    and the weak-duality boundary term `(2/pi) r0 * (4/pi) p0 = (8/pi^2) r0 p0 >= 0`. -/
theorem boundary_atom_factor_four_over_pi (pi r0 p0 : K)
    (hpi : 0 < pi) (hr0 : 0 ≤ r0) (hp0 : 0 ≤ p0) :
    (4 / pi) - (4 / pi) * (1 - p0) = (4 / pi) * p0 ∧
    (2 / pi) * r0 * ((4 / pi) * p0) = (8 / (pi * pi)) * r0 * p0 ∧
    0 ≤ (8 / (pi * pi)) * r0 * p0 := by
  have hpi2_pos : 0 < pi * pi := sq_pos hpi
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h1 : (4 / pi) - (4 / pi) * (1 - p0) = (4 / pi) * p0 := by grind
  have h2 : (2 / pi) * r0 * ((4 / pi) * p0) = (8 / (pi * pi)) * r0 * p0 := by grind
  have h8 : 0 < 8 / (pi * pi) := div_pos_of_pos (by grind) hpi2_pos
  have h3 : 0 ≤ (8 / (pi * pi)) * r0 * p0 :=
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) hr0) hp0
  exact ⟨h1, h2, h3⟩

/-- Weak-duality algebraic rearrangement:
    Given `I_w - D_lam = D_r0 + D_mu + P` with `D_lam, D_r0, D_mu >= 0`, we have `P <= I_w`. -/
theorem weak_duality_algebraic_rearrangement
    (I_w D_lam D_r0 D_mu P : K)
    (h_lam : 0 ≤ D_lam) (h_r0 : 0 ≤ D_r0) (h_mu : 0 ≤ D_mu)
    (h_id : I_w - D_lam = D_r0 + D_mu + P) :
    P ≤ I_w := by
  grind

end StripAndDuality

/-! ## Section 3: Theorem 4.1 (Part B) & Corollary 4.3 Algebraic Core -/

section SandwichAndAsymptoticsAlgebra

variable {K : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- Pointwise domination algebra for the primal witness `sigma_Omega`:
    when `eps * pi * C^2 = 1`, we have `(2 * eps * C^2) / c^3 = 2 / (pi * c^3)`. -/
theorem primal_witness_envelope_algebra (pi eps C c : K)
    (hpi : pi ≠ 0) (hc : c ≠ 0) (heps : eps * pi * (C * C) = 1) :
    (2 * eps * (C * C)) / (c * c * c) = 2 / (pi * (c * c * c)) := by
  grind

/-- Primal excess strict lower bound algebra (Theorem 4.1 Part B):
    From `phi0 = eps * Omega^2 / 4`, `I_phi < eps * pi * Omega / 2`, `Omega = B + 2/pi`,
    and `eps * pi = 1 / C^2`, proves
    `2 * pi * phi0 - B * I_phi > (B + 2/pi) * (2/pi) / (2 * C^2)`. -/
theorem primal_excess_lower_algebra
    (pi B Omega eps C phi0 I_phi : K)
    (_hpi : 0 < pi) (hB : 0 < B) (hC : 0 < C)
    (hOmega : Omega = B + 2 / pi)
    (hphi0 : phi0 = eps * (Omega * Omega) / 4)
    (heps : eps * pi = 1 / (C * C))
    (hI : I_phi < eps * pi * Omega / 2) :
    ((B + 2 / pi) * (2 / pi)) / (2 * (C * C)) < 2 * pi * phi0 - B * I_phi := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hC2_pos : 0 < C * C := sq_pos hC
  have h1 : B * I_phi < B * (eps * pi * Omega / 2) := by
    have hd : 0 < eps * pi * Omega / 2 - I_phi := by grind
    have hm : 0 < B * (eps * pi * Omega / 2 - I_phi) := OrderedRing.mul_pos hB hd
    grind
  have h2_id : 2 * pi * phi0 - B * (eps * pi * Omega / 2) =
      ((B + 2 / pi) * (2 / pi)) / (2 * (C * C)) := by
    have h4 : (4 : K) ≠ 0 := by grind
    have h2 : (2 : K) ≠ 0 := by grind
    have hC2 : C * C ≠ 0 := by grind
    rw [hphi0, hOmega]
    grind
  grind

/-- Global minorant algebra (Theorem 4.1 Part B):
    For `x = (pi/2) B > 0`, `e > 2`, `E = exp(-x)` obeying `x * E <= 1/e` and `2 x E^2 <= 1/e`,
    proves `(1 + E/e)^2 < 1 + 1/x`, yielding `(4/(pi e)) B exp(-pi B/2) < L(B)` globally
    for every `B > 0`. -/
theorem global_minorant_factor_algebra
    (x e E : K)
    (hx : 0 < x) (he : 2 < e)
    (hb1 : x * E ≤ 1 / e)
    (hb2 : 2 * x * (E * E) ≤ 1 / e) :
    (1 + E / e) * (1 + E / e) < 1 + 1 / x := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have he_pos : 0 < e := by grind
  have h2_pos : (0 : K) < 2 := by grind
  have he2_pos : 0 < e * e := sq_pos he_pos
  have he3_pos : 0 < e * e * e := OrderedRing.mul_pos he2_pos he_pos
  have hterm1 : 2 * x * (E / e) ≤ 2 / (e * e) := by
    have hm : 2 * (x * E) ≤ 2 * (1 / e) := by grind
    have hd := div_le_div_of_pos hm he_pos
    have hl : 2 * (x * E) / e = 2 * x * (E / e) := by grind
    have hr : 2 * (1 / e) / e = 2 / (e * e) := by grind
    rw [hl, hr] at hd
    exact hd
  have hterm2 : x * ((E / e) * (E / e)) ≤ 1 / (2 * (e * e * e)) := by
    have hd := div_le_div_of_pos hb2 (OrderedRing.mul_pos h2_pos he2_pos)
    have hl : (2 * x * (E * E)) / (2 * (e * e)) = x * ((E / e) * (E / e)) := by grind
    have hr : (1 / e) / (2 * (e * e)) = 1 / (2 * (e * e * e)) := by grind
    rw [hl, hr] at hd
    exact hd
  have hsum_lt_one : 2 / (e * e) + 1 / (2 * (e * e * e)) < 1 := by
    have hpoly : 4 * e + 1 < 2 * (e * e * e) := by
      have hm1 : 4 < e * e := by
        have h : 0 < (e - 2) * (e + 2) := OrderedRing.mul_pos (by grind) (by grind)
        grind
      have hm2 : 4 * e < e * (e * e) := by
        have h : 0 < e * (e * e - 4) := OrderedRing.mul_pos he_pos (by grind)
        grind
      have hm3 : 8 < e * (e * e) := by
        have h : 0 < 4 * (e - 2) := OrderedRing.mul_pos (by grind) (by grind)
        grind
      grind
    have h2e3_pos : 0 < 2 * (e * e * e) := OrderedRing.mul_pos h2_pos he3_pos
    have hdiv := div_lt_div_of_pos hpoly h2e3_pos
    have hl : (4 * e + 1) / (2 * (e * e * e)) = 2 / (e * e) + 1 / (2 * (e * e * e)) := by grind
    have hr : (2 * (e * e * e)) / (2 * (e * e * e)) = 1 := by grind
    rw [hl, hr] at hdiv
    exact hdiv
  have hxsum : x * (2 * (E / e) + (E / e) * (E / e)) < 1 := by grind
  have hdivx := div_lt_div_of_pos hxsum hx
  have hlx : (x * (2 * (E / e) + (E / e) * (E / e))) / x = 2 * (E / e) + (E / e) * (E / e) := by
    grind
  rw [hlx] at hdivx
  grind

/-- Corollary 4.3 surrogate second-derivative positivity on `(4/pi, infty)`:
    `((pi * c1) / 2) * ((pi / 2) * B - 2) * E > 0` for `B > 4/pi`. -/
theorem legendre_convexity_second_deriv_pos
    (pi c1 B E : K)
    (hpi : 0 < pi) (hc1 : 0 < c1) (hE : 0 < E) (hB : 4 / pi < B) :
    0 < ((pi * c1) / 2) * ((pi / 2) * B - 2) * E := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have h2 : (0 : K) < 2 := by grind
  have hpi2 : 0 < pi / 2 := div_pos_of_pos hpi h2
  have hfact : 0 < (pi / 2) * B - 2 := by
    have hd : 0 < B - 4 / pi := by grind
    have hm : 0 < (pi / 2) * (B - 4 / pi) := OrderedRing.mul_pos hpi2 hd
    have heq : (pi / 2) * (B - 4 / pi) = (pi / 2) * B - 2 := by grind
    rw [heq] at hm
    exact hm
  have hlead : 0 < (pi * c1) / 2 := div_pos_of_pos (OrderedRing.mul_pos hpi hc1) h2
  exact OrderedRing.mul_pos (OrderedRing.mul_pos hlead hfact) hE

/-- Corollary 4.3 exact stationary value rewrite and strict `+1` bonus:
    At `delta = c1 * (y - 1) * E` with `y = (pi/2) B > 2` and `delta > 0`,
    `2 * (B * delta + c1 * B * E) = (4/pi) * delta * (y + y / (y - 1)) > (4/pi) * delta * (y + 1)`. -/
theorem legendre_optimal_value_rewrite
    (pi c1 B y E delta : K)
    (hpi : 0 < pi) (hdelta : 0 < delta) (hy : 2 < y)
    (hBy : y = (pi / 2) * B)
    (hstat : delta = c1 * (y - 1) * E) :
    2 * (B * delta + c1 * B * E) = (4 / pi) * delta * (y + y / (y - 1)) ∧
    (4 / pi) * delta * (y + 1) < 2 * (B * delta + c1 * B * E) := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hym1_pos : 0 < y - 1 := by grind
  have hval : 2 * (B * delta + c1 * B * E) = (4 / pi) * delta * (y + y / (y - 1)) := by
    have hB : B = (2 / pi) * y := by grind
    have hcE : c1 * E = delta / (y - 1) := by grind
    have hre : c1 * B * E = B * (c1 * E) := by grind
    rw [hre, hcE, hB]
    grind
  have hy_frac : 1 < y / (y - 1) := by
    have hd := div_lt_div_of_pos (show y - 1 < y by grind) hym1_pos
    have h1 : (y - 1) / (y - 1) = 1 := by grind
    rw [h1] at hd
    exact hd
  have hpos : 0 < (4 / pi) * delta :=
    OrderedRing.mul_pos (div_pos_of_pos (by grind) hpi) hdelta
  have hgt : (4 / pi) * delta * (y + 1) < (4 / pi) * delta * (y + y / (y - 1)) := by
    have hd : 0 < (y + y / (y - 1)) - (y + 1) := by grind
    have hm : 0 < ((4 / pi) * delta) * ((y + y / (y - 1)) - (y + 1)) :=
      OrderedRing.mul_pos hpos hd
    grind
  exact ⟨hval, by rw [hval]; exact hgt⟩

/-- Corollary 4.3 small-`B` floor gap algebra:
    Given `cosh_sq = (e^3 + 2 + e^(-3)) / 4` (i.e. `cosh(3/2)^2`) and `10 + 5 / e^3 < e^3`,
    proves `20 / (pi^2 * e^3) < 6 / (pi^2 * cosh_sq)`, comparing the small-`B` floor
    `L(4/pi)` against the surrogate upper bound `g(4/pi) <= 20 / (pi^2 * e^3)` for
    `delta <= 1 / (pi * e^3)` so that `inf_{B>0}[B delta + L(B)] >= g(B_*)`. -/
theorem legendre_small_B_floor_gap
    (pi e3 cosh_sq : K)
    (hpi : 0 < pi) (he3 : 0 < e3)
    (hcosh : 4 * cosh_sq = e3 + 2 + 1 / e3)
    (hgap : 10 + 5 / e3 < e3) :
    20 / ((pi * pi) * e3) < 6 / ((pi * pi) * cosh_sq) := by
  have h01 : (0 : K) < 1 := OrderedRing.zero_lt_one
  have hcosh_pos : 0 < cosh_sq := by
    have hinv : 0 < 1 / e3 := div_pos_of_pos h01 he3
    grind
  have h20 : 20 * cosh_sq < 6 * e3 := by grind
  have hpi2 : 0 < pi * pi := sq_pos hpi
  have hden_pos : 0 < (pi * pi) * e3 * cosh_sq :=
    OrderedRing.mul_pos (OrderedRing.mul_pos hpi2 he3) hcosh_pos
  have hd := div_lt_div_of_pos h20 hden_pos
  have hl : (20 * cosh_sq) / ((pi * pi) * e3 * cosh_sq) = 20 / ((pi * pi) * e3) := by grind
  have hr : (6 * e3) / ((pi * pi) * e3 * cosh_sq) = 6 / ((pi * pi) * cosh_sq) := by grind
  rw [hl, hr] at hd
  exact hd

end SandwichAndAsymptoticsAlgebra

/-! ## Section 4: Zero-Axiom Kernel-Verified Rational Constant Certificates -/

section RationalCertificates

/-- Exact integer certificate (0 axioms) establishing `0.4683985 < 4 / (pi * e) < 0.468399`
    conditional on `pi in [31415926/10^7, 31415927/10^7]` and `e in [27182818/10^7, 27182819/10^7]`.
    Certifies the 6-decimal rounding `4 / (pi * e) ≈ 0.468399`. -/
theorem cert_four_over_pi_e_bracket :
    4683985 * (31415927 * 27182819) < 4 * 10000000 * (10000000 * 10000000) ∧
    4 * 1000000 * (10000000 * 10000000) < 468399 * (31415926 * 27182818) := by
  decide

/-- Exact integer certificate (0 axioms) establishing `1.7769485 < (4 / pi) * e^(1/3) < 1.7769495`
    (cubed in exact integer arithmetic: `((4/pi) e^(1/3))^3 = 64 e / pi^3`) conditional on
    `pi in [31415926/10^7, 31415927/10^7]` and `e in [27182818/10^7, 27182819/10^7]`.
    Certifies the 6-decimal rounding `(4 / pi) * e^(1/3) ≈ 1.776949` for Proposition 4.2. -/
theorem cert_sharpened_prefactor_bracket :
    (17769485 * 17769485 * 17769485) * (31415927 * 31415927 * 31415927) <
      64 * 27182818 * (10000000 * 10000000 * 10000000 * 10000000 * 10000000) ∧
    64 * 27182819 * (10000000 * 10000000 * 10000000 * 10000000 * 10000000) <
      (17769495 * 17769495 * 17769495) * (31415926 * 31415926 * 31415926) := by
  decide

/-- Exact integer certificate (0 axioms) establishing `0.117099 < 1 / (pi * e) < 0.117100`
    and `0.015847 < 1 / (pi * e^3) < 0.015848` conditional on the same 7-digit rational
    enclosures of `pi` and `e`. -/
theorem cert_minorant_and_threshold_brackets :
    117099 * (31415927 * 27182819) < 1000000 * (10000000 * 10000000) ∧
    1000000 * (10000000 * 10000000) < 117100 * (31415926 * 27182818) ∧
    15847 * (31415927 * 27182819 * 27182819 * 27182819) <
      1000000 * (10000000 * 10000000 * 10000000 * 10000000) ∧
    1000000 * (10000000 * 10000000 * 10000000 * 10000000) <
      15848 * (31415926 * 27182818 * 27182818 * 27182818) := by
  decide

/-- Exact integer certificate (0 axioms) proving `10 + 5 / e^3 < e^3` for `e >= 27/10`,
    discharging the hypothesis of `legendre_small_B_floor_gap` without transcendental approximations. -/
theorem cert_cosh_3_2_gap_rational :
    10 * (27 * 27 * 27) * (10 * 10 * 10) + 5 * (10 * 10 * 10) * (10 * 10 * 10) <
      (27 * 27 * 27) * (27 * 27 * 27) := by
  decide

/-- Exact integer certificate (0 axioms) proving HSSW's single-circle stiff-fluid gap at `c_s = 1`
    satisfies `0.2537 < 32/(3 pi) - pi < 0.2538` conditional on `pi in [31415926/10^7, 31415927/10^7]`. -/
theorem cert_hssw_stiff_gap_bracket :
    2537 * (3 * 31415927 * 10000000) + 3 * 31415927 * 31415927 * 10000 <
      32 * 10000 * (10000000 * 10000000) ∧
    32 * 10000 * (10000000 * 10000000) <
      2538 * (3 * 31415926 * 10000000) + 3 * 31415926 * 31415926 * 10000 := by
  decide

/-- Exact integer certificate (0 axioms) proving the global `(1 - c_s)^(2/3)` prefactor of Remark 2.2
    obeys `6.225 < 2 * (48 pi / 5)^(1/3) < 6.226` (cubed in exact integer arithmetic) conditional on
    `pi in [31415926/10^7, 31415927/10^7]`. -/
theorem cert_global_23_constant_bracket :
    (6225 * 6225 * 6225) * 5 * 10000000 < 8 * 48 * 31415926 * (1000 * 1000 * 1000) ∧
    8 * 48 * 31415927 * (1000 * 1000 * 1000) < (6226 * 6226 * 6226) * 5 * 10000000 := by
  decide

end RationalCertificates

end StiffSoundHydrohedron
