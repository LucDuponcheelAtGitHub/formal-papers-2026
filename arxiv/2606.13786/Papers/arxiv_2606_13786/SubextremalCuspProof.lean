module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariadna Ribes Metidieri, Béatrice Bonga,
   Badri Krishnan, José Luis Jaramillo, "Universality in the Transition from Inspiral to Plunge
   for Extreme-Mass-Ratio-Inspirals: High-Accuracy Analytic Solutions and Catastrophe Theory",
   arXiv:2606.13786 (v2), https://arxiv.org/abs/2606.13786. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13786.KerrGeodesics
public import Papers.arxiv_2606_13786.PainleveTritronquee
public import Papers.arxiv_2606_13786.CatastropheTheory

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Subextremal Nonexistence of Cusp Crossing, Extremal Uniqueness, and Appendix C Repairs

Standard Lean axioms formalization of the quadruple-root cusp analysis, subextremal
nonexistence of cusp crossings, extremal uniqueness, Appendix C errata repairs and
monotonicity, fold-branch transversality, and printed `R_4` overlap check.

- **Main declarations**: `incMobiusR_zero_eq`, `HasQuadrupleRoot`, `quadrupleRoot_relations`,
  `quadrupleRoot_implies_cusp`, `cusp_circular_implies_quadrupleRoot`,
  `secondFold_fourthRoot_repaired`, `erratum_fold_r4_counterexample`, `cuspCondChiQ`,
  `cuspCondChiQMinus`, `cuspCondF`, `cuspCondChiQ_eq_cuspCondF`, `cuspCondChiQ_formal_limit_zero`,
  `hasQuadrupleRoot_implies_cuspCondChiQ`, `cuspCondF_eq_r`, `cuspCondF_neg_of_subextremal`,
  `cuspCondChiQ_neg_of_subextremal`, `subextremal_kerr_no_quadrupleRoot`,
  `subextremal_kerr_no_cusp_crossing`, `extremal_cuspCondChiQ_iff`, `extremal_cusp_unique`,
  `extremal_cusp_witness`, `appC_real_radicands_iff`, `appC_chi_ge_half_of_real_radicands`,
  `erratum_appC_domain_counterexample`, `cuspCondF_boundary_lo`, `cuspCondF_boundary_lo_neg`,
  `cuspCondF_boundary_lo_tendsto_zero`, `cuspCondF_boundary_hi_repaired`,
  `cuspCondF_boundary_hi_neg`, `erratum_appC_upperBoundary_counterexample`,
  `erratum_appC_nonmonotone_true_domain`, `cuspCondF_strictAntiOn_Icc`,
  `cuspCondF_near_extremal_expansion`, `foldBranchConstraint`, `hasDerivAt_foldBranchConstraint`,
  `fold_transversality_iff`, `erratum_transversality_counterexample`,
  `erratum_regionR4_printed_overlap`.
- **Source correspondence**: `main.tex`, Sec. III.A
  (Eq. (40), line 551), Sec. V.B.3 (Eqs. (95)–(102), lines 1057–1135), and App. C
  (Eqs. (C1)–(C11), lines 1269–1341); repairs to printed `r_4`, App. C simultaneous-negativity
  and `x = 1` endpoint claims, upper boundary `4\chi^4` vs `4\chi^2`, non-monotonicity on
  `(1/2, 2\chi^2)`, fold transversality signs, and printed `R_4` left endpoint.
-/

public section

namespace Papers.arxiv_2606_13786

open Asymptotics Filter Polynomial Set
open scoped Topology

private lemma rpow_mul_inv_one {x : ℝ} (hx : 0 < x) {p q : ℝ} (hpq : p + q = 0) :
    x ^ p * x ^ q = 1 := by rw [← Real.rpow_add hx, hpq, Real.rpow_zero]

private lemma rpow_pow_nat_eq {x : ℝ} (hx : 0 ≤ x) {p : ℝ} {n : ℕ} {q : ℝ}
    (hq : p * n = q) : (x ^ p) ^ n = x ^ q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hq]

private lemma two_rpow_ids :
    (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 ∧
      (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ) = 2 ∧
      ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) ∧
      ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 ∧
      ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 ∧
      ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 = 1 / 2 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  refine ⟨rpow_mul_inv_one (by norm_num) (by norm_num),
    by rw [← Real.rpow_add (by norm_num)]; norm_num,
    rpow_pow_nat_eq h2 (by norm_num : (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3),
    by rw [rpow_pow_nat_eq h2 (by norm_num : (1 / 3 : ℝ) * (3 : ℕ) = 1), Real.rpow_one],
    by rw [rpow_pow_nat_eq h2 (by norm_num : (2 / 3 : ℝ) * (3 : ℕ) = 2)]; norm_num,
    by rw [rpow_pow_nat_eq h2 (by norm_num : -(1 / 3 : ℝ) * (3 : ℕ) = -1),
      Real.rpow_neg_one]; norm_num⟩

private lemma quad_root_identity (r χ : ℝ) :
    (3 * r - r ^ 2 - χ ^ 2) ^ 2 - r * (2 * r - 1) * (2 * χ ^ 2 - r) =
      (r ^ 2 - 2 * r + χ ^ 2) ^ 2 + 4 * (1 - χ ^ 2) * r ^ 2 := by ring

private lemma chi_q_x_ids {χ q : ℝ} (hχ : 0 < χ) (hq : 0 < q) :
    let x := χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ)
    x ^ 3 = χ ^ 2 * q ∧ χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) = x ^ 2 ∧
      (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q =
        x ^ 2 * ((2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) := by
  intro x
  have hχ43 : χ ^ (4 / 3 : ℝ) = (χ ^ (2 / 3 : ℝ)) ^ 2 :=
    (rpow_pow_nat_eq hχ.le (by norm_num : (2 / 3 : ℝ) * (2 : ℕ) = 4 / 3)).symm
  have hq23 : q ^ (2 / 3 : ℝ) = (q ^ (1 / 3 : ℝ)) ^ 2 :=
    (rpow_pow_nat_eq hq.le (by norm_num : (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3)).symm
  have hx2 : χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) = x ^ 2 := by rw [hχ43, hq23]; dsimp only [x]; ring
  have hx3 : x ^ 3 = χ ^ 2 * q := by
    dsimp only [x]
    rw [mul_pow, rpow_pow_nat_eq hχ.le (by norm_num : (2 / 3 : ℝ) * (3 : ℕ) = 2),
      rpow_pow_nat_eq hq.le (by norm_num : (1 / 3 : ℝ) * (3 : ℕ) = 1), Real.rpow_one]; norm_num
  have hχ2 : χ ^ 2 ≠ 0 := (sq_pos_of_pos hχ).ne'
  refine ⟨hx3, hx2, ?_⟩
  rw [mul_assoc, hx2, show q = x ^ 3 / χ ^ 2 by field_simp; linarith]; ring

/-! ### 1. Cusp Singularity, Quadruple Root, and Second Fold Branch -/

/-- Inclined Möbius coordinate evaluated at `s = 0`. -/
theorem incMobiusR_zero_eq (M a E L Q : ℝ) :
    incMobiusR M a E L Q 0 = 2 * a ^ 2 * Q / (M * ((L - a * E) ^ 2 + Q)) := by
  rw [incMobiusR_apply, mul_zero, add_zero]

/-- Quadruple-root factorization `R(r) = -(1 - E^2) (r_cusp - r)^4` of `kerrRadialPoly`. -/
def HasQuadrupleRoot (M a E L Q r_cusp : ℝ) : Prop :=
  kerrRadialPoly M a E L Q = C (-(1 - E ^ 2)) * (C r_cusp - X) ^ 4

theorem hasQuadrupleRoot_def (M a E L Q r_cusp : ℝ) :
    HasQuadrupleRoot M a E L Q r_cusp =
      (kerrRadialPoly M a E L Q = C (-(1 - E ^ 2)) * (C r_cusp - X) ^ 4) := by rfl

@[simp, grind =] theorem hasQuadrupleRoot_iff {M a E L Q r_cusp : ℝ} :
    HasQuadrupleRoot M a E L Q r_cusp ↔
      kerrRadialPoly M a E L Q = C (-(1 - E ^ 2)) * (C r_cusp - X) ^ 4 := by rfl

/-- Pointwise potential identity from `HasQuadrupleRoot`. -/
theorem kerrRadialPot_of_hasQuadrupleRoot {M a E L Q r_cusp : ℝ}
    (h : HasQuadrupleRoot M a E L Q r_cusp) (r : ℝ) :
    kerrRadialPot M a E L Q r = -(1 - E ^ 2) * (r_cusp - r) ^ 4 := by
  rw [← eval_kerrRadialPoly, hasQuadrupleRoot_iff.mp h]
  simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X]

private lemma tripleRoot_of_quadrupleRoot {M a E L Q r_cusp : ℝ}
    (h : HasQuadrupleRoot M a E L Q r_cusp) :
    kerrRadialPoly M a E L Q = C (1 - E ^ 2) * (C r_cusp - X) ^ 3 * (X - C r_cusp) := by
  rw [hasQuadrupleRoot_iff.mp h]; simp only [map_neg]; ring

/-- Any quadruple root satisfies `IsISSO`. -/
theorem isISSO_of_hasQuadrupleRoot {M a E L Q r_cusp : ℝ}
    (h : HasQuadrupleRoot M a E L Q r_cusp) : IsISSO M a E L Q r_cusp :=
  isISSO_of_tripleRoot (tripleRoot_of_quadrupleRoot h)

/-- The fourth root of a quadruple-root ISSO equals `r_cusp = a^2 Q / ((1 - E^2) r_cusp^3)`. -/
theorem fourthRoot_eq_cusp_of_hasQuadrupleRoot {M a E L Q r_cusp : ℝ} (hE : E ^ 2 < 1)
    (hr : r_cusp ≠ 0) (h : HasQuadrupleRoot M a E L Q r_cusp) :
    r_cusp = a ^ 2 * Q / ((1 - E ^ 2) * r_cusp ^ 3) :=
  fourthRoot_eq_of_tripleRoot hE hr (tripleRoot_of_quadrupleRoot h)

private lemma quadrupleRoot_poly_expand (c r : ℝ) :
    C (-c) * (C r - X) ^ 4 =
      C (-c) * X ^ 4 + C (4 * c * r) * X ^ 3 + C (-6 * c * r ^ 2) * X ^ 2 +
        C (4 * c * r ^ 3) * X - C (c * r ^ 4) := by
  simp only [map_neg, map_mul, map_pow, C_ofNat]; ring

/-- Algebraic parameter relations forced by `HasQuadrupleRoot` when `0 < M` and `E^2 < 1`. -/
theorem quadrupleRoot_relations {M a E L Q r_cusp : ℝ} (hM : 0 < M) (hE : E ^ 2 < 1)
    (h : HasQuadrupleRoot M a E L Q r_cusp) :
    (1 - E ^ 2) * r_cusp = M / 2 ∧ L ^ 2 + Q + a ^ 2 * (1 - E ^ 2) = 3 * M * r_cusp ∧
      (L - a * E) ^ 2 + Q = r_cusp ^ 2 ∧ a ^ 2 * Q = (M / 2) * r_cusp ^ 3 ∧ 0 < r_cusp := by
  have hfac := hasQuadrupleRoot_iff.mp h; rw [quadrupleRoot_poly_expand] at hfac
  have hc3 := congrArg (·.coeff 3) hfac; have hc2 := congrArg (·.coeff 2) hfac
  have hc1 := congrArg (·.coeff 1) hfac; have hc0 := congrArg (·.coeff 0) hfac
  simp only [kerrRadialPoly_apply, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero, zero_sub] at hc3 hc2 hc1 hc0
  have h1 : (1 - E ^ 2) * r_cusp = M / 2 := by linarith
  have hr_pos : 0 < r_cusp := pos_of_mul_pos_right (by linarith) (sub_pos.mpr hE).le
  have h2 : L ^ 2 + Q + a ^ 2 * (1 - E ^ 2) = 3 * M * r_cusp := by
    linear_combination -hc2 + 6 * r_cusp * h1
  have h3 : (L - a * E) ^ 2 + Q = r_cusp ^ 2 := by
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hM.ne')
      (by linear_combination hc1 + 4 * r_cusp ^ 2 * h1)
  have h4 : a ^ 2 * Q = (M / 2) * r_cusp ^ 3 := by
    linear_combination -hc0 + r_cusp ^ 3 * h1
  exact ⟨h1, h2, h3, h4, hr_pos⟩

/-- A quadruple root satisfies the inclined cusp condition `incCuspX1 = incCuspX2 = 0`,
`incConstC = E^2`, `incMobiusR ... 0 = r_cusp`, and vanishing potential derivatives up to order
three. -/
theorem quadrupleRoot_implies_cusp {M a E L Q r_cusp : ℝ} (hM : 0 < M) (ha : 0 < a) (hQ : 0 < Q)
    (hE : E ^ 2 < 1) (h : HasQuadrupleRoot M a E L Q r_cusp) :
    incCuspX1 M a E L Q = 0 ∧ incCuspX2 M a E L Q = 0 ∧ incConstC M a E L Q = E ^ 2 ∧
      incMobiusR M a E L Q 0 = r_cusp ∧ kerrVeff M a E L Q r_cusp = E ^ 2 ∧
      deriv (kerrVeff M a E L Q) r_cusp = 0 ∧ deriv (deriv (kerrVeff M a E L Q)) r_cusp = 0 ∧
      deriv (deriv (deriv (kerrVeff M a E L Q))) r_cusp = 0 := by
  obtain ⟨h1, h2, h3, h4, hr_pos⟩ := quadrupleRoot_relations hM hE h
  have hM0 := hM.ne'; have hr0 := hr_pos.ne'
  have hP : (-a * E + L) ^ 2 + Q = r_cusp ^ 2 := by linear_combination h3
  have hK : a ^ 2 * (-1 + E ^ 2) - L ^ 2 - Q = -3 * M * r_cusp := by linear_combination -h2
  have h2aQ : 2 * a ^ 2 * Q = M * r_cusp ^ 3 := by linear_combination 2 * h4
  have hmob : incMobiusR M a E L Q 0 = r_cusp := by
    rw [incMobiusR_zero_eq, h3, h2aQ]; field_simp
  have hx1 : incCuspX1 M a E L Q = 0 := by
    rw [incCuspX1_apply, hK, hP]
    rw [show 4 * a ^ 4 * Q ^ 2 + 2 * a ^ 2 * (-3 * M * r_cusp) * Q * r_cusp ^ 2 +
        2 * M ^ 2 * (r_cusp ^ 2) ^ 3 = (2 * a ^ 2 * Q) ^ 2 -
        3 * M * r_cusp ^ 3 * (2 * a ^ 2 * Q) + 2 * M ^ 2 * (r_cusp ^ 2) ^ 3 by ring, h2aQ]
    ring
  have hx2 : incCuspX2 M a E L Q = 0 := by
    rw [incCuspX2_apply]
    rw [show -3 * (-a * E + L) ^ 4 * M ^ 2 + 2 * (-a ^ 4 * (-1 + E ^ 2) + a ^ 2 * L ^ 2 -
        3 * (-a * E + L) ^ 2 * M ^ 2) * Q + (2 * a ^ 2 - 3 * M ^ 2) * Q ^ 2 =
        -3 * M ^ 2 * ((-a * E + L) ^ 2 + Q) ^ 2 + (2 * a ^ 2 * Q) *
        (L ^ 2 + Q + a ^ 2 * (1 - E ^ 2)) by ring, hP, h2aQ, h2]
    ring
  have hisso := isISSO_of_hasQuadrupleRoot h
  have hisso' := hisso; rw [isISSO_iff] at hisso'
  have hcirc := hisso'.1; have hcirc' := hcirc; rw [isCircularOrbit_iff] at hcirc'
  obtain ⟨hc_iff, hd1_iff, hd2_iff, hd3_eq⟩ := kerrVeff_critical_iff_kerrRadialPot hr0
  have hV0 := hc_iff.mpr hcirc'.1
  have hV3 : deriv (deriv (deriv (kerrVeff M a E L Q))) r_cusp = 0 := by
    rw [hd3_eq hisso, deriv_deriv_deriv_kerrRadialPot, kerrRadialPotDr3_apply,
      show 24 * (E ^ 2 - 1) * r_cusp + 12 * M = -24 * ((1 - E ^ 2) * r_cusp) + 12 * M by ring,
      h1]
    ring
  have hC : incConstC M a E L Q = E ^ 2 := by
    have hden0 : M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * 0 ≠ 0 := by
      rw [mul_zero, add_zero, h3]; positivity
    have hk := kerrVeff_incMobiusR (s := 0) ha hQ hden0
    rw [hmob, hV0, cuspPotentialPaper_apply] at hk; linarith
  exact ⟨hx1, hx2, hC, hmob, hV0, (hd1_iff hcirc'.1).mpr hcirc'.2,
    (hd2_iff hcirc).mpr hisso'.2, hV3⟩

/-- Converse: vanishing cusp control parameters and circularity at `s = 0` imply
`HasQuadrupleRoot` at `incMobiusR M a E L Q 0`. -/
theorem cusp_circular_implies_quadrupleRoot {M a E L Q : ℝ} (hM : 0 < M) (ha : 0 < a) (hQ : 0 < Q)
    (_hE : E ^ 2 < 1) (hx1 : incCuspX1 M a E L Q = 0) (hx2 : incCuspX2 M a E L Q = 0)
    (hcirc : kerrVeff M a E L Q (incMobiusR M a E L Q 0) = E ^ 2) :
    HasQuadrupleRoot M a E L Q (incMobiusR M a E L Q 0) := by
  set P := (L - a * E) ^ 2 + Q; have hP : 0 < P := by dsimp only [P]; positivity
  set α := Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ); have hα : 0 < α := by positivity
  set r_cusp := incMobiusR M a E L Q 0
  have hr_cusp_eq : r_cusp = 2 * a ^ 2 * Q / (M * P) := incMobiusR_zero_eq M a E L Q
  have hr_cusp_pos : 0 < r_cusp := by rw [hr_cusp_eq]; positivity
  have hC : incConstC M a E L Q = E ^ 2 := by
    have hden0 : M * P + α * 0 ≠ 0 := by rw [mul_zero, add_zero]; positivity
    have hk := kerrVeff_incMobiusR (M := M) (a := a) (E := E) (L := L) (Q := Q) (s := 0)
      ha hQ hden0
    change kerrVeff M a E L Q r_cusp =
      incConstC M a E L Q + cuspPotentialPaper (incCuspX1 M a E L Q) (incCuspX2 M a E L Q) 0 at hk
    rw [hcirc, cuspPotentialPaper_apply] at hk; linarith
  set c := -((M * P / α) ^ 4 / 4)
  have heval : ∀ r ∈ Set.Ioi (0 : ℝ),
      (kerrRadialPoly M a E L Q).eval r = (C c * (C r_cusp - X) ^ 4).eval r := by
    intro r (hr : 0 < r)
    set s := (2 * a ^ 2 * Q / r - M * P) / α
    have hden_eq : M * P + α * s = 2 * a ^ 2 * Q / r := by dsimp only [s]; field_simp; ring
    have hden : M * P + α * s ≠ 0 := by rw [hden_eq]; positivity
    have hmob : incMobiusR M a E L Q s = r := by
      rw [incMobiusR_apply]; change 2 * a ^ 2 * Q / (M * P + α * s) = r; rw [hden_eq]; field_simp
    have hk := kerrVeff_incMobiusR (M := M) (a := a) (E := E) (L := L) (Q := Q) (s := s)
      ha hQ hden
    rw [hmob, hC, hx1, hx2, cuspPotentialPaper_apply] at hk
    have hrs : r * s = (M * P / α) * (r_cusp - r) := by
      have h2aQ : 2 * a ^ 2 * Q = r_cusp * (M * P) := by rw [hr_cusp_eq]; field_simp
      dsimp only [s]; rw [h2aQ]; field_simp
    rw [eval_kerrRadialPoly, show kerrRadialPot M a E L Q r =
      r ^ 4 * (E ^ 2 - kerrVeff M a E L Q r) by rw [kerrVeff_apply]; field_simp; ring,
      hk, show E ^ 2 - (E ^ 2 + (s ^ 4 / 4 + 0 * s ^ 2 / 2 + 0 * s)) = -(s ^ 4 / 4) by ring,
      show r ^ 4 * -(s ^ 4 / 4) = -((r * s) ^ 4 / 4) by ring, hrs]
    simp only [eval_mul, eval_pow, eval_sub, eval_C, eval_X, c]; ring
  have hpoly : kerrRadialPoly M a E L Q = C c * (C r_cusp - X) ^ 4 :=
    Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0 : ℝ)).mono heval)
  have hc4 := congrArg (·.coeff 4) hpoly
  have hLHS : (kerrRadialPoly M a E L Q).coeff 4 = E ^ 2 - 1 := by
    simp only [kerrRadialPoly_apply, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
      coeff_C, Nat.reduceEqDiff, ↓reduceIte, sub_zero, add_zero]
  have hRHS : (C c * (C r_cusp - X) ^ 4).coeff 4 = c := by
    rw [show C c * (C r_cusp - X) ^ 4 = C c * X ^ 4 + C (-4 * c * r_cusp) * X ^ 3 +
      C (6 * c * r_cusp ^ 2) * X ^ 2 + C (-4 * c * r_cusp ^ 3) * X + C (c * r_cusp ^ 4) by
      simp only [map_neg, map_mul, map_pow, C_ofNat]; ring]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte,
      add_zero]
  rw [hLHS, hRHS] at hc4
  rw [hasQuadrupleRoot_iff, hpoly, ← hc4, show E ^ 2 - 1 = -(1 - E ^ 2) by ring]

/-- Repaired Vieta formula for the second fold branch (`r_1 = r_2 = r_4 = r_fold ≠ r_3`):
`r_fold = a^2 Q / ((1 - E^2) r_3 r_fold^2)`. -/
theorem secondFold_fourthRoot_repaired {M a E L Q r_fold r_3 : ℝ} (hE : E ^ 2 < 1)
    (hr3 : r_3 ≠ 0) (hrf : r_fold ≠ 0)
    (hfac : kerrRadialPoly M a E L Q = C (1 - E ^ 2) * (C r_fold - X) ^ 3 * (X - C r_3)) :
    r_fold = a ^ 2 * Q / ((1 - E ^ 2) * r_3 * r_fold ^ 2) := by
  have hv := fourthRoot_eq_of_tripleRoot hE hrf hfac
  have h1E : 1 - E ^ 2 ≠ 0 := sub_ne_zero.mpr hE.ne'
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h1E hr3) (pow_ne_zero 2 hrf))]
  rw [eq_div_iff (mul_ne_zero h1E (pow_ne_zero 3 hrf))] at hv
  linear_combination hv

/-- Counterexample to the printed second-fold formula `r_4 = a^2 Q / ((1 - E^2) r_3 r_fold)`
at `M = 6, a = 4√2, E = 1/2, L = 15√2/4, Q = 15/8, r_fold = 2, r_3 = 10`. -/
theorem erratum_fold_r4_counterexample :
    let M : ℝ := 6; let a : ℝ := 4 * Real.sqrt 2; let E : ℝ := 1 / 2
    let L : ℝ := 15 * Real.sqrt 2 / 4; let Q : ℝ := 15 / 8
    let r_fold : ℝ := 2; let r_3 : ℝ := 10
    0 < M ∧ 0 < a ∧ a < M ∧ 0 < Q ∧ 0 < E ∧ E ^ 2 < 1 ∧ 0 < r_fold ∧ r_fold < r_3 ∧
      kerrRadialPoly M a E L Q = C (1 - E ^ 2) * (C r_fold - X) ^ 3 * (X - C r_3) ∧
      r_fold = a ^ 2 * Q / ((1 - E ^ 2) * r_3 * r_fold ^ 2) ∧
      r_fold ≠ a ^ 2 * Q / ((1 - E ^ 2) * r_3 * r_fold) := by
  intro M a E L Q r_fold r_3
  have ha2 : a ^ 2 = 32 := by dsimp only [a]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hL2 : L ^ 2 = 225 / 8 := by
    dsimp only [L]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hLu2 : (L - a * E) ^ 2 = 49 / 8 := by
    dsimp only [L, a, E]
    rw [show 15 * Real.sqrt 2 / 4 - 4 * Real.sqrt 2 * (1 / 2) = 7 * Real.sqrt 2 / 4 by ring]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hpoly : kerrRadialPoly M a E L Q = C (1 - E ^ 2) * (C r_fold - X) ^ 3 * (X - C r_3) := by
    rw [kerrRadialPoly_apply]
    rw [show C (1 - E ^ 2) * (C r_fold - X) ^ 3 * (X - C r_3) =
      C (-(1 - E ^ 2)) * X ^ 4 + C ((1 - E ^ 2) * (3 * r_fold + r_3)) * X ^ 3 +
        C (-(1 - E ^ 2) * (3 * r_fold ^ 2 + 3 * r_fold * r_3)) * X ^ 2 +
        C ((1 - E ^ 2) * (r_fold ^ 3 + 3 * r_fold ^ 2 * r_3)) * X -
        C ((1 - E ^ 2) * r_fold ^ 3 * r_3) by
      simp only [map_neg, map_mul, map_pow, map_add, map_sub, C_ofNat]; ring]
    rw [ha2, hL2, hLu2]; dsimp only [M, E, Q, r_fold, r_3]; norm_num
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  refine ⟨by norm_num, ha_pos, by dsimp only [M]; nlinarith [ha2], by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hpoly, ?_, ?_⟩ <;>
    · rw [show a ^ 2 * Q = 60 by rw [ha2]; dsimp only [Q]; norm_num]
      dsimp only [E, r_3, r_fold]; norm_num

/-! ### 2. Algebraic Cusp Condition, Subextremal Nonexistence, and Extremal Uniqueness -/

/-- Algebraic cusp-crossing equation in dimensionless variables `(χ, q)`. -/
noncomputable def cuspCondChiQ (χ q : ℝ) : ℝ :=
  χ ^ 2 + χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
    Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) -
    3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) +
    (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ)

theorem cuspCondChiQ_def (χ : ℝ) : cuspCondChiQ χ = fun q ↦
    χ ^ 2 + χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
      Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) -
      3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) +
      (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) := by rfl

@[simp, grind =] theorem cuspCondChiQ_apply (χ q : ℝ) : cuspCondChiQ χ q =
    χ ^ 2 + χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
      Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) -
      3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) +
      (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) := by rfl

/-- Retrograde-sign variant (`L - a E < 0`) of the algebraic cusp condition in `(χ, q)`. -/
noncomputable def cuspCondChiQMinus (χ q : ℝ) : ℝ :=
  χ ^ 2 - χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
    Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) -
    3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) +
    (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ)

theorem cuspCondChiQMinus_def (χ : ℝ) : cuspCondChiQMinus χ = fun q ↦
    χ ^ 2 - χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
      Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) -
      3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) +
      (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) := by rfl

@[simp, grind =] theorem cuspCondChiQMinus_apply (χ q : ℝ) : cuspCondChiQMinus χ q =
    χ ^ 2 - χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
      Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) -
      3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) +
      (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) := by rfl

/-- Reduced cusp condition function `F(χ, x)` in terms of `x = χ^{2/3} q^{1/3}`. -/
noncomputable def cuspCondF (χ x : ℝ) : ℝ :=
  χ ^ 2 + x * χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) *
    Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) -
    3 * (2 : ℝ) ^ (1 / 3 : ℝ) * x + (2 : ℝ) ^ (2 / 3 : ℝ) * x ^ 2

theorem cuspCondF_def (χ : ℝ) : cuspCondF χ = fun x ↦
    χ ^ 2 + x * χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) *
      Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) -
      3 * (2 : ℝ) ^ (1 / 3 : ℝ) * x + (2 : ℝ) ^ (2 / 3 : ℝ) * x ^ 2 := by rfl

@[simp, grind =] theorem cuspCondF_apply (χ x : ℝ) : cuspCondF χ x =
    χ ^ 2 + x * χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) *
      Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) -
      3 * (2 : ℝ) ^ (1 / 3 : ℝ) * x + (2 : ℝ) ^ (2 / 3 : ℝ) * x ^ 2 := by rfl

/-- Exact identification `cuspCondChiQ χ q = cuspCondF χ (χ^{2/3} q^{1/3})` for `0 < χ, q`. -/
theorem cuspCondChiQ_eq_cuspCondF {χ q : ℝ} (hχ : 0 < χ) (hq : 0 < q) :
    cuspCondChiQ χ q = cuspCondF χ (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ)) := by
  set x := χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ)
  obtain ⟨_, hx2, hrad⟩ := chi_q_x_ids hχ hq
  have hsq : Real.sqrt (x ^ 2 * ((2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2)) =
      x * Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq (by positivity)]
  rw [cuspCondChiQ_apply, cuspCondF_apply, hrad, hsq,
    show (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * (χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ)) by ring, hx2]
  dsimp only [x]; ring

/-- Formal limit `χ → 0⁺` of Eq. (101) (`main.tex:1273`): for any `q > 0`, the combined-radicand
form of the cusp condition has strictly positive radicand for sufficiently small `χ > 0` and
converges to `0` along `𝓝[>] 0` (without evaluating at the singular point `χ = 0`). -/
theorem cuspCondChiQ_formal_limit_zero {q : ℝ} (hq : 0 < q) :
    (∀ᶠ χ in 𝓝[>] (0 : ℝ),
      0 < χ ^ 2 * (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
        ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q)) ∧
    Tendsto (fun χ : ℝ ↦ χ ^ 2 + Real.sqrt (χ ^ 2 *
        (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
        ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q)) -
      3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) +
      (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hrad_eq : ∀ {χ : ℝ}, 0 < χ →
      χ ^ 2 * (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ))) *
        ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) =
      (4 * χ ^ 2 - (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) / q ^ (1 / 3 : ℝ)) *
        ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) := by
    intro χ hχ
    have hχ23 : χ ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hχ _).ne'
    have hq13 : q ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq _).ne'
    have hχ2 : χ ^ 2 = χ ^ (4 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hχ]; norm_num
    field_simp [hχ23, hq13]; rw [hχ2]; ring
  have h1 : Tendsto (fun χ : ℝ ↦ (4 * χ ^ (2 / 3 : ℝ) - (2 : ℝ) ^ (2 / 3 : ℝ) / q ^ (1 / 3 : ℝ)))
      (𝓝[>] 0) (𝓝 (-((2 : ℝ) ^ (2 / 3 : ℝ) / q ^ (1 / 3 : ℝ)))) := by
    have hcont : ContinuousAt
        (fun χ : ℝ ↦ 4 * χ ^ (2 / 3 : ℝ) - (2 : ℝ) ^ (2 / 3 : ℝ) / q ^ (1 / 3 : ℝ)) 0 :=
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 (2 / 3) (Or.inr (by norm_num)))).sub
        continuousAt_const
    simpa [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)] using
      tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have h2 : Tendsto (fun χ : ℝ ↦ (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q)
      (𝓝[>] 0) (𝓝 (-q)) := by
    have hcont : ContinuousAt
        (fun χ : ℝ ↦ (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) 0 :=
      ((continuousAt_const.mul
        (Real.continuousAt_rpow_const 0 (4 / 3) (Or.inr (by norm_num)))).mul
        continuousAt_const).sub continuousAt_const
    simpa [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)] using
      tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      h1.eventually (gt_mem_nhds (neg_lt_zero.mpr (by positivity))),
      h2.eventually (gt_mem_nhds (neg_lt_zero.mpr hq))] with χ hχ h1' h2'
    rw [hrad_eq hχ]
    have hfac : 4 * χ ^ 2 - (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) / q ^ (1 / 3 : ℝ) =
        χ ^ (4 / 3 : ℝ) * (4 * χ ^ (2 / 3 : ℝ) - (2 : ℝ) ^ (2 / 3 : ℝ) / q ^ (1 / 3 : ℝ)) := by
      have hχ2 : χ ^ 2 = χ ^ (4 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hχ]; norm_num
      rw [hχ2]; ring
    rw [hfac]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hχ _) h1') h2'
  · let g : ℝ → ℝ := fun χ ↦ χ ^ 2 + Real.sqrt
        ((4 * χ ^ 2 - (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) / q ^ (1 / 3 : ℝ)) *
          ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q)) -
      3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) +
      (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ)
    have hg_cont : ContinuousAt g 0 := by
      have h43 : ContinuousAt (fun χ : ℝ ↦ χ ^ (4 / 3 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (4 / 3) (Or.inr (by norm_num))
      have h23 : ContinuousAt (fun χ : ℝ ↦ χ ^ (2 / 3 : ℝ)) 0 :=
        Real.continuousAt_rpow_const 0 (2 / 3) (Or.inr (by norm_num))
      exact (((continuousAt_id.pow 2).add
        ((((continuousAt_const.mul (continuousAt_id.pow 2)).sub
          ((continuousAt_const.mul h43).div_const _)).mul
          (((continuousAt_const.mul h43).mul continuousAt_const).sub
            continuousAt_const)).sqrt)).sub
        ((continuousAt_const.mul h23).mul continuousAt_const)).add
        ((continuousAt_const.mul h43).mul continuousAt_const)
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0),
        Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
      norm_num
    refine (tendsto_nhdsWithin_of_tendsto_nhds (hg0 ▸ hg_cont.tendsto)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with χ hχ
    dsimp only [g]; rw [hrad_eq hχ]

/-- Any positive-energy bound quadruple root satisfies the algebraic cusp condition. -/
theorem hasQuadrupleRoot_implies_cuspCondChiQ {M a E L Q r_cusp : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hQ : 0 < Q) (hE0 : 0 < E) (hE : E ^ 2 < 1) (h : HasQuadrupleRoot M a E L Q r_cusp) :
    let χ := a / M; let q := Q / M ^ 2; let x := χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ)
    r_cusp / M = (2 : ℝ) ^ (1 / 3 : ℝ) * x ∧ 0 < 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x ∧
      0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2 ∧
      (0 ≤ L - a * E → cuspCondChiQ χ q = 0) ∧
      (L - a * E < 0 → cuspCondChiQMinus χ q = 0) := by
  intro χ q x
  obtain ⟨h1, h2, h3, h4, hr_pos⟩ := quadrupleRoot_relations hM hE h
  have hM0 := hM.ne'; have hχ : 0 < χ := div_pos ha hM; have hq : 0 < q := by positivity
  have hx : 0 < x := by positivity
  obtain ⟨hx3, hx2, hrad_fac⟩ := chi_q_x_ids hχ hq
  obtain ⟨_, h2p, h2_23, h2c, _, _⟩ := two_rpow_ids
  set ρ := r_cusp / M; have hρ_pos : 0 < ρ := div_pos hr_pos hM
  have h2aQ : 2 * a ^ 2 * Q = M * r_cusp ^ 3 := by linear_combination 2 * h4
  have hρ3 : ρ ^ 3 = 2 * χ ^ 2 * q := by dsimp only [ρ, χ, q]; field_simp; linarith
  have hr_eq : ρ = (2 : ℝ) ^ (1 / 3 : ℝ) * x :=
    (pow_left_inj₀ hρ_pos.le (by positivity) (by norm_num : 3 ≠ 0)).mp
      (by rw [hρ3, mul_pow, h2c, hx3]; ring)
  have h1mE2 : (1 - E ^ 2) * ρ = 1 / 2 := by
    dsimp only [ρ]; rw [mul_div_assoc', div_eq_iff hM0]; linarith
  have h2ρ : 2 / ρ = (2 : ℝ) ^ (2 / 3 : ℝ) / x := by
    rw [hr_eq, div_eq_div_iff (mul_ne_zero (by positivity) hx.ne') hx.ne']
    calc 2 * x = ((2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (2 / 3 : ℝ)) * x := by rw [h2p]
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (1 / 3 : ℝ) * x) := by ring
  have hE2_eq : 4 * E ^ 2 = 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x := by
    rw [← h2ρ]; have hρ0 := hρ_pos.ne'; field_simp; linear_combination -4 * h1mE2
  have hsq1 : Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) = 2 * E := by
    rw [← hE2_eq, show 4 * E ^ 2 = (2 * E) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hρ2 : (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) = ρ ^ 2 := by
    have htmp : ρ ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) * x ^ 2 := by rw [hr_eq, mul_pow, h2_23]
    rw [mul_assoc, hx2, htmp]
  have hLu_sq : ((L - a * E) / M) ^ 2 =
      (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q := by
    rw [hρ2]; dsimp only [ρ, q]; field_simp; linear_combination h3
  have hrad2_nn : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2 :=
    nonneg_of_mul_nonneg_right (hrad_fac ▸ hLu_sq ▸ sq_nonneg _) (sq_pos_of_pos hx)
  have hsum : χ ^ 2 + 2 * χ * E * ((L - a * E) / M) - 3 * ρ + ρ ^ 2 = 0 := by
    have htmp : a ^ 2 + 2 * a * E * (L - a * E) - 3 * M * r_cusp + r_cusp ^ 2 = 0 := by
      linear_combination h2 - h3
    dsimp only [χ, ρ]; field_simp; linarith
  have h3ρ : 3 * (2 : ℝ) ^ (1 / 3 : ℝ) * χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ) = 3 * ρ := by
    rw [hr_eq]; dsimp only [x]; ring
  refine ⟨hr_eq, hE2_eq ▸ by positivity, hrad2_nn, fun hp ↦ ?_, fun hn ↦ ?_⟩
  · rw [cuspCondChiQ_apply, hsq1, ← hLu_sq, Real.sqrt_sq (div_nonneg hp hM.le), h3ρ, hρ2]
    linear_combination hsum
  · rw [cuspCondChiQMinus_apply, hsq1, ← hLu_sq,
      show ((L - a * E) / M) ^ 2 = (-((L - a * E) / M)) ^ 2 by ring,
      Real.sqrt_sq (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hn.le hM.le)), h3ρ, hρ2]
    linear_combination hsum

/-- Exact change of variables `r = 2^{1/3} x` rewriting `cuspCondF` into a single square root. -/
theorem cuspCondF_eq_r {χ x : ℝ} (hχ : 0 < χ) (hx : 0 < x)
    (h1 : 0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) (_h2 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) :
    let r := (2 : ℝ) ^ (1 / 3 : ℝ) * x
    cuspCondF χ x = χ ^ 2 - 3 * r + r ^ 2 + Real.sqrt (r * (2 * r - 1) * (2 * χ ^ 2 - r)) := by
  intro r
  obtain ⟨_, h2p, h2_23, h2c, _, _⟩ := two_rpow_ids
  have hr2 : r ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) * x ^ 2 := by dsimp only [r]; rw [mul_pow, h2_23]
  have hprod : (x * χ) ^ 2 * ((4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) *
      ((2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2)) = r * (2 * r - 1) * (2 * χ ^ 2 - r) := by
    have hx0 := hx.ne'; have hχ0 := hχ.ne'
    set α := (2 : ℝ) ^ (1 / 3 : ℝ)
    have hα2 : (2 : ℝ) ^ (2 / 3 : ℝ) = α ^ 2 := h2_23.symm
    have hα3 : α ^ 3 = 2 := h2c
    have hα4 : α ^ 4 = 2 * α := by rw [pow_succ', hα3, mul_comm]
    have hL : (x * χ) ^ 2 * ((4 - α ^ 2 / x) * (α ^ 2 - x / χ ^ 2)) =
        -4 * x ^ 3 + 4 * α ^ 2 * x ^ 2 * χ ^ 2 + α ^ 2 * x ^ 2 - α ^ 4 * x * χ ^ 2 := by
      field_simp; ring
    have hR : (α * x) * (2 * (α * x) - 1) * (2 * χ ^ 2 - α * x) =
        -2 * α ^ 3 * x ^ 3 + 4 * α ^ 2 * x ^ 2 * χ ^ 2 + α ^ 2 * x ^ 2 - 2 * α * x * χ ^ 2 := by
      ring
    dsimp only [r]; rw [hα2, hL, hR, hα3, hα4]; ring
  have hsqrt : x * χ * Real.sqrt (4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) *
      Real.sqrt ((2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) =
      Real.sqrt (r * (2 * r - 1) * (2 * χ ^ 2 - r)) := by
    rw [← hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hx hχ).le,
      Real.sqrt_mul h1]; ring
  rw [cuspCondF_apply, hsqrt, hr2]; dsimp only [r]; ring

/-- Core subextremal nonexistence: `cuspCondF χ x < 0` for all `0 < χ < 1` and real radicands. -/
theorem cuspCondF_neg_of_subextremal {χ x : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hx : 0 < x)
    (h1 : 0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) (h2 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) :
    cuspCondF χ x < 0 := by
  rw [cuspCondF_eq_r hχ0 hx h1 h2]
  set r := (2 : ℝ) ^ (1 / 3 : ℝ) * x; have hr_pos : 0 < r := mul_pos (by positivity) hx
  obtain ⟨_, h2p, _, _, _, _⟩ := two_rpow_ids
  have hr_lo : 1 / 2 ≤ r := by
    have hle := mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mp (sub_nonneg.mp h1))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ))
    rw [mul_comm ((2 : ℝ) ^ (2 / 3 : ℝ)), h2p] at hle
    dsimp only [r]; linarith
  have hr_hi : r ≤ 2 * χ ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hχ0)).mp (sub_nonneg.mp h2))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ))
    rw [← mul_assoc, h2p] at hle
    dsimp only [r]; linarith
  have hχ2_lt : χ ^ 2 < 1 := by nlinarith
  have hpos_lin : 0 < 3 * r - r ^ 2 - χ ^ 2 := by
    rw [show 3 * r - r ^ 2 - χ ^ 2 = (r - 1 / 2) * (2 * χ ^ 2 - r) + (5 / 2 - 2 * χ ^ 2) * r by
      ring]; nlinarith
  have hrad_nn : 0 ≤ r * (2 * r - 1) * (2 * χ ^ 2 - r) :=
    mul_nonneg (mul_nonneg hr_pos.le (by linarith)) (by linarith)
  have hdiff : 0 < (3 * r - r ^ 2 - χ ^ 2) ^ 2 - r * (2 * r - 1) * (2 * χ ^ 2 - r) := by
    rw [quad_root_identity]
    have : 0 < 4 * (1 - χ ^ 2) * r ^ 2 :=
      mul_pos (mul_pos (by norm_num) (sub_pos.mpr hχ2_lt)) (sq_pos_of_pos hr_pos)
    linarith [sq_nonneg (r ^ 2 - 2 * r + χ ^ 2)]
  nlinarith [Real.sq_sqrt hrad_nn, Real.sqrt_nonneg (r * (2 * r - 1) * (2 * χ ^ 2 - r))]

/-- Nonexistence in `(χ, q)` variables: `cuspCondChiQ χ q < 0` for all `0 < χ < 1` and `q > 0`
with real radicands. -/
theorem cuspCondChiQ_neg_of_subextremal {χ q : ℝ} (hχ0 : 0 < χ) (hχ1 : χ < 1) (hq : 0 < q)
    (h1 : 0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / (χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ)))
    (h2 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) :
    cuspCondChiQ χ q < 0 := by
  rw [cuspCondChiQ_eq_cuspCondF hχ0 hq]
  set x := χ ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ); have hx : 0 < x := by positivity
  obtain ⟨_, _, hrad⟩ := chi_q_x_ids hχ0 hq
  exact cuspCondF_neg_of_subextremal hχ0 hχ1 hx h1
    (nonneg_of_mul_nonneg_right (hrad ▸ h2) (sq_pos_of_pos hx))

private lemma quadrupleRoot_dimless_sq {M a E L Q r_cusp : ℝ} (hM : 0 < M) (hE : E ^ 2 < 1)
    (h : HasQuadrupleRoot M a E L Q r_cusp) :
    0 < r_cusp / M ∧ (3 * (r_cusp / M) - (r_cusp / M) ^ 2 - (a / M) ^ 2) ^ 2 -
      (r_cusp / M) * (2 * (r_cusp / M) - 1) * (2 * (a / M) ^ 2 - (r_cusp / M)) = 0 := by
  obtain ⟨h1, h2, h3, h4, hr_pos⟩ := quadrupleRoot_relations hM hE h
  set r := r_cusp / M; set χ := a / M; have hM0 := hM.ne'; have hr' : 0 < r := div_pos hr_pos hM
  have hsum : (L - a * E) * (2 * a * E) = 3 * M * r_cusp - r_cusp ^ 2 - a ^ 2 := by
    linear_combination h2 - h3
  have hsq : (3 * M * r_cusp - r_cusp ^ 2 - a ^ 2) ^ 2 * r_cusp =
      (2 * r_cusp - M) * (2 * a ^ 2 * r_cusp ^ 2 - M * r_cusp ^ 3) := by
    have hE2 : 2 * r_cusp * E ^ 2 = 2 * r_cusp - M := by linear_combination -2 * h1
    have hL2 : (L - a * E) ^ 2 = r_cusp ^ 2 - Q := by linear_combination h3
    have hbase : (3 * M * r_cusp - r_cusp ^ 2 - a ^ 2) ^ 2 =
        4 * a ^ 2 * E ^ 2 * (L - a * E) ^ 2 := by rw [← hsum]; ring
    have hm : (3 * M * r_cusp - r_cusp ^ 2 - a ^ 2) ^ 2 * r_cusp =
        (2 * r_cusp * E ^ 2) * (2 * a ^ 2 * (L - a * E) ^ 2) := by
      linear_combination r_cusp * hbase
    have h2aQ : 2 * a ^ 2 * Q = M * r_cusp ^ 3 := by linear_combination 2 * h4
    rw [hE2, hL2] at hm
    rw [hm, show 2 * a ^ 2 * (r_cusp ^ 2 - Q) = 2 * a ^ 2 * r_cusp ^ 2 - 2 * a ^ 2 * Q by ring,
      h2aQ]
  have hsc : ((3 * r - r ^ 2 - χ ^ 2) ^ 2 - r * (2 * r - 1) * (2 * χ ^ 2 - r)) * r = 0 := by
    dsimp only [r, χ]; field_simp; linear_combination hsq
  exact ⟨hr', (mul_eq_zero.mp hsc).resolve_right hr'.ne'⟩

/-- **No subextremal Kerr quadruple root**: for all `0 < M`, `0 < a < M`, `0 < Q`, `E^2 < 1`,
and all `L, r_cusp : ℝ`, `¬ HasQuadrupleRoot M a E L Q r_cusp`. -/
theorem subextremal_kerr_no_quadrupleRoot {M a E L Q r_cusp : ℝ} (hM : 0 < M) (ha : 0 < a)
    (haM : a < M) (_hQ : 0 < Q) (hE : E ^ 2 < 1) : ¬ HasQuadrupleRoot M a E L Q r_cusp := by
  intro h
  obtain ⟨hr, hzero⟩ := quadrupleRoot_dimless_sq hM hE h
  rw [quad_root_identity] at hzero
  have hχ0 : 0 < a / M := div_pos ha hM
  have hχ1 : a / M < 1 := (div_lt_one hM).mpr haM
  have h1m : 0 < 1 - (a / M) ^ 2 := sub_pos.mpr (by nlinarith)
  have hpos : 0 < 4 * (1 - (a / M) ^ 2) * (r_cusp / M) ^ 2 := by positivity
  linarith [sq_nonneg ((r_cusp / M) ^ 2 - 2 * (r_cusp / M) + (a / M) ^ 2)]

/-- **No subextremal Kerr cusp crossing**: `incCuspX1 = 0 ∧ incCuspX2 = 0 ∧ V_eff(r_0) = E^2`
cannot hold for `0 < M`, `0 < a < M`, `0 < Q`, `E^2 < 1`. -/
theorem subextremal_kerr_no_cusp_crossing {M a E L Q : ℝ} (hM : 0 < M) (ha : 0 < a) (haM : a < M)
    (hQ : 0 < Q) (hE : E ^ 2 < 1) :
    ¬ (incCuspX1 M a E L Q = 0 ∧ incCuspX2 M a E L Q = 0 ∧
      kerrVeff M a E L Q (incMobiusR M a E L Q 0) = E ^ 2) := by
  rintro ⟨hx1, hx2, hcirc⟩
  exact subextremal_kerr_no_quadrupleRoot hM ha haM hQ hE
    (cusp_circular_implies_quadrupleRoot hM ha hQ hE hx1 hx2 hcirc)

/-- Extremal algebraic uniqueness: at `χ = 1`, `cuspCondChiQ 1 q = 0 ↔ q = 1 / 2`. -/
theorem extremal_cuspCondChiQ_iff {q : ℝ} (hq : 0 < q)
    (h1 : 0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / ((1 : ℝ) ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ)))
    (h2 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (1 : ℝ) ^ (4 / 3 : ℝ) * q ^ (2 / 3 : ℝ) - q) :
    cuspCondChiQ 1 q = 0 ↔ q = 1 / 2 := by
  rw [cuspCondChiQ_eq_cuspCondF one_pos hq]
  set x := (1 : ℝ) ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ); have hx_pos : 0 < x := by positivity
  obtain ⟨hx3, _, hrad⟩ := chi_q_x_ids one_pos hq
  have h2' : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / (1 : ℝ) ^ 2 :=
    nonneg_of_mul_nonneg_right (hrad ▸ h2) (sq_pos_of_pos hx_pos)
  rw [cuspCondF_eq_r one_pos hx_pos h1 h2']
  set r := (2 : ℝ) ^ (1 / 3 : ℝ) * x
  obtain ⟨_, h2p, _, h2c, _, _⟩ := two_rpow_ids
  have hr_cube : r ^ 3 = 2 * q := by dsimp only [r]; rw [mul_pow, h2c, hx3]; ring
  have hrad_nn : 0 ≤ r * (2 * r - 1) * (2 * (1 : ℝ) ^ 2 - r) := by
    have hlo := mul_le_mul_of_nonneg_right ((div_le_iff₀ hx_pos).mp (sub_nonneg.mp h1))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ))
    rw [mul_comm ((2 : ℝ) ^ (2 / 3 : ℝ)), h2p] at hlo
    have hhi := mul_le_mul_of_nonneg_left (by linarith : x ≤ (2 : ℝ) ^ (2 / 3 : ℝ))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ))
    rw [h2p] at hhi
    have : 1 / 2 ≤ r := by dsimp only [r]; linarith
    have : r ≤ 2 := by dsimp only [r]; linarith
    exact mul_nonneg (mul_nonneg (mul_pos (by positivity) hx_pos).le (by linarith)) (by linarith)
  constructor
  · intro hz
    have hsq : Real.sqrt (r * (2 * r - 1) * (2 * (1 : ℝ) ^ 2 - r)) = 3 * r - r ^ 2 - 1 := by
      linarith
    have hsq2 : (3 * r - r ^ 2 - 1 ^ 2) ^ 2 = r * (2 * r - 1) * (2 * 1 ^ 2 - r) := by
      rw [← Real.sq_sqrt hrad_nn, hsq]; ring
    have hid : (r - 1) ^ 4 = 0 := by linear_combination -(quad_root_identity r 1) + hsq2
    have hsq0 : (r - 1) ^ 2 = 0 := sq_eq_zero_iff.mp (by linear_combination hid)
    have hr1 : r = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [hr1, one_pow] at hr_cube; linarith
  · rintro rfl
    have hr1 : r = 1 := (pow_left_inj₀ (mul_pos (by positivity) hx_pos).le zero_le_one
      (by norm_num : 3 ≠ 0)).mp (by rw [hr_cube]; norm_num)
    rw [hr1]; norm_num

/-- **Extremal Kerr cusp uniqueness**: for `0 < M, 0 < Q, 0 < E, E^2 < 1`, a quadruple root
at `a = M` occurs iff `(Q, r_cusp, E, L) = (M^2/2, M, 1/√2, √2 M)`. -/
theorem extremal_cusp_unique {M E L Q r_cusp : ℝ} (hM : 0 < M) (_hQ : 0 < Q) (hE0 : 0 < E)
    (hE : E ^ 2 < 1) :
    HasQuadrupleRoot M M E L Q r_cusp ↔
      Q = M ^ 2 / 2 ∧ r_cusp = M ∧ E = 1 / Real.sqrt 2 ∧ L = Real.sqrt 2 * M := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, _⟩ := quadrupleRoot_relations hM hE h
    obtain ⟨_, hzero⟩ := quadrupleRoot_dimless_sq hM hE h
    rw [div_self hM.ne'] at hzero
    have hid : (r_cusp / M - 1) ^ 4 = 0 := by
      linear_combination -(quad_root_identity (r_cusp / M) 1) + hzero
    have hsq0 : (r_cusp / M - 1) ^ 2 = 0 := sq_eq_zero_iff.mp (by linear_combination hid)
    have hr1 : r_cusp / M = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hrc : r_cusp = M := (div_eq_one_iff_eq hM.ne').mp hr1
    rw [hrc] at h1 h2 h3 h4
    have hM0 := hM.ne'
    have hQ_eq : Q = M ^ 2 / 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hM0) (by linear_combination h4)
    have hE2_val : E ^ 2 = 1 / 2 := by
      linarith [mul_left_cancel₀ hM0 (by linear_combination h1 : M * (1 - E ^ 2) = M * (1 / 2))]
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hE_eq : E = 1 / Real.sqrt 2 :=
      (sq_eq_sq₀ hE0.le (by positivity)).mp (by rw [div_pow, one_pow, h2_sq, hE2_val])
    have h20 : Real.sqrt 2 ≠ 0 := by positivity
    have hsum : (L - M * E) * (2 * M * E) = M ^ 2 := by linear_combination h2 - h3
    rw [hE_eq] at hsum
    have hL_eq : L = Real.sqrt 2 * M := by
      have h1' : (L * Real.sqrt 2 - M) * (2 * M) = 2 * M ^ 2 := by
        have htmp := congrArg (· * Real.sqrt 2 ^ 2) hsum
        have hl : (L - M * (1 / Real.sqrt 2)) * (2 * M * (1 / Real.sqrt 2)) *
            Real.sqrt 2 ^ 2 = (L * Real.sqrt 2 - M) * (2 * M) := by field_simp
        rw [hl, h2_sq] at htmp; linarith
      have h2' : L * Real.sqrt 2 - M = M :=
        mul_right_cancel₀ (mul_ne_zero two_ne_zero hM0) (by linarith)
      have hmul : L * 2 = (Real.sqrt 2 * M) * 2 := by
        calc L * 2 = L * Real.sqrt 2 ^ 2 := by rw [h2_sq]
          _ = (L * Real.sqrt 2) * Real.sqrt 2 := by ring
          _ = (2 * M) * Real.sqrt 2 := by rw [show L * Real.sqrt 2 = 2 * M by linarith]
          _ = (Real.sqrt 2 * M) * 2 := by ring
      linarith
    exact ⟨hQ_eq, hrc, hE_eq, hL_eq⟩
  · rintro ⟨hQ_eq, hrc_eq, hE_eq, hL_eq⟩
    rw [hQ_eq, hrc_eq, hE_eq, hL_eq]
    have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h20 : Real.sqrt 2 ≠ 0 := by positivity
    have hE2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, h2_sq]
    have hL2 : (Real.sqrt 2 * M) ^ 2 = 2 * M ^ 2 := by rw [mul_pow, h2_sq]
    have hLu2 : (Real.sqrt 2 * M - M * (1 / Real.sqrt 2)) ^ 2 = M ^ 2 / 2 := by
      field_simp; rw [h2_sq]; ring
    rw [hasQuadrupleRoot_iff, kerrRadialPoly_apply, quadrupleRoot_poly_expand, hE2, hL2, hLu2]
    apply Polynomial.funext; intro r
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    ring

/-- Explicit extremal cusp witness at `M = 1, a = 1, E = 1/√2, L = √2, Q = 1/2, r_cusp = 1`. -/
theorem extremal_cusp_witness :
    let M : ℝ := 1; let a : ℝ := 1; let E : ℝ := 1 / Real.sqrt 2
    let L : ℝ := Real.sqrt 2; let Q : ℝ := 1 / 2; let r_cusp : ℝ := 1
    HasQuadrupleRoot M a E L Q r_cusp ∧ incCuspX1 M a E L Q = 0 ∧ incCuspX2 M a E L Q = 0 ∧
      kerrVeff M a E L Q r_cusp = E ^ 2 ∧ deriv (kerrVeff M a E L Q) r_cusp = 0 ∧
      deriv (deriv (kerrVeff M a E L Q)) r_cusp = 0 ∧
      deriv (deriv (deriv (kerrVeff M a E L Q))) r_cusp = 0 ∧ cuspCondChiQ 1 (1 / 2) = 0 := by
  intro M a E L Q r_cusp
  have hE2 : E ^ 2 = 1 / 2 := by
    dsimp only [E]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hE0 : 0 < E := by dsimp only [E]; positivity
  have hquad : HasQuadrupleRoot M a E L Q r_cusp :=
    (extremal_cusp_unique one_pos (by norm_num) hE0 (by rw [hE2]; norm_num)).mpr
      ⟨by norm_num, rfl, rfl, by dsimp only [L, M]; ring⟩
  obtain ⟨hx1, hx2, -, -, hV0, hV1, hV2, hV3⟩ :=
    quadrupleRoot_implies_cusp one_pos one_pos (by norm_num) (by rw [hE2]; norm_num) hquad
  have h1 : 0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) /
      ((1 : ℝ) ^ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (1 / 3 : ℝ)) := by
    rw [Real.one_rpow, one_mul, one_div, Real.inv_rpow (by norm_num), div_inv_eq_mul,
      ← Real.rpow_add (by norm_num)]; norm_num
  have h2 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * (1 : ℝ) ^ (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (2 / 3 : ℝ) -
      (1 / 2 : ℝ) := by
    rw [Real.one_rpow, mul_one, ← Real.mul_rpow (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.one_rpow]; norm_num
  exact ⟨hquad, hx1, hx2, hV0, hV1, hV2, hV3,
    (extremal_cuspCondChiQ_iff (by norm_num) h1 h2).mpr rfl⟩

/-! ### 3. Appendix C Errata Repairs, Monotonicity, and Near-Extremal Expansion -/

/-- Exact real-radicands domain equivalence for `cuspCondF`: `2^{-4/3} ≤ x ≤ 2^{2/3} χ^2`. -/
theorem appC_real_radicands_iff {χ x : ℝ} (hχ : 0 < χ) (hx : 0 < x) :
    (0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x ∧ 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) ↔
      (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ x ∧ x ≤ (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ 2 := by
  have h2_eq : (2 : ℝ) ^ (2 / 3 : ℝ) / 4 = (2 : ℝ) ^ (-(4 / 3 : ℝ)) := by
    rw [div_eq_mul_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; norm_num
  have hχ2 : 0 < χ ^ 2 := sq_pos_of_pos hχ
  constructor
  · rintro ⟨h1, h2⟩
    have := (div_le_iff₀ hx).mp (sub_nonneg.mp h1)
    exact ⟨h2_eq ▸ (div_le_iff₀ (by norm_num)).mpr (by linarith),
      (div_le_iff₀ hχ2).mp (sub_nonneg.mp h2)⟩
  · rintro ⟨ha, hb⟩
    rw [← h2_eq] at ha
    exact ⟨sub_nonneg.mpr ((div_le_iff₀ hx).mpr
      (by linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp ha])),
      sub_nonneg.mpr ((div_le_iff₀ hχ2).mpr hb)⟩

/-- Real radicands for `cuspCondF` force `1 / 2 ≤ χ` (matching Appendix C of v2,
`main.tex:1303–1309`). -/
theorem appC_chi_ge_half_of_real_radicands {χ x : ℝ} (hχ : 0 < χ) (hx : 0 < x)
    (h1 : 0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x) (h2 : 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) :
    1 / 2 ≤ χ := by
  obtain ⟨ha, hb⟩ := (appC_real_radicands_iff hχ hx).mp ⟨h1, h2⟩
  have h4 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) / (2 : ℝ) ^ (2 / 3 : ℝ) = 1 / 4 := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
      show -(4 / 3 : ℝ) + -(2 / 3 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
    norm_num
  have hχ2 : (1 / 2 : ℝ) ^ 2 ≤ χ ^ 2 := by
    have := (div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ))).mpr (ha.trans hb)
    rw [h4] at this; linarith
  nlinarith

/-- Counterexamples to the printed Appendix C (`arXiv:2606.13786v2`,
`main.tex:1295, 1319, 1332–1334`) claims that (i) both factors in `(2 - 1/x)(2 - x/χ^2) ≥ 0`
cannot be simultaneously negative for `0 < χ ≤ 1`, and (ii) `x = 1` is the lower endpoint of
`[1/2, 2χ^2]` where `2 - 1/χ^2 ≥ 0` for all `1/2 < χ < 1`. -/
theorem erratum_appC_domain_counterexample :
    (let χ : ℝ := 1 / 4; let x : ℝ := 3 / 8; let u : ℝ := 3 / 10
     0 < χ ∧ χ ≤ 1 ∧ 2 - 1 / x < 0 ∧ 2 - x / χ ^ 2 < 0 ∧
       4 - (2 : ℝ) ^ (2 / 3 : ℝ) / u < 0 ∧ (2 : ℝ) ^ (2 / 3 : ℝ) - u / χ ^ 2 < 0) ∧
    (let χ : ℝ := 3 / 5; let x : ℝ := 3 / 5
     1 / 2 < χ ∧ χ < 1 ∧ 1 / 2 ≤ x ∧ x ≤ 2 * χ ^ 2 ∧
       0 < 2 - 1 / x ∧ 0 < 2 - x / χ ^ 2 ∧ 2 * χ ^ 2 < 1 ∧ 2 - 1 / χ ^ 2 < 0) := by
  obtain ⟨_, _, _, _, h2_23, _⟩ := two_rpow_ids
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · have : 6 / 5 < (2 : ℝ) ^ (2 / 3 : ℝ) :=
      (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0)).mp
        (by rw [h2_23]; norm_num)
    linarith
  · have : (2 : ℝ) ^ (2 / 3 : ℝ) < 24 / 5 :=
      (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp
        (by rw [h2_23]; norm_num)
    linarith

/-- Lower boundary evaluation `cuspCondF χ (2^{-1/3}) = -2 + χ √(2 - 1/χ^2) + χ^2` for `χ ≠ 0`. -/
theorem cuspCondF_boundary_lo {χ : ℝ} (_hχ : χ ≠ 0) :
    cuspCondF χ ((2 : ℝ) ^ (-(1 / 3 : ℝ))) = -2 + χ * Real.sqrt (2 - 1 / χ ^ 2) + χ ^ 2 := by
  obtain ⟨h3, _, _, _, _, _⟩ := two_rpow_ids
  have h1 : (2 : ℝ) ^ (2 / 3 : ℝ) / (2 : ℝ) ^ (-(1 / 3 : ℝ)) = 2 := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) - (2 : ℝ) ^ (-(1 / 3 : ℝ)) / χ ^ 2 =
      (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 - 1 / χ ^ 2) := by
    have h2_eq : (2 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) = (2 : ℝ) ^ (-(1 / 3 : ℝ) + (1 : ℝ)) := by norm_num
        _ = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (1 : ℝ) := Real.rpow_add (by norm_num) _ _
        _ = (2 : ℝ) ^ (-(1 / 3 : ℝ)) * 2 := by rw [Real.rpow_one]
    rw [h2_eq]; ring
  have h4 : (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 = 1 := by
    rw [rpow_pow_nat_eq (by norm_num) (by norm_num : -(1 / 3 : ℝ) * (2 : ℕ) = -(2 / 3 : ℝ))]
    exact rpow_mul_inv_one (by norm_num) (by norm_num)
  have hsq : (2 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ (-(1 / 3 : ℝ))) = 1 := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
  rw [cuspCondF_apply, h1, show (4 : ℝ) - 2 = 2 by norm_num, h2, Real.sqrt_mul (by positivity)]
  linear_combination -3 * h3 + h4 + χ * Real.sqrt (2 - 1 / χ ^ 2) * hsq

/-- Negativity on the lower boundary `x = 2^{-1/3}` for `1 / √2 ≤ χ < 1`. -/
theorem cuspCondF_boundary_lo_neg {χ : ℝ} (hχ0 : 1 / Real.sqrt 2 ≤ χ) (hχ1 : χ < 1) :
    cuspCondF χ ((2 : ℝ) ^ (-(1 / 3 : ℝ))) < 0 := by
  have hχ_pos : 0 < χ := lt_of_lt_of_le (by positivity) hχ0
  rw [cuspCondF_boundary_lo hχ_pos.ne']
  have hχ2_lo : 1 / 2 ≤ χ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hχ0 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at this
  have hχ2_lt : χ ^ 2 < 1 := by nlinarith
  have hrad : 0 ≤ 2 - 1 / χ ^ 2 := by
    have : 1 / χ ^ 2 ≤ 2 := (div_le_iff₀ (sq_pos_of_pos hχ_pos)).mpr (by linarith)
    linarith
  have hdiff : (χ * Real.sqrt (2 - 1 / χ ^ 2)) ^ 2 < (2 - χ ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hrad, show χ ^ 2 * (2 - 1 / χ ^ 2) = 2 * χ ^ 2 - 1 by field_simp]
    have hid : (2 - χ ^ 2) ^ 2 - (2 * χ ^ 2 - 1) = (1 - χ ^ 2) * (5 - χ ^ 2) := by ring
    have hpos : 0 < (1 - χ ^ 2) * (5 - χ ^ 2) := mul_pos (by linarith) (by linarith)
    linarith
  have hlt := lt_of_pow_lt_pow_left₀ 2 (by linarith : 0 ≤ 2 - χ ^ 2) hdiff
  linarith

/-- Limit `cuspCondF χ (2^{-1/3}) → 0` as `χ → 1⁻`. -/
theorem cuspCondF_boundary_lo_tendsto_zero :
    Tendsto (fun χ ↦ cuspCondF χ ((2 : ℝ) ^ (-(1 / 3 : ℝ)))) (𝓝[<] 1) (𝓝 0) := by
  let g : ℝ → ℝ := fun χ ↦ -2 + χ * Real.sqrt (2 - 1 / χ ^ 2) + χ ^ 2
  have hg_cont : ContinuousAt g 1 :=
    (continuousAt_const.add (continuousAt_id.mul ((continuousAt_const.sub
      (continuousAt_const.div (continuousAt_id.pow 2) (by norm_num))).sqrt))).add
      (continuousAt_id.pow 2)
  have h_tend : Tendsto g (𝓝[<] 1) (𝓝 0) := by
    rw [show (0 : ℝ) = g 1 by dsimp only [g]; norm_num]
    exact tendsto_nhdsWithin_of_tendsto_nhds hg_cont.tendsto
  refine h_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with χ hχ
  exact (cuspCondF_boundary_lo hχ.1.ne').symm

/-- Repaired upper boundary formula:
`cuspCondF χ (2^{2/3} χ^2) = χ^2 (-5 + 4 χ^2)` for `χ > 0`. -/
theorem cuspCondF_boundary_hi_repaired {χ : ℝ} (hχ : 0 < χ) :
    cuspCondF χ ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ 2) = χ ^ 2 * (-5 + 4 * χ ^ 2) := by
  have hχ2_0 : χ ^ 2 ≠ 0 := (sq_pos_of_pos hχ).ne'
  have hrad : (2 : ℝ) ^ (2 / 3 : ℝ) - (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ 2 / χ ^ 2 = 0 := by
    field_simp; ring
  obtain ⟨_, h1, _, _, _, _⟩ := two_rpow_ids
  have h2 : (2 : ℝ) ^ (2 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = 4 := by
    rw [rpow_pow_nat_eq (by norm_num) (by norm_num : (2 / 3 : ℝ) * (2 : ℕ) = 4 / 3),
      ← Real.rpow_add (by norm_num), show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num]; norm_num
  rw [cuspCondF_apply, hrad, Real.sqrt_zero, mul_zero, add_zero]
  linear_combination -3 * χ ^ 2 * h1 + χ ^ 4 * h2

/-- Negativity on the upper boundary `x = 2^{2/3} χ^2` for `0 < χ ≤ 1`. -/
theorem cuspCondF_boundary_hi_neg {χ : ℝ} (hχ0 : 0 < χ) (hχ1 : χ ≤ 1) :
    cuspCondF χ ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ 2) < 0 := by
  rw [cuspCondF_boundary_hi_repaired hχ0]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hχ0) (by nlinarith)

/-- Counterexample to the printed upper-boundary formula `χ^2 (-5 + 4 χ^4)` at `χ = 1 / 2`. -/
theorem erratum_appC_upperBoundary_counterexample :
    cuspCondF (1 / 2) ((2 : ℝ) ^ (2 / 3 : ℝ) * (1 / 2) ^ 2) = -1 ∧
      cuspCondF (1 / 2) ((2 : ℝ) ^ (2 / 3 : ℝ) * (1 / 2) ^ 2) ≠
        (1 / 2 : ℝ) ^ 2 * (-5 + 4 * (1 / 2 : ℝ) ^ 4) ∧
      (1 / 2 : ℝ) ^ 2 * (-5 + 4 * (1 / 2 : ℝ) ^ 4) = -19 / 16 := by
  rw [cuspCondF_boundary_hi_repaired (by norm_num)]; refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Non-monotonicity of `cuspCondF (4/5)` on `[2^{-4/3}, 2^{2/3} χ^2]`. -/
theorem erratum_appC_nonmonotone_true_domain :
    let χ : ℝ := 4 / 5; let x₀ : ℝ := (2 : ℝ) ^ (-(4 / 3 : ℝ))
    let x₁ : ℝ := (5 / 8 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ))
    let x₂ : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ 2
    x₀ < x₁ ∧ x₁ < x₂ ∧
      (∀ x ∈ ({x₀, x₁, x₂} : Set ℝ),
        0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x ∧ 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2) ∧
      cuspCondF χ x₀ < cuspCondF χ x₁ ∧ cuspCondF χ x₂ < cuspCondF χ x₁ := by
  intro χ x₀ x₁ x₂
  have h2m43 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [show (-(4 / 3 : ℝ)) = -1 + -(1 / 3 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_neg_one]; norm_num
  have h223 : (2 : ℝ) ^ (2 / 3 : ℝ) = 2 * (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [show (2 / 3 : ℝ) = 1 + -(1 / 3 : ℝ) by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one]
  have h2m13_pos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have hx01 : x₀ < x₁ := by dsimp only [x₀, x₁]; rw [h2m43]; nlinarith
  have hx12 : x₁ < x₂ := by dsimp only [x₁, x₂, χ]; rw [h223]; nlinarith
  have hx0_pos : 0 < x₀ := by positivity
  have hx1_pos : 0 < x₁ := by positivity
  have hx2_pos : 0 < x₂ := by positivity
  have hχ_pos : 0 < χ := by norm_num
  have hrad0 := (appC_real_radicands_iff hχ_pos hx0_pos).mpr ⟨le_rfl, (hx01.trans hx12).le⟩
  have hrad1 := (appC_real_radicands_iff hχ_pos hx1_pos).mpr ⟨hx01.le, hx12.le⟩
  have hrad2 := (appC_real_radicands_iff hχ_pos hx2_pos).mpr ⟨(hx01.trans hx12).le, le_rfl⟩
  have hdom : ∀ x ∈ ({x₀, x₁, x₂} : Set ℝ),
      0 ≤ 4 - (2 : ℝ) ^ (2 / 3 : ℝ) / x ∧ 0 ≤ (2 : ℝ) ^ (2 / 3 : ℝ) - x / χ ^ 2 := by
    intro x hx; rcases hx with rfl | rfl | rfl <;> [exact hrad0; exact hrad1; exact hrad2]
  obtain ⟨hinv, _, _, _, _, _⟩ := two_rpow_ids
  have hr0 : (2 : ℝ) ^ (1 / 3 : ℝ) * x₀ = 1 / 2 := by
    dsimp only [x₀]; rw [h2m43]; linear_combination (1 / 2 : ℝ) * hinv
  have hr1 : (2 : ℝ) ^ (1 / 3 : ℝ) * x₁ = 5 / 8 := by
    dsimp only [x₁]; linear_combination (5 / 8 : ℝ) * hinv
  have hf0 : cuspCondF χ x₀ = -61 / 100 := by
    rw [cuspCondF_eq_r hχ_pos hx0_pos hrad0.1 hrad0.2, hr0]; dsimp only [χ]; norm_num
  have hf1 : cuspCondF χ x₁ = -1351 / 1600 + Real.sqrt (131 / 1280) := by
    rw [cuspCondF_eq_r hχ_pos hx1_pos hrad1.1 hrad1.2, hr1]; dsimp only [χ]; norm_num
  have hf2 : cuspCondF χ x₂ = -976 / 625 := by
    dsimp only [x₂]; rw [cuspCondF_boundary_hi_repaired hχ_pos]; dsimp only [χ]; norm_num
  have hsq : (15 / 64 : ℝ) < Real.sqrt (131 / 1280) := by
    have : (15 / 64 : ℝ) ^ 2 < 131 / 1280 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 131 / 1280), Real.sqrt_nonneg (131 / 1280)]
  refine ⟨hx01, hx12, hdom, by rw [hf0, hf1]; linarith, by rw [hf2, hf1]; linarith⟩

private lemma appC_deriv_num_neg {c r : ℝ} (hc_hi : c < 1) (hr_lo : 1 < r) (hr_hi : r < 2 * c) :
    (2 * r - 3) * Real.sqrt (r * (2 * r - 1) * (2 * c - r)) +
      (-3 * r ^ 2 + (4 * c + 1) * r - c) < 0 := by
  set t := 2 * c - r; have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_hi : t < 2 - r := by dsimp only [t]; linarith
  have hQ_pos : 0 < r * (2 * r - 1) * t := mul_pos (mul_pos (by linarith) (by linarith)) ht_pos
  set A := -3 * r ^ 2 + (4 * c + 1) * r - c
  set B := (2 * r - 3) * Real.sqrt (r * (2 * r - 1) * t)
  have hA_eq : A = (4 * r - 1) / 2 * t - r * (2 * r - 1) / 2 := by dsimp only [A, t]; ring
  have hB2 : B ^ 2 = (2 * r - 3) ^ 2 * r * (2 * r - 1) * t := by
    dsimp only [B]; rw [mul_pow, Real.sq_sqrt hQ_pos.le]; ring
  let P : ℝ → ℝ := fun u ↦ (2 * r - 3) ^ 2 * r * (2 * r - 1) * u -
    ((4 * r - 1) / 2 * u - r * (2 * r - 1) / 2) ^ 2
  have hP_end : P (2 - r) = -(r - 1) ^ 3 * (8 * r ^ 2 - 11 * r - 1) := by dsimp only [P]; ring
  have hPt : B ^ 2 - A ^ 2 = P t := by dsimp only [P]; rw [hB2, hA_eq]
  rcases lt_or_ge r (3 / 2) with hr32 | hr32
  · have hB_neg : B < 0 := mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr hQ_pos)
    rcases le_or_gt A 0 with hA_le | hA_pos
    · exact add_neg_of_neg_of_nonpos hB_neg hA_le
    · have hinc := mul_lt_mul_of_pos_left ht_hi (by linarith : 0 < (4 * r - 1) / 2)
      have hA_end : 0 < -3 * r ^ 2 + 5 * r - 1 := by
        linarith [show (4 * r - 1) / 2 * (2 - r) - r * (2 * r - 1) / 2 =
          -3 * r ^ 2 + 5 * r - 1 by ring]
      have hr_ub : r < 29 / 20 := by
        by_contra hle; push Not at hle
        have hid : -3 * r ^ 2 + 5 * r - 1 =
            -3 * (r - 29 / 20) ^ 2 - (37 / 10) * (r - 29 / 20) - 23 / 400 := by ring
        linarith [sq_nonneg (r - 29 / 20)]
      have h8r : 8 * r ^ 2 - 11 * r - 1 < 0 := by
        linarith [show 3 * (8 * r ^ 2 - 11 * r - 1) = (7 * r - 11) - 8 * (-3 * r ^ 2 + 5 * r - 1) by
          ring]
      have hP1 : 0 < P (2 - r) := by
        rw [hP_end, show -(r - 1) ^ 3 * (8 * r ^ 2 - 11 * r - 1) =
          (r - 1) ^ 3 * -(8 * r ^ 2 - 11 * r - 1) by ring]
        exact mul_pos (pow_pos (by linarith) 3) (neg_pos.mpr h8r)
      set t₀ := r * (2 * r - 1) / (4 * r - 1); have h4r : 0 < 4 * r - 1 := by linarith
      have ht0_pos : 0 < t₀ := div_pos (mul_pos (by linarith) (by linarith)) h4r
      have ht0_lt : t₀ < t := by
        have hmul : (4 * r - 1) / 2 * (t - t₀) = A := by
          rw [hA_eq]; dsimp only [t₀]; field_simp
        have := pos_of_mul_pos_right (hmul.symm ▸ hA_pos) (by linarith); linarith
      have hP0 : 0 < P t₀ := by
        have hA0 : (4 * r - 1) / 2 * t₀ - r * (2 * r - 1) / 2 = 0 := by
          dsimp only [t₀]; field_simp; ring
        dsimp only [P]; rw [hA0, zero_pow two_ne_zero, sub_zero]
        exact mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith))
          (by linarith)) ht0_pos
      have hconc : ((2 - r) - t₀) * P t = ((2 - r) - t) * P t₀ + (t - t₀) * P (2 - r) +
          ((4 * r - 1) / 2) ^ 2 * ((2 - r) - t₀) * ((2 - r) - t) * (t - t₀) := by
        dsimp only [P]; ring
      have hRHS : 0 < ((2 - r) - t) * P t₀ + (t - t₀) * P (2 - r) +
          ((4 * r - 1) / 2) ^ 2 * ((2 - r) - t₀) * ((2 - r) - t) * (t - t₀) := by
        have ha : 0 < ((2 - r) - t) * P t₀ := mul_pos (by linarith) hP0
        have hb : 0 < (t - t₀) * P (2 - r) := mul_pos (by linarith) hP1
        have hc' : 0 ≤ ((4 * r - 1) / 2) ^ 2 * ((2 - r) - t₀) * ((2 - r) - t) * (t - t₀) :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith))
            (by linarith)
        linarith
      have hP_pos : 0 < B ^ 2 - A ^ 2 := by
        rw [hPt]; exact pos_of_mul_pos_right (hconc.symm ▸ hRHS) (by linarith : 0 ≤ (2 - r) - t₀)
      have h_mul : (B + A) * (B - A) = B ^ 2 - A ^ 2 := by ring
      by_contra hge; push Not at hge
      have hle : (B + A) * (B - A) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hge (by linarith)
      linarith
  · have hA_end : (4 * r - 1) / 2 * (2 - r) - r * (2 * r - 1) / 2 < 0 := by
      rw [show (4 * r - 1) / 2 * (2 - r) - r * (2 * r - 1) / 2 =
        -3 * (r - 3 / 2) ^ 2 - 4 * (r - 3 / 2) - 1 / 4 by ring]
      linarith [sq_nonneg (r - 3 / 2)]
    have hA_neg : A < 0 := by
      have := mul_lt_mul_of_pos_left ht_hi (by linarith : 0 < (4 * r - 1) / 2)
      rw [hA_eq]; linarith
    have hP_end_neg : P (2 - r) < 0 := by
      rw [hP_end, show 8 * r ^ 2 - 11 * r - 1 = 8 * (r - 3 / 2) ^ 2 + 13 * (r - 3 / 2) + 1 / 2 by
        ring]
      have h8 : 0 < 8 * (r - 3 / 2) ^ 2 + 13 * (r - 3 / 2) + 1 / 2 := by
        linarith [sq_nonneg (r - 3 / 2)]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos (by linarith) 3)) h8
    have hdiff : P (2 - r) - P t = (2 - r - t) * ((2 * r - 3) ^ 2 * r * (2 * r - 1) -
        (4 * r - 1) / 2 * (((4 * r - 1) / 2 * (2 - r) - r * (2 * r - 1) / 2) + A)) := by
      dsimp only [P]; rw [hA_eq]; ring
    have hdiff_pos : 0 < P (2 - r) - P t := by
      rw [hdiff]
      have h1' : 0 ≤ (2 * r - 3) ^ 2 * r * (2 * r - 1) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)
      have hneg_sum : ((4 * r - 1) / 2 * (2 - r) - r * (2 * r - 1) / 2) + A < 0 := by linarith
      have h2' : 0 < -((4 * r - 1) / 2 * (((4 * r - 1) / 2 * (2 - r) -
          r * (2 * r - 1) / 2) + A)) := neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) hneg_sum)
      exact mul_pos (by linarith) (add_pos_of_nonneg_of_pos h1' h2')
    have hP_neg : B ^ 2 - A ^ 2 < 0 := by rw [hPt]; linarith
    have hB_nn : 0 ≤ B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h_mul : (B + A) * (B - A) = B ^ 2 - A ^ 2 := by ring
    by_contra hge; push Not at hge
    have hle : 0 ≤ (B + A) * (B - A) := mul_nonneg hge (by linarith)
    linarith

/-- Strict monotonicity (decreasing) of `cuspCondF χ` on `[2^{-1/3}, 2^{2/3} χ^2]` for
`1 / √2 < χ < 1`. -/
theorem cuspCondF_strictAntiOn_Icc {χ : ℝ} (hχ0 : 1 / Real.sqrt 2 < χ) (hχ1 : χ < 1) :
    StrictAntiOn (cuspCondF χ)
      (Set.Icc ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ((2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ 2)) := by
  have hχ_pos : 0 < χ := lt_trans (by positivity) hχ0
  set a_x := (2 : ℝ) ^ (-(1 / 3 : ℝ)); set b_x := (2 : ℝ) ^ (2 / 3 : ℝ) * χ ^ 2
  have ha_pos : 0 < a_x := by positivity
  have hcont : ContinuousOn (cuspCondF χ) (Set.Icc a_x b_x) := by
    rw [cuspCondF_def]
    have hne : ∀ x ∈ Set.Icc a_x b_x, x ≠ 0 := fun x hx ↦ (lt_of_lt_of_le ha_pos hx.1).ne'
    have hχ2 : χ ^ 2 ≠ 0 := (sq_pos_of_pos hχ_pos).ne'
    exact ((continuousOn_const.add (((continuousOn_id.mul continuousOn_const).mul
      ((continuousOn_const.sub (continuousOn_const.div continuousOn_id hne)).sqrt)).mul
      ((continuousOn_const.sub (continuousOn_id.div continuousOn_const fun _ _ ↦ hχ2)).sqrt))).sub
      (continuousOn_const.mul continuousOn_id)).add
      (continuousOn_const.mul (continuousOn_id.pow 2))
  refine strictAntiOn_of_deriv_neg (convex_Icc a_x b_x) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  set α := (2 : ℝ) ^ (1 / 3 : ℝ); have hα_pos : 0 < α := by positivity
  obtain ⟨hα_inv, h2m, _, _, _, _⟩ := two_rpow_ids
  set c := χ ^ 2; set r := α * x
  have hc_lt : c < 1 := by dsimp only [c]; nlinarith
  have hr_lo : 1 < r := by dsimp only [r]; rw [← hα_inv]; exact mul_lt_mul_of_pos_left hx.1 hα_pos
  have hr_hi : r < 2 * c := by
    have hmul := mul_lt_mul_of_pos_left hx.2 hα_pos
    dsimp only [r, c]
    rwa [show α * b_x = 2 * χ ^ 2 by dsimp only [b_x]; linear_combination χ ^ 2 * h2m] at hmul
  let Q : ℝ → ℝ := fun t ↦ t * (2 * t - 1) * (2 * c - t)
  let g : ℝ → ℝ := fun t ↦ c - 3 * t + t ^ 2 + Real.sqrt (Q t)
  have hev : cuspCondF χ =ᶠ[𝓝 x] fun y ↦ g (α * y) := by
    refine eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo a_x b_x, isOpen_Ioo.mem_nhds hx, fun y hy ↦ ?_⟩
    have hy_pos : 0 < y := lt_trans ha_pos hy.1
    have h4m : (2 : ℝ) ^ (-(4 / 3 : ℝ)) ≤ y :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans hy.1.le
    obtain ⟨h1, h2⟩ := (appC_real_radicands_iff hχ_pos hy_pos).mpr ⟨h4m, hy.2.le⟩
    exact cuspCondF_eq_r hχ_pos hy_pos h1 h2
  have hQ_pos : 0 < Q r := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hsq0 : Real.sqrt (Q r) ≠ 0 := (Real.sqrt_pos.mpr hQ_pos).ne'
  have hQ_d : HasDerivAt Q (2 * (-3 * r ^ 2 + (4 * c + 1) * r - c)) r := by
    rw [show Q = fun t ↦ -2 * t ^ 3 + (4 * c + 1) * t ^ 2 - 2 * c * t by
      ext t; dsimp only [Q]; ring]
    exact (((((hasDerivAt_pow 3 r).const_mul (-2)).add ((hasDerivAt_pow 2 r).const_mul
      (4 * c + 1))).sub ((hasDerivAt_id' r).const_mul (2 * c))).congr_deriv (by ring))
  have hg_d : HasDerivAt g
      (((2 * r - 3) * Real.sqrt (Q r) + (-3 * r ^ 2 + (4 * c + 1) * r - c)) / Real.sqrt (Q r))
      r := by
    have hp : HasDerivAt (fun t ↦ c - 3 * t + t ^ 2) (2 * r - 3) r :=
      (((hasDerivAt_const r c).sub ((hasDerivAt_id' r).const_mul 3)).add
        (hasDerivAt_pow 2 r)).congr_deriv (by simp; ring)
    have hs : HasDerivAt (fun t ↦ Real.sqrt (Q t))
        ((-3 * r ^ 2 + (4 * c + 1) * r - c) / Real.sqrt (Q r)) r :=
      ((Real.hasDerivAt_sqrt hQ_pos.ne').comp r hQ_d).congr_deriv (by field_simp)
    exact (hp.add hs).congr_deriv (by field_simp)
  have hcomp : HasDerivAt (fun y ↦ g (α * y)) (α * (((2 * r - 3) * Real.sqrt (Q r) +
      (-3 * r ^ 2 + (4 * c + 1) * r - c)) / Real.sqrt (Q r))) x :=
    (hg_d.comp x (((hasDerivAt_id' x).const_mul α).congr_deriv (mul_one α))).congr_deriv (by ring)
  rw [(hcomp.congr_of_eventuallyEq hev).deriv]
  exact mul_neg_of_pos_of_neg hα_pos (div_neg_of_neg_of_pos
    (appC_deriv_num_neg hc_lt hr_lo hr_hi) (Real.sqrt_pos.mpr hQ_pos))

private lemma near_extremal_rat_bound (u ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16)
    (huε : |u| * ε ≤ 1 / 8) :
    let r := 1 + u * ε; let χ := 1 - ε
    let A := χ ^ 2 - 3 * r + r ^ 2; let Q := r * (2 * r - 1) * (2 * χ ^ 2 - r)
    0 < χ ∧ 7 / 8 ≤ r ∧ r ≤ 9 / 8 ∧ r ≤ 2 * χ ^ 2 ∧ A - Real.sqrt Q ≤ -1 / 2 ∧
      |A + Real.sqrt Q + 4 * ε| ≤
        2 * (((u ^ 2 + 3) ^ 2 + 16 * |u| + 8 * u ^ 2 + 6 +
          4 * (u ^ 2 + 9 * |u| + 27)) * ε ^ 2) := by
  intro r χ A Q
  have hu_le : |u * ε| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos hε0]; exact huε
  have h_abs := abs_le.mp hu_le
  have hχ : 0 < χ := by dsimp only [χ]; linarith
  have hr_lo : 7 / 8 ≤ r := by dsimp only [r]; linarith
  have hr_hi : r ≤ 9 / 8 := by dsimp only [r]; linarith
  have hχ_lo : 15 / 16 ≤ χ := by dsimp only [χ]; linarith
  have hχ2_lo : (15 / 16 : ℝ) ^ 2 ≤ χ ^ 2 := pow_le_pow_left₀ (by norm_num) hχ_lo 2
  have hχ2_hi : χ ^ 2 ≤ 1 := by
    have hχ_le1 : χ ≤ 1 := by dsimp only [χ]; linarith
    calc χ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hχ.le hχ_le1 2
      _ = 1 := one_pow 2
  have hr_lt : r ≤ 2 * χ ^ 2 := by linarith
  have hA_bnd : A ≤ -1 / 2 := by
    have h32 : |r - 3 / 2| ≤ 5 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq32 : (r - 3 / 2) ^ 2 ≤ (5 / 8) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h32 2
    have hAid : A = χ ^ 2 + (r - 3 / 2) ^ 2 - 9 / 4 := by dsimp only [A]; ring
    linarith
  have hS_nn : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
  have hden_neg : A - Real.sqrt Q ≤ -1 / 2 := by linarith
  have hQ_nn : 0 ≤ Q := by
    dsimp only [Q]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hS2 : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ_nn
  have hid : A ^ 2 - Real.sqrt Q ^ 2 = (r ^ 2 - 2 * r + χ ^ 2) ^ 2 + 4 * (1 - χ ^ 2) * r ^ 2 := by
    rw [hS2]; dsimp only [A, Q]; ring
  have hnum_fac : (r ^ 2 - 2 * r + χ ^ 2) ^ 2 + 4 * (1 - χ ^ 2) * r ^ 2 - 8 * ε =
      ε ^ 2 * ((-2 + (u ^ 2 + 1) * ε) ^ 2 + 16 * u + 8 * u ^ 2 * ε - 4 * r ^ 2) := by
    dsimp only [r, χ]; ring
  have h_num_bnd : |A ^ 2 - Real.sqrt Q ^ 2 - 8 * ε| ≤
      ((u ^ 2 + 3) ^ 2 + 16 * |u| + 8 * u ^ 2 + 6) * ε ^ 2 := by
    rw [hid, hnum_fac, abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm (ε ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ε)
    have hb1 : |-2 + (u ^ 2 + 1) * ε| ≤ u ^ 2 + 3 := by
      have h1 := abs_add_le (-2 : ℝ) ((u ^ 2 + 1) * ε)
      rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ u ^ 2 + 1), abs_of_pos hε0] at h1
      have h2 : (u ^ 2 + 1) * ε ≤ u ^ 2 + 1 := by
        calc (u ^ 2 + 1) * ε ≤ (u ^ 2 + 1) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = u ^ 2 + 1 := mul_one _
      linarith
    have hb1_sq : (-2 + (u ^ 2 + 1) * ε) ^ 2 ≤ (u ^ 2 + 3) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb1 2
    have hb2 : |16 * u + 8 * u ^ 2 * ε - 4 * r ^ 2| ≤ 16 * |u| + 8 * u ^ 2 + 6 := by
      have h1 : |16 * u + 8 * u ^ 2 * ε - 4 * r ^ 2| ≤
          |16 * u + 8 * u ^ 2 * ε| + 4 * r ^ 2 := by
        calc |16 * u + 8 * u ^ 2 * ε - 4 * r ^ 2|
          _ ≤ |16 * u + 8 * u ^ 2 * ε| + |4 * r ^ 2| := abs_sub _ _
          _ = |16 * u + 8 * u ^ 2 * ε| + 4 * r ^ 2 := by
            rw [abs_of_nonneg (by positivity : 0 ≤ 4 * r ^ 2)]
      have h2 : |16 * u + 8 * u ^ 2 * ε| ≤ 16 * |u| + 8 * u ^ 2 * ε := by
        calc |16 * u + 8 * u ^ 2 * ε|
          _ ≤ |16 * u| + |8 * u ^ 2 * ε| := abs_add_le _ _
          _ = 16 * |u| + 8 * u ^ 2 * ε := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16),
              abs_of_nonneg (by positivity : 0 ≤ 8 * u ^ 2 * ε)]
      have hr2 : r ^ 2 ≤ (9 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hr_hi 2
      have hu2ε : 8 * u ^ 2 * ε ≤ 8 * u ^ 2 := by
        calc 8 * u ^ 2 * ε ≤ 8 * u ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 8 * u ^ 2 := mul_one _
      linarith
    have htot := abs_add_le ((-2 + (u ^ 2 + 1) * ε) ^ 2) (16 * u + 8 * u ^ 2 * ε - 4 * r ^ 2)
    have hsq_abs : |(-2 + (u ^ 2 + 1) * ε) ^ 2| = (-2 + (u ^ 2 + 1) * ε) ^ 2 :=
      abs_of_nonneg (sq_nonneg _)
    rw [hsq_abs] at htot
    rw [show (-2 + (u ^ 2 + 1) * ε) ^ 2 + 16 * u + 8 * u ^ 2 * ε - 4 * r ^ 2 =
      (-2 + (u ^ 2 + 1) * ε) ^ 2 + (16 * u + 8 * u ^ 2 * ε - 4 * r ^ 2) by ring]
    linarith
  have hA1_bnd : |A + 1| ≤ (u ^ 2 + |u| + 3) * ε := by
    have hA1 : A + 1 = ε * (-2 - u + (1 + u ^ 2) * ε) := by dsimp only [A, r, χ]; ring
    rw [hA1, abs_mul, abs_of_pos hε0, mul_comm ε]
    refine mul_le_mul_of_nonneg_right ?_ hε0.le
    have h2 : |-2 - u| ≤ 2 + |u| := by
      calc |-2 - u| ≤ |(-2 : ℝ)| + |u| := abs_sub _ _
        _ = 2 + |u| := by norm_num
    have h1 : |-2 - u + (1 + u ^ 2) * ε| ≤ |-2 - u| + (1 + u ^ 2) * ε := by
      calc |-2 - u + (1 + u ^ 2) * ε| ≤ |-2 - u| + |(1 + u ^ 2) * ε| := abs_add_le _ _
        _ = |-2 - u| + (1 + u ^ 2) * ε := by
          rw [abs_of_nonneg (by positivity : 0 ≤ (1 + u ^ 2) * ε)]
    have h3 : (1 + u ^ 2) * ε ≤ 1 + u ^ 2 := by
      calc (1 + u ^ 2) * ε ≤ (1 + u ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 + u ^ 2 := mul_one _
    linarith
  have hS1_bnd : |Real.sqrt Q - 1| ≤ (8 * |u| + 24) * ε := by
    have hS_le : |Real.sqrt Q - 1| ≤ |Q - 1| := by
      have hm : |Real.sqrt Q - 1| * |Real.sqrt Q + 1| = |Q - 1| := by
        rw [← abs_mul,
          show (Real.sqrt Q - 1) * (Real.sqrt Q + 1) = Real.sqrt Q ^ 2 - 1 by ring, hS2]
      have hge : 1 ≤ |Real.sqrt Q + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
      calc |Real.sqrt Q - 1| = |Real.sqrt Q - 1| * 1 := (mul_one _).symm
        _ ≤ |Real.sqrt Q - 1| * |Real.sqrt Q + 1| := mul_le_mul_of_nonneg_left hge (abs_nonneg _)
        _ = |Q - 1| := hm
    set p := u * ε; set q := 2 * u * ε; set s := (-4 - u + 2 * ε) * ε
    have hQ1 : Q - 1 = p * (1 + q) + q + s * (1 + p) * (1 + q) := by
      dsimp only [Q, r, χ, p, q, s]; ring
    have hs_abs : |s| ≤ (6 + |u|) * ε := by
      dsimp only [s]; rw [abs_mul, abs_of_pos hε0]
      refine mul_le_mul_of_nonneg_right ?_ hε0.le
      calc |-4 - u + 2 * ε| ≤ |-4 - u| + |2 * ε| := abs_add_le _ _
        _ ≤ (|(-4 : ℝ)| + |u|) + 2 * ε := add_le_add (abs_sub _ _)
          (le_of_eq (abs_of_nonneg (by positivity)))
        _ ≤ 6 + |u| := by norm_num; linarith
    have hp_abs : |p| = |u| * ε := by dsimp only [p]; rw [abs_mul, abs_of_pos hε0]
    have hq_abs : |q| = 2 * (|u| * ε) := by
      dsimp only [q]
      rw [show 2 * u * ε = 2 * (u * ε) by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, abs_of_pos hε0]
    have h1p : |1 + p| ≤ 2 := by
      calc |1 + p| ≤ |(1 : ℝ)| + |p| := abs_add_le _ _
        _ ≤ 2 := by rw [abs_one, hp_abs]; linarith
    have h1q : |1 + q| ≤ 2 := by
      calc |1 + q| ≤ |(1 : ℝ)| + |q| := abs_add_le _ _
        _ ≤ 2 := by rw [abs_one, hq_abs]; linarith
    have h12 : |1 + p| * |1 + q| ≤ 4 := by
      calc |1 + p| * |1 + q| ≤ 2 * 2 := mul_le_mul h1p h1q (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hp1q : |p| * |1 + q| ≤ 2 * (|u| * ε) := by
      calc |p| * |1 + q| ≤ (|u| * ε) * 2 := mul_le_mul hp_abs.le h1q (abs_nonneg _) (by positivity)
        _ = 2 * (|u| * ε) := by ring
    have hspq : |s| * |1 + p| * |1 + q| ≤ 4 * ((6 + |u|) * ε) := by
      rw [mul_assoc]
      calc |s| * (|1 + p| * |1 + q|) ≤ ((6 + |u|) * ε) * 4 :=
          mul_le_mul hs_abs h12 (by positivity) (by positivity)
        _ = 4 * ((6 + |u|) * ε) := by ring
    have h1t : |p * (1 + q)| = |p| * |1 + q| := abs_mul _ _
    have h2t : |s * (1 + p) * (1 + q)| = |s| * |1 + p| * |1 + q| := by rw [abs_mul, abs_mul]
    calc |Real.sqrt Q - 1| ≤ |Q - 1| := hS_le
      _ = |p * (1 + q) + q + s * (1 + p) * (1 + q)| := by rw [hQ1]
      _ ≤ |p * (1 + q) + q| + |s * (1 + p) * (1 + q)| := abs_add_le _ _
      _ ≤ (|p * (1 + q)| + |q|) + |s * (1 + p) * (1 + q)| := add_le_add (abs_add_le _ _) le_rfl
      _ = |p| * |1 + q| + |q| + |s| * |1 + p| * |1 + q| := by rw [h1t, h2t]
      _ ≤ (8 * |u| + 24) * ε := by rw [hq_abs]; linarith
  have hD2 : |A - Real.sqrt Q + 2| ≤ (u ^ 2 + 9 * |u| + 27) * ε := by
    rw [show A - Real.sqrt Q + 2 = (A + 1) - (Real.sqrt Q - 1) by ring]
    linarith [abs_sub (A + 1) (Real.sqrt Q - 1)]
  have hexact : A + Real.sqrt Q + 4 * ε =
      ((A ^ 2 - Real.sqrt Q ^ 2 - 8 * ε) + 4 * ε * (A - Real.sqrt Q + 2)) / (A - Real.sqrt Q) := by
    have hne : A - Real.sqrt Q ≠ 0 := by linarith
    field_simp; ring
  have hnum_tot : |(A ^ 2 - Real.sqrt Q ^ 2 - 8 * ε) + 4 * ε * (A - Real.sqrt Q + 2)| ≤
      (((u ^ 2 + 3) ^ 2 + 16 * |u| + 8 * u ^ 2 + 6) +
        4 * (u ^ 2 + 9 * |u| + 27)) * ε ^ 2 := by
    have htri := abs_add_le (A ^ 2 - Real.sqrt Q ^ 2 - 8 * ε) (4 * ε * (A - Real.sqrt Q + 2))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_pos hε0] at htri
    have h4ε : 4 * ε * |A - Real.sqrt Q + 2| ≤ 4 * (u ^ 2 + 9 * |u| + 27) * ε ^ 2 := by
      calc 4 * ε * |A - Real.sqrt Q + 2|
        _ ≤ 4 * ε * ((u ^ 2 + 9 * |u| + 27) * ε) := mul_le_mul_of_nonneg_left hD2 (by positivity)
        _ = 4 * (u ^ 2 + 9 * |u| + 27) * ε ^ 2 := by ring
    linarith
  have hdiv : |A + Real.sqrt Q + 4 * ε| ≤
      2 * (((u ^ 2 + 3) ^ 2 + 16 * |u| + 8 * u ^ 2 + 6 + 4 * (u ^ 2 + 9 * |u| + 27)) * ε ^ 2) := by
    rw [hexact, abs_div]
    have hda : 1 / 2 ≤ |A - Real.sqrt Q| := by rw [abs_of_nonpos (by linarith)]; linarith
    rw [div_le_iff₀ (by linarith)]
    let K := (u ^ 2 + 3) ^ 2 + 16 * |u| + 8 * u ^ 2 + 6 + 4 * (u ^ 2 + 9 * |u| + 27)
    calc |(A ^ 2 - Real.sqrt Q ^ 2 - 8 * ε) + 4 * ε * (A - Real.sqrt Q + 2)|
      _ ≤ K * ε ^ 2 := hnum_tot
      _ = 2 * (K * ε ^ 2) * (1 / 2) := by ring
      _ ≤ 2 * (K * ε ^ 2) * |A - Real.sqrt Q| := mul_le_mul_of_nonneg_left hda (by positivity)
  exact ⟨hχ, hr_lo, hr_hi, hr_lt, hden_neg, hdiv⟩

/-- Near-extremal asymptotic expansion:
`cuspCondF (1 - ε) (2^{-1/3} - (2^{2/3}/3) x₁ ε) = -4 ε + O(ε^2)` as `ε → 0⁺`. -/
theorem cuspCondF_near_extremal_expansion (x₁ : ℝ) :
    Tendsto (fun ε : ℝ ↦
        cuspCondF (1 - ε) ((2 : ℝ) ^ (-(1 / 3 : ℝ)) - (2 : ℝ) ^ (2 / 3 : ℝ) / 3 * x₁ * ε) / ε)
      (𝓝[>] 0) (𝓝 (-4)) ∧
    IsBigO (𝓝[>] 0)
      (fun ε : ℝ ↦
        cuspCondF (1 - ε) ((2 : ℝ) ^ (-(1 / 3 : ℝ)) - (2 : ℝ) ^ (2 / 3 : ℝ) / 3 * x₁ * ε) + 4 * ε)
      (fun ε : ℝ ↦ ε ^ 2) := by
  let u := -(2 / 3 : ℝ) * x₁
  let δ₀ : ℝ := min (1 / 16 : ℝ) (1 / (8 * (|u| + 1)))
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨h2m, h2p, _, _, _, _⟩ := two_rpow_ids
  let C : ℝ := 2 * ((u ^ 2 + 3) ^ 2 + 16 * |u| + 8 * u ^ 2 + 6 + 4 * (u ^ 2 + 9 * |u| + 27))
  have hbig : IsBigO (𝓝[>] 0)
      (fun ε ↦ cuspCondF (1 - ε)
        ((2 : ℝ) ^ (-(1 / 3 : ℝ)) - (2 : ℝ) ^ (2 / 3 : ℝ) / 3 * x₁ * ε) + 4 * ε)
      (fun ε ↦ ε ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with ε hε
    have huε : |u| * ε ≤ 1 / 8 := by
      have h1 : ε < 1 / (8 * (|u| + 1)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have h2 : |u| * ε ≤ |u| / (8 * (|u| + 1)) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
      have h3 : |u| / (8 * (|u| + 1)) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [abs_nonneg u]
      linarith
    have hε1 : ε ≤ 1 / 16 := (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
    obtain ⟨hχ, hr_lo, _, hr_lt, _, hdiv⟩ := near_extremal_rat_bound u ε hε.1 hε1 huε
    have hrf_eq : (2 : ℝ) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (-(1 / 3 : ℝ)) -
        (2 : ℝ) ^ (2 / 3 : ℝ) / 3 * x₁ * ε) = 1 + u * ε := by
      dsimp only [u]; linear_combination h2m - (x₁ * ε / 3) * h2p
    have hx_pos : 0 < (2 : ℝ) ^ (-(1 / 3 : ℝ)) - (2 : ℝ) ^ (2 / 3 : ℝ) / 3 * x₁ * ε :=
      pos_of_mul_pos_right (by rw [hrf_eq]; linarith) (by positivity)
    have h2_inv : (2 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (-(4 / 3 : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_add (by norm_num), show (1 / 3 : ℝ) + -(4 / 3 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]; norm_num
    have h2_hi : (2 : ℝ) ^ (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 / 3 : ℝ) * (1 - ε) ^ 2) =
        2 * (1 - ε) ^ 2 := by linear_combination (1 - ε) ^ 2 * h2p
    have h213 : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    obtain ⟨h1, h2⟩ := (appC_real_radicands_iff hχ hx_pos).mpr
      ⟨le_of_mul_le_mul_left (by rw [hrf_eq, h2_inv]; linarith) h213,
       le_of_mul_le_mul_left (by rw [hrf_eq, h2_hi]; exact hr_lt) h213⟩
    have heq := cuspCondF_eq_r hχ hx_pos h1 h2
    rw [hrf_eq] at heq
    rw [Real.norm_eq_abs, heq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    calc |(1 - ε) ^ 2 - 3 * (1 + u * ε) + (1 + u * ε) ^ 2 +
          Real.sqrt ((1 + u * ε) * (2 * (1 + u * ε) - 1) * (2 * (1 - ε) ^ 2 - (1 + u * ε))) +
          4 * ε|
      _ ≤ 2 * (((u ^ 2 + 3) ^ 2 + 16 * |u| + 8 * u ^ 2 + 6 +
            4 * (u ^ 2 + 9 * |u| + 27)) * ε ^ 2) := hdiv
      _ = C * ε ^ 2 := by dsimp only [C]; ring
  refine ⟨?_, hbig⟩
  have hzero : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ε⁻¹) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε0 := hε.ne'; dsimp only [id_eq]; field_simp
  have ht0 := ((hbig.mul (isBigO_refl (fun ε : ℝ ↦ ε⁻¹) _)).trans_tendsto hzero).sub_const 4
  rw [zero_sub] at ht0
  refine ht0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε0 := hε.ne'; field_simp; ring

/-! ### 4. Fold Transversality and Printed `R_4` Overlap -/

/-- Fold-branch constraint `x₁ + sgn * (2 / 3) √(-x₂^3 / 3)` (`sgn = ±1`). -/
noncomputable def foldBranchConstraint (sgn x₁ x₂ : ℝ) : ℝ :=
  x₁ + sgn * (2 / 3 : ℝ) * Real.sqrt (-x₂ ^ 3 / 3)

theorem foldBranchConstraint_def (sgn x₁ : ℝ) :
    foldBranchConstraint sgn x₁ = fun x₂ ↦ x₁ + sgn * (2 / 3 : ℝ) * Real.sqrt (-x₂ ^ 3 / 3) := by
  rfl

@[simp, grind =] theorem foldBranchConstraint_apply (sgn x₁ x₂ : ℝ) :
    foldBranchConstraint sgn x₁ x₂ = x₁ + sgn * (2 / 3 : ℝ) * Real.sqrt (-x₂ ^ 3 / 3) := by rfl

/-- Derivative of `foldBranchConstraint sgn (x₁ λ) (x₂ λ)` when `x₂ λ₀ < 0`. -/
theorem hasDerivAt_foldBranchConstraint {sgn lam₀ x₁' x₂' : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hx₁ : HasDerivAt x₁ x₁' lam₀) (hx₂ : HasDerivAt x₂ x₂' lam₀) (hx₂_neg : x₂ lam₀ < 0) :
    HasDerivAt (fun lam ↦ foldBranchConstraint sgn (x₁ lam) (x₂ lam))
      (x₁' - sgn * Real.sqrt (-x₂ lam₀ / 3) * x₂') lam₀ := by
  have hneg : 0 < -x₂ lam₀ := neg_pos.mpr hx₂_neg
  have hu_pos : 0 < -(x₂ lam₀) ^ 3 / 3 := by
    rw [show -(x₂ lam₀) ^ 3 / 3 = (-x₂ lam₀) ^ 3 / 3 by ring]; positivity
  have hu : HasDerivAt (fun lam ↦ -(x₂ lam) ^ 3 / 3) (-(x₂ lam₀) ^ 2 * x₂') lam₀ :=
    (((hx₂.pow 3).neg).div_const 3).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun lam ↦ Real.sqrt (-(x₂ lam) ^ 3 / 3))
      (-(x₂ lam₀) ^ 2 * x₂' / (2 * Real.sqrt (-(x₂ lam₀) ^ 3 / 3))) lam₀ :=
    ((Real.hasDerivAt_sqrt hu_pos.ne').comp lam₀ hu).congr_deriv (by ring)
  have hsqrt_simp : Real.sqrt (-(x₂ lam₀) ^ 3 / 3) = (-x₂ lam₀) * Real.sqrt (-x₂ lam₀ / 3) := by
    rw [show -(x₂ lam₀) ^ 3 / 3 = (-x₂ lam₀) ^ 2 * (-x₂ lam₀ / 3) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hneg.le]
  set S := Real.sqrt (-x₂ lam₀ / 3)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hS_sq : S ^ 2 = -x₂ lam₀ / 3 := Real.sq_sqrt (by positivity)
  have hcoef : sgn * (2 / 3 : ℝ) * (-(x₂ lam₀) ^ 2 * x₂' / (2 * Real.sqrt (-(x₂ lam₀) ^ 3 / 3))) =
      -(sgn * S * x₂') := by
    rw [hsqrt_simp]
    have hx2_ne := hx₂_neg.ne
    have hden : 2 * (-x₂ lam₀ * S) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx2_ne) hS_ne)
    rw [mul_div_assoc', div_eq_iff hden]
    calc sgn * (2 / 3 : ℝ) * (-(x₂ lam₀) ^ 2 * x₂')
      _ = sgn * x₂ lam₀ * x₂' * 2 * (-x₂ lam₀ / 3) := by ring
      _ = sgn * x₂ lam₀ * x₂' * 2 * S ^ 2 := by rw [← hS_sq]
      _ = -(sgn * S * x₂') * (2 * (-x₂ lam₀ * S)) := by ring
  refine ((hx₁.add (hsqrt.const_mul (sgn * (2 / 3 : ℝ)))).congr_of_eventuallyEq
    (Eventually.of_forall fun lam ↦ ?_)).congr_deriv (by rw [hcoef]; ring)
  dsimp only [Pi.add_apply]; rw [foldBranchConstraint_apply]

/-- Fold transversality equivalence on each branch `sgn = ±1` at `x₂ λ₀ < 0`. -/
theorem fold_transversality_iff {sgn lam₀ x₁' x₂' : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hx₁ : HasDerivAt x₁ x₁' lam₀) (hx₂ : HasDerivAt x₂ x₂' lam₀)
    (hx₂_neg : x₂ lam₀ < 0) :
    HasDerivAt (fun lam ↦ foldBranchConstraint sgn (x₁ lam) (x₂ lam))
        (x₁' - sgn * Real.sqrt (-x₂ lam₀ / 3) * x₂') lam₀ ∧
      (deriv (fun lam ↦ foldBranchConstraint sgn (x₁ lam) (x₂ lam)) lam₀ ≠ 0 ↔
        x₁' - sgn * Real.sqrt (-x₂ lam₀ / 3) * x₂' ≠ 0) := by
  have hd : HasDerivAt (fun lam ↦ foldBranchConstraint sgn (x₁ lam) (x₂ lam))
      (x₁' - sgn * Real.sqrt (-x₂ lam₀ / 3) * x₂') lam₀ := by
    rcases hsgn with rfl | rfl <;> exact hasDerivAt_foldBranchConstraint hx₁ hx₂ hx₂_neg
  exact ⟨hd, by rw [hd.deriv]⟩

/-- Counterexample showing the printed opposite-sign transversality condition misclassifies both a
transverse crossing `x₁_trans` and a tangent curve `x₁_tan` on `sgn = 1`. -/
theorem erratum_transversality_counterexample :
    let x₂ : ℝ → ℝ := fun lam ↦ -3 + 2 * lam
    let x₁_trans : ℝ → ℝ := fun lam ↦ -2 - 2 * lam
    let x₁_tan : ℝ → ℝ := fun lam ↦ -2 + 2 * lam
    foldBranchConstraint 1 (x₁_trans 0) (x₂ 0) = 0 ∧
      foldBranchConstraint 1 (x₁_tan 0) (x₂ 0) = 0 ∧
      deriv (fun lam ↦ foldBranchConstraint 1 (x₁_trans lam) (x₂ lam)) 0 = -4 ∧
      deriv (fun lam ↦ foldBranchConstraint 1 (x₁_trans lam) (x₂ lam)) 0 ≠ 0 ∧
      deriv (fun lam ↦ foldBranchConstraint (-1) (x₁_trans lam) (x₂ lam)) 0 = 0 ∧
      deriv (fun lam ↦ foldBranchConstraint 1 (x₁_tan lam) (x₂ lam)) 0 = 0 ∧
      deriv (fun lam ↦ foldBranchConstraint (-1) (x₁_tan lam) (x₂ lam)) 0 = 4 ∧
      deriv (fun lam ↦ foldBranchConstraint (-1) (x₁_tan lam) (x₂ lam)) 0 ≠ 0 := by
  intro x₂ x₁_trans x₁_tan
  have hx2 : HasDerivAt x₂ 2 0 :=
    ((hasDerivAt_const 0 (-3 : ℝ)).add ((hasDerivAt_id' 0).const_mul 2)).congr_deriv (by ring)
  have hx1_tr : HasDerivAt x₁_trans (-2) 0 :=
    ((hasDerivAt_const 0 (-2 : ℝ)).sub ((hasDerivAt_id' 0).const_mul 2)).congr_deriv (by ring)
  have hx1_tn : HasDerivAt x₁_tan 2 0 :=
    ((hasDerivAt_const 0 (-2 : ℝ)).add ((hasDerivAt_id' 0).const_mul 2)).congr_deriv (by ring)
  have hneg : x₂ 0 < 0 := by dsimp only [x₂]; norm_num
  have hsq1 : Real.sqrt (-x₂ 0 / 3) = 1 := by dsimp only [x₂]; norm_num
  have hsq9 : Real.sqrt (-x₂ 0 ^ 3 / 3) = 3 := by
    dsimp only [x₂]; norm_num; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htr1 := (fold_transversality_iff (Or.inl rfl) hx1_tr hx2 hneg).1.deriv
  have htrm := (fold_transversality_iff (Or.inr rfl) hx1_tr hx2 hneg).1.deriv
  have htn1 := (fold_transversality_iff (Or.inl rfl) hx1_tn hx2 hneg).1.deriv
  have htnm := (fold_transversality_iff (Or.inr rfl) hx1_tn hx2 hneg).1.deriv
  rw [hsq1] at htr1 htrm htn1 htnm
  refine ⟨?_, ?_, by linarith, by rw [htr1]; norm_num, by linarith, by linarith, by linarith,
    by rw [htnm]; norm_num⟩
  · rw [foldBranchConstraint_apply, hsq9]; dsimp only [x₁_trans]; norm_num
  · rw [foldBranchConstraint_apply, hsq9]; dsimp only [x₁_tan]; norm_num

/-- Overlap witness for the printed `R_4` left endpoint:
`-6^{1/5} · 7/10 < T_0 - 6^{1/5} · 7/10` and `0 ∈ regionR2` lies strictly inside
`(-6^{1/5} · 7/10, T_0 - 10^{-3})`. -/
theorem erratum_regionR4_printed_overlap :
    -((6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10)) < approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) ∧
      ∃ T ∈ regionR2, T ∈ Set.Ioo (-((6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10)))
        (approxPoleT0 - (1 / 1000 : ℝ)) := by
  have h6_ge1 : (1 : ℝ) ≤ (6 : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have h6_pos : (0 : ℝ) < (6 : ℝ) ^ (1 / 5 : ℝ) := by positivity
  have hT0_gt2 : (2 : ℝ) < approxPoleT0 := by
    rw [approxPoleT0_def]
    calc (2 : ℝ) < (770766 / 323285 : ℝ) * 1 := by norm_num
      _ ≤ (770766 / 323285 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left h6_ge1 (by norm_num)
  have hdiff : 0 ≤ approxPoleT0 - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) := by
    rw [approxPoleT0_def]
    have hfac : (770766 / 323285 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ) - (6 : ℝ) ^ (1 / 5 : ℝ) * (7 / 10) =
        (770766 / 323285 - 7 / 10 : ℝ) * (6 : ℝ) ^ (1 / 5 : ℝ) := by ring
    rw [hfac]; positivity
  refine ⟨by linarith [approxPoleT0_pos], 0, ?_, ⟨by linarith, by linarith⟩⟩
  rw [mem_regionR2_iff]; exact ⟨by linarith, hdiff⟩

end Papers.arxiv_2606_13786
