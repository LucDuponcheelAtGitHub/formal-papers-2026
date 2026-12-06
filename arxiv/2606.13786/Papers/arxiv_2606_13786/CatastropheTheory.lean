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
public import PaperLib.Analysis.Bifurcation.Cusp
public import PaperLib.Analysis.Bifurcation.ScalarNormalForm
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Catastrophe Theory of Kerr Geodesics: Fold and Cusp Normal Forms

Standard Lean axioms formalization of fold/cusp normal forms, Kerr effective potential reductions,
and verified repairs to compiled Eqs. (84) and (86).
- **Main declarations**: `foldPotential`, `foldNormalForm`, `fold_equilibria_classification`,
  `exists_fold_saddleNode_branch`, `cuspPotentialPaper`, `cuspEquilibriumPaper`,
  `cuspDiscriminantPaper`, `cuspPotentialPaper_eq`, `cuspEquilibriumPaper_eq`,
  `cuspDiscriminantPaper_eq`, `cuspPaper_three_equilibria_of_pos`,
  `cuspPaper_fold_iff_and_two_equilibria`, `cuspPaper_origin_of_eq_zero_of_nonneg`,
  `cuspPaper_unique_equilibrium_of_neg`, `isCuspSingularityAt_cuspEquilibriumPaper`,
  `exists_cuspPaper_fold_curve`, `kerrVeff`, `kerrVeff_eq_inv_poly`,
  `kerrVeff_critical_iff_kerrRadialPot`, `eqMobiusR`, `eqConstC`, `eqFoldParamX1`,
  `deriv_eqMobiusR_ne_zero`, `kerrVeff_eqMobiusR`, `eqFoldCaustic_iff`,
  `eqCaustic_radius_repaired`, `erratum_eq61_counterexample`,
  `eqCaustic_circular_radius_repaired`, `erratum_eq63_counterexample`,
  `eqCaustic_circular_quartic`, `incMobiusR`, `incCuspX1`, `incCuspX2`, `incConstC`,
  `deriv_incMobiusR_ne_zero`, `kerrVeff_incMobiusR`, `kerrVeff_incFold_iff_of_branch`,
  `kerrVeff_incFold_iff`, `incFold_of_isISSO`, `kerr_inclined_witness`.
- **Source correspondence**: `main.tex`, Sec. V.B.1–2
  and App. B (lines 878–1056, 1240–1266; Eqs. (68)–(94), (B1a)–(B1c)); verified repairs to
  Eq. (84) (`\label{eq:r_l-e}`, `main.tex:1004`, `\sqrt{3}|L - aE|`,
  `erratum_eq61_counterexample`) and Eq. (86) (`main.tex:1014`, `2M/(3(1 - E^2))`,
  `erratum_eq63_counterexample`).
-/

public section
namespace Papers.arxiv_2606_13786
open Polynomial Set
open scoped ContDiff Topology

private lemma rpow_pow_eq {x : ℝ} (hx : 0 ≤ x) {p : ℝ} {n : ℕ} (q : ℝ) (hq : p * n = q) :
    (x ^ p) ^ n = x ^ q := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hq]
private lemma rpow_pow_nat {x : ℝ} (hx : 0 ≤ x) {p : ℝ} {n : ℕ} (m : ℕ) (hm : p * n = m) :
    (x ^ p) ^ n = x ^ m := by rw [rpow_pow_eq hx m hm, Real.rpow_natCast]
private lemma tripleRoot_poly_expand (c r₀ r₄ : ℝ) : C c * (C r₀ - X) ^ 3 * (X - C r₄) =
    C (-c) * X ^ 4 + C (c * (3 * r₀ + r₄)) * X ^ 3 + C (-c * (3 * r₀ ^ 2 + 3 * r₀ * r₄)) *
      X ^ 2 + C (c * (r₀ ^ 3 + 3 * r₀ ^ 2 * r₄)) * X - C (c * r₀ ^ 3 * r₄) := by
  simp only [map_add, map_mul, map_pow, map_neg, C_ofNat]; ring
private lemma cdOn_hasDerivAt {f : ℝ → ℝ} {s : Set ℝ} {n : WithTop ℕ∞} (hs : IsOpen s)
    (hf : ContDiffOn ℝ n f s) (hn : n ≠ 0) {t : ℝ} (ht : t ∈ s) : HasDerivAt f (deriv f t) t :=
  ((hf.contDiffAt (hs.mem_nhds ht)).differentiableAt hn).hasDerivAt
private lemma deriv_poly4 {f : ℝ → ℝ} (c₄ c₃ c₂ c₁ c₀ : ℝ)
    (hf : ∀ t, f t = c₄ * t ^ 4 + c₃ * t ^ 3 + c₂ * t ^ 2 + c₁ * t + c₀) (x : ℝ) :
    deriv f x = 4 * c₄ * x ^ 3 + 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁ := by
  rw [funext hf]
  exact ((((((hasDerivAt_pow 4 x).const_mul c₄).fun_add ((hasDerivAt_pow 3 x).const_mul
    c₃)).fun_add ((hasDerivAt_pow 2 x).const_mul c₂)).fun_add ((hasDerivAt_id' x).const_mul
    c₁)).add_const c₀).congr_deriv (by ring) |>.deriv

/-! ### 1. Fold and Cusp Normal Forms and Bifurcation Bridges -/
/-- Fold catastrophe potential in one state variable and one control parameter. -/
noncomputable def foldPotential (x₁ s : ℝ) : ℝ := s ^ 3 / 3 - x₁ * s
theorem foldPotential_def (x₁ : ℝ) : foldPotential x₁ = fun s ↦ s ^ 3 / 3 - x₁ * s := by rfl
@[simp, grind =] theorem foldPotential_apply (x₁ s : ℝ) :
    foldPotential x₁ s = s ^ 3 / 3 - x₁ * s := by rfl
/-- Fold catastrophe equilibrium map `s^2 - x₁`. -/
noncomputable def foldNormalForm (x₁ s : ℝ) : ℝ := s ^ 2 - x₁
theorem foldNormalForm_def (x₁ : ℝ) : foldNormalForm x₁ = fun s ↦ s ^ 2 - x₁ := by rfl
@[simp, grind =] theorem foldNormalForm_apply (x₁ s : ℝ) :
    foldNormalForm x₁ s = s ^ 2 - x₁ := by rfl
/-- First state derivative of `foldPotential` equals `foldNormalForm`. -/
@[simp] theorem deriv_foldPotential (x₁ s : ℝ) :
    deriv (foldPotential x₁) s = foldNormalForm x₁ s := by
  rw [deriv_poly4 0 (1 / 3) 0 (-x₁) 0 (fun t ↦ by simp; ring), foldNormalForm_apply]; ring
/-- First state derivative of `foldNormalForm`. -/
@[simp] theorem deriv_foldNormalForm (x₁ s : ℝ) : deriv (foldNormalForm x₁) s = 2 * s := by
  rw [deriv_poly4 0 0 1 0 (-x₁) (fun t ↦ by simp; ring)]; ring
/-- Second state derivative of `foldNormalForm`. -/
@[simp] theorem deriv_deriv_foldNormalForm (x₁ s : ℝ) :
    deriv (deriv (foldNormalForm x₁)) s = 2 := by
  rw [deriv_poly4 0 0 0 2 0 (fun t ↦ by simp)]; ring

/-- Equilibrium classification of `foldNormalForm` across `x₁ > 0`, `x₁ = 0`, and `x₁ < 0`. -/
theorem fold_equilibria_classification (x₁ : ℝ) :
    {s : ℝ | deriv (foldPotential x₁) s = 0} = {s : ℝ | foldNormalForm x₁ s = 0} ∧
      (0 < x₁ → {s : ℝ | foldNormalForm x₁ s = 0} = {Real.sqrt x₁, -Real.sqrt x₁} ∧
        Real.sqrt x₁ ≠ -Real.sqrt x₁ ∧ {s : ℝ | foldNormalForm x₁ s = 0}.ncard = 2 ∧
        0 < deriv (foldNormalForm x₁) (Real.sqrt x₁) ∧
        deriv (foldNormalForm x₁) (-Real.sqrt x₁) < 0) ∧
      (x₁ = 0 → {s : ℝ | foldNormalForm x₁ s = 0} = {0} ∧
        {s : ℝ | foldNormalForm x₁ s = 0}.ncard = 1 ∧
        deriv (foldNormalForm x₁) 0 = 0 ∧ deriv (deriv (foldNormalForm x₁)) 0 ≠ 0) ∧
      (x₁ < 0 → {s : ℝ | foldNormalForm x₁ s = 0} = ∅) := by
  refine ⟨by simp, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hrt := Real.sqrt_pos.mpr hx
    have hset : {s : ℝ | foldNormalForm x₁ s = 0} = {Real.sqrt x₁, -Real.sqrt x₁} := by
      ext s; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, foldNormalForm_apply]
      rw [show s ^ 2 - x₁ = (s - Real.sqrt x₁) * (s + Real.sqrt x₁) by
        linear_combination Real.sq_sqrt hx.le, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
    exact ⟨hset, by linarith, by rw [hset, ncard_pair (by linarith)],
      by rw [deriv_foldNormalForm]; positivity, by rw [deriv_foldNormalForm]; linarith⟩
  · subst hx; have hset : {s : ℝ | foldNormalForm 0 s = 0} = {0} := by ext s; simp
    exact ⟨hset, by rw [hset, ncard_singleton], by simp, by simp⟩
  · ext s; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, foldNormalForm_apply]
    nlinarith [sq_nonneg s]

/-- Saddle-node branch for `foldNormalForm` via `Bifurcation.exists_saddleNode_branch`. -/
theorem exists_fold_saddleNode_branch :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ x₁Curve : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) x₁Curve (Ioo (-ε) ε) ∧ x₁Curve 0 = 0 ∧
        (∀ x₁ ∈ Ioo (-η) η, ∀ s ∈ Ioo (-ε) ε, foldNormalForm x₁ s = 0 ↔ x₁ = x₁Curve s) ∧
        deriv x₁Curve 0 = 0 ∧ deriv (deriv x₁Curve) 0 = 2 ∧ deriv (deriv x₁Curve) 0 ≠ 0 := by
  have hμ : deriv (fun x₁ : ℝ ↦ foldNormalForm x₁ 0) 0 = -1 := by
    rw [show (fun x₁ : ℝ ↦ foldNormalForm x₁ 0) = fun x₁ ↦ -x₁ by ext; simp]
    exact (hasDerivAt_id' (0 : ℝ)).neg.deriv
  have hxx : deriv (deriv (fun s ↦ foldNormalForm 0 s)) 0 = 2 := by
    change deriv (deriv (foldNormalForm 0)) 0 = 2; simp
  obtain ⟨ε, hε, η, hη, -, x₁Curve, hxC, hxC0, -, hiff, hd1, hd2, hd2_ne, -⟩ :=
    Bifurcation.exists_saddleNode_branch (f := fun p : ℝ × ℝ ↦ foldNormalForm p.1 p.2)
      (Ω := univ) (μ₀ := 0) (x₀ := 0) (k := (⊤ : ℕ∞)) isOpen_univ (mem_univ _) le_top
      (by change ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun p : ℝ × ℝ ↦ p.2 ^ 2 - p.1) univ; fun_prop)
      (by simp) (by change deriv (foldNormalForm 0) 0 = 0; simp)
      (by rw [hμ]; norm_num) (by rw [hxx]; norm_num)
  simp only [zero_sub, zero_add] at hxC hiff
  exact ⟨ε, hε, η, hη, x₁Curve, hxC, hxC0, hiff, hd1, by rw [hd2, hxx, hμ]; norm_num, hd2_ne⟩

/-- Paper-convention cusp catastrophe potential `s^4 / 4 + x₂ * s^2 / 2 + x₁ * s`. -/
noncomputable def cuspPotentialPaper (x₁ x₂ s : ℝ) : ℝ := s ^ 4 / 4 + x₂ * s ^ 2 / 2 + x₁ * s
theorem cuspPotentialPaper_def (x₁ x₂ : ℝ) :
    cuspPotentialPaper x₁ x₂ = fun s ↦ s ^ 4 / 4 + x₂ * s ^ 2 / 2 + x₁ * s := by rfl
@[simp, grind =] theorem cuspPotentialPaper_apply (x₁ x₂ s : ℝ) :
    cuspPotentialPaper x₁ x₂ s = s ^ 4 / 4 + x₂ * s ^ 2 / 2 + x₁ * s := by rfl
/-- Paper-convention depressed cubic equilibrium polynomial `s^3 + x₂ * s + x₁`. -/
noncomputable def cuspEquilibriumPaper (x₁ x₂ s : ℝ) : ℝ := s ^ 3 + x₂ * s + x₁
theorem cuspEquilibriumPaper_def (x₁ x₂ : ℝ) :
    cuspEquilibriumPaper x₁ x₂ = fun s ↦ s ^ 3 + x₂ * s + x₁ := by rfl
@[simp, grind =] theorem cuspEquilibriumPaper_apply (x₁ x₂ s : ℝ) :
    cuspEquilibriumPaper x₁ x₂ s = s ^ 3 + x₂ * s + x₁ := by rfl
/-- Paper-convention depressed cubic discriminant `-(4 * x₂^3 + 27 * x₁^2)`. -/
noncomputable def cuspDiscriminantPaper (x₁ x₂ : ℝ) : ℝ := -(4 * x₂ ^ 3 + 27 * x₁ ^ 2)
theorem cuspDiscriminantPaper_def (x₁ : ℝ) :
    cuspDiscriminantPaper x₁ = fun x₂ ↦ -(4 * x₂ ^ 3 + 27 * x₁ ^ 2) := by rfl
@[simp, grind =] theorem cuspDiscriminantPaper_apply (x₁ x₂ : ℝ) :
    cuspDiscriminantPaper x₁ x₂ = -(4 * x₂ ^ 3 + 27 * x₁ ^ 2) := by rfl
/-- First state derivative of `cuspPotentialPaper` equals `cuspEquilibriumPaper`. -/
@[simp] theorem deriv_cuspPotentialPaper (x₁ x₂ s : ℝ) :
    deriv (cuspPotentialPaper x₁ x₂) s = cuspEquilibriumPaper x₁ x₂ s := by
  rw [deriv_poly4 (1 / 4) 0 (x₂ / 2) x₁ 0 (fun t ↦ by simp; ring), cuspEquilibriumPaper_apply]
  ring
/-- First state derivative of `cuspEquilibriumPaper`. -/
@[simp] theorem deriv_cuspEquilibriumPaper (x₁ x₂ s : ℝ) :
    deriv (cuspEquilibriumPaper x₁ x₂) s = 3 * s ^ 2 + x₂ := by
  rw [deriv_poly4 0 1 0 x₂ x₁ (fun t ↦ by simp)]; ring
/-- Second state derivative of `cuspEquilibriumPaper`. -/
@[simp] theorem deriv_deriv_cuspEquilibriumPaper (x₁ x₂ s : ℝ) :
    deriv (deriv (cuspEquilibriumPaper x₁ x₂)) s = 6 * s := by
  rw [deriv_poly4 0 0 3 0 x₂ (fun t ↦ by simp)]; ring
/-- Third state derivative of `cuspEquilibriumPaper`. -/
@[simp] theorem deriv_deriv_deriv_cuspEquilibriumPaper (x₁ x₂ s : ℝ) :
    deriv (deriv (deriv (cuspEquilibriumPaper x₁ x₂))) s = 6 := by
  rw [deriv_poly4 0 0 0 6 0 (fun t ↦ by simp)]; ring
/-- Exact identification of `cuspPotentialPaper` with `Bifurcation.cuspPotential`. -/
theorem cuspPotentialPaper_eq (x₁ x₂ s : ℝ) :
    cuspPotentialPaper x₁ x₂ s = Bifurcation.cuspPotential (-x₁) (-x₂) s := by simp; ring
/-- Exact identification of `cuspEquilibriumPaper` with `-Bifurcation.cuspNormalForm`. -/
theorem cuspEquilibriumPaper_eq (x₁ x₂ s : ℝ) :
    cuspEquilibriumPaper x₁ x₂ s = -Bifurcation.cuspNormalForm (-x₁) (-x₂) s := by simp; ring
/-- Exact identification of `cuspDiscriminantPaper` with `Bifurcation.cuspDiscriminant`. -/
theorem cuspDiscriminantPaper_eq (x₁ x₂ : ℝ) :
    cuspDiscriminantPaper x₁ x₂ = Bifurcation.cuspDiscriminant (-x₁) (-x₂) := by simp; ring
private lemma deriv_cuspEquilibriumPaper_eq_neg (x₁ x₂ s : ℝ) :
    deriv (cuspEquilibriumPaper x₁ x₂) s = -deriv (Bifurcation.cuspNormalForm (-x₁) (-x₂)) s := by
  rw [funext (cuspEquilibriumPaper_eq x₁ x₂), deriv.fun_neg]
private lemma zeroSet_cuspEquilibriumPaper (x₁ x₂ : ℝ) :
    {s : ℝ | cuspEquilibriumPaper x₁ x₂ s = 0} =
      {s : ℝ | Bifurcation.cuspNormalForm (-x₁) (-x₂) s = 0} := by
  ext s; simp only [mem_ofPred_eq, cuspEquilibriumPaper_eq, neg_eq_zero]

/-- Inside the cusp (`cuspDiscriminantPaper > 0`), three ordered equilibria alternate extrema. -/
theorem cuspPaper_three_equilibria_of_pos {x₁ x₂ : ℝ} (hΔ : 0 < cuspDiscriminantPaper x₁ x₂) :
    ∃ s₁ s₂ s₃ : ℝ, s₁ < s₂ ∧ s₂ < s₃ ∧
      {s : ℝ | cuspEquilibriumPaper x₁ x₂ s = 0} = {s₁, s₂, s₃} ∧
      0 < deriv (cuspEquilibriumPaper x₁ x₂) s₁ ∧ deriv (cuspEquilibriumPaper x₁ x₂) s₂ < 0 ∧
      0 < deriv (cuspEquilibriumPaper x₁ x₂) s₃ ∧ IsLocalMin (cuspPotentialPaper x₁ x₂) s₁ ∧
      IsLocalMax (cuspPotentialPaper x₁ x₂) s₂ ∧ IsLocalMin (cuspPotentialPaper x₁ x₂) s₃ := by
  rw [cuspDiscriminantPaper_eq] at hΔ
  obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, _, hd₁, hd₂, hd₃, hm₁, hM₂, hm₃⟩ :=
    Bifurcation.exists_three_cuspNormalForm_eq_zero_of_pos hΔ
  have hpot : cuspPotentialPaper x₁ x₂ = Bifurcation.cuspPotential (-x₁) (-x₂) :=
    funext (cuspPotentialPaper_eq x₁ x₂)
  refine ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, by rwa [zeroSet_cuspEquilibriumPaper], ?_, ?_, ?_,
    hpot ▸ hm₁, hpot ▸ hM₂, hpot ▸ hm₃⟩ <;> · rw [deriv_cuspEquilibriumPaper_eq_neg]; linarith

/-- Along the fold lines (`x₂ < 0`), vanishing discriminant characterizes `x₁ = ±(2/3)√(-x₂^3/3)`
and yields one nondegenerate fold and one stable root. -/
theorem cuspPaper_fold_iff_and_two_equilibria {x₁ x₂ : ℝ} (hx₂ : x₂ < 0) :
    (cuspDiscriminantPaper x₁ x₂ = 0 ↔ x₁ = (2 / 3 : ℝ) * Real.sqrt (-x₂ ^ 3 / 3) ∨
      x₁ = -(2 / 3 : ℝ) * Real.sqrt (-x₂ ^ 3 / 3)) ∧
    (cuspDiscriminantPaper x₁ x₂ = 0 → let s_sn : ℝ := -3 * x₁ / (2 * x₂)
      s_sn ≠ 0 ∧ cuspEquilibriumPaper x₁ x₂ s_sn = 0 ∧
        deriv (cuspEquilibriumPaper x₁ x₂) s_sn = 0 ∧
        deriv (deriv (cuspEquilibriumPaper x₁ x₂)) s_sn ≠ 0 ∧
        cuspEquilibriumPaper x₁ x₂ (-2 * s_sn) = 0 ∧
        0 < deriv (cuspEquilibriumPaper x₁ x₂) (-2 * s_sn) ∧
        {s : ℝ | cuspEquilibriumPaper x₁ x₂ s = 0} = {s_sn, -2 * s_sn}) := by
  have hsq : ((2 / 3 : ℝ) * Real.sqrt (-x₂ ^ 3 / 3)) ^ 2 = -(4 * x₂ ^ 3) / 27 := by
    rw [mul_pow, Real.sq_sqrt (by nlinarith [sq_nonneg x₂])]; ring
  refine ⟨?_, fun hΔ ↦ ?_⟩
  · rw [cuspDiscriminantPaper_apply]; refine ⟨fun hΔ ↦ ?_, ?_⟩
    · simpa [neg_mul] using sq_eq_sq_iff_eq_or_eq_neg.mp
        (show x₁ ^ 2 = ((2 / 3 : ℝ) * Real.sqrt (-x₂ ^ 3 / 3)) ^ 2 by rw [hsq]; linarith)
    · rintro (rfl | rfl) <;> [rw [hsq]; rw [neg_mul, neg_sq, hsq]] <;> ring
  · rw [cuspDiscriminantPaper_eq] at hΔ
    obtain ⟨hne, hz₁, hd₁, -, -, -, -, hz₂, hd₂, hset⟩ :=
      Bifurcation.cuspFold_saddleNode_and_stable hΔ (by linarith : 0 < -x₂)
    rw [show -3 * (-x₁) / (2 * (-x₂)) = -3 * x₁ / (2 * x₂) by ring] at hne hz₁ hd₁ hz₂ hd₂ hset
    exact ⟨hne, by rw [cuspEquilibriumPaper_eq, hz₁, neg_zero],
      by rw [deriv_cuspEquilibriumPaper_eq_neg, hd₁, neg_zero],
      by rw [deriv_deriv_cuspEquilibriumPaper]; exact mul_ne_zero (by norm_num) hne,
      by rw [cuspEquilibriumPaper_eq, hz₂, neg_zero],
      by rw [deriv_cuspEquilibriumPaper_eq_neg]; linarith, by rwa [zeroSet_cuspEquilibriumPaper]⟩

/-- At `x₂ ≥ 0`, vanishing cusp discriminant forces the triply degenerate origin `x₁ = x₂ = 0`. -/
theorem cuspPaper_origin_of_eq_zero_of_nonneg {x₁ x₂ : ℝ} (hΔ : cuspDiscriminantPaper x₁ x₂ = 0)
    (hx₂ : 0 ≤ x₂) : x₁ = 0 ∧ x₂ = 0 ∧ {s : ℝ | cuspEquilibriumPaper x₁ x₂ s = 0} = {0} := by
  rw [cuspDiscriminantPaper_eq] at hΔ
  obtain ⟨hx1, hx2, hset⟩ := Bifurcation.cuspOrigin_of_eq_zero_of_nonpos hΔ (by linarith)
  exact ⟨by linarith, by linarith, by rwa [zeroSet_cuspEquilibriumPaper]⟩

/-- Outside the cusp (`cuspDiscriminantPaper < 0`), there is a unique strict global minimum. -/
theorem cuspPaper_unique_equilibrium_of_neg {x₁ x₂ : ℝ} (hΔ : cuspDiscriminantPaper x₁ x₂ < 0) :
    (∃! s₀ : ℝ, cuspEquilibriumPaper x₁ x₂ s₀ = 0) ∧
      ∀ s₀ s : ℝ, cuspEquilibriumPaper x₁ x₂ s₀ = 0 → s ≠ s₀ →
        cuspPotentialPaper x₁ x₂ s₀ < cuspPotentialPaper x₁ x₂ s := by
  rw [cuspDiscriminantPaper_eq] at hΔ; refine ⟨?_, fun s₀ s hs₀ hne ↦ ?_⟩
  · simpa only [cuspEquilibriumPaper_eq, neg_eq_zero] using
      Bifurcation.existsUnique_cuspNormalForm_eq_zero_of_neg hΔ
  · rw [cuspEquilibriumPaper_eq, neg_eq_zero] at hs₀
    simpa only [cuspPotentialPaper_eq] using Bifurcation.cuspPotential_lt_of_neg hΔ hs₀ hne

/-- Codimension-two cusp singularity for `cuspEquilibriumPaper` at `((0, 0), 0)`. -/
theorem isCuspSingularityAt_cuspEquilibriumPaper : Bifurcation.IsCuspSingularityAt
    (fun p : (ℝ × ℝ) × ℝ ↦ cuspEquilibriumPaper p.1.1 p.1.2 p.2) (0, 0) 0 := by
  rw [Bifurcation.isCuspSingularityAt_iff]; dsimp only
  change _ ∧ deriv (cuspEquilibriumPaper 0 0) 0 = 0 ∧
    deriv (deriv (cuspEquilibriumPaper 0 0)) 0 = 0 ∧
    deriv (deriv (deriv (cuspEquilibriumPaper 0 0))) 0 ≠ 0 ∧ _
  rw [show (fun x₁ : ℝ ↦ cuspEquilibriumPaper x₁ 0 0) = id by ext; simp, deriv_id,
    show (fun x₂ : ℝ ↦ deriv (cuspEquilibriumPaper 0 x₂) 0) = id by
      ext x₂; simp [deriv_cuspEquilibriumPaper], deriv_id,
    show (fun x₂ : ℝ ↦ cuspEquilibriumPaper 0 x₂ 0) = fun _ ↦ (0 : ℝ) by ext; simp, deriv_const,
    show (fun x₁ : ℝ ↦ deriv (cuspEquilibriumPaper x₁ 0) 0) = fun _ ↦ (0 : ℝ) by
      ext; simp [deriv_cuspEquilibriumPaper], deriv_const]; simp

/-- Local `C^2` cuspidal fold-locus curve via `Bifurcation.exists_cusp_fold_curve`. -/
theorem exists_cuspPaper_fold_curve :
    ∃ ε > (0 : ℝ), ∃ U_P : Set (ℝ × ℝ), IsOpen U_P ∧ (0, 0) ∈ U_P ∧
      ∃ pCurve : ℝ → ℝ × ℝ, ContDiffOn ℝ 2 pCurve (Ioo (-ε) ε) ∧ pCurve 0 = (0, 0) ∧
        (∀ s ∈ Ioo (-ε) ε, pCurve s ∈ U_P) ∧ (∀ p ∈ U_P, ∀ s ∈ Ioo (-ε) ε,
          (cuspEquilibriumPaper p.1 p.2 s = 0 ∧ deriv (cuspEquilibriumPaper p.1 p.2) s = 0) ↔
            p = pCurve s) ∧ deriv pCurve 0 = (0, 0) ∧ deriv (deriv pCurve) 0 ≠ (0, 0) := by
  obtain ⟨ε, hε, U_P, hU, hmem, -, pCurve, hpC, hpC0, hpU, hiff, hd1, hd2⟩ :=
    Bifurcation.exists_cusp_fold_curve (F := fun p ↦ cuspEquilibriumPaper p.1.1 p.1.2 p.2)
      (Ω := univ) (p₀ := (0, 0)) (x₀ := 0) isOpen_univ (mem_univ _)
      (by change ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × ℝ ↦ p.2 ^ 3 + p.1.2 * p.2 + p.1.1) univ
          fun_prop) isCuspSingularityAt_cuspEquilibriumPaper
  simp only [zero_sub, zero_add] at hpC hpU hiff
  exact ⟨ε, hε, U_P, hU, hmem, pCurve, hpC, hpC0, hpU, hiff, hd1, hd2⟩

/-! ### 2. Kerr Effective Potential, Equatorial Fold Reduction, and Errata 2a/2b -/
/-- Kerr radial effective potential `V_eff(r) = E^2 - R(r) / r^4`. -/
noncomputable def kerrVeff (M a E L Q r : ℝ) : ℝ := E ^ 2 - kerrRadialPot M a E L Q r / r ^ 4
theorem kerrVeff_def (M a E L Q : ℝ) :
    kerrVeff M a E L Q = fun r ↦ E ^ 2 - kerrRadialPot M a E L Q r / r ^ 4 := by rfl
@[simp, grind =] theorem kerrVeff_apply (M a E L Q r : ℝ) :
    kerrVeff M a E L Q r = E ^ 2 - kerrRadialPot M a E L Q r / r ^ 4 := by rfl
/-- Explicit inverse-radius expansion of `kerrVeff` for `r ≠ 0`. -/
theorem kerrVeff_eq_inv_poly {M a E L Q r : ℝ} (hr : r ≠ 0) :
    kerrVeff M a E L Q r = 1 - 2 * M / r + (L ^ 2 + Q + a ^ 2 * (1 - E ^ 2)) / r ^ 2 -
      2 * M * (Q + (L - a * E) ^ 2) / r ^ 3 + a ^ 2 * Q / r ^ 4 := by
  simp only [kerrVeff_apply, kerrRadialPot_apply, kerrDelta_apply]; field_simp; ring

private lemma kerrR_d1_d2 (M a E L Q r : ℝ) :
    HasDerivAt (deriv (kerrRadialPot M a E L Q))
      (deriv (deriv (kerrRadialPot M a E L Q)) r) r ∧
    HasDerivAt (deriv (deriv (kerrRadialPot M a E L Q)))
      (deriv (deriv (deriv (kerrRadialPot M a E L Q))) r) r :=
  have h1 : ContDiffOn ℝ 2 (deriv (kerrRadialPot M a E L Q)) univ :=
    ((contDiff_kerrRadialPot M a E L Q).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ ⊤)).contDiffOn
      |>.deriv_of_isOpen isOpen_univ (by norm_num)
  ⟨cdOn_hasDerivAt isOpen_univ h1 (by norm_num) (mem_univ r), cdOn_hasDerivAt isOpen_univ
    (h1.deriv_of_isOpen isOpen_univ (by norm_num)) one_ne_zero (mem_univ r)⟩
/-- First radial derivative of `kerrVeff` for `r ≠ 0`. -/
theorem deriv_kerrVeff {M a E L Q r : ℝ} (hr : r ≠ 0) : deriv (kerrVeff M a E L Q) r =
    (-r * deriv (kerrRadialPot M a E L Q) r + 4 * kerrRadialPot M a E L Q r) / r ^ 5 := by
  have hall := (hasDerivAt_const r (E ^ 2)).fun_sub
    ((hasDerivAt_kerrRadialPot M a E L Q r).fun_div (hasDerivAt_pow 4 r) (pow_ne_zero 4 hr))
  rw [← kerrVeff_def M a E L Q] at hall; rw [deriv_kerrRadialPot]
  exact (hall.congr_deriv (by field_simp; ring)).deriv
/-- Second radial derivative of `kerrVeff` for `r ≠ 0`. -/
theorem deriv_deriv_kerrVeff {M a E L Q r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (kerrVeff M a E L Q)) r = (-r ^ 2 * deriv (deriv (kerrRadialPot M a E L Q)) r +
      8 * r * deriv (kerrRadialPot M a E L Q) r - 20 * kerrRadialPot M a E L Q r) / r ^ 6 := by
  have hneg : HasDerivAt (fun t : ℝ ↦ -t) (-1) r := (hasDerivAt_id' r).neg
  have hnum := (hneg.fun_mul (kerrR_d1_d2 M a E L Q r).1).fun_add
    ((hasDerivAt_kerrRadialPot M a E L Q r).const_mul 4)
  rw [((hnum.fun_div (hasDerivAt_pow 5 r) (pow_ne_zero 5 hr)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ ht ↦ deriv_kerrVeff ht)).deriv,
    deriv_kerrRadialPot]; field_simp; ring
/-- Third radial derivative of `kerrVeff` for `r ≠ 0`. -/
theorem deriv_deriv_deriv_kerrVeff {M a E L Q r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (deriv (kerrVeff M a E L Q))) r =
      (-r ^ 3 * deriv (deriv (deriv (kerrRadialPot M a E L Q))) r +
        12 * r ^ 2 * deriv (deriv (kerrRadialPot M a E L Q)) r -
        60 * r * deriv (kerrRadialPot M a E L Q) r + 120 * kerrRadialPot M a E L Q r) /
        r ^ 7 := by
  have hneg2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * r) r :=
    (hasDerivAt_pow 2 r).neg.congr_deriv (by ring)
  have hnum := ((hneg2.fun_mul (kerrR_d1_d2 M a E L Q r).2).fun_add
    (((hasDerivAt_id' r).const_mul 8).fun_mul (kerrR_d1_d2 M a E L Q r).1)).fun_sub
    ((hasDerivAt_kerrRadialPot M a E L Q r).const_mul 20)
  rw [((hnum.fun_div (hasDerivAt_pow 6 r) (pow_ne_zero 6 hr)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ne.mem_nhds hr) fun _ ht ↦
      deriv_deriv_kerrVeff ht)).deriv, deriv_kerrRadialPot]; field_simp; ring

/-- Equivalence of critical/degeneracy conditions between `kerrVeff` and `kerrRadialPot`. -/
theorem kerrVeff_critical_iff_kerrRadialPot {M a E L Q r : ℝ} (hr : r ≠ 0) :
    (kerrVeff M a E L Q r = E ^ 2 ↔ kerrRadialPot M a E L Q r = 0) ∧
      (kerrRadialPot M a E L Q r = 0 →
        (deriv (kerrVeff M a E L Q) r = 0 ↔ deriv (kerrRadialPot M a E L Q) r = 0)) ∧
      (IsCircularOrbit M a E L Q r →
        (deriv (deriv (kerrVeff M a E L Q)) r = 0 ↔
          deriv (deriv (kerrRadialPot M a E L Q)) r = 0)) ∧
      (IsISSO M a E L Q r → deriv (deriv (deriv (kerrVeff M a E L Q))) r =
        -deriv (deriv (deriv (kerrRadialPot M a E L Q))) r / r ^ 4) := by
  refine ⟨?_, fun hR0 ↦ ?_, fun hcirc ↦ ?_, fun hisso ↦ ?_⟩
  · rw [kerrVeff_apply, sub_eq_self, div_eq_zero_iff]; exact or_iff_left (pow_ne_zero 4 hr)
  · rw [deriv_kerrVeff hr, hR0]; simp [div_eq_zero_iff, pow_ne_zero 5 hr, hr]
  · rw [isCircularOrbit_iff] at hcirc; rw [deriv_deriv_kerrVeff hr, hcirc.1, hcirc.2]
    simp [div_eq_zero_iff, pow_ne_zero 6 hr, hr]
  · rw [isISSO_iff, isCircularOrbit_iff] at hisso
    rw [deriv_deriv_deriv_kerrVeff hr, hisso.1.1, hisso.1.2, hisso.2]; field_simp; ring

/- Totalization guard: `Real.rpow` uses complex `cos(p * π)` on negative bases; guarding with
   `|L - a * E|` and `|M|` preserves the real cube-root branch across `L - a * E ≠ 0`. -/
/-- Equatorial Möbius coordinate `r(s)` (guarded via `|L - a * E|` and `|M|` for retrograde). -/
noncomputable def eqMobiusR (M a E L s : ℝ) : ℝ := 6 * M * (L - a * E) ^ 2 /
  (a ^ 2 * (1 - E ^ 2) + L ^ 2 -
    (6 : ℝ) ^ (2 / 3 : ℝ) * |L - a * E| ^ (4 / 3 : ℝ) * |M| ^ (2 / 3 : ℝ) * s)
theorem eqMobiusR_def (M a E L : ℝ) : eqMobiusR M a E L = fun s ↦ 6 * M * (L - a * E) ^ 2 /
    (a ^ 2 * (1 - E ^ 2) + L ^ 2 -
      (6 : ℝ) ^ (2 / 3 : ℝ) * |L - a * E| ^ (4 / 3 : ℝ) * |M| ^ (2 / 3 : ℝ) * s) := by rfl
@[simp, grind =] theorem eqMobiusR_apply (M a E L s : ℝ) : eqMobiusR M a E L s =
    6 * M * (L - a * E) ^ 2 / (a ^ 2 * (1 - E ^ 2) + L ^ 2 -
      (6 : ℝ) ^ (2 / 3 : ℝ) * |L - a * E| ^ (4 / 3 : ℝ) * |M| ^ (2 / 3 : ℝ) * s) := by rfl
/-- Constant offset `C_{I=0}` in the equatorial fold-potential reduction. -/
noncomputable def eqConstC (M a E L : ℝ) : ℝ :=
  (18 * M ^ 2 * (L - a * E) ^ 2 * (a ^ 2 * (4 * E ^ 2 - 1) - 6 * a * E * L + 2 * L ^ 2) +
    (L ^ 2 + a ^ 2 * (1 - E ^ 2)) ^ 3) / (54 * M ^ 2 * (L - a * E) ^ 4)
theorem eqConstC_def (M a E : ℝ) : eqConstC M a E = fun L ↦ (18 * M ^ 2 * (L - a * E) ^ 2 *
    (a ^ 2 * (4 * E ^ 2 - 1) - 6 * a * E * L + 2 * L ^ 2) + (L ^ 2 + a ^ 2 * (1 - E ^ 2)) ^ 3) /
    (54 * M ^ 2 * (L - a * E) ^ 4) := by rfl
@[simp, grind =] theorem eqConstC_apply (M a E L : ℝ) : eqConstC M a E L =
    (18 * M ^ 2 * (L - a * E) ^ 2 * (a ^ 2 * (4 * E ^ 2 - 1) - 6 * a * E * L + 2 * L ^ 2) +
      (L ^ 2 + a ^ 2 * (1 - E ^ 2)) ^ 3) / (54 * M ^ 2 * (L - a * E) ^ 4) := by rfl
/-- Equatorial fold control parameter `x₁` (guarded via `|L - a * E|` and `|M|`). -/
noncomputable def eqFoldParamX1 (M a E L : ℝ) : ℝ :=
  ((L ^ 2 + a ^ 2 * (1 - E ^ 2)) ^ 2 - 12 * M ^ 2 * (L - a * E) ^ 2) /
    ((6 : ℝ) ^ (4 / 3 : ℝ) * |L - a * E| ^ (8 / 3 : ℝ) * |M| ^ (4 / 3 : ℝ))
theorem eqFoldParamX1_def (M a E : ℝ) : eqFoldParamX1 M a E = fun L ↦
    ((L ^ 2 + a ^ 2 * (1 - E ^ 2)) ^ 2 - 12 * M ^ 2 * (L - a * E) ^ 2) /
      ((6 : ℝ) ^ (4 / 3 : ℝ) * |L - a * E| ^ (8 / 3 : ℝ) * |M| ^ (4 / 3 : ℝ)) := by rfl
@[simp, grind =] theorem eqFoldParamX1_apply (M a E L : ℝ) : eqFoldParamX1 M a E L =
    ((L ^ 2 + a ^ 2 * (1 - E ^ 2)) ^ 2 - 12 * M ^ 2 * (L - a * E) ^ 2) /
      ((6 : ℝ) ^ (4 / 3 : ℝ) * |L - a * E| ^ (8 / 3 : ℝ) * |M| ^ (4 / 3 : ℝ)) := by rfl

/-- Local-diffeomorphism condition for `eqMobiusR` (`M ≠ 0`, `L - a * E ≠ 0`, nonzero denom). -/
theorem deriv_eqMobiusR_ne_zero {M a E L s : ℝ} (hM : M ≠ 0) (hu : L - a * E ≠ 0)
    (hden : a ^ 2 * (1 - E ^ 2) + L ^ 2 -
      (6 : ℝ) ^ (2 / 3 : ℝ) * |L - a * E| ^ (4 / 3 : ℝ) * |M| ^ (2 / 3 : ℝ) * s ≠ 0) :
    deriv (eqMobiusR M a E L) s ≠ 0 := by
  set α := (6 : ℝ) ^ (2 / 3 : ℝ) * |L - a * E| ^ (4 / 3 : ℝ) * |M| ^ (2 / 3 : ℝ)
  have hq := (hasDerivAt_const s (6 * M * (L - a * E) ^ 2)).fun_div ((hasDerivAt_const s
    (a ^ 2 * (1 - E ^ 2) + L ^ 2)).fun_sub ((hasDerivAt_id' s).const_mul α)) hden
  rw [← eqMobiusR_def M a E L] at hq
  have hα : 0 < α := by have := abs_pos.mpr hu; have := abs_pos.mpr hM; positivity
  rw [hq.deriv, show 0 * (a ^ 2 * (1 - E ^ 2) + L ^ 2 - α * s) -
    6 * M * (L - a * E) ^ 2 * (0 - α * 1) = 6 * M * (L - a * E) ^ 2 * α by ring]
  exact div_ne_zero (by have := pow_ne_zero 2 hu; have := hα.ne'; positivity) (pow_ne_zero 2 hden)

/-- Equatorial Kerr effective potential reduces to `eqConstC + foldPotential` under `eqMobiusR`.
-/
theorem kerrVeff_eqMobiusR {M a E L s : ℝ} (hM : M ≠ 0) (hu : L - a * E ≠ 0)
    (hden : a ^ 2 * (1 - E ^ 2) + L ^ 2 -
      (6 : ℝ) ^ (2 / 3 : ℝ) * |L - a * E| ^ (4 / 3 : ℝ) * |M| ^ (2 / 3 : ℝ) * s ≠ 0) :
    kerrVeff M a E L 0 (eqMobiusR M a E L s) =
      eqConstC M a E L + foldPotential (eqFoldParamX1 M a E L) s := by
  set α := (6 : ℝ) ^ (2 / 3 : ℝ) * |L - a * E| ^ (4 / 3 : ℝ) * |M| ^ (2 / 3 : ℝ)
  have hα : 0 < α := by have := abs_pos.mpr hu; have := abs_pos.mpr hM; positivity
  have hα2 : α ^ 2 = (6 : ℝ) ^ (4 / 3 : ℝ) * |L - a * E| ^ (8 / 3 : ℝ) * |M| ^ (4 / 3 : ℝ) := by
    simp only [α, mul_pow]; rw [rpow_pow_eq (by norm_num) (4 / 3) (by norm_num),
      rpow_pow_eq (abs_nonneg _) (8 / 3) (by norm_num),
      rpow_pow_eq (abs_nonneg M) (4 / 3) (by norm_num)]
  have hα3 : α ^ 3 = 36 * (L - a * E) ^ 4 * M ^ 2 := by
    simp only [α, mul_pow]; rw [rpow_pow_nat (by norm_num) 2 (by norm_num),
      rpow_pow_nat (abs_nonneg _) 4 (by norm_num), rpow_pow_nat (abs_nonneg M) 2 (by norm_num),
      show |L - a * E| ^ 4 = (|L - a * E| ^ 2) ^ 2 by ring, sq_abs, sq_abs]; ring
  rw [eqMobiusR_apply, eqFoldParamX1_apply, ← hα2]
  suffices haux : ∀ α' ≠ (0 : ℝ), α' ^ 3 = 36 * (L - a * E) ^ 4 * M ^ 2 →
      a ^ 2 * (1 - E ^ 2) + L ^ 2 - α' * s ≠ 0 →
      kerrVeff M a E L 0 (6 * M * (L - a * E) ^ 2 / (a ^ 2 * (1 - E ^ 2) + L ^ 2 - α' * s)) =
        eqConstC M a E L + foldPotential
          (((L ^ 2 + a ^ 2 * (1 - E ^ 2)) ^ 2 - 12 * M ^ 2 * (L - a * E) ^ 2) / α' ^ 2) s from
    haux α hα.ne' hα3 hden
  intro α' hα' hα'3 hden'
  set K := a ^ 2 * (1 - E ^ 2) + L ^ 2; set d := 6 * M * (L - a * E) ^ 2
  set r := d / (K - α' * s); set u₀ := K / d; set u₁ := α' / d
  have hr : r ≠ 0 := div_ne_zero (by have := pow_ne_zero 2 hu; positivity) hden'
  have hd2 : d ^ 2 = α' ^ 3 := by dsimp only [d]; linear_combination -hα'3
  rw [kerrVeff_eq_inv_poly hr, show L ^ 2 + 0 + a ^ 2 * (1 - E ^ 2) = K by dsimp only [K]; ring]
  simp only [zero_add, mul_zero, div_eq_mul_inv, ← inv_pow, show r⁻¹ = u₀ - u₁ * s by
    dsimp only [r, u₀, u₁, K, d]; rw [inv_div]; ring, foldPotential_apply]
  have h0 : 1 - 2 * M * u₀ + K * u₀ ^ 2 - 2 * M * (L - a * E) ^ 2 * u₀ ^ 3 =
      eqConstC M a E L := by rw [eqConstC_apply]; dsimp only [u₀, K, d]; field_simp; ring
  have h1 : 2 * M * u₁ - 2 * K * u₀ * u₁ + 6 * M * (L - a * E) ^ 2 * u₀ ^ 2 * u₁ =
      -((L ^ 2 + a ^ 2 * (1 - E ^ 2)) ^ 2 - 12 * M ^ 2 * (L - a * E) ^ 2) / α' ^ 2 := by
    rw [show 2 * M * u₁ - 2 * K * u₀ * u₁ + 6 * M * (L - a * E) ^ 2 * u₀ ^ 2 * u₁ =
        α' * (12 * M ^ 2 * (L - a * E) ^ 2 - K ^ 2) / d ^ 2 by
        dsimp only [u₀, u₁, d]; field_simp; ring, hd2]; dsimp only [K]; field_simp; ring
  have h2 : K * u₁ ^ 2 - 6 * M * (L - a * E) ^ 2 * u₀ * u₁ ^ 2 = 0 := by
    dsimp only [u₀, u₁, d]; field_simp; ring
  have h3 : 2 * M * (L - a * E) ^ 2 * u₁ ^ 3 = 1 / 3 := by
    rw [show u₁ ^ 3 = α' ^ 3 / d ^ 3 by dsimp only [u₁]; rw [div_pow], hα'3]; dsimp only [d]
    field_simp; ring
  linear_combination h0 + s * h1 + s ^ 2 * h2 + s ^ 3 * h3

/-- Caustic locus `eqFoldParamX1 = 0` equivalence. -/
theorem eqFoldCaustic_iff {M a E L : ℝ} (hM : M ≠ 0) (hu : L - a * E ≠ 0) :
    eqFoldParamX1 M a E L = 0 ↔
      (L ^ 2 + a ^ 2 * (1 - E ^ 2)) / (L - a * E) = 2 * Real.sqrt 3 * M ∨
      (L ^ 2 + a ^ 2 * (1 - E ^ 2)) / (L - a * E) = -(2 * Real.sqrt 3 * M) := by
  have hden : (6 : ℝ) ^ (4 / 3 : ℝ) * |L - a * E| ^ (8 / 3 : ℝ) * |M| ^ (4 / 3 : ℝ) ≠ 0 := by
    have := abs_pos.mpr hu; have := abs_pos.mpr hM; positivity
  rw [eqFoldParamX1_apply, div_eq_zero_iff, or_iff_left hden, sub_eq_zero,
    show 12 * M ^ 2 * (L - a * E) ^ 2 = (2 * Real.sqrt 3 * M * (L - a * E)) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring, sq_eq_sq_iff_eq_or_eq_neg]
  simp only [div_eq_iff hu]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

/-- Sharp repair of the caustic radius formula (`r = \sqrt{3}|L - aE|`). -/
theorem eqCaustic_radius_repaired {M a E L : ℝ} (hM : 0 < M) (hu : L - a * E ≠ 0)
    (hK : 0 < L ^ 2 + a ^ 2 * (1 - E ^ 2)) (hcaustic : eqFoldParamX1 M a E L = 0) :
    eqMobiusR M a E L 0 = Real.sqrt 3 * |L - a * E| := by
  have hden : (6 : ℝ) ^ (4 / 3 : ℝ) * |L - a * E| ^ (8 / 3 : ℝ) * |M| ^ (4 / 3 : ℝ) ≠ 0 := by
    have := abs_pos.mpr hu; have := abs_pos.mpr hM.ne'; positivity
  rw [eqFoldParamX1_apply, div_eq_zero_iff, or_iff_left hden, sub_eq_zero] at hcaustic
  have hKeq : L ^ 2 + a ^ 2 * (1 - E ^ 2) = 2 * Real.sqrt 3 * M * |L - a * E| :=
    (sq_eq_sq₀ hK.le (by positivity)).mp (by
      rw [hcaustic, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; ring)
  have h3ne : Real.sqrt 3 ≠ 0 := by positivity
  have habs : |L - a * E| ≠ 0 := abs_ne_zero.mpr hu
  rw [eqMobiusR_apply, mul_zero, sub_zero, show a ^ 2 * (1 - E ^ 2) + L ^ 2 =
    2 * Real.sqrt 3 * M * |L - a * E| by linarith, show (L - a * E) ^ 2 = |L - a * E| ^ 2 from
      (sq_abs _).symm]
  field_simp; rw [Real.sq_sqrt (by norm_num)]; ring

private lemma eqISSO_caustic_relations {M a E L r₀ : ℝ} (hM : 0 < M) (hr₀ : 0 < r₀)
    (hE : E ^ 2 < 1) (hisso : IsISSO M a E L 0 r₀) :
    L - a * E ≠ 0 ∧ 1 - E ^ 2 = 2 * M / (3 * r₀) ∧ (L - a * E) ^ 2 = r₀ ^ 2 / 3 ∧
      L ^ 2 + a ^ 2 * (1 - E ^ 2) = 2 * M * r₀ ∧
      eqFoldParamX1 M a E L = 0 ∧ eqMobiusR M a E L 0 = r₀ := by
  have hfac := kerrRadialPoly_eq_tripleRoot_of_isISSO hE hr₀.ne' hisso
  rw [tripleRoot_poly_expand, mul_zero, zero_div] at hfac
  have hc3 := congrArg (·.coeff 3) hfac; have hc2 := congrArg (·.coeff 2) hfac
  have hc1 := congrArg (·.coeff 1) hfac
  simp only [kerrRadialPoly_apply, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X,
    coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, sub_zero] at hc3 hc2 hc1
  have h1mE2 : 1 - E ^ 2 = 2 * M / (3 * r₀) :=
    (eq_div_iff (mul_ne_zero (by norm_num) hr₀.ne')).mpr (by linarith)
  have hK : L ^ 2 + a ^ 2 * (1 - E ^ 2) = 2 * M * r₀ := by linear_combination -hc2 - r₀ * hc3
  have hu2 : (L - a * E) ^ 2 = r₀ ^ 2 / 3 := by
    have h1 : 2 * M * (L - a * E) ^ 2 = (1 - E ^ 2) * r₀ ^ 3 := by linarith
    have hM0 := hM.ne'; rw [h1mE2] at h1; field_simp at h1 ⊢; linarith
  have hu : L - a * E ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hu2; nlinarith
  refine ⟨hu, h1mE2, hu2, hK, ?_, ?_⟩
  · rw [eqFoldParamX1_apply, hK, hu2, div_eq_zero_iff]; exact Or.inl (by ring)
  · rw [eqMobiusR_apply, mul_zero, sub_zero, add_comm (a ^ 2 * (1 - E ^ 2)), hK, hu2]
    field_simp; ring

private lemma retro_witnesses :
    (IsISSO 1 0 (2 * Real.sqrt 2 / 3) (-(2 * Real.sqrt 3)) 0 6 ∧
      (2 * Real.sqrt 2 / 3) ^ 2 = 8 / 9) ∧
    (let r₀ := kerrEquatorialISCORadius 1 (81 / 169) false; let v := Real.sqrt (1 / r₀)
     let E := kerrEquatorialEnergy (81 / 169) v false
     let L := kerrEquatorialL 1 (81 / 169) v false
     0 < r₀ ∧ E ^ 2 < 1 ∧ L - 1 * (81 / 169) * E < 0 ∧ IsISSO 1 (1 * (81 / 169)) E L 0 r₀) := by
  have hE2 : (2 * Real.sqrt 2 / 3) ^ 2 = 8 / 9 := by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hL2 : (-(2 * Real.sqrt 3)) ^ 2 = 12 := by
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  refine ⟨⟨isISSO_of_tripleRoot (r₄ := 0) ?_, hE2⟩, ?_⟩
  · rw [kerrRadialPoly_apply, tripleRoot_poly_expand]
    simp only [zero_mul, sub_zero, add_zero, zero_pow two_ne_zero, mul_zero, hE2, hL2]; norm_num
  · obtain ⟨hr₀, hD, hquar⟩ := kerrEquatorialISCORadius_quartic (M := 1) (χ := 81 / 169)
      (prograde := false) one_pos (by norm_num) (by norm_num)
    have hisso := kerrEquatorialISCORadius_isISSO (M := 1) (χ := 81 / 169) (prograde := false)
      one_pos (by norm_num) (by norm_num)
    simp only [Bool.false_eq_true, ↓reduceIte] at hD hquar
    set r₀ := kerrEquatorialISCORadius 1 (81 / 169) false; set v := Real.sqrt (1 / r₀)
    set E := kerrEquatorialEnergy (81 / 169) v false
    set L := kerrEquatorialL 1 (81 / 169) v false
    set D := 1 - 3 * v ^ 2 + (-2 : ℝ) * (81 / 169) * v ^ 3
    have hD' : 0 < D := by dsimp only [D]; convert hD using 1
    have hsqD_pos := Real.sqrt_pos.mpr hD'
    have hv_pos : 0 < v := Real.sqrt_pos.mpr (div_pos one_pos hr₀)
    have h1mE2 : 1 - E ^ 2 = 2 * v ^ 2 / 3 := by
      dsimp only [E]; rw [kerrEquatorialEnergy_apply]; simp only [Bool.false_eq_true, ↓reduceIte,
        div_pow, show 1 - 3 * v ^ 2 + -2 * (81 / 169) * v ^ 3 = D from rfl, Real.sq_sqrt hD'.le]
      have hD0 := hD'.ne'; field_simp; dsimp only [D]
      linear_combination (28561 : ℝ) * v ^ 2 * hquar
    have hu_neg : L - 1 * (81 / 169) * E < 0 := by
      have hv0 : v ≠ 0 := hv_pos.ne'; have hsq0 : Real.sqrt D ≠ 0 := hsqD_pos.ne'
      rw [show L - 1 * (81 / 169) * E = -(1 + (81 / 169) * v) / (v * Real.sqrt D) by
        dsimp only [L, E]; rw [kerrEquatorialL_apply, kerrEquatorialEnergy_apply]
        simp only [Bool.false_eq_true, ↓reduceIte,
          show 1 - 3 * v ^ 2 + -2 * (81 / 169) * v ^ 3 = D from rfl]; field_simp; ring]
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos hv_pos hsqD_pos)
    exact ⟨hr₀, by linarith [h1mE2, sq_pos_of_pos hv_pos], hu_neg, hisso⟩

/-- Counterexample to unguarded `\sqrt{3}(L - aE)` at retrograde Schwarzschild (`r₀ = 6`) and Kerr
(`χ = 81/169`) ISCOs, while repaired `\sqrt{3}|L - aE|` holds. -/
theorem erratum_eq61_counterexample :
    (let M : ℝ := 1; let r₀ : ℝ := 6; let E := 2 * Real.sqrt 2 / 3; let L := -(2 * Real.sqrt 3)
     IsISSO M 0 E L 0 r₀ ∧ eqFoldParamX1 M 0 E L = 0 ∧
       eqMobiusR M 0 E L 0 = r₀ ∧ eqMobiusR M 0 E L 0 = Real.sqrt 3 * |L - 0 * E| ∧
       Real.sqrt 3 * (L - 0 * E) < 0 ∧ Real.sqrt 3 * (L - 0 * E) ≠ r₀) ∧
    (let M : ℝ := 1; let χ : ℝ := 81 / 169; let r₀ := kerrEquatorialISCORadius M χ false
     let v := Real.sqrt (M / r₀)
     let E := kerrEquatorialEnergy χ v false; let L := kerrEquatorialL M χ v false
     IsISSO M (M * χ) E L 0 r₀ ∧ eqFoldParamX1 M (M * χ) E L = 0 ∧
       eqMobiusR M (M * χ) E L 0 = r₀ ∧
       eqMobiusR M (M * χ) E L 0 = Real.sqrt 3 * |L - M * χ * E| ∧
       Real.sqrt 3 * (L - M * χ * E) < 0 ∧ Real.sqrt 3 * (L - M * χ * E) ≠ r₀) := by
  obtain ⟨⟨hisso₁, hE2⟩, ⟨hr₀, hE2_lt, hu_neg, hisso₂⟩⟩ := retro_witnesses; refine ⟨?_, ?_⟩
  · obtain ⟨hu, _, _, hK, hX1, hmob⟩ :=
      eqISSO_caustic_relations one_pos (by norm_num) (by rw [hE2]; norm_num) hisso₁
    have hneg : Real.sqrt 3 * (-(2 * Real.sqrt 3) - 0 * (2 * Real.sqrt 2 / 3)) < 0 := by
      rw [zero_mul, sub_zero]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact ⟨hisso₁, hX1, hmob, eqCaustic_radius_repaired one_pos hu (by linarith) hX1,
      hneg, ne_of_lt (lt_trans hneg (by norm_num))⟩
  · obtain ⟨hu, _, _, hK, hX1, hmob⟩ := eqISSO_caustic_relations one_pos hr₀ hE2_lt hisso₂
    have hneg := mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)) hu_neg
    exact ⟨hisso₂, hX1, hmob, eqCaustic_radius_repaired one_pos hu (by rw [hK]; positivity) hX1,
      hneg, by linarith⟩

/-- Sharp repair of the circular caustic radius formula for both prograde and retrograde orbits:
`r = 2M/(3(1 - E^2))`. -/
theorem eqCaustic_circular_radius_repaired {M a E L r : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hE : E ^ 2 < 1) (hu : L - a * E ≠ 0) (hcaustic : eqFoldParamX1 M a E L = 0)
    (hmob : r = eqMobiusR M a E L 0) (hcirc : kerrVeff M a E L 0 r = E ^ 2) :
    r = 2 * M / (3 * (1 - E ^ 2)) ∧ (L - a * E) ^ 2 = r ^ 2 / 3 ∧
      L ^ 2 + a ^ 2 * (1 - E ^ 2) = 2 * M * r := by
  have hden0 : (6 : ℝ) ^ (4 / 3 : ℝ) * |L - a * E| ^ (8 / 3 : ℝ) * |M| ^ (4 / 3 : ℝ) ≠ 0 := by
    have := abs_pos.mpr hu; have := abs_pos.mpr hM.ne'; positivity
  rw [eqFoldParamX1_apply, div_eq_zero_iff, or_iff_left hden0, sub_eq_zero] at hcaustic
  rw [eqMobiusR_apply, mul_zero, sub_zero] at hmob
  have hK_ne : a ^ 2 * (1 - E ^ 2) + L ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero] at hmob; linarith
  have hu2_eq : 6 * M * (L - a * E) ^ 2 = r * (a ^ 2 * (1 - E ^ 2) + L ^ 2) := by
    rw [hmob, div_mul_cancel₀ _ hK_ne]
  have hK_eq : a ^ 2 * (1 - E ^ 2) + L ^ 2 = 2 * M * r := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination hcaustic + 2 * M * hu2_eq)).resolve_left hK_ne)
  have hu2 : (L - a * E) ^ 2 = r ^ 2 / 3 := by
    rw [hK_eq] at hu2_eq
    linarith [(mul_eq_zero.mp (show 2 * M * (3 * (L - a * E) ^ 2 - r ^ 2) = 0 by
      linear_combination hu2_eq)).resolve_left (mul_ne_zero two_ne_zero hM.ne')]
  rw [kerrVeff_eq_inv_poly hr.ne'] at hcirc
  simp only [add_zero, zero_add, mul_zero, zero_div] at hcirc
  rw [show L ^ 2 + a ^ 2 * (1 - E ^ 2) = 2 * M * r by linarith, hu2] at hcirc
  have h1E := sub_ne_zero.mpr hE.ne'; have hr0 := hr.ne'
  have hE_rel : 3 * (1 - E ^ 2) * r = 2 * M := by field_simp at hcirc; linarith
  exact ⟨(eq_div_iff (mul_ne_zero (by norm_num) h1E)).mpr (by linarith), hu2, by linarith⟩

/-- Counterexample to printed retrograde `2M(4 + 3)/(3(1 - E^2))` (off by factor `7`), while
repaired `2M/(3(1 - E^2))` holds at both retrograde ISCOs. -/
theorem erratum_eq63_counterexample :
    (let M : ℝ := 1; let r₀ : ℝ := 6; let E := 2 * Real.sqrt 2 / 3; let L := -(2 * Real.sqrt 3)
     IsISSO M 0 E L 0 r₀ ∧ r₀ = 2 * M / (3 * (1 - E ^ 2)) ∧
       2 * M * (4 + 3) / (3 * (1 - E ^ 2)) = 42 ∧ 2 * M * (4 + 3) / (3 * (1 - E ^ 2)) ≠ r₀) ∧
    (let M : ℝ := 1; let χ : ℝ := 81 / 169; let r₀ := kerrEquatorialISCORadius M χ false
     let v := Real.sqrt (M / r₀)
     let E := kerrEquatorialEnergy χ v false; let L := kerrEquatorialL M χ v false
     IsISSO M (M * χ) E L 0 r₀ ∧ r₀ = 2 * M / (3 * (1 - E ^ 2)) ∧
       2 * M * (4 + 3) / (3 * (1 - E ^ 2)) = 7 * r₀ ∧
       2 * M * (4 + 3) / (3 * (1 - E ^ 2)) ≠ r₀) := by
  obtain ⟨⟨hisso₁, hE2⟩, ⟨hr₀, hE2_lt, _, hisso₂⟩⟩ := retro_witnesses
  refine ⟨⟨hisso₁, by rw [hE2]; norm_num, by rw [hE2]; norm_num, by rw [hE2]; norm_num⟩, ?_⟩
  obtain ⟨_, h1mE2, _, _, _, _⟩ := eqISSO_caustic_relations one_pos hr₀ hE2_lt hisso₂
  set r₀ := kerrEquatorialISCORadius 1 (81 / 169) false
  set E := kerrEquatorialEnergy (81 / 169) (Real.sqrt (1 / r₀)) false
  have hr_rep : r₀ = 2 * 1 / (3 * (1 - E ^ 2)) := by rw [h1mE2]; field_simp
  have h7 : 2 * 1 * (4 + 3) / (3 * (1 - E ^ 2)) = 7 * r₀ := by
    rw [show 2 * 1 * (4 + 3) / (3 * (1 - E ^ 2)) = 7 * (2 * 1 / (3 * (1 - E ^ 2))) by ring,
      ← hr_rep]
  exact ⟨hisso₂, hr_rep, h7, by rw [h7]; linarith⟩

/-- Equatorial circular caustic quartic (`r^2 - (6M - sgn * 2 a \sqrt{3 - 2M/r}) r + 3a^2 = 0`).
-/
theorem eqCaustic_circular_quartic {M a E L r : ℝ} (hM : 0 < M) (hr : 0 < r) (hE0 : 0 ≤ E)
    (hE : E ^ 2 < 1) (hu : L - a * E ≠ 0) (hcaustic : eqFoldParamX1 M a E L = 0)
    (hmob : r = eqMobiusR M a E L 0) (hcirc : kerrVeff M a E L 0 r = E ^ 2) :
    let sgn : ℝ := if 0 < L - a * E then 1 else -1
    0 ≤ 3 - 2 * M / r ∧
      r ^ 2 - (6 * M - sgn * 2 * a * Real.sqrt (3 - 2 * M / r)) * r + 3 * a ^ 2 = 0 := by
  intro sgn; obtain ⟨hr_eq, hu2, hK⟩ :=
    eqCaustic_circular_radius_repaired hM hr hE hu hcaustic hmob hcirc
  have h1E := sub_ne_zero.mpr hE.ne'; have hr0 := hr.ne'
  have hE2_eq : 3 * E ^ 2 = 3 - 2 * M / r := by
    have h1 : 3 * (1 - E ^ 2) * r = 2 * M := by rw [hr_eq]; field_simp
    field_simp; linear_combination -h1
  have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu_val : L - a * E = sgn * (r / Real.sqrt 3) := by
    have h3pos : 0 < r / Real.sqrt 3 := by positivity
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (L - a * E) ^ 2 = (r / Real.sqrt 3) ^ 2 by
        rw [div_pow, h3sq, hu2]) with h | h <;> dsimp only [sgn]
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd (by rw [h]; exact h3pos) hn), one_mul, h]
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (by linarith)), neg_one_mul, h]
  have hsgn2 : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hdiv : 3 / Real.sqrt 3 = Real.sqrt 3 :=
    (div_eq_iff (by positivity : Real.sqrt 3 ≠ 0)).mpr (by rw [← sq, h3sq])
  have hL_sq : 3 * L ^ 2 = 3 * a ^ 2 * E ^ 2 + 2 * a * E * Real.sqrt 3 * sgn * r +
      sgn ^ 2 * r ^ 2 := by
    rw [show L = a * E + sgn * (r / Real.sqrt 3) by linarith, show 3 * (a * E + sgn * (r /
      Real.sqrt 3)) ^ 2 = 3 * a ^ 2 * E ^ 2 + 2 * a * E * sgn * r * (3 / Real.sqrt 3) +
      3 * sgn ^ 2 * (r / Real.sqrt 3) ^ 2 by ring, hdiv, div_pow, h3sq]; ring
  rw [show Real.sqrt (3 - 2 * M / r) = Real.sqrt 3 * E by
    rw [← hE2_eq, Real.sqrt_mul (by norm_num), Real.sqrt_sq hE0]]
  exact ⟨by rw [← hE2_eq]; positivity, by linear_combination 3 * hK - hL_sq - r ^ 2 * hsgn2⟩

/-! ### 3. Inclined Cusp Reduction, Fold Lines, and Genuine Witness -/
/-- Inclined Möbius coordinate `r(s)` for `0 < a` and `0 < Q`. -/
noncomputable def incMobiusR (M a E L Q s : ℝ) : ℝ :=
  2 * a ^ 2 * Q / (M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s)
theorem incMobiusR_def (M a E L Q : ℝ) : incMobiusR M a E L Q = fun s ↦ 2 * a ^ 2 * Q /
    (M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s) := by rfl
@[simp, grind =] theorem incMobiusR_apply (M a E L Q s : ℝ) :
    incMobiusR M a E L Q s = 2 * a ^ 2 * Q /
      (M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s) := by rfl
/-- Inclined cusp asymmetry control parameter `x₁`. -/
noncomputable def incCuspX1 (M a E L Q : ℝ) : ℝ :=
  -M / (2 * Real.sqrt 2 * a ^ (9 / 2 : ℝ) * Q ^ (9 / 4 : ℝ)) * (4 * a ^ 4 * Q ^ 2 +
    2 * a ^ 2 * (a ^ 2 * (-1 + E ^ 2) - L ^ 2 - Q) * Q * ((-a * E + L) ^ 2 + Q) +
    2 * M ^ 2 * ((-a * E + L) ^ 2 + Q) ^ 3)
theorem incCuspX1_def (M a E L : ℝ) : incCuspX1 M a E L = fun Q ↦ -M / (2 * Real.sqrt 2 *
    a ^ (9 / 2 : ℝ) * Q ^ (9 / 4 : ℝ)) * (4 * a ^ 4 * Q ^ 2 + 2 * a ^ 2 *
    (a ^ 2 * (-1 + E ^ 2) - L ^ 2 - Q) * Q * ((-a * E + L) ^ 2 + Q) +
    2 * M ^ 2 * ((-a * E + L) ^ 2 + Q) ^ 3) := by rfl
@[simp, grind =] theorem incCuspX1_apply (M a E L Q : ℝ) : incCuspX1 M a E L Q = -M / (2 *
    Real.sqrt 2 * a ^ (9 / 2 : ℝ) * Q ^ (9 / 4 : ℝ)) * (4 * a ^ 4 * Q ^ 2 + 2 * a ^ 2 *
    (a ^ 2 * (-1 + E ^ 2) - L ^ 2 - Q) * Q * ((-a * E + L) ^ 2 + Q) +
    2 * M ^ 2 * ((-a * E + L) ^ 2 + Q) ^ 3) := by rfl
/-- Inclined cusp splitting control parameter `x₂`. -/
noncomputable def incCuspX2 (M a E L Q : ℝ) : ℝ :=
  1 / (2 * a ^ 3 * Q ^ (3 / 2 : ℝ)) * (-3 * (-a * E + L) ^ 4 * M ^ 2 +
    2 * (-a ^ 4 * (-1 + E ^ 2) + a ^ 2 * L ^ 2 - 3 * (-a * E + L) ^ 2 * M ^ 2) * Q +
    (2 * a ^ 2 - 3 * M ^ 2) * Q ^ 2)
theorem incCuspX2_def (M a E L : ℝ) : incCuspX2 M a E L = fun Q ↦ 1 / (2 * a ^ 3 *
    Q ^ (3 / 2 : ℝ)) * (-3 * (-a * E + L) ^ 4 * M ^ 2 + 2 * (-a ^ 4 * (-1 + E ^ 2) +
    a ^ 2 * L ^ 2 - 3 * (-a * E + L) ^ 2 * M ^ 2) * Q + (2 * a ^ 2 - 3 * M ^ 2) * Q ^ 2) := by rfl
@[simp, grind =] theorem incCuspX2_apply (M a E L Q : ℝ) : incCuspX2 M a E L Q = 1 / (2 * a ^ 3 *
    Q ^ (3 / 2 : ℝ)) * (-3 * (-a * E + L) ^ 4 * M ^ 2 + 2 * (-a ^ 4 * (-1 + E ^ 2) +
    a ^ 2 * L ^ 2 - 3 * (-a * E + L) ^ 2 * M ^ 2) * Q + (2 * a ^ 2 - 3 * M ^ 2) * Q ^ 2) := by rfl
/-- Constant offset `C` in the inclined cusp-potential reduction. -/
noncomputable def incConstC (M a E L Q : ℝ) : ℝ :=
  1 - M ^ 2 * ((-a * E + L) ^ 2 + Q) / (a ^ 2 * Q) -
    M ^ 2 * (a ^ 2 * (-1 + E ^ 2) - L ^ 2 - Q) * ((-a * E + L) ^ 2 + Q) ^ 2 /
      (4 * a ^ 4 * Q ^ 2) - 3 * M ^ 4 * ((-a * E + L) ^ 2 + Q) ^ 4 / (16 * a ^ 6 * Q ^ 3)
theorem incConstC_def (M a E L : ℝ) : incConstC M a E L = fun Q ↦ 1 - M ^ 2 *
    ((-a * E + L) ^ 2 + Q) / (a ^ 2 * Q) - M ^ 2 * (a ^ 2 * (-1 + E ^ 2) - L ^ 2 - Q) *
    ((-a * E + L) ^ 2 + Q) ^ 2 / (4 * a ^ 4 * Q ^ 2) -
    3 * M ^ 4 * ((-a * E + L) ^ 2 + Q) ^ 4 / (16 * a ^ 6 * Q ^ 3) := by rfl
@[simp, grind =] theorem incConstC_apply (M a E L Q : ℝ) : incConstC M a E L Q = 1 - M ^ 2 *
    ((-a * E + L) ^ 2 + Q) / (a ^ 2 * Q) - M ^ 2 * (a ^ 2 * (-1 + E ^ 2) - L ^ 2 - Q) *
    ((-a * E + L) ^ 2 + Q) ^ 2 / (4 * a ^ 4 * Q ^ 2) -
    3 * M ^ 4 * ((-a * E + L) ^ 2 + Q) ^ 4 / (16 * a ^ 6 * Q ^ 3) := by rfl

/-- Local-diffeomorphism condition for `incMobiusR` (`0 < a`, `0 < Q`, nonzero denominator). -/
theorem deriv_incMobiusR_ne_zero {M a E L Q s : ℝ} (ha : 0 < a) (hQ : 0 < Q)
    (hden : M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s ≠ 0) :
    deriv (incMobiusR M a E L Q) s ≠ 0 := by
  set α := Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ); have hα : 0 < α := by positivity
  have hq := (hasDerivAt_const s (2 * a ^ 2 * Q)).fun_div ((hasDerivAt_const s
    (M * ((L - a * E) ^ 2 + Q))).fun_add ((hasDerivAt_id' s).const_mul α)) hden
  rw [← incMobiusR_def M a E L Q] at hq
  rw [hq.deriv, show 0 * (M * ((L - a * E) ^ 2 + Q) + α * s) - 2 * a ^ 2 * Q * (0 + α * 1) =
    -(2 * a ^ 2 * Q * α) by ring]
  exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (pow_ne_zero 2 hden)

/-- Reduction of the inclined Kerr effective potential to `incConstC + cuspPotentialPaper`. -/
theorem kerrVeff_incMobiusR {M a E L Q s : ℝ} (ha : 0 < a) (hQ : 0 < Q)
    (hden : M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s ≠ 0) :
    kerrVeff M a E L Q (incMobiusR M a E L Q s) =
      incConstC M a E L Q + cuspPotentialPaper (incCuspX1 M a E L Q) (incCuspX2 M a E L Q) s := by
  set α := Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ); have hα : 0 < α := by positivity
  have ha2 := rpow_pow_nat ha.le 3 (by norm_num : (3 / 2 : ℝ) * 2 = 3)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hα_eq : α = Real.sqrt 2 * a ^ (3 / 2 : ℝ) * Q ^ (3 / 4 : ℝ) := by
    dsimp only [α]; rw [show Real.sqrt (2 * a ^ 3) = Real.sqrt 2 * a ^ (3 / 2 : ℝ) from
      (sq_eq_sq₀ (by positivity) (by positivity)).mp
        (by rw [Real.sq_sqrt (by positivity), mul_pow, h2, ha2])]
  have hα2 : α ^ 2 = 2 * a ^ 3 * Q ^ (3 / 2 : ℝ) := by
    dsimp only [α]
    rw [mul_pow, Real.sq_sqrt (by positivity), rpow_pow_eq hQ.le (3 / 2) (by norm_num)]
  have hα3 : α ^ 3 = 2 * Real.sqrt 2 * a ^ (9 / 2 : ℝ) * Q ^ (9 / 4 : ℝ) := by
    rw [hα_eq]; simp only [mul_pow]; rw [pow_succ (Real.sqrt 2) 2, h2,
      rpow_pow_eq ha.le (9 / 2) (by norm_num), rpow_pow_eq hQ.le (9 / 4) (by norm_num)]
  have hα4 : α ^ 4 = 4 * a ^ 6 * Q ^ 3 := by
    rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, hα2, mul_pow, mul_pow,
      rpow_pow_nat hQ.le 3 (by norm_num)]; ring
  let x₁f : ℝ → ℝ := fun α' ↦ -M / α' ^ 3 * (4 * a ^ 4 * Q ^ 2 + 2 * a ^ 2 *
    (a ^ 2 * (-1 + E ^ 2) - L ^ 2 - Q) * Q * ((-a * E + L) ^ 2 + Q) +
    2 * M ^ 2 * ((-a * E + L) ^ 2 + Q) ^ 3)
  let x₂f : ℝ → ℝ := fun α' ↦ 1 / α' ^ 2 * (-3 * (-a * E + L) ^ 4 * M ^ 2 + 2 *
    (-a ^ 4 * (-1 + E ^ 2) + a ^ 2 * L ^ 2 - 3 * (-a * E + L) ^ 2 * M ^ 2) * Q +
    (2 * a ^ 2 - 3 * M ^ 2) * Q ^ 2)
  rw [incMobiusR_apply, incCuspX1_apply, incCuspX2_apply, ← hα2, ← hα3]
  change kerrVeff M a E L Q (2 * a ^ 2 * Q / (M * ((L - a * E) ^ 2 + Q) + α * s)) =
    incConstC M a E L Q + cuspPotentialPaper (x₁f α) (x₂f α) s
  suffices haux : ∀ α' > (0 : ℝ), α' ^ 4 = 4 * a ^ 6 * Q ^ 3 →
      M * ((L - a * E) ^ 2 + Q) + α' * s ≠ 0 →
      kerrVeff M a E L Q (2 * a ^ 2 * Q / (M * ((L - a * E) ^ 2 + Q) + α' * s)) =
        incConstC M a E L Q + cuspPotentialPaper (x₁f α') (x₂f α') s from haux α hα hα4 hden
  intro α' hα' hα'4 hden'; set P := (L - a * E) ^ 2 + Q
  set K := L ^ 2 + Q + a ^ 2 * (1 - E ^ 2); set r := 2 * a ^ 2 * Q / (M * P + α' * s)
  set u₀ := M * P / (2 * a ^ 2 * Q); set u₁ := α' / (2 * a ^ 2 * Q)
  have ha0 := ha.ne'; have hQ0 := hQ.ne'; have hα0 := hα'.ne'
  have hr : r ≠ 0 := div_ne_zero (by positivity) hden'
  have h8 : 8 * a ^ 6 * Q ^ 3 = 2 * α' ^ 4 := by linear_combination -2 * hα'4
  rw [kerrVeff_eq_inv_poly hr, show L ^ 2 + Q + a ^ 2 * (1 - E ^ 2) = K from rfl,
    show Q + (L - a * E) ^ 2 = P by dsimp only [P]; ring]
  simp only [div_eq_mul_inv, ← inv_pow, show r⁻¹ = u₀ + u₁ * s by
    dsimp only [r, u₀, u₁, P]; rw [inv_div]; ring, cuspPotentialPaper_apply]
  linear_combination (by rw [incConstC_apply]; dsimp only [u₀, P, K]; field_simp; ring :
      1 - 2 * M * u₀ + K * u₀ ^ 2 - 2 * M * P * u₀ ^ 3 + a ^ 2 * Q * u₀ ^ 4 =
        incConstC M a E L Q) +
    s * (by rw [show -2 * M * u₁ + 2 * K * u₀ * u₁ - 6 * M * P * u₀ ^ 2 * u₁ +
        4 * a ^ 2 * Q * u₀ ^ 3 * u₁ = α' * (-8 * M * a ^ 4 * Q ^ 2 +
        4 * M * a ^ 2 * Q * K * P - 4 * M ^ 3 * P ^ 3) / (8 * a ^ 6 * Q ^ 3) by
        dsimp only [u₀, u₁]; field_simp; ring, h8]; dsimp only [x₁f, P, K]; field_simp; ring :
      -2 * M * u₁ + 2 * K * u₀ * u₁ - 6 * M * P * u₀ ^ 2 * u₁ + 4 * a ^ 2 * Q * u₀ ^ 3 * u₁ =
        x₁f α') +
    s ^ 2 * (by rw [show K * u₁ ^ 2 - 6 * M * P * u₀ * u₁ ^ 2 + 6 * a ^ 2 * Q * u₀ ^ 2 * u₁ ^ 2 =
        α' ^ 2 * (2 * a ^ 2 * Q * K - 3 * M ^ 2 * P ^ 2) / (8 * a ^ 6 * Q ^ 3) by
        dsimp only [u₀, u₁]; field_simp; ring, h8]; dsimp only [x₂f, P, K]; field_simp; ring :
      K * u₁ ^ 2 - 6 * M * P * u₀ * u₁ ^ 2 + 6 * a ^ 2 * Q * u₀ ^ 2 * u₁ ^ 2 = x₂f α' / 2) +
    s ^ 3 * (by dsimp only [u₀, u₁]; field_simp; ring :
      -2 * M * P * u₁ ^ 3 + 4 * a ^ 2 * Q * u₀ * u₁ ^ 3 = 0) +
    s ^ 4 * (by dsimp only [u₁]; rw [div_pow, hα'4]; field_simp; ring :
      a ^ 2 * Q * u₁ ^ 4 = 1 / 4)

private lemma comp_incMobiusR_third_deriv (M a E L Q s : ℝ) (ha : 0 < a) (hQ : 0 < Q)
    (hden : M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s ≠ 0) :
    let V := kerrVeff M a E L Q; let μ := incMobiusR M a E L Q
    let x₁ := incCuspX1 M a E L Q; let x₂ := incCuspX2 M a E L Q
    cuspEquilibriumPaper x₁ x₂ s = deriv V (μ s) * deriv μ s ∧
      3 * s ^ 2 + x₂ = deriv (deriv V) (μ s) * deriv μ s ^ 2 +
        deriv V (μ s) * deriv (deriv μ) s ∧
      6 * s = deriv (deriv (deriv V)) (μ s) * deriv μ s ^ 3 +
        3 * deriv (deriv V) (μ s) * deriv μ s * deriv (deriv μ) s +
        deriv V (μ s) * deriv (deriv (deriv μ)) s := by
  intro V μ x₁ x₂; set α := Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ)
  set P := M * ((L - a * E) ^ 2 + Q); set U : Set ℝ := {t | P + α * t ≠ 0}
  set S : Set ℝ := {r | r ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
  have hμ_c3 : ContDiffOn ℝ 3 μ U := (show μ = fun t ↦ (2 * a ^ 2 * Q) / (P + α * t) from
    incMobiusR_def M a E L Q) ▸ contDiffOn_const.div (contDiffOn_const.add
    (contDiffOn_const.mul contDiffOn_id)) fun _ h ↦ h
  have hV_c3 : ContDiffOn ℝ 3 V S := (show V = fun r ↦ E ^ 2 - kerrRadialPot M a E L Q r / r ^ 4
    from kerrVeff_def M a E L Q) ▸ contDiffOn_const.sub (((contDiff_kerrRadialPot M a E L Q).of_le
      (by norm_num)).contDiffOn.div (contDiffOn_id.pow 4) (fun r hr ↦ pow_ne_zero 4 hr))
  have hμ_ne : ∀ t ∈ U, μ t ∈ S := fun t ht ↦ by
    dsimp only [μ, S]; rw [incMobiusR_apply]; exact div_ne_zero (by positivity) ht
  have hμ_d1 : ContDiffOn ℝ 2 (deriv μ) U := hμ_c3.deriv_of_isOpen hU (by norm_num)
  have hμ_d2 : ContDiffOn ℝ 1 (deriv (deriv μ)) U := hμ_d1.deriv_of_isOpen hU (by norm_num)
  have hV_d1 : ContDiffOn ℝ 2 (deriv V) S := hV_c3.deriv_of_isOpen isOpen_ne (by norm_num)
  have hV_d2 : ContDiffOn ℝ 1 (deriv (deriv V)) S := hV_d1.deriv_of_isOpen isOpen_ne (by norm_num)
  set g : ℝ → ℝ := fun t ↦ incConstC M a E L Q + cuspPotentialPaper x₁ x₂ t
  have hg_val : deriv g = cuspEquilibriumPaper x₁ x₂ := funext fun t ↦ by
    dsimp only [g]; rw [deriv_const_add, deriv_cuspPotentialPaper]
  have hg1 : ∀ t ∈ U, deriv g t = deriv V (μ t) * deriv μ t := fun t ht ↦
    (((cdOn_hasDerivAt isOpen_ne hV_c3 (by norm_num) (hμ_ne t ht)).comp t (cdOn_hasDerivAt hU
      hμ_c3 (by norm_num) ht)).congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds ht)
      fun _ hy ↦ (kerrVeff_incMobiusR ha hQ hy).symm)).deriv
  have hdV_c : ∀ t ∈ U, HasDerivAt (fun y ↦ deriv V (μ y))
      (deriv (deriv V) (μ t) * deriv μ t) t := fun t ht ↦
    (cdOn_hasDerivAt isOpen_ne hV_d1 (by norm_num) (hμ_ne t ht)).comp t
      (cdOn_hasDerivAt hU hμ_c3 (by norm_num) ht)
  have hg2 : ∀ t ∈ U, deriv (deriv g) t = deriv (deriv V) (μ t) * deriv μ t ^ 2 +
      deriv V (μ t) * deriv (deriv μ) t := fun t ht ↦
    (((hdV_c t ht).mul (cdOn_hasDerivAt hU hμ_d1 (by norm_num) ht)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds ht) hg1)).deriv.symm ▸ by ring
  have hg3 := ((((cdOn_hasDerivAt isOpen_ne hV_d2 one_ne_zero (hμ_ne s hden)).comp s
    (cdOn_hasDerivAt hU hμ_c3 (by norm_num) hden)).mul ((cdOn_hasDerivAt hU hμ_d1 (by norm_num)
    hden).pow 2)).add ((hdV_c s hden).mul (cdOn_hasDerivAt hU hμ_d2 one_ne_zero
    hden))).congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hden) hg2) |>.deriv
  refine ⟨by rw [← hg_val, hg1 s hden],
    by rw [← deriv_cuspEquilibriumPaper x₁ x₂ s, ← hg_val, hg2 s hden], ?_⟩
  rw [← deriv_deriv_cuspEquilibriumPaper x₁ x₂ s, ← hg_val]
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one] at hg3
  linear_combination hg3

/-- Fold-line characterization on each branch `s = sgn * √(-incCuspX2 / 3)` (`sgn = ±1`). -/
theorem kerrVeff_incFold_iff_of_branch {M a E L Q sgn : ℝ} (ha : 0 < a) (hQ : 0 < Q)
    (hsgn : sgn = 1 ∨ sgn = -1) (hx2 : incCuspX2 M a E L Q < 0)
    (hden : M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) *
      (sgn * Real.sqrt (-incCuspX2 M a E L Q / 3)) ≠ 0) :
    let s := sgn * Real.sqrt (-incCuspX2 M a E L Q / 3); let rFold := incMobiusR M a E L Q s
    (deriv (kerrVeff M a E L Q) rFold = 0 ∧ deriv (deriv (kerrVeff M a E L Q)) rFold = 0 ∧
      deriv (deriv (deriv (kerrVeff M a E L Q))) rFold ≠ 0) ↔
      incCuspX1 M a E L Q = sgn * (2 / 3 : ℝ) * Real.sqrt (-incCuspX2 M a E L Q ^ 3 / 3) := by
  intro s rFold; obtain ⟨hg1, hg2, hg3⟩ := comp_incMobiusR_third_deriv M a E L Q s ha hQ hden
  have hdμ_ne := deriv_incMobiusR_ne_zero ha hQ hden
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hrad1 : 0 < -incCuspX2 M a E L Q / 3 := by linarith
  have hs_ne : s ≠ 0 :=
    mul_ne_zero (by rcases hsgn with rfl | rfl <;> norm_num) (Real.sqrt_pos.mpr hrad1).ne'
  have hs2 : 3 * s ^ 2 + incCuspX2 M a E L Q = 0 := by
    dsimp only [s]; rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt hrad1.le]; ring
  have hcube : s ^ 3 + incCuspX2 M a E L Q * s =
      -(sgn * (2 / 3 : ℝ) * Real.sqrt (-incCuspX2 M a E L Q ^ 3 / 3)) := by
    have hx23 : 0 ≤ -incCuspX2 M a E L Q ^ 3 / 3 :=
      div_nonneg (by nlinarith [sq_nonneg (incCuspX2 M a E L Q)]) (by norm_num)
    have hrt : (-incCuspX2 M a E L Q) * Real.sqrt (-incCuspX2 M a E L Q / 3) =
        Real.sqrt (-incCuspX2 M a E L Q ^ 3 / 3) :=
      (sq_eq_sq₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp (by
        rw [mul_pow, Real.sq_sqrt hrad1.le, Real.sq_sqrt hx23]; ring)
    rw [show s ^ 3 + incCuspX2 M a E L Q * s = s * (s ^ 2 + incCuspX2 M a E L Q) by ring,
      show s ^ 2 = -incCuspX2 M a E L Q / 3 by linear_combination hs2 / 3]
    dsimp only [s]; linear_combination -(sgn * (2 / 3 : ℝ)) * hrt
  refine ⟨?_, fun hx1 ↦ ?_⟩
  · rintro ⟨hV1, -, -⟩; rw [hV1, zero_mul, cuspEquilibriumPaper_apply] at hg1
    linear_combination hg1 - hcube
  · have hc0 : cuspEquilibriumPaper (incCuspX1 M a E L Q) (incCuspX2 M a E L Q) s = 0 := by
      rw [cuspEquilibriumPaper_apply, hx1]; linear_combination hcube
    have hV1 := (mul_eq_zero.mp (hg1.symm.trans hc0)).resolve_right hdμ_ne
    have hV2 : deriv (deriv (kerrVeff M a E L Q)) rFold = 0 := by
      rw [hV1, zero_mul, add_zero, hs2] at hg2
      exact (mul_eq_zero.mp hg2.symm).resolve_right (pow_ne_zero 2 hdμ_ne)
    refine ⟨hV1, hV2, fun h0 ↦ hs_ne ?_⟩; rw [hV1, hV2, h0] at hg3; linarith

/-- Complete inclined fold-line characterization (`V' = V'' = 0 ∧ V''' ≠ 0`). -/
theorem kerrVeff_incFold_iff {M a E L Q s : ℝ} (ha : 0 < a) (hQ : 0 < Q)
    (hden : M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s ≠ 0) :
    let r := incMobiusR M a E L Q s
    (deriv (kerrVeff M a E L Q) r = 0 ∧ deriv (deriv (kerrVeff M a E L Q)) r = 0 ∧
      deriv (deriv (deriv (kerrVeff M a E L Q))) r ≠ 0) ↔
      ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ incCuspX2 M a E L Q < 0 ∧
        s = sgn * Real.sqrt (-incCuspX2 M a E L Q / 3) ∧
        incCuspX1 M a E L Q = sgn * (2 / 3 : ℝ) * Real.sqrt (-incCuspX2 M a E L Q ^ 3 / 3) := by
  intro r; refine ⟨fun ⟨hV1, hV2, hV3⟩ ↦ ?_, fun ⟨sgn, hsgn, hx2_lt, hs_eq, hx1_eq⟩ ↦ ?_⟩
  · obtain ⟨_, hg2, hg3⟩ := comp_incMobiusR_third_deriv M a E L Q s ha hQ hden
    have hdμ_ne := deriv_incMobiusR_ne_zero (M := M) (E := E) (L := L) ha hQ hden
    have hs_ne : s ≠ 0 := fun hs0 ↦ by
      dsimp only [r] at hV1 hV2 hV3; simp only [hV1, hV2, zero_mul, mul_zero, add_zero,
        show 6 * s = 0 by rw [hs0, mul_zero]] at hg3
      exact hV3 ((mul_eq_zero.mp hg3.symm).resolve_right (pow_ne_zero 3 hdμ_ne))
    have hx2_eq : incCuspX2 M a E L Q = -3 * s ^ 2 := by
      rw [hV1, hV2, zero_mul, zero_mul, add_zero] at hg2; linarith
    have hx2_lt : incCuspX2 M a E L Q < 0 := by rw [hx2_eq]; nlinarith [sq_pos_of_ne_zero hs_ne]
    obtain ⟨sgn, hsgn, hs_eq⟩ : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
        s = sgn * Real.sqrt (-incCuspX2 M a E L Q / 3) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show s ^ 2 = Real.sqrt (-incCuspX2 M a E L Q / 3) ^ 2
          by rw [Real.sq_sqrt (by linarith), hx2_eq]; ring) with h | h
      · exact ⟨1, Or.inl rfl, by rw [one_mul, h]⟩
      · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, h]⟩
    exact ⟨sgn, hsgn, hx2_lt, hs_eq, (kerrVeff_incFold_iff_of_branch ha hQ hsgn hx2_lt
      (hs_eq ▸ hden)).mp (by rw [← hs_eq]; exact ⟨hV1, hV2, hV3⟩)⟩
  · rw [show r = incMobiusR M a E L Q (sgn * Real.sqrt (-incCuspX2 M a E L Q / 3)) by
      dsimp only [r]; rw [hs_eq]]
    exact (kerrVeff_incFold_iff_of_branch ha hQ hsgn hx2_lt (hs_eq ▸ hden)).mpr hx1_eq

/-- Any inclined ISSO (`0 < a`, `0 < Q`, `r₀ ≠ 0`) with `V'''(r₀) ≠ 0` lies on a fold line. -/
theorem incFold_of_isISSO {M a E L Q r₀ : ℝ} (ha : 0 < a) (hQ : 0 < Q) (hr₀ : r₀ ≠ 0)
    (hisso : IsISSO M a E L Q r₀) (hV3 : deriv (deriv (deriv (kerrVeff M a E L Q))) r₀ ≠ 0) :
    ∃ s sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s ≠ 0 ∧
      incMobiusR M a E L Q s = r₀ ∧ incCuspX2 M a E L Q < 0 ∧
      s = sgn * Real.sqrt (-incCuspX2 M a E L Q / 3) ∧
      incCuspX1 M a E L Q = sgn * (2 / 3 : ℝ) * Real.sqrt (-incCuspX2 M a E L Q ^ 3 / 3) := by
  set α := Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ); set P := M * ((L - a * E) ^ 2 + Q)
  have hα : 0 < α := by positivity
  set s := (2 * a ^ 2 * Q / r₀ - P) / α
  have hden_eq : M * ((L - a * E) ^ 2 + Q) + α * s = 2 * a ^ 2 * Q / r₀ := by
    dsimp only [s, P]; field_simp; ring
  have hden : P + α * s ≠ 0 := (show P + α * s = _ from hden_eq) ▸ div_ne_zero (by positivity) hr₀
  have hmob : incMobiusR M a E L Q s = r₀ := by rw [incMobiusR_apply, hden_eq]; field_simp
  rw [isISSO_iff] at hisso; have hcirc := hisso.1; have hcirc' := hcirc
  rw [isCircularOrbit_iff] at hcirc'
  obtain ⟨_, hdr_iff, hdr2_iff, _⟩ := kerrVeff_critical_iff_kerrRadialPot hr₀
  have hV1 := (hdr_iff hcirc'.1).mpr hcirc'.2; have hV2 := (hdr2_iff hcirc).mpr hisso.2
  rw [← hmob] at hV1 hV2 hV3
  obtain ⟨sgn, hsgn, hx2_lt, hs_eq, hx1_eq⟩ := (kerrVeff_incFold_iff ha hQ hden).mp ⟨hV1, hV2, hV3⟩
  exact ⟨s, sgn, hsgn, hden, hmob, hx2_lt, hs_eq, hx1_eq⟩

/-- Genuine subextremal inclined Kerr (`0 < a < M`, `0 < Q`) non-vacuity witness at `M = 1`,
`a = 2√2/3`, `E = 7/8`, `L = 5√2/4`, `Q = 8/3`, `r₀ = 8/3`. -/
theorem kerr_inclined_witness :
    let M : ℝ := 1; let a : ℝ := 2 * Real.sqrt 2 / 3; let E : ℝ := 7 / 8
    let L : ℝ := 5 * Real.sqrt 2 / 4; let Q : ℝ := 8 / 3; let r₀ : ℝ := 8 / 3
    0 < M ∧ 0 < a ∧ a < M ∧ 0 < Q ∧ 0 < E ∧ E ^ 2 < 1 ∧ 0 < r₀ ∧
      IsISSO M a E L Q r₀ ∧ kerrVeff M a E L Q r₀ = E ^ 2 ∧
      deriv (kerrVeff M a E L Q) r₀ = 0 ∧ deriv (deriv (kerrVeff M a E L Q)) r₀ = 0 ∧
      deriv (deriv (deriv (kerrVeff M a E L Q))) r₀ ≠ 0 ∧ incCuspX2 M a E L Q < 0 ∧
      incCuspX1 M a E L Q = -(2 / 3 : ℝ) * Real.sqrt (-incCuspX2 M a E L Q ^ 3 / 3) ∧
      M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) *
        (-Real.sqrt (-incCuspX2 M a E L Q / 3)) ≠ 0 ∧
      incMobiusR M a E L Q (-Real.sqrt (-incCuspX2 M a E L Q / 3)) = r₀ := by
  intro M a E L Q r₀; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha2 : (2 * Real.sqrt 2 / 3) ^ 2 = 8 / 9 := by ring_nf; rw [h2]; norm_num
  have hL2 : (5 * Real.sqrt 2 / 4) ^ 2 = 25 / 8 := by ring_nf; rw [h2]; norm_num
  have hLu2 : (5 * Real.sqrt 2 / 4 - 2 * Real.sqrt 2 / 3 * (7 / 8)) ^ 2 = 8 / 9 := by
    ring_nf; rw [h2]; norm_num
  have hisso : IsISSO M a E L Q r₀ := isISSO_of_tripleRoot (r₄ := (8 / 15 : ℝ)) (by
    dsimp only [M, a, E, L, Q, r₀]
    rw [kerrRadialPoly_apply, tripleRoot_poly_expand, ha2, hL2, hLu2]; norm_num)
  have hisso' := hisso; rw [isISSO_iff] at hisso'; have hcirc := hisso'.1; have hcirc' := hcirc
  rw [isCircularOrbit_iff] at hcirc'
  obtain ⟨hc_iff, hd1_iff, hd2_iff, hd3_eq⟩ :=
    kerrVeff_critical_iff_kerrRadialPot (by norm_num : r₀ ≠ 0)
  have hV3 : deriv (deriv (deriv (kerrVeff M a E L Q))) r₀ ≠ 0 := by
    rw [hd3_eq hisso, deriv_deriv_deriv_kerrRadialPot, kerrRadialPotDr3_apply]
    dsimp only [M, E, r₀]; norm_num
  obtain ⟨s, sgn, hsgn, hden, hmob, hx2_lt, hs_eq, hx1_eq⟩ :=
    incFold_of_isISSO ha_pos (by norm_num) (by norm_num) hisso hV3
  have hs_neg : s < 0 := by
    have ha0 := ha_pos.ne'; have hQ0 : Q ≠ 0 := by norm_num
    have hden_val : M * ((L - a * E) ^ 2 + Q) + Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) * s =
        2 * a ^ 2 * Q / r₀ := by rw [← hmob, incMobiusR_apply]; field_simp
    have hP : M * ((L - a * E) ^ 2 + Q) = 32 / 9 := by
      dsimp only [M, L, a, E, Q]; rw [hLu2]; norm_num
    have hRHS : 2 * a ^ 2 * Q / r₀ = 16 / 9 := by dsimp only [a, Q, r₀]; rw [ha2]; norm_num
    nlinarith [show 0 < Real.sqrt (2 * a ^ 3) * Q ^ (3 / 4 : ℝ) by positivity]
  have hsgn_eq : sgn = -1 := hsgn.resolve_left fun h1 ↦ by
    rw [h1, one_mul] at hs_eq; linarith [Real.sqrt_nonneg (-incCuspX2 M a E L Q / 3)]
  subst hsgn_eq; rw [neg_one_mul] at hs_eq hx1_eq
  exact ⟨by norm_num, ha_pos, by dsimp only [a, M]; nlinarith [ha2], by norm_num, by norm_num,
    by norm_num, by norm_num, hisso, hc_iff.mpr hcirc'.1, (hd1_iff hcirc'.1).mpr hcirc'.2,
    (hd2_iff hcirc).mpr hisso'.2, hV3, hx2_lt, by linear_combination hx1_eq, hs_eq ▸ hden,
    hs_eq ▸ hmob⟩

end Papers.arxiv_2606_13786
