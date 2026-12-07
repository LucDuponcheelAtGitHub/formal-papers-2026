module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Soroosh Shafiee, Nam
   Ho-Nguyen, "Auto-Conditioned Frank-Wolfe Algorithms", arXiv:2605.15512,
   https://arxiv.org/abs/2605.15512. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_15512.Acceleration
public import Papers.arxiv_2605_15512.AwayStepSubroutine
public import Papers.arxiv_2605_15512.BasicSubroutines
public import Papers.arxiv_2605_15512.Damping
public import Papers.arxiv_2605_15512.GeneralConvergence
public import Papers.arxiv_2605_15512.GeometricQuantities
public import Papers.arxiv_2605_15512.PairwiseSubroutine

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Concrete Non-Vacuity Witnesses and Corollary 1 Counterexample

Concrete non-degenerate instantiations and Corollary 1 counterexample for
*Auto-Conditioned Frank-Wolfe Algorithms* (`arXiv:2605.15512v2`), proved under standard Lean
axioms:

1. **2D cross-polytope witness (`witness_crossPolytope_all_hypotheses`)**: on
   `E₂ = EuclideanSpace ℝ (Fin 2)` with `A₂ = {e₀, -e₀, e₁, -e₁}`,
   `f₂ x = (1 / 2) * ‖x - (1 / 2) • e₀‖ ^ 2`, and `paperDamping 1`, all four subroutines
   (`cfwSubroutine`, `mpSubroutine`, `pfwSubroutine`, `afwSubroutine`) simultaneously satisfy
   `IsAdmissibleSubroutine`, `IsRegularDictionary A₂ f₂ x₀₂ xStar₂`, `0 < minDirectionalWidth A₂`,
   `0 < geoStrongConvexity A₂ f₂ gradf₂`, and `0 < f₂ x₀₂ - f₂ xStar₂`.
2. **2D closed-ball witness (`witness_closedBall_theorem3`)**: on `B₂ = Metric.closedBall 0 1 ⊆ E₂`
   with `fB x = (1 / 2) * ‖x - 2 • e₀‖ ^ 2`, jointly satisfies every hypothesis of both
   `cfw_accelerate_sublinear` and `cfw_accelerate_linear` with `0 < fB x₀B - fB xStarB`.
3. **Counterexample to literal Corollary 1 (`cor_nonconvex_counterexample`)**: on `E₂` with
   `A_ce = {0, e₀, e₁}` (`D_A = √2`), `xNeg1_ce = e₁`, `x₀_ce = e₀`,
   `f_ce x = (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ⟪e₁, x⟫ + (1 / 2) * (ceBump x) ^ 2`
   (`L₀ = localLipEst f_ce gradf_ce xNeg1_ce x₀_ce = 2`, `L = 4`), `rSeq_ce = 1`, `η = 3 / 2`,
   and `sparseCfwSubroutine` having `goodIterSet = {64 ^ m : m ∈ ℕ}`, every hypothesis of
   literal Corollary 1 (`\label{cor:nonconvex}`) holds while `min_{k ≤ t} ⟪gradf x_k, d_k⟫` fails
   to be `O(1 / √t)` and exceeds `C / √t` for arbitrarily large `t ≥ goodSigIndex ... 0`.

## Source correspondence

- `unified.tex` (`arXiv:2605.15512v2`): `\label{cond:sub}`, `\label{cor:nonconvex}`,
  `\label{lem:fw-sub}`, `\label{lem:mp-sub}`, `\label{lem:pairwise-sub}`, `\label{lem:away-sub}`,
  `\label{thm:accelerate}`, `\label{def:mdw}`, `\label{def:geo-strong-convexity}`.
-/

public section

namespace Papers.arxiv_2605_15512

open Filter Metric Set Topology
open scoped Asymptotics RealInnerProductSpace

section QuadraticHelpers

private lemma hasLipschitzGrad_half_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) (fun x : E ↦ x - c) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by rw [one_mul, sub_sub_sub_cancel_right]⟩
  have hf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (x - c)
  convert hf.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c) using 1
  · ext u; simp [div_eq_inv_mul]
  · simp

private lemma strongConvexOn_half_norm_sub_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn Set.univ 1 (fun x : E ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hid : ∀ z : E, (1 / 2 : ℝ) * ‖z - c‖ ^ 2 - (1 : ℝ) / 2 * ‖z‖ ^ 2 =
      (1 / 2 : ℝ) * ‖c‖ ^ 2 - ⟪z, c⟫ := fun z ↦ by rw [norm_sub_sq_real]; ring
  dsimp only
  rw [hid (a • x + b • y), hid x, hid y, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, smul_eq_mul, smul_eq_mul]
  have hcomb : (1 / 2 : ℝ) * ‖c‖ ^ 2 =
      a * ((1 / 2 : ℝ) * ‖c‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖c‖ ^ 2) := by
    calc (1 / 2 : ℝ) * ‖c‖ ^ 2 = (a + b) * ((1 / 2 : ℝ) * ‖c‖ ^ 2) := by rw [hab, one_mul]
      _ = _ := add_mul _ _ _
  linarith

end QuadraticHelpers

section CrossPolytopeWitness

/-- Two-dimensional Euclidean ambient space `ℝ²`. -/
abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- First standard basis vector in `E₂`. -/
noncomputable def e₀ : E₂ := EuclideanSpace.single 0 1

/-- Second standard basis vector in `E₂`. -/
noncomputable def e₁ : E₂ := EuclideanSpace.single 1 1

/-- Symmetric 2D cross-polytope dictionary `{e₀, -e₀, e₁, -e₁}`. -/
noncomputable def A₂ : Set E₂ := {e₀, -e₀, e₁, -e₁}

/-- Strongly convex `1`-smooth objective `f₂ x = (1 / 2) * ‖x - (1 / 2) • e₀‖ ^ 2`. -/
noncomputable def f₂ (x : E₂) : ℝ := (1 / 2 : ℝ) * ‖x - ((1 / 2 : ℝ) • e₀)‖ ^ 2

@[simp]
theorem f₂_apply (x : E₂) : f₂ x = (1 / 2 : ℝ) * ‖x - ((1 / 2 : ℝ) • e₀)‖ ^ 2 := by simp [f₂]

/-- Gradient `gradf₂ x = x - (1 / 2) • e₀` of `f₂`. -/
noncomputable def gradf₂ (x : E₂) : E₂ := x - ((1 / 2 : ℝ) • e₀)

@[simp]
theorem gradf₂_apply (x : E₂) : gradf₂ x = x - ((1 / 2 : ℝ) • e₀) := by simp [gradf₂]

/-- Initial iterate `x₀₂ = e₁ ∈ A₂` for the 2D cross-polytope witness. -/
noncomputable def x₀₂ : E₂ := e₁

/-- Unique constrained and unconstrained minimizer `xStar₂ = (1 / 2) • e₀ ∈ convexHull ℝ A₂`. -/
noncomputable def xStar₂ : E₂ := (1 / 2 : ℝ) • e₀

private lemma e₀_apply (i : Fin 2) : e₀ i = if i = 0 then 1 else 0 := by
  simp [e₀, PiLp.single_apply]

private lemma e₁_apply (i : Fin 2) : e₁ i = if i = 1 then 1 else 0 := by
  simp [e₁, PiLp.single_apply]

private lemma e₀_norm : ‖e₀‖ = 1 := by
  simp [e₀, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0]

private lemma e₁_norm : ‖e₁‖ = 1 := by
  simp [e₁, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1]

private lemma e₀_inner_e₁ : ⟪e₀, e₁⟫ = 0 := by
  simpa [e₀, e₁] using
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)

private lemma eq_coord_smul_add (y : E₂) : y = y 0 • e₀ + y 1 • e₁ := by
  ext i; fin_cases i <;> simp [e₀_apply, e₁_apply]

private lemma A₂_finite : A₂.Finite := by
  rw [show A₂ = {e₀, -e₀, e₁, -e₁} by simp [A₂]]
  exact (((Set.finite_singleton (-e₁)).insert e₁).insert (-e₀)).insert e₀

private lemma A₂_symm : ∀ a ∈ A₂, -a ∈ A₂ := fun a ha ↦ by
  simp only [A₂, mem_insert_iff, mem_singleton_iff] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl <;> simp

private lemma A₂_diam_le : ∀ x ∈ A₂, ∀ y ∈ A₂, ‖x - y‖ ≤ (2 : ℝ) := by
  have hn : ∀ z ∈ A₂, ‖z‖ ≤ (1 : ℝ) := fun z hz ↦ by
    simp only [A₂, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [e₀_norm, e₁_norm]
  intro x hx y hy; exact (norm_sub_le x y).trans (by linarith [hn x hx, hn y hy])

private lemma xStar₂_mem_convexHull_A₂ : xStar₂ ∈ convexHull ℝ A₂ := by
  have he₀ : e₀ ∈ A₂ := by simp [A₂]
  have h0 : (0 : E₂) ∈ convexHull ℝ A₂ := symm_zero_mem_convexHull ⟨e₀, he₀⟩ A₂_symm
  simpa [xStar₂] using (convex_convexHull ℝ A₂) (subset_convexHull ℝ A₂ he₀) h0
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)

private lemma gauge_convexHull_A₂_le (y : E₂) :
    gauge (convexHull ℝ A₂) y ≤ |y 0| + |y 1| := by
  set s : ℝ := |y 0| + |y 1|
  have hs_nn : 0 ≤ s := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · have hy0 : y 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (y 0), abs_nonneg (y 1)])
    have hy1 : y 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (y 0), abs_nonneg (y 1)])
    rw [eq_coord_smul_add y, hy0, hy1, zero_smul, zero_smul, add_zero, gauge_zero, ← hs0]
  · set a₀ : E₂ := if 0 ≤ y 0 then e₀ else -e₀
    set a₁ : E₂ := if 0 ≤ y 1 then e₁ else -e₁
    have ha₀ : a₀ ∈ A₂ := by dsimp [a₀]; split_ifs <;> simp [A₂]
    have ha₁ : a₁ ∈ A₂ := by dsimp [a₁]; split_ifs <;> simp [A₂]
    have hz : (|y 0| / s) • a₀ + (|y 1| / s) • a₁ ∈ convexHull ℝ A₂ :=
      (convex_convexHull ℝ A₂) (subset_convexHull ℝ A₂ ha₀) (subset_convexHull ℝ A₂ ha₁)
        (div_nonneg (abs_nonneg _) hs_pos.le) (div_nonneg (abs_nonneg _) hs_pos.le)
        (by rw [← add_div, div_self hs_pos.ne'])
    have hsmul : ∀ (t : ℝ) (u : E₂), |t| • (if 0 ≤ t then u else -u) = t • u := fun t u ↦ by
      split_ifs with ht <;> simp [abs_of_nonneg, abs_of_neg, not_le.mp, *]
    have hsy : s • ((|y 0| / s) • a₀ + (|y 1| / s) • a₁) = y := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
        mul_div_cancel₀ _ hs_pos.ne', hsmul (y 0) e₀, hsmul (y 1) e₁, ← eq_coord_smul_add y]
    exact gauge_le_of_mem hs_nn ⟨_, hz, hsy⟩

private lemma isRegularDictionary_A₂ : IsRegularDictionary A₂ f₂ x₀₂ xStar₂ := by
  refine ⟨A₂_symm, fun _ ↦ ⟨4, ?_⟩⟩
  rintro _ ⟨x, ⟨_, hfx⟩, rfl⟩
  have hx₀_le : ‖x₀₂ - xStar₂‖ ≤ (3 / 2 : ℝ) := by
    refine (norm_sub_le _ _).trans ?_
    simp [x₀₂, xStar₂, norm_smul, e₁_norm, e₀_norm]; norm_num
  have hsq : ‖x - xStar₂‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    have hf_le : (1 / 2 : ℝ) * ‖x - xStar₂‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x₀₂ - xStar₂‖ ^ 2 := by
      simpa [f₂_apply, xStar₂] using hfx
    linarith [sq_le_sq' (by linarith [norm_nonneg (x₀₂ - xStar₂)]) hx₀_le]
  have hnorm : ‖x - xStar₂‖ ≤ 2 := by by_contra! hgt; nlinarith [norm_nonneg (x - xStar₂)]
  have h0 : |(x - xStar₂) 0| ≤ ‖x - xStar₂‖ := PiLp.norm_apply_le (x - xStar₂) 0
  have h1 : |(x - xStar₂) 1| ≤ ‖x - xStar₂‖ := PiLp.norm_apply_le (x - xStar₂) 1
  exact (gauge_convexHull_A₂_le (x - xStar₂)).trans (by linarith)

/-- **Joint non-vacuity witness on the 2D cross-polytope:** simultaneously exhibits `lmo` and
`amo` satisfying `TauCeti.HasLipschitzGrad 1 f₂ gradf₂`, `StrongConvexOn Set.univ 1 f₂`,
`ConvexOn ℝ Set.univ f₂`, `IsAdmissibleDamping (paperDamping 1)`,
`IsRegularDictionary A₂ f₂ x₀₂ xStar₂`, `IsAdmissibleSubroutine` for all four subroutines
(`cfwSubroutine`, `mpSubroutine`, `pfwSubroutine`, `afwSubroutine`),
`0 < minDirectionalWidth A₂`, `0 < geoStrongConvexity A₂ f₂ gradf₂`, and
`0 < f₂ x₀₂ - f₂ xStar₂`. -/
theorem witness_crossPolytope_all_hypotheses :
    ∃ (lmo : ℕ → E₂ → E₂) (amo : ℕ → E₂ → Finset E₂ → E₂),
      IsCompact A₂ ∧ (∀ a ∈ A₂, -a ∈ A₂) ∧ (∀ x ∈ A₂, ∀ y ∈ A₂, ‖x - y‖ ≤ (2 : ℝ)) ∧
      TauCeti.HasLipschitzGrad 1 f₂ gradf₂ ∧ StrongConvexOn Set.univ 1 f₂ ∧
      ConvexOn ℝ Set.univ f₂ ∧ IsAdmissibleDamping (paperDamping 1) ∧
      IsRegularDictionary A₂ f₂ x₀₂ xStar₂ ∧
      (∀ t x, lmo t x ∈ A₂ ∧ IsMinOn (fun u ↦ ⟪gradf₂ x, u⟫) A₂ (lmo t x)) ∧
      IsAmoFor gradf₂ amo ∧
      IsAdmissibleSubroutine f₂ gradf₂ (paperDamping 1) (cfwSubroutine E₂) lmo x₀₂ (1 / 2)
        (convexHull ℝ A₂) 2 xStar₂ ∧
      IsAdmissibleSubroutine f₂ gradf₂ (paperDamping 1) (mpSubroutine E₂) lmo x₀₂ (1 / 2)
        (Submodule.span ℝ A₂ : Set E₂) 2 xStar₂ ∧
      IsAdmissibleSubroutine f₂ gradf₂ (paperDamping 1) (pfwSubroutine amo) lmo x₀₂ (1 / 2)
        (convexHull ℝ A₂) 2 xStar₂ ∧
      IsAdmissibleSubroutine f₂ gradf₂ (paperDamping 1) (afwSubroutine gradf₂ amo) lmo x₀₂
        (1 / 2) (convexHull ℝ A₂) 2 xStar₂ ∧
      0 < minDirectionalWidth A₂ ∧ 0 < geoStrongConvexity A₂ f₂ gradf₂ ∧
      x₀₂ ∈ A₂ ∧ xStar₂ ∈ convexHull ℝ A₂ ∧ (∀ x : E₂, f₂ xStar₂ ≤ f₂ x) ∧
      x₀₂ ≠ xStar₂ ∧ 0 < f₂ x₀₂ - f₂ xStar₂ := by
  have hAcpt : IsCompact A₂ := A₂_finite.isCompact
  have hAne : A₂.Nonempty := ⟨e₀, by simp [A₂]⟩
  have he₀_ne_neg : e₀ ≠ -e₀ := fun h ↦ by
    have h0 := congrArg (fun v : E₂ ↦ v 0) h; simp [e₀_apply] at h0; norm_num at h0
  have hAnt : A₂.Nontrivial := ⟨e₀, by simp [A₂], -e₀, by simp [A₂], he₀_ne_neg⟩
  have hAnz : ∃ a ∈ A₂, a ≠ 0 :=
    ⟨e₀, by simp [A₂], fun h ↦ by have h1 := e₀_norm; simp [h] at h1⟩
  have hsmooth : TauCeti.HasLipschitzGrad 1 f₂ gradf₂ := by
    rw [funext f₂_apply, funext gradf₂_apply]
    exact hasLipschitzGrad_half_norm_sub_sq ((1 / 2 : ℝ) • e₀)
  have hsc : StrongConvexOn Set.univ 1 f₂ := by
    rw [funext f₂_apply]; exact strongConvexOn_half_norm_sub_sq ((1 / 2 : ℝ) • e₀)
  have hdamp := isAdmissibleDamping_paperDamping zero_lt_one
  obtain ⟨lmo, hlmo⟩ := exists_lmo_selector hAcpt hAne gradf₂
  obtain ⟨amo, hamo⟩ := exists_amo_selector gradf₂
  have hx₀_A : x₀₂ ∈ A₂ := by simp [x₀₂, A₂]
  have hxStar_span : xStar₂ ∈ Submodule.span ℝ A₂ := by
    rw [show xStar₂ = (1 / 2 : ℝ) • e₀ by simp [xStar₂]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [A₂]))
  have hcfw := cfw_isAdmissibleSubroutine f₂ gradf₂ (paperDamping 1) lmo x₀₂ (1 / 2) hAne
    A₂_diam_le hlmo (subset_convexHull ℝ A₂ hx₀_A) xStar₂_mem_convexHull_A₂
    hsmooth.hasFDerivAt (by norm_num)
  have hmp := mp_isAdmissibleSubroutine f₂ gradf₂ (paperDamping 1) lmo x₀₂ (1 / 2) hAne
    A₂_diam_le hlmo (Submodule.subset_span hx₀_A) hxStar_span isRegularDictionary_A₂
    hsmooth.hasFDerivAt
  have hpfw := pfw_isAdmissibleSubroutine hsmooth hdamp A₂_finite A₂_diam_le hamo hlmo hx₀_A
    xStar₂_mem_convexHull_A₂ hsmooth.hasFDerivAt (L₀ := 1 / 2) (by norm_num) (by norm_num)
  have hafw := afw_isAdmissibleSubroutine hsmooth hdamp amo lmo A₂_diam_le hlmo hamo hx₀_A
    xStar₂_mem_convexHull_A₂ (L₀ := 1 / 2) (by norm_num) (by norm_num)
  have hopt : ∀ x : E₂, f₂ xStar₂ ≤ f₂ x := fun x ↦ by
    have h0 : f₂ xStar₂ = 0 := by simp [f₂_apply, xStar₂]
    rw [h0]; exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hne : x₀₂ ≠ xStar₂ := fun h ↦ by
    have h1 := congrArg (fun v : E₂ ↦ v 1) h; simp [x₀₂, xStar₂, e₀_apply, e₁_apply] at h1
  have hgap : 0 < f₂ x₀₂ - f₂ xStar₂ := by
    have h0 : f₂ xStar₂ = 0 := by simp [f₂_apply, xStar₂]
    have hpos : 0 < ‖x₀₂ - ((1 / 2 : ℝ) • e₀)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (by simpa [xStar₂] using hne))
    rw [h0, sub_zero, f₂_apply]; exact mul_pos (by norm_num) (sq_pos_of_pos hpos)
  exact ⟨lmo, amo, hAcpt, A₂_symm, A₂_diam_le, hsmooth, hsc,
    strongConvexOn_univ_convexOn hsc zero_le_one, hdamp, isRegularDictionary_A₂, hlmo, hamo,
    hcfw, hmp, hpfw, hafw, minDirectionalWidth_pos hAcpt A₂_symm hAnz,
    geoStrongConvexity_pos hsc zero_lt_one hsmooth.hasFDerivAt A₂_finite hAnt,
    hx₀_A, xStar₂_mem_convexHull_A₂, hopt, hne, hgap⟩

end CrossPolytopeWitness

section ClosedBallWitness

/-- Unit Euclidean closed ball `B₂ = Metric.closedBall 0 1 ⊆ E₂`. -/
noncomputable def B₂ : Set E₂ := Metric.closedBall (0 : E₂) 1

/-- Strongly convex `1`-smooth objective `fB x = (1 / 2) * ‖x - 2 • e₀‖ ^ 2`. -/
noncomputable def fB (x : E₂) : ℝ := (1 / 2 : ℝ) * ‖x - ((2 : ℝ) • e₀)‖ ^ 2

@[simp]
theorem fB_apply (x : E₂) : fB x = (1 / 2 : ℝ) * ‖x - ((2 : ℝ) • e₀)‖ ^ 2 := by simp [fB]

/-- Gradient `gradfB x = x - 2 • e₀` of `fB`. -/
noncomputable def gradfB (x : E₂) : E₂ := x - ((2 : ℝ) • e₀)

@[simp]
theorem gradfB_apply (x : E₂) : gradfB x = x - ((2 : ℝ) • e₀) := by simp [gradfB]

/-- Constrained minimizer `xStarB = e₀ ∈ B₂` of `fB` over `B₂`. -/
noncomputable def xStarB : E₂ := e₀

/-- Pre-initialization point `xNeg1B = e₁ ∈ B₂`. -/
noncomputable def xNeg1B : E₂ := e₁

/-- Initial LMO iterate `x₀B = (1 / √5) • (2 • e₀ - e₁) ∈ B₂` minimizing
`v ↦ ⟪gradfB xNeg1B, v⟫` over `B₂`. -/
noncomputable def x₀B : E₂ := (1 / Real.sqrt 5) • ((2 : ℝ) • e₀ - e₁)

private lemma norm_two_e₀_sub_e₁ : ‖(2 : ℝ) • e₀ - e₁‖ = Real.sqrt 5 := by
  have hsq : ‖(2 : ℝ) • e₀ - e₁‖ ^ 2 = 5 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg zero_le_two, e₀_norm, e₁_norm,
      real_inner_smul_left, e₀_inner_e₁]; norm_num
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

private lemma x₀B_norm : ‖x₀B‖ = 1 := by
  dsimp only [x₀B]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_two_e₀_sub_e₁, one_div,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']

private lemma B₂_convexHull_eq : convexHull ℝ B₂ = B₂ := by
  simpa [B₂] using (convex_closedBall (0 : E₂) 1).convexHull_eq

private lemma B₂_isCompact : IsCompact B₂ := by
  have : ProperSpace E₂ := FiniteDimensional.proper ℝ E₂
  simpa [B₂] using isCompact_closedBall (0 : E₂) 1

private lemma B₂_diam_le : ∀ x ∈ B₂, ∀ y ∈ B₂, ‖x - y‖ ≤ (2 : ℝ) := by
  intro x hx y hy
  simp only [B₂, mem_closedBall_zero_iff] at hx hy
  exact (norm_sub_le x y).trans (by linarith)

private lemma x₀B_mem_B₂ : x₀B ∈ B₂ := by
  simp only [B₂, mem_closedBall_zero_iff, x₀B_norm, le_refl]

private lemma x₀B_isMin_gradfB : IsMinOn (fun v ↦ ⟪gradfB xNeg1B, v⟫) B₂ x₀B := by
  intro v hv
  simp only [B₂, mem_closedBall_zero_iff] at hv
  have hgrad_eq : gradfB xNeg1B = -((2 : ℝ) • e₀ - e₁) := by
    simp only [gradfB_apply, xNeg1B]; abel
  have hnorm_grad : ‖gradfB xNeg1B‖ = Real.sqrt 5 := by
    rw [hgrad_eq, norm_neg, norm_two_e₀_sub_e₁]
  have hx₀_val : ⟪gradfB xNeg1B, x₀B⟫ = -Real.sqrt 5 := by
    rw [hgrad_eq, show x₀B = (1 / Real.sqrt 5) • ((2 : ℝ) • e₀ - e₁) by simp [x₀B],
      inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_two_e₀_sub_e₁,
      Real.sq_sqrt (by norm_num)]
    have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    calc -(1 / Real.sqrt 5 * 5) = -(Real.sqrt 5 * Real.sqrt 5 / Real.sqrt 5) := by
          rw [Real.mul_self_sqrt (by norm_num)]; ring
      _ = -Real.sqrt 5 := by rw [mul_div_cancel_right₀ _ hs5]
  have hcs := (abs_real_inner_le_norm (gradfB xNeg1B) v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  rw [hnorm_grad, mul_one] at hcs
  change ⟪gradfB xNeg1B, x₀B⟫ ≤ ⟪gradfB xNeg1B, v⟫
  linarith [(abs_le.mp hcs).1]

private lemma hasNonzeroGradOn_B₂ : HasNonzeroGradOn 1 (convexHull ℝ B₂) gradfB := by
  rw [hasNonzeroGradOn_iff]
  refine ⟨zero_lt_one, fun x hx ↦ ?_⟩
  rw [B₂_convexHull_eq] at hx; simp only [B₂, mem_closedBall_zero_iff] at hx
  have htwo : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg zero_le_two, e₀_norm, mul_one]
  have htri : ‖(2 : ℝ) • e₀‖ ≤ ‖gradfB x‖ + ‖x‖ := by
    have h := norm_le_norm_sub_add ((2 : ℝ) • e₀) x; rwa [norm_sub_rev] at h
  linarith

private lemma fB_xStarB_eq : fB xStarB = 1 / 2 := by
  have hsub : xStarB - (2 : ℝ) • e₀ = -e₀ := by simp only [xStarB]; module
  rw [fB_apply, hsub, norm_neg, e₀_norm]; norm_num

private lemma xStarB_isMin_fB : ∀ x ∈ convexHull ℝ B₂, fB xStarB ≤ fB x := fun x hx ↦ by
  have h1 : (1 : ℝ) ≤ ‖gradfB x‖ := (hasNonzeroGradOn_iff.mp hasNonzeroGradOn_B₂).2 x hx
  have hsq : (1 : ℝ) ≤ ‖x - (2 : ℝ) • e₀‖ ^ 2 := by
    simpa [gradfB_apply] using sq_le_sq' (by linarith) h1
  rw [fB_xStarB_eq, fB_apply]; linarith

private lemma fB_x₀B_gt_xStarB : 0 < fB x₀B - fB xStarB := by
  have hinner : ⟪x₀B, e₀⟫ = 2 / Real.sqrt 5 := by
    rw [show x₀B = (1 / Real.sqrt 5) • ((2 : ℝ) • e₀ - e₁) by simp [x₀B],
      real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, e₀_norm, real_inner_comm, e₀_inner_e₁]; ring
  have hsqrt_gt : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hfrac_lt : 8 / Real.sqrt 5 < 4 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hmul : 2 * (2 * (2 / Real.sqrt 5)) = 8 / Real.sqrt 5 := by ring
  have hsq_gt : 1 < ‖x₀B - (2 : ℝ) • e₀‖ ^ 2 := by
    rw [norm_sub_sq_real, x₀B_norm, norm_smul, Real.norm_of_nonneg zero_le_two, e₀_norm,
      real_inner_smul_right, hinner]
    linarith
  rw [fB_xStarB_eq, fB_apply]; linarith

/-- **Joint non-vacuity witness on the 2D closed ball for Theorem 3:** simultaneously exhibits
an LMO `lmo` on `B₂ = Metric.closedBall 0 1` satisfying every hypothesis of both
`cfw_accelerate_sublinear` (`\label{thm:accelerate:sublinear}`) and `cfw_accelerate_linear`
(`\label{thm:accelerate:linear}`) with `0 < fB x₀B - fB xStarB`. -/
theorem witness_closedBall_theorem3 :
    ∃ lmo : ℕ → E₂ → E₂,
      IsCompact B₂ ∧ convexHull ℝ B₂ = B₂ ∧ (∀ x ∈ B₂, ∀ y ∈ B₂, ‖x - y‖ ≤ (2 : ℝ)) ∧
      TauCeti.HasLipschitzGrad 1 fB gradfB ∧ StrongConvexOn Set.univ 1 fB ∧
      ConvexOn ℝ Set.univ fB ∧ IsAdmissibleDamping (paperDamping 1) ∧
      (∀ t x, lmo t x ∈ B₂ ∧ IsMinOn (fun u ↦ ⟪gradfB x, u⟫) B₂ (lmo t x)) ∧
      xNeg1B ∈ B₂ ∧ x₀B ∈ B₂ ∧ IsMinOn (fun v ↦ ⟪gradfB xNeg1B, v⟫) B₂ x₀B ∧
      xStarB ∈ convexHull ℝ B₂ ∧ (∀ x ∈ convexHull ℝ B₂, fB xStarB ≤ fB x) ∧
      IsStronglyConvexSet 1 (convexHull ℝ B₂) ∧ HasNonzeroGradOn 1 (convexHull ℝ B₂) gradfB ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      0 < fB x₀B - fB xStarB := by
  have hB₂_ne : B₂.Nonempty := ⟨0, by simp [B₂]⟩
  obtain ⟨lmo, hlmo⟩ := exists_lmo_selector B₂_isCompact hB₂_ne gradfB
  have hsmooth : TauCeti.HasLipschitzGrad 1 fB gradfB := by
    rw [funext fB_apply, funext gradfB_apply]
    exact hasLipschitzGrad_half_norm_sub_sq ((2 : ℝ) • e₀)
  have hsc : StrongConvexOn Set.univ 1 fB := by
    rw [funext fB_apply]; exact strongConvexOn_half_norm_sub_sq ((2 : ℝ) • e₀)
  have hxNeg1 : xNeg1B ∈ B₂ := by simp [B₂, xNeg1B, e₁_norm]
  have hxStar : xStarB ∈ convexHull ℝ B₂ := by rw [B₂_convexHull_eq]; simp [B₂, xStarB, e₀_norm]
  have hscX : IsStronglyConvexSet 1 (convexHull ℝ B₂) := by
    rw [B₂_convexHull_eq, show B₂ = Metric.closedBall (0 : E₂) 1 by simp [B₂]]
    simpa using isStronglyConvexSet_closedBall (0 : E₂) zero_lt_one
  exact ⟨lmo, B₂_isCompact, B₂_convexHull_eq, B₂_diam_le, hsmooth, hsc,
    strongConvexOn_univ_convexOn hsc zero_le_one, isAdmissibleDamping_paperDamping zero_lt_one,
    hlmo, hxNeg1, x₀B_mem_B₂, x₀B_isMin_gradfB, hxStar, xStarB_isMin_fB, hscX,
    hasNonzeroGradOn_B₂, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
    fB_x₀B_gt_xStarB⟩

end ClosedBallWitness

section Corollary1Counterexample

/-- Three-atom 2D dictionary `{0, e₀, e₁} ⊆ E₂` for the Corollary 1 counterexample. -/
noncomputable def A_ce : Set E₂ := {0, e₀, e₁}

/-- Feasible domain `convexHull ℝ A_ce ⊆ E₂` for the Corollary 1 counterexample. -/
noncomputable def X_ce : Set E₂ := convexHull ℝ A_ce

/-- Algorithm 1 pre-initialization atom `x_{-1} = e₁ ∈ A_ce`. -/
noncomputable def xNeg1_ce : E₂ := e₁

/-- Algorithm 1 initial LMO atom `x₀ = e₀ ∈ A_ce` minimizing `v ↦ ⟪gradf_ce xNeg1_ce, v⟫`
over `A_ce`. -/
noncomputable def x₀_ce : E₂ := e₀

/-- Hinge component `max 0 ((9 / 8) * ⟪e₁ - e₀, x⟫ - 5 / 8)` calibrating `L₀ = 2` at `e₁`. -/
noncomputable def ceBump (x : E₂) : ℝ := max 0 ((9 / 8 : ℝ) * ⟪e₁ - e₀, x⟫ - 5 / 8)

@[simp]
theorem ceBump_apply (x : E₂) :
    ceBump x = max 0 ((9 / 8 : ℝ) * ⟪e₁ - e₀, x⟫ - 5 / 8) := by simp [ceBump]

/-- Smooth objective `f_ce x = (1 / 2) * ‖x‖ ^ 2 + (1 / 2) * ⟪e₁, x⟫ + (1 / 2) * (ceBump x) ^ 2`
with `4`-Lipschitz gradient and `L₀ = localLipEst f_ce gradf_ce e₁ e₀ = 2`. -/
noncomputable def f_ce (x : E₂) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ⟪e₁, x⟫ + (1 / 2 : ℝ) * (ceBump x) ^ 2

@[simp]
theorem f_ce_apply (x : E₂) :
    f_ce x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ⟪e₁, x⟫ + (1 / 2 : ℝ) * (ceBump x) ^ 2 := by
  simp [f_ce]

/-- Exact gradient `gradf_ce x = x + (1 / 2) • e₁ + ((9 / 8) * ceBump x) • (e₁ - e₀)` of
`f_ce`. -/
noncomputable def gradf_ce (x : E₂) : E₂ :=
  x + (1 / 2 : ℝ) • e₁ + ((9 / 8 : ℝ) * ceBump x) • (e₁ - e₀)

@[simp]
theorem gradf_ce_apply (x : E₂) :
    gradf_ce x = x + (1 / 2 : ℝ) • e₁ + ((9 / 8 : ℝ) * ceBump x) • (e₁ - e₀) := by
  simp [gradf_ce]

/-- Constant damping schedule `rSeq_ce t = 1`. -/
def rSeq_ce : ℕ → ℝ := fun _ ↦ 1

@[simp]
theorem rSeq_ce_apply (t : ℕ) : rSeq_ce t = 1 := by simp [rSeq_ce]

/-- Global linear minimization oracle on `A_ce = {0, e₀, e₁}`. -/
noncomputable def lmo_ce (_ : ℕ) (x : E₂) : E₂ :=
  if ⟪gradf_ce x, e₀⟫ ≤ 0 ∧ ⟪gradf_ce x, e₀⟫ ≤ ⟪gradf_ce x, e₁⟫ then e₀
  else if ⟪gradf_ce x, e₁⟫ ≤ 0 then e₁ else 0

@[simp]
theorem lmo_ce_apply (t : ℕ) (x : E₂) :
    lmo_ce t x =
      if ⟪gradf_ce x, e₀⟫ ≤ 0 ∧ ⟪gradf_ce x, e₀⟫ ≤ ⟪gradf_ce x, e₁⟫ then e₀
      else if ⟪gradf_ce x, e₁⟫ ≤ 0 then e₁ else 0 := by
  simp [lmo_ce]

/-- Sparse good-iteration predicate `t = 64 ^ m`. -/
def isPow64 (t : ℕ) : Prop := ∃ m : ℕ, t = 64 ^ m

/-- Sparse closed-loop Frank-Wolfe subroutine with `γMax = 1` on powers of `64` and `γMax = 0`
otherwise. -/
noncomputable def sparseCfwSubroutine : AcFwSubroutine E₂ Unit where
  init _ := ()
  step t x v _ :=
    (x - v, if @decide (isPow64 t) (Classical.propDecidable _) then (1 : WithTop ℝ) else 0)
  advance _ _ _ _ _ _ := ()

@[simp]
theorem sparseCfwSubroutine_step (t : ℕ) (x v : E₂) (st : Unit) :
    sparseCfwSubroutine.step t x v st =
      (x - v, if @decide (isPow64 t) (Classical.propDecidable _) then (1 : WithTop ℝ) else 0) := by
  simp [sparseCfwSubroutine]

private lemma e₁_inner_e₀ : ⟪e₁, e₀⟫ = 0 := by
  rw [real_inner_comm, e₀_inner_e₁]

private lemma e₀_inner_e₀ : ⟪e₀, e₀⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, e₀_norm, one_pow]

private lemma e₁_inner_e₁ : ⟪e₁, e₁⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, e₁_norm, one_pow]

private lemma e₁_sub_e₀_norm_sq : ‖e₁ - e₀‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real, e₁_norm, e₀_norm, e₁_inner_e₀]; norm_num

private lemma e₁_sub_e₀_norm : ‖e₁ - e₀‖ = Real.sqrt 2 := by
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt e₁_sub_e₀_norm_sq

private lemma e₀_sub_e₁_norm : ‖e₀ - e₁‖ = Real.sqrt 2 := by
  rw [norm_sub_rev, e₁_sub_e₀_norm]

private lemma e₁_ne_e₀ : e₁ ≠ e₀ := fun h ↦ by
  have h1 := congrArg (fun v : E₂ ↦ v 1) h
  simp [e₁_apply, e₀_apply] at h1

private lemma A_ce_finite : A_ce.Finite := by
  rw [show A_ce = {0, e₀, e₁} from rfl]
  exact ((Set.finite_singleton e₁).insert e₀).insert 0

private lemma A_ce_diam_le : ∀ x ∈ A_ce, ∀ y ∈ A_ce, ‖x - y‖ ≤ Real.sqrt 2 := by
  intro x hx y hy
  simp only [A_ce, mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · simp [Real.sqrt_nonneg]
  · simp [e₀_norm]
  · simp [e₁_norm]
  · simp [e₀_norm]
  · simp [Real.sqrt_nonneg]
  · rw [e₀_sub_e₁_norm]
  · simp [e₁_norm]
  · rw [e₁_sub_e₀_norm]
  · simp [Real.sqrt_nonneg]

private lemma hasFDerivAt_half_ceBump_sq (x : E₂) :
    HasFDerivAt (fun y : E₂ ↦ (1 / 2 : ℝ) * (ceBump y) ^ 2)
      (innerSL ℝ (((9 / 8 : ℝ) * ceBump x) • (e₁ - e₀))) x := by
  set L_s : E₂ →L[ℝ] ℝ := innerSL ℝ ((9 / 8 : ℝ) • (e₁ - e₀))
  set s : E₂ → ℝ := fun y ↦ (9 / 8 : ℝ) * ⟪e₁ - e₀, y⟫ - 5 / 8
  have hs_eq : ∀ y : E₂, s y = L_s y - 5 / 8 := fun y ↦ by
    simp [s, L_s, inner_sub_left]
  have hs_fderiv : HasFDerivAt s L_s x := by
    convert (L_s.hasFDerivAt (x := x)).sub_const (5 / 8 : ℝ) using 1
    ext y; exact hs_eq y
  have hs_cont : Continuous s :=
    (L_s.continuous.sub continuous_const).congr (fun y ↦ (hs_eq y).symm)
  rcases lt_trichotomy (s x) 0 with hx_lt | hx_eq | hx_gt
  · have hbx : ceBump x = 0 := max_eq_left hx_lt.le
    have hev : (fun y : E₂ ↦ (1 / 2 : ℝ) * (ceBump y) ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isOpen_lt hs_cont continuous_const).mem_nhds hx_lt] with y hy
      have hby : ceBump y = 0 := max_eq_left hy.le
      rw [hby]; ring
    rw [hbx, mul_zero, zero_smul, map_zero]
    exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  · have hbx : ceBump x = 0 := by
      rw [ceBump_apply]
      exact max_eq_left hx_eq.le
    rw [hbx, mul_zero, zero_smul, map_zero, hasFDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    set K : ℝ := (1 / 2 : ℝ) * ‖L_s‖ ^ 2 + 1
    have hK : 0 < K := by positivity
    refine Metric.eventually_nhds_iff.mpr ⟨c / K, div_pos hc hK, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    have hsh : s (x + h) = L_s h := by
      rw [hs_eq (x + h), map_add, add_sub_right_comm, ← hs_eq x, hx_eq, zero_add]
    have hbh_nn : 0 ≤ ceBump (x + h) := le_max_left _ _
    have hbh_le : ceBump (x + h) ≤ ‖L_s‖ * ‖h‖ := by
      change max 0 (s (x + h)) ≤ ‖L_s‖ * ‖h‖
      rw [hsh]
      exact max_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        ((le_abs_self _).trans (L_s.le_opNorm h))
    have hsq_le : (ceBump (x + h)) ^ 2 ≤ ‖L_s‖ ^ 2 * ‖h‖ ^ 2 := by
      calc (ceBump (x + h)) ^ 2 ≤ (‖L_s‖ * ‖h‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg L_s, norm_nonneg h]) hbh_le
        _ = ‖L_s‖ ^ 2 * ‖h‖ ^ 2 := mul_pow _ _ 2
    have hnorm_eq : ‖(1 / 2 : ℝ) * (ceBump (x + h)) ^ 2 - (1 / 2 : ℝ) * (ceBump x) ^ 2 -
        (0 : E₂ →L[ℝ] ℝ) h‖ = (1 / 2 : ℝ) * (ceBump (x + h)) ^ 2 := by
      rw [hbx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
        zero_apply, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    rw [hnorm_eq]
    calc (1 / 2 : ℝ) * (ceBump (x + h)) ^ 2
        ≤ (1 / 2 : ℝ) * (‖L_s‖ ^ 2 * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_le (by norm_num)
      _ ≤ K * ‖h‖ ^ 2 := by
          have h1 : (1 / 2 : ℝ) * ‖L_s‖ ^ 2 ≤ K := by dsimp [K]; linarith
          calc (1 / 2 : ℝ) * (‖L_s‖ ^ 2 * ‖h‖ ^ 2)
              = ((1 / 2 : ℝ) * ‖L_s‖ ^ 2) * ‖h‖ ^ 2 := by ring
            _ ≤ K * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (K * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (lt_div_iff₀' hK).mp hh |>.le
  · have hbx : ceBump x = s x := max_eq_right hx_gt.le
    have hquad := ((TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt (s x)).comp x
      hs_fderiv
    have hev : (fun y : E₂ ↦ (1 / 2 : ℝ) * (ceBump y) ^ 2) =ᶠ[𝓝 x]
        fun y : E₂ ↦ ‖s y‖ ^ 2 / 2 := by
      filter_upwards [(isOpen_lt continuous_const hs_cont).mem_nhds hx_gt] with y hy
      have hby : ceBump y = s y := max_eq_right hy.le
      rw [hby, Real.norm_eq_abs, sq_abs]; ring
    refine (hquad.congr_of_eventuallyEq hev).congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, id_eq, innerSL_apply_apply, L_s, hbx,
      real_inner_smul_left, Real.inner_apply]
    ring

private lemma hasLipschitzGrad_four_f_ce : TauCeti.HasLipschitzGrad 4 f_ce gradf_ce := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h1 : HasFDerivAt (fun y : E₂ ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) (innerSL ℝ x) x := by
      have hf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E₂)).hasFDerivAt x
      exact (hf.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp [div_eq_inv_mul])).congr_fderiv rfl
    have h2 : HasFDerivAt (fun y : E₂ ↦ (1 / 2 : ℝ) * ⟪e₁, y⟫)
        (innerSL ℝ ((1 / 2 : ℝ) • e₁)) x := by
      convert (innerSL ℝ ((1 / 2 : ℝ) • e₁)).hasFDerivAt (x := x) using 1
      ext y; simp
    have h3 := hasFDerivAt_half_ceBump_sq x
    convert (h1.add h2).add h3 using 1
    · ext y; simp [f_ce_apply]
    · ext u; simp [gradf_ce_apply]
  · have hdiff : gradf_ce x - gradf_ce y =
        (x - y) + ((9 / 8 : ℝ) * (ceBump x - ceBump y)) • (e₁ - e₀) := by
      simp only [gradf_ce_apply]; module
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦
      (abs_max_sub_max_le_max (0 : ℝ) a 0 b).trans_eq (by simp)
    have hbump_diff : |ceBump x - ceBump y| ≤ (9 / 8 : ℝ) * ‖e₁ - e₀‖ * ‖x - y‖ := by
      rw [ceBump_apply, ceBump_apply]
      have h1 := hmax ((9 / 8 : ℝ) * ⟪e₁ - e₀, x⟫ - 5 / 8)
        ((9 / 8 : ℝ) * ⟪e₁ - e₀, y⟫ - 5 / 8)
      have hsub : ((9 / 8 : ℝ) * ⟪e₁ - e₀, x⟫ - 5 / 8) -
          ((9 / 8 : ℝ) * ⟪e₁ - e₀, y⟫ - 5 / 8) = (9 / 8 : ℝ) * ⟪e₁ - e₀, x - y⟫ := by
        rw [inner_sub_right]; ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)] at h1
      refine h1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (e₁ - e₀) (x - y)) (by norm_num)
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
    have h2 : (9 / 8 : ℝ) * |ceBump x - ceBump y| * ‖e₁ - e₀‖ ≤ (81 / 32 : ℝ) * ‖x - y‖ := by
      calc (9 / 8 : ℝ) * |ceBump x - ceBump y| * ‖e₁ - e₀‖
          ≤ (9 / 8 : ℝ) * ((9 / 8 : ℝ) * ‖e₁ - e₀‖ * ‖x - y‖) * ‖e₁ - e₀‖ := by gcongr
        _ = (81 / 64 : ℝ) * ‖e₁ - e₀‖ ^ 2 * ‖x - y‖ := by ring
        _ = (81 / 32 : ℝ) * ‖x - y‖ := by rw [e₁_sub_e₀_norm_sq]; ring
    linarith [norm_nonneg (x - y)]

private lemma ceBump_e₁ : ceBump e₁ = 1 / 2 := by
  rw [ceBump_apply, inner_sub_left, e₁_inner_e₁, e₀_inner_e₁]
  norm_num

private lemma ceBump_smul_e₀ {c : ℝ} (hc : 0 ≤ c) : ceBump (c • e₀) = 0 := by
  rw [ceBump_apply, real_inner_smul_right, inner_sub_left, e₁_inner_e₀, e₀_inner_e₀]
  exact max_eq_left (by linarith)

private lemma f_ce_smul_e₀ {c : ℝ} (hc : 0 ≤ c) : f_ce (c • e₀) = (1 / 2 : ℝ) * c ^ 2 := by
  rw [f_ce_apply, ceBump_smul_e₀ hc, norm_smul, Real.norm_of_nonneg hc, e₀_norm, mul_one,
    real_inner_smul_right, e₁_inner_e₀]
  ring

private lemma gradf_ce_smul_e₀ {c : ℝ} (hc : 0 ≤ c) :
    gradf_ce (c • e₀) = c • e₀ + (1 / 2 : ℝ) • e₁ := by
  rw [gradf_ce_apply, ceBump_smul_e₀ hc]; simp

private lemma f_ce_e₁ : f_ce e₁ = 9 / 8 := by
  rw [f_ce_apply, ceBump_e₁, e₁_norm, e₁_inner_e₁]
  norm_num

private lemma gradf_ce_e₁ :
    gradf_ce e₁ = (-9 / 16 : ℝ) • e₀ + (33 / 16 : ℝ) • e₁ := by
  rw [gradf_ce_apply, ceBump_e₁]
  module

private lemma x₀_ce_isMin_gradf_ce :
    IsMinOn (fun v ↦ ⟪gradf_ce xNeg1_ce, v⟫) A_ce x₀_ce := by
  intro v hv
  have hge₀ : ⟪gradf_ce e₁, e₀⟫ = -9 / 16 := by
    rw [gradf_ce_e₁, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      e₀_inner_e₀, e₁_inner_e₀]; norm_num
  have hge₁ : ⟪gradf_ce e₁, e₁⟫ = 33 / 16 := by
    rw [gradf_ce_e₁, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      e₀_inner_e₁, e₁_inner_e₁]; norm_num
  simp only [A_ce, mem_insert_iff, mem_singleton_iff] at hv
  change ⟪gradf_ce xNeg1_ce, x₀_ce⟫ ≤ ⟪gradf_ce xNeg1_ce, v⟫
  simp only [xNeg1_ce, x₀_ce]
  rcases hv with rfl | rfl | rfl
  · rw [inner_zero_right, hge₀]; norm_num
  · exact le_rfl
  · rw [hge₀, hge₁]; norm_num

private lemma localLipEst_ce_init : localLipEst f_ce gradf_ce xNeg1_ce x₀_ce = 2 := by
  simp only [xNeg1_ce, x₀_ce]
  rw [localLipEst_of_ne f_ce gradf_ce e₁_ne_e₀]
  have hf0 : f_ce e₀ = 1 / 2 := by simpa using f_ce_smul_e₀ zero_le_one
  have hinner : ⟪gradf_ce e₁, e₀ - e₁⟫ = -21 / 8 := by
    rw [gradf_ce_e₁, inner_sub_right, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, e₀_inner_e₀,
      e₀_inner_e₁, e₁_inner_e₀, e₁_inner_e₁]
    norm_num
  have hnorm : ‖e₀ - e₁‖ ^ 2 = 2 := by rw [norm_sub_rev, e₁_sub_e₀_norm_sq]
  rw [hf0, f_ce_e₁, hinner, hnorm]
  norm_num

private lemma convexHull_A_ce_inner_e₁_nonneg {x : E₂} (hx : x ∈ convexHull ℝ A_ce) :
    0 ≤ ⟪e₁, x⟫ := by
  have hconv : Convex ℝ {y : E₂ | 0 ≤ ⟪e₁, y⟫} := by
    intro y hy z hz a b ha hb _
    change 0 ≤ ⟪e₁, a • y + b • z⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
  refine convexHull_min (fun y hy ↦ ?_) hconv hx
  simp only [A_ce, mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · simp
  · simp [e₁_inner_e₀]
  · simp

private lemma f_ce_zero_eq : f_ce 0 = 0 := by
  have hcb : ceBump 0 = 0 := by simpa using ceBump_smul_e₀ le_rfl
  rw [f_ce_apply, hcb]; simp

private lemma f_ce_zero_isMin : ∀ x ∈ convexHull ℝ A_ce, f_ce 0 ≤ f_ce x := fun x hx ↦ by
  rw [f_ce_zero_eq, f_ce_apply]
  have he₁ := convexHull_A_ce_inner_e₁_nonneg hx
  positivity

private lemma isAdmissibleDamping_rSeq_ce : IsAdmissibleDamping rSeq_ce := by
  rw [isAdmissibleDamping_iff]
  refine ⟨fun _ ↦ ⟨zero_lt_one, le_rfl⟩, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
  rw [funext rSeq_ce_apply]; exact hasProd_one

/-- Oracle correctness `lmo_ce_spec` on `A_ce = {0, e₀, e₁}`. -/
theorem lmo_ce_spec :
    ∀ t x, lmo_ce t x ∈ A_ce ∧ IsMinOn (fun u ↦ ⟪gradf_ce x, u⟫) A_ce (lmo_ce t x) := by
  intro t x
  rw [lmo_ce_apply]
  split_ifs with h0 h1
  · refine ⟨by simp [A_ce], fun u hu ↦ ?_⟩
    simp only [A_ce, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · simpa using h0.1
    · exact le_rfl
    · exact h0.2
  · refine ⟨by simp [A_ce], fun u hu ↦ ?_⟩
    simp only [A_ce, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · simpa using h1
    · change ⟪gradf_ce x, e₁⟫ ≤ ⟪gradf_ce x, e₀⟫
      by_contra! hlt
      exact h0 ⟨hlt.le.trans h1, hlt.le⟩
    · exact le_rfl
  · refine ⟨by simp [A_ce], fun u hu ↦ ?_⟩
    have h1gt : 0 < ⟪gradf_ce x, e₁⟫ := lt_of_not_ge h1
    simp only [A_ce, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact le_rfl
    · change ⟪gradf_ce x, 0⟫ ≤ ⟪gradf_ce x, e₀⟫
      rw [inner_zero_right]
      by_contra! hlt
      exact h0 ⟨hlt.le, hlt.le.trans h1gt.le⟩
    · simpa using h1gt.le

private lemma lmo_ce_smul_e₀ {c : ℝ} (hc : 0 < c) (t : ℕ) : lmo_ce t (c • e₀) = 0 := by
  have hg₀ : ⟪gradf_ce (c • e₀), e₀⟫ = c := by
    rw [gradf_ce_smul_e₀ hc.le, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      e₀_inner_e₀, e₁_inner_e₀]; ring
  have hg₁ : ⟪gradf_ce (c • e₀), e₁⟫ = 1 / 2 := by
    rw [gradf_ce_smul_e₀ hc.le, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      e₀_inner_e₁, e₁_inner_e₁]; ring
  rw [lmo_ce_apply]
  split_ifs with h0 h1
  · exact absurd (hg₀ ▸ h0.1) hc.not_ge
  · exact absurd (hg₁ ▸ h1) (by norm_num)
  · rfl

private lemma localLipEst_ce_ray_le {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    localLipEst f_ce gradf_ce (c • e₀) (d • e₀) ≤ 1 := by
  by_cases hcd : c = d
  · subst hcd; simp
  · have hne : c • e₀ ≠ d • e₀ := fun h ↦
      hcd (by simpa [e₀_apply] using congrArg (fun v : E₂ ↦ v 0) h)
    rw [localLipEst_of_ne f_ce gradf_ce hne]
    have hdiff_eq : d • e₀ - c • e₀ = (d - c) • e₀ := by module
    have hnorm_sq : ‖d • e₀ - c • e₀‖ ^ 2 = (d - c) ^ 2 := by
      rw [hdiff_eq, norm_smul, Real.norm_eq_abs, e₀_norm, mul_one, sq_abs]
    have hinner : ⟪gradf_ce (c • e₀), d • e₀ - c • e₀⟫ = c * (d - c) := by
      rw [gradf_ce_smul_e₀ hc, hdiff_eq, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, e₀_inner_e₀,
        e₁_inner_e₀]
      ring
    have hnum : f_ce (d • e₀) - f_ce (c • e₀) - ⟪gradf_ce (c • e₀), d • e₀ - c • e₀⟫ =
        (1 / 2 : ℝ) * (d - c) ^ 2 := by
      rw [f_ce_smul_e₀ hd, f_ce_smul_e₀ hc, hinner]; ring
    have hpos : 0 < (d - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hcd))
    rw [hnorm_sq, hnum, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
    have hfrac : 2 * ((1 / 2 : ℝ) * (d - c) ^ 2) / (d - c) ^ 2 = 1 := by
      field_simp [hpos.ne']
    exact hfrac.le

/-- Joint inductive trajectory characterization `(x_t, L_t)` for `sparseCfwSubroutine` on the
ray `ℝ≥0 • e₀`: `x_t = ((1 / 2) ^ |{k < t : isPow64 k}|) • e₀` and `L_t = 2`. -/
theorem acFwTrace_sparse (t : ℕ) :
    acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t =
      ((1 / 2 : ℝ) ^
        (@Finset.filter ℕ isPow64 (fun k ↦ Classical.propDecidable (isPow64 k))
          (Finset.range t)).card) • e₀ ∧
    acFwL f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t = 2 := by
  classical
  induction t with
  | zero => simp [acFwX_zero, acFwL_zero, x₀_ce]
  | succ k ih =>
    set c_k : ℝ :=
      (1 / 2 : ℝ) ^ ((Finset.range k).filter (fun j ↦ isPow64 j)).card
    have hc_pos : 0 < c_k := by positivity
    have hx_k : acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k =
        c_k • e₀ := ih.1
    have hL_k : acFwL f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k = 2 := ih.2
    have hv_k : acFwV f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k = 0 := by
      rw [acFwV_def, hx_k, lmo_ce_smul_e₀ hc_pos]
    have hd_k : acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k =
        c_k • e₀ := by
      rw [acFwDir_def, sparseCfwSubroutine_step, hv_k, sub_zero, hx_k]
    have hinner_k : ⟪gradf_ce (c_k • e₀), c_k • e₀⟫ = c_k ^ 2 := by
      rw [gradf_ce_smul_e₀ hc_pos.le, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, e₀_inner_e₀,
        e₁_inner_e₀]
      ring
    have hnorm_k : ‖c_k • e₀‖ ^ 2 = c_k ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, e₀_norm, mul_one]
    have hraw : ⟪gradf_ce (acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k),
          acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k⟫ /
        (acFwL f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k *
          ‖acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k‖ ^ 2) =
        1 / 2 := by
      rw [hx_k, hd_k, hL_k, hinner_k, hnorm_k]
      field_simp [hc_pos.ne']
    have hfilt : (Finset.range (k + 1)).filter (fun j ↦ isPow64 j) =
        if isPow64 k then insert k ((Finset.range k).filter (fun j ↦ isPow64 j))
        else (Finset.range k).filter (fun j ↦ isPow64 j) := by
      rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hk : isPow64 k
    · have hgamma : acFwGamma f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k =
          1 / 2 := by
        rw [acFwGamma_def, hraw, acFwGammaMax_def, sparseCfwSubroutine_step]
        simp only [hk, decide_true, ↓reduceIte, ← WithTop.coe_one, cappedStep_coe]
        norm_num
      have hxBar : acFwXBar f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k =
          ((1 / 2 : ℝ) * c_k) • e₀ := by
        rw [acFwXBar_def, hx_k, hd_k, hgamma]
        module
      have hacc : f_ce (acFwXBar f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k) <
          f_ce (acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k) := by
        rw [hxBar, hx_k, f_ce_smul_e₀ (by positivity), f_ce_smul_e₀ hc_pos.le]
        nlinarith [sq_pos_of_pos hc_pos]
      have hcard : ((Finset.range (k + 1)).filter (fun j ↦ isPow64 j)).card =
          ((Finset.range k).filter (fun j ↦ isPow64 j)).card + 1 := by
        rw [hfilt, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.card_insert_of_notMem]
        simp
      refine ⟨?_, ?_⟩
      · rw [acFwX_succ, ite_eq_left_iff.mpr (fun h ↦ absurd hacc h), hxBar, hcard, pow_succ']
      · rw [acFwL_succ, hx_k, hxBar, hL_k, rSeq_ce_apply, one_mul]
        exact max_eq_right ((localLipEst_ce_ray_le hc_pos.le (by positivity)).trans (by norm_num))
    · have hgamma : acFwGamma f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k = 0 := by
        rw [acFwGamma_def, hraw, acFwGammaMax_def, sparseCfwSubroutine_step]
        simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, ← WithTop.coe_zero,
          cappedStep_coe]
        norm_num
      have hxBar : acFwXBar f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k =
          c_k • e₀ := by
        rw [acFwXBar_def, hx_k, hgamma, zero_smul, sub_zero]
      have hcard : ((Finset.range (k + 1)).filter (fun j ↦ isPow64 j)).card =
          ((Finset.range k).filter (fun j ↦ isPow64 j)).card := by
        rw [hfilt, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
      refine ⟨?_, ?_⟩
      · rw [acFwX_succ]
        split_ifs with h
        · rw [hxBar, hx_k] at h; exact absurd h (lt_irrefl _)
        · rw [hx_k, hcard]
      · rw [acFwL_succ, hx_k, hxBar, localLipEst_self, hL_k, rSeq_ce_apply, one_mul]
        exact max_eq_right (by norm_num)

/-- Adaptive curvature estimate `L_t = 2` for all `t` along the sparse counterexample trace. -/
theorem acFwL_sparse (t : ℕ) :
    acFwL f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t = 2 :=
  (acFwTrace_sparse t).2

/-- Explicit iterate formula `x_t = ((1 / 2) ^ |{k < t : isPow64 k}|) • e₀` for
`sparseCfwSubroutine`. -/
theorem acFwX_sparse (t : ℕ) :
    acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t =
      ((1 / 2 : ℝ) ^
        (@Finset.filter ℕ isPow64 (fun k ↦ Classical.propDecidable (isPow64 k))
          (Finset.range t)).card) • e₀ :=
  (acFwTrace_sparse t).1

private lemma acFwDir_sparse (t : ℕ) :
    acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t =
      acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t := by
  classical
  set c_t : ℝ :=
    (1 / 2 : ℝ) ^ ((Finset.range t).filter (fun j ↦ isPow64 j)).card
  have hc_pos : 0 < c_t := by positivity
  have hx : acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t = c_t • e₀ :=
    acFwX_sparse t
  rw [acFwDir_def, sparseCfwSubroutine_step, acFwV_def, hx, lmo_ce_smul_e₀ hc_pos, sub_zero]

/-- Good-iteration set `{t | isPow64 t}` for `sparseCfwSubroutine`. -/
theorem goodIterSet_sparse :
    goodIterSet f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 = {t | isPow64 t} := by
  classical
  ext t
  rw [mem_goodIterSet_iff, Set.mem_ofPred_eq]
  set c_t : ℝ :=
    (1 / 2 : ℝ) ^ ((Finset.range t).filter (fun j ↦ isPow64 j)).card
  have hc_pos : 0 < c_t := by positivity
  have hx : acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t = c_t • e₀ :=
    acFwX_sparse t
  have hinner : ⟪gradf_ce (c_t • e₀), c_t • e₀⟫ = c_t ^ 2 := by
    rw [gradf_ce_smul_e₀ hc_pos.le, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, e₀_inner_e₀,
      e₁_inner_e₀]
    ring
  have hnorm : ‖c_t • e₀‖ ^ 2 = c_t ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, e₀_norm, mul_one]
  have hraw : ⟪gradf_ce (acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t),
        acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t⟫ /
      (acFwL f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t *
        ‖acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t‖ ^ 2) = 1 / 2 := by
    rw [acFwDir_sparse t, acFwL_sparse t, hx, hinner, hnorm]
    field_simp [hc_pos.ne']
  by_cases ht : isPow64 t
  · have hgmax : acFwGammaMax f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t =
        (1 : WithTop ℝ) := by
      rw [acFwGammaMax_def, sparseCfwSubroutine_step]; simp [ht]
    simp [ht, hgmax]
  · have hgmax : acFwGammaMax f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t =
        (0 : WithTop ℝ) := by
      rw [acFwGammaMax_def, sparseCfwSubroutine_step]; simp [ht]
    have hgamma : acFwGamma f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t = 0 := by
      rw [acFwGamma_def, hraw, hgmax, ← WithTop.coe_zero, cappedStep_coe]; norm_num
    simp [ht, hgmax, hgamma]

/-- Significant-descent index set `Set.univ` for `sparseCfwSubroutine` at `η = 3 / 2`. -/
theorem sigDescentSet_sparse :
    sigDescentSet f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 (3 / 2) =
      Set.univ := by
  ext t; simp only [mem_sigDescentSet_iff, acFwL_sparse, Set.mem_univ, iff_true]; norm_num

/-- First good significant-descent iteration `goodSigIndex ... 0 = 1`. -/
theorem goodSigIndex_sparse_zero :
    goodSigIndex f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 (3 / 2) 0 = 1 := by
  rw [goodSigIndex_def, goodSigSet_def, goodIterSet_sparse, sigDescentSet_sparse, Set.inter_univ,
    Nat.nth_zero]
  refine le_antisymm (Nat.sInf_le ⟨0, by norm_num⟩) (le_csInf ⟨1, ⟨0, by norm_num⟩⟩ fun t ht ↦ ?_)
  obtain ⟨m, rfl⟩ := ht
  exact Nat.one_le_pow m 64 (by norm_num)

/-- Condition 2 admissibility of `sparseCfwSubroutine` over `convexHull ℝ A_ce` with `D_A = √2`
and minimizer `0`. -/
theorem sparseCfwSubroutine_isAdmissible :
    IsAdmissibleSubroutine f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2
      (convexHull ℝ A_ce) (Real.sqrt 2) 0 := by
  classical
  have h1_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by simp
  have hc_bounds : ∀ t : ℕ,
      (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ((Finset.range t).filter (fun j ↦ isPow64 j)).card ∧
      (1 / 2 : ℝ) ^ ((Finset.range t).filter (fun j ↦ isPow64 j)).card ≤ 1 := fun t ↦
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t γ hγ0 hγmax ↦ ?_, fun t ↦ ?_, ?_, fun _ ↦ ?_⟩
  · rw [acFwDir_sparse, acFwX_sparse, norm_smul, Real.norm_of_nonneg (hc_bounds t).1,
      e₀_norm, mul_one]
    exact (hc_bounds t).2.trans h1_sqrt2
  · rw [acFwGammaMax_def, sparseCfwSubroutine_step]; split_ifs <;> simp
  · have hγ1 : γ ≤ 1 := by
      rw [acFwGammaMax_def, sparseCfwSubroutine_step] at hγmax
      split_ifs at hγmax
      · exact WithTop.coe_le_coe.mp hγmax
      · exact (WithTop.coe_le_coe.mp hγmax).trans zero_le_one
    set c_t : ℝ :=
      (1 / 2 : ℝ) ^ ((Finset.range t).filter (fun j ↦ isPow64 j)).card
    have hx_t : acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t = c_t • e₀ :=
      acFwX_sparse t
    rw [acFwDir_sparse, hx_t,
      show c_t • e₀ - γ • (c_t • e₀) =
          (1 - (1 - γ) * c_t) • (0 : E₂) + ((1 - γ) * c_t) • e₀ by simp; module]
    have hcoeff0 : 0 ≤ (1 - γ) * c_t := mul_nonneg (sub_nonneg.mpr hγ1) (hc_bounds t).1
    have hcoeff1 : (1 - γ) * c_t ≤ 1 :=
      (mul_le_of_le_one_left (hc_bounds t).1 (by linarith)).trans (hc_bounds t).2
    exact (convex_convexHull ℝ A_ce)
      (subset_convexHull ℝ A_ce (by simp [A_ce]))
      (subset_convexHull ℝ A_ce (by simp [A_ce]))
      (sub_nonneg.mpr hcoeff1) hcoeff0 (sub_add_cancel 1 _)
  · rw [acFwDir_sparse, acFwX_sparse, gradf_ce_smul_e₀ (hc_bounds t).1, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      e₀_inner_e₀, e₁_inner_e₀]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ ((Finset.range t).filter (fun j ↦ isPow64 j)).card)]
  · rw [goodIterSet_sparse]
    refine (Set.infinite_range_of_injective (Nat.pow_right_injective (a := 64) (by norm_num))).mono
      ?_
    rintro _ ⟨m, rfl⟩; exact ⟨m, rfl⟩
  · refine ⟨1, le_rfl, fun t ↦ ?_⟩
    set c_t : ℝ :=
      (1 / 2 : ℝ) ^ ((Finset.range t).filter (fun j ↦ isPow64 j)).card
    have hxc : acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 t = c_t • e₀ :=
      acFwX_sparse t
    rw [div_one, acFwDir_sparse, hxc, f_ce_zero_eq, sub_zero, f_ce_smul_e₀ (hc_bounds t).1,
      gradf_ce_smul_e₀ (hc_bounds t).1, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, e₀_inner_e₀,
      e₁_inner_e₀]
    nlinarith [sq_nonneg c_t]

private lemma card_filter_isPow64_pow64 [DecidablePred isPow64] (m : ℕ) :
    ((Finset.range (64 ^ m)).filter (fun k ↦ isPow64 k)).card = m := by
  have heq : (Finset.range (64 ^ m)).filter (fun k ↦ isPow64 k) =
      (Finset.range m).image (fun j ↦ 64 ^ j) := by
    ext k; rw [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk_lt, ⟨j, rfl⟩⟩
      refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      by_contra! hm_le
      exact absurd (Nat.pow_le_pow_right (by norm_num : 0 < 64) hm_le) (by omega)
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Nat.pow_lt_pow_right (by norm_num) (Finset.mem_range.mp hj), j, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (Nat.pow_right_injective (a := 64) (by norm_num)),
    Finset.card_range]

private lemma min_stationarity_sparse_pow64 (m : ℕ) :
    ((Finset.range (64 ^ m + 1)).image
      (fun k ↦ ⟪gradf_ce (acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k),
        acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k⟫)).min' (by simp) =
      (1 / 4 : ℝ) ^ m := by
  classical
  have hterm : ∀ k : ℕ,
      ⟪gradf_ce (acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k),
        acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k⟫ =
        (1 / 4 : ℝ) ^ ((Finset.range k).filter (fun j ↦ isPow64 j)).card := fun k ↦ by
    set c_k : ℝ :=
      (1 / 2 : ℝ) ^ ((Finset.range k).filter (fun j ↦ isPow64 j)).card
    have hc_nn : 0 ≤ c_k := by positivity
    rw [acFwDir_sparse, acFwX_sparse, gradf_ce_smul_e₀ hc_nn, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      e₀_inner_e₀, e₁_inner_e₀]
    have hsq : c_k * (c_k * 1) + 1 / 2 * (c_k * 0) = (1 / 4 : ℝ) ^
        ((Finset.range k).filter (fun j ↦ isPow64 j)).card := by
      dsimp [c_k]
      simp only [mul_one, mul_zero, add_zero, ← mul_pow]
      norm_num
    exact hsq
  refine le_antisymm ?_ (Finset.le_min' _ _ _ fun y hy ↦ ?_)
  · refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨64 ^ m, Finset.mem_range.mpr (by omega), ?_⟩)
    rw [hterm, card_filter_isPow64_pow64]
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hcard_le : ((Finset.range k).filter (fun j ↦ isPow64 j)).card ≤ m :=
      (Finset.card_le_card (Finset.filter_subset_filter _
        (Finset.range_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))).trans_eq
        (card_filter_isPow64_pow64 m)
    rw [hterm]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_le

private lemma inv_sqrt_pow64 (m : ℕ) :
    1 / Real.sqrt (((64 ^ m : ℕ) : ℝ)) = (1 / 8 : ℝ) ^ m := by
  have hcast : ((64 ^ m : ℕ) : ℝ) = (8 ^ m : ℝ) ^ 2 := by
    push_cast; rw [show (64 : ℝ) = 8 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
  rw [hcast, Real.sqrt_sq (by positivity), one_div, ← inv_pow, ← one_div]

/-- **Counterexample to literal Corollary 1 (`\label{cor:nonconvex}`, `unified.tex:860-865`):**
`f_ce`, `rSeq_ce`, `sparseCfwSubroutine`, `lmo_ce`, `A_ce = {0, e₀, e₁}` (`D_A = √2`),
`xNeg1_ce = e₁`, `x₀_ce = e₀`, `xStar = 0`, `L₀ = localLipEst f_ce gradf_ce e₁ e₀ = 2`,
`L = 4`, and `η = 3 / 2` jointly satisfy every explicit hypothesis of Corollary 1, yet
`\min_{k ≤ t} ⟪gradf_ce x_k, d_k⟫` fails to be `O(1 / √t)` and exceeds `C / √t` at arbitrarily
large `t ≥ goodSigIndex ... 0`. -/
theorem cor_nonconvex_counterexample :
    TauCeti.HasLipschitzGrad 4 f_ce gradf_ce ∧
    IsCompact A_ce ∧
    (∀ x ∈ A_ce, ∀ y ∈ A_ce, ‖x - y‖ ≤ Real.sqrt 2) ∧
    IsAdmissibleDamping rSeq_ce ∧
    (∀ t x, lmo_ce t x ∈ A_ce ∧ IsMinOn (fun u ↦ ⟪gradf_ce x, u⟫) A_ce (lmo_ce t x)) ∧
    xNeg1_ce ∈ A_ce ∧
    x₀_ce ∈ A_ce ∧
    IsMinOn (fun v ↦ ⟪gradf_ce xNeg1_ce, v⟫) A_ce x₀_ce ∧
    localLipEst f_ce gradf_ce xNeg1_ce x₀_ce = 2 ∧
    IsAdmissibleSubroutine f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2
      (convexHull ℝ A_ce) (Real.sqrt 2) 0 ∧
    x₀_ce ∈ convexHull ℝ A_ce ∧
    (0 : E₂) ∈ convexHull ℝ A_ce ∧
    (∀ x ∈ convexHull ℝ A_ce, f_ce 0 ≤ f_ce x) ∧
    (0 : ℝ) < 2 ∧ (2 : ℝ) ≤ 4 ∧ (1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2 ∧
    ¬ ((fun t : ℕ ↦ ((Finset.range (t + 1)).image
        (fun k ↦ ⟪gradf_ce (acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k),
          acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k⟫)).min' (by simp))
      =O[Filter.atTop] (fun t : ℕ ↦ 1 / Real.sqrt (t : ℝ))) ∧
    (∀ C : ℝ,
      ∃ t ≥ goodSigIndex f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 (3 / 2) 0,
        C / Real.sqrt (t : ℝ) <
          ((Finset.range (t + 1)).image
            (fun k ↦ ⟪gradf_ce (acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k),
              acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k⟫)).min'
            (by simp)) := by
  have hxNeg1 : xNeg1_ce ∈ A_ce := by simp [xNeg1_ce, A_ce]
  have hx₀ : x₀_ce ∈ A_ce := by simp [x₀_ce, A_ce]
  have hx₀_conv : x₀_ce ∈ convexHull ℝ A_ce := subset_convexHull ℝ A_ce hx₀
  have h0_conv : (0 : E₂) ∈ convexHull ℝ A_ce := subset_convexHull ℝ A_ce (by simp [A_ce])
  refine ⟨hasLipschitzGrad_four_f_ce, A_ce_finite.isCompact, A_ce_diam_le,
    isAdmissibleDamping_rSeq_ce, lmo_ce_spec, hxNeg1, hx₀, x₀_ce_isMin_gradf_ce,
    localLipEst_ce_init, sparseCfwSubroutine_isAdmissible, hx₀_conv, h0_conv, f_ce_zero_isMin,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro hbigO
    rw [Asymptotics.isBigO_iff] at hbigO
    obtain ⟨c, hc⟩ := hbigO
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hc
    obtain ⟨m, hm⟩ := exists_nat_gt (max c (T : ℝ))
    have hTm : T ≤ 64 ^ m :=
      ((show T < m by exact_mod_cast (le_max_right c _).trans_lt hm).le).trans
        (Nat.lt_pow_self (by norm_num : 1 < 64)).le
    have hbound := hT (64 ^ m) hTm
    have hm_nn : 0 ≤ ((Finset.range (64 ^ m + 1)).image
        (fun k ↦ ⟪gradf_ce (acFwX f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k),
          acFwDir f_ce gradf_ce rSeq_ce sparseCfwSubroutine lmo_ce x₀_ce 2 k⟫)).min'
          (by simp) := by
      rw [min_stationarity_sparse_pow64]; positivity
    rw [Real.norm_of_nonneg hm_nn, Real.norm_of_nonneg (by positivity),
      min_stationarity_sparse_pow64, inv_sqrt_pow64] at hbound
    have hpow2 : (2 : ℝ) ^ m ≤ c := by
      have hdiv := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 8 : ℝ) ^ m)).mpr hbound
      rwa [show (1 / 4 : ℝ) ^ m / (1 / 8 : ℝ) ^ m = (2 : ℝ) ^ m by rw [← div_pow]; norm_num]
        at hdiv
    have h2m_gt : c < (2 : ℝ) ^ m :=
      ((le_max_left _ _).trans_lt hm).trans
        (by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2))
    linarith
  · intro C
    obtain ⟨m, hm⟩ := exists_nat_gt (max C 1)
    refine ⟨64 ^ m, by rw [goodSigIndex_sparse_zero]; exact Nat.one_le_pow m 64 (by norm_num), ?_⟩
    rw [min_stationarity_sparse_pow64]
    have hC_lt : C < (2 : ℝ) ^ m :=
      ((le_max_left C 1).trans_lt hm).trans
        (by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2))
    have hrew : C / Real.sqrt (((64 ^ m : ℕ) : ℝ)) = C * (1 / 8 : ℝ) ^ m := by
      rw [div_eq_mul_one_div, inv_sqrt_pow64]
    have hrew2 : (2 : ℝ) ^ m * (1 / 8 : ℝ) ^ m = (1 / 4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    rw [hrew, ← hrew2]; exact mul_lt_mul_of_pos_right hC_lt (by positivity)

end Corollary1Counterexample

end Papers.arxiv_2605_15512
