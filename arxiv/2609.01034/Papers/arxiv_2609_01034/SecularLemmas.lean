module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, "The Multiple Timescales
   of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow",
   arXiv:2609.01034 (v1), https://arxiv.org/abs/2609.01034. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Sequences

/-!
# Secular Difference Equations and Periodic/Ergodic Time-Averaging

This module develops the discrete non-secularity difference equations, periodic primitive
characterizations, and long-time ergodic averaging tools used in the multiscale perturbative
derivation of the central flow at the edge of stability.

## Main definitions

* `Papers.arxiv_2609_01034.discreteDiff`: discrete forward difference operator
  `(Δφ)(t₁) = φ(t₁ + 1) - φ(t₁)`.
* `Papers.arxiv_2609_01034.secularSolution`: general solution family of the forced secular
  difference equation `Δφ(t₁) + 2 φ(t₁) = α + β (-1)^{t₁} + γ(t₁)`.
* `Papers.arxiv_2609_01034.periodAverage`: single-period time average
  `T⁻¹ • ∫ t in 0..T, φ t`.
* `Papers.arxiv_2609_01034.HasErgodicAverage` and
  `Papers.arxiv_2609_01034.ergodicAverage`: long-time Cesàro integral average as `T → +∞`.

## Source correspondence (`arXiv:2609.01034v1`)

* Discrete drift non-secularity (`eq_zero_of_discreteDiff_eq_const_of_isBounded`,
  `eq_zero_of_tendsto_discreteDiff_of_isBounded`,
  `eq_zero_of_discreteDiff_eq_const_add_alternating_of_isBounded`): Sections 4.2, 5, 6, and
  Appendices A–C (`notes.tex`, lines 365–379, 689–695, 926–933).
* Lemma 4.2 (`notes.tex`, lines 342--357): `secular_iff`,
  `exists_isBounded_secular_iff`, `beta_eq_zero_of_isBounded_secular`.
* Lemma C.1 (`notes.tex`, lines 886--918): `secular_general_iff`,
  `exists_isBounded_secular_general_iff`, `beta_eq_zero_of_isBounded_secular_general`, and the
  inner-product vector extension `beta_eq_zero_of_isBounded_secular_euclidean`.
* Lemma A.1 (`notes.tex`, lines 709--740):
  `periodic_exists_isBounded_primitive_iff`,
  `periodAverage_eq_zero_of_hasDerivAt_of_isBounded`, `periodAverage_deriv_eq_zero_of_periodic`.
* Long-time ergodic averaging and compactness extraction (`notes.tex`, lines 965–977):
  `hasErgodicAverage_of_periodic`, `hasErgodicAverage_deriv_zero_of_isBounded`,
  `ContinuousLinearMap.hasErgodicAverage_comp`,
  `exists_seq_tendsto_cesaro_integral_of_isBounded`,
  `exists_seq_tendsto_cesaro_integral_mem_of_isBounded`.

## Axioms

All declarations in this module are proved strictly from standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology MeasureTheory
open scoped RealInnerProductSpace

/-! ### Discrete forward difference operator and non-secularity drift lemmas -/

/-- Discrete forward difference operator `(Δφ)(t₁) = φ(t₁ + 1) - φ(t₁)` on sequences valued in
an additive commutative group. -/
def discreteDiff {E : Type*} [AddCommGroup E] (φ : ℕ → E) (t₁ : ℕ) : E :=
  φ (t₁ + 1) - φ t₁

/-- Unapplied definitional unfolding of `discreteDiff`. -/
theorem discreteDiff_def {E : Type*} [AddCommGroup E] (φ : ℕ → E) :
    discreteDiff φ = fun t₁ ↦ φ (t₁ + 1) - φ t₁ := by
  rfl

/-- Evaluation formula for the discrete forward difference operator `discreteDiff`. -/
@[simp]
theorem discreteDiff_apply {E : Type*} [AddCommGroup E] (φ : ℕ → E) (t₁ : ℕ) :
    discreteDiff φ t₁ = φ (t₁ + 1) - φ t₁ := by
  rfl

/-- Additivity of the discrete forward difference operator `discreteDiff`. -/
theorem discreteDiff_add {E : Type*} [AddCommGroup E] (φ ψ : ℕ → E) (t₁ : ℕ) :
    discreteDiff (fun k ↦ φ k + ψ k) t₁ = discreteDiff φ t₁ + discreteDiff ψ t₁ := by
  simp only [discreteDiff_apply]
  abel

/-- Subtraction linearity of the discrete forward difference operator `discreteDiff`. -/
theorem discreteDiff_sub {E : Type*} [AddCommGroup E] (φ ψ : ℕ → E) (t₁ : ℕ) :
    discreteDiff (fun k ↦ φ k - ψ k) t₁ = discreteDiff φ t₁ - discreteDiff ψ t₁ := by
  simp only [discreteDiff_apply]
  abel

/-- Scalar-multiplication linearity of the discrete forward difference operator `discreteDiff`. -/
theorem discreteDiff_smul {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (c : R) (φ : ℕ → E) (t₁ : ℕ) :
    discreteDiff (fun k ↦ c • φ k) t₁ = c • discreteDiff φ t₁ := by
  simp [smul_sub]

/-- The discrete forward difference of a constant sequence vanishes identically. -/
theorem discreteDiff_const {E : Type*} [AddCommGroup E] (c : E) (t₁ : ℕ) :
    discreteDiff (fun _ ↦ c) t₁ = 0 := by
  simp

/-- Telescoping sum identity `∑_{k < n} (Δφ)(k) = φ(n) - φ(0)`. -/
theorem sum_range_discreteDiff {E : Type*} [AddCommGroup E] (φ : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.range n, discreteDiff φ k = φ n - φ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, discreteDiff_apply]
    abel

/-- Alternating-sign multiplier identity relating `(Δ + 2)((-1)^k A_k)` to `-(-1)^k (ΔA)(k)`. -/
theorem discreteDiff_alternating_mul (A : ℕ → ℝ) (t₁ : ℕ) :
    discreteDiff (fun k ↦ (-1 : ℝ) ^ k * A k) t₁ + 2 * ((-1 : ℝ) ^ t₁ * A t₁) =
      -((-1 : ℝ) ^ t₁) * discreteDiff A t₁ := by
  simp only [discreteDiff_apply, pow_succ]
  ring

/-- If a bounded sequence in a real normed space has forward differences converging to `L`, then
the limiting drift `L` must vanish. -/
theorem eq_zero_of_tendsto_discreteDiff_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℕ → E} {L : E}
    (hlim : Tendsto (discreteDiff φ) atTop (𝓝 L))
    (hbdd : Bornology.IsBounded (Set.range φ)) : L = 0 := by
  have hces : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (φ n - φ 0)) atTop (𝓝 L) := by
    have h := hlim.cesaro_smul
    simpa only [sum_range_discreteDiff] using h
  obtain ⟨M, hM⟩ := (hbdd.sub hbdd).exists_pos_norm_le
  have hzero : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (φ n - φ 0)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (n : ℝ)⁻¹ * M) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      exact hM.2 (φ n - φ 0) ⟨φ n, Set.mem_range_self n, φ 0, Set.mem_range_self 0, rfl⟩
    · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const M
  exact tendsto_nhds_unique hces hzero

/-- If a bounded sequence in a real normed space has constant forward difference `c`, then
`c = 0`. -/
theorem eq_zero_of_discreteDiff_eq_const_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℕ → E} {c : E}
    (hdiff : ∀ t₁ : ℕ, discreteDiff φ t₁ = c)
    (hbdd : Bornology.IsBounded (Set.range φ)) : c = 0 := by
  refine eq_zero_of_tendsto_discreteDiff_of_isBounded ?_ hbdd
  rw [funext hdiff]
  exact tendsto_const_nhds

/-- If a sequence has vanishing forward differences, it is constant and equal to its initial
value. -/
theorem apply_eq_zero_of_discreteDiff_eq_zero {E : Type*} [AddCommGroup E] {φ : ℕ → E}
    (hdiff : ∀ t₁ : ℕ, discreteDiff φ t₁ = 0) (t₁ : ℕ) : φ t₁ = φ 0 := by
  have hsum := sum_range_discreteDiff φ t₁
  simp only [hdiff, Finset.sum_const_zero] at hsum
  exact sub_eq_zero.mp hsum.symm

/-- If a bounded sequence in a real normed space has constant forward difference `c`, then
`c = 0` and the sequence is constant. -/
theorem eq_zero_and_const_of_discreteDiff_eq_const_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℕ → E} {c : E}
    (hdiff : ∀ t₁ : ℕ, discreteDiff φ t₁ = c)
    (hbdd : Bornology.IsBounded (Set.range φ)) :
    c = 0 ∧ ∀ t₁ : ℕ, φ t₁ = φ 0 := by
  have hc : c = 0 := eq_zero_of_discreteDiff_eq_const_of_isBounded hdiff hbdd
  exact ⟨hc, apply_eq_zero_of_discreteDiff_eq_zero (fun t₁ ↦ (hdiff t₁).trans hc)⟩

private theorem sum_range_neg_one_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k = (1 - (-1 : ℝ) ^ n) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- Explicit formula and boundedness for solutions of the purely alternating difference equation
`Δφ(t₁) = (-1)^{t₁} • d`. -/
theorem isBounded_of_discreteDiff_eq_alternating {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℕ → E} {d : E}
    (hdiff : ∀ t₁ : ℕ, discreteDiff φ t₁ = (-1 : ℝ) ^ t₁ • d) :
    (∀ t₁ : ℕ, φ t₁ = φ 0 + ((1 - (-1 : ℝ) ^ t₁) / 2) • d) ∧
      Bornology.IsBounded (Set.range φ) := by
  have hform : ∀ t₁ : ℕ, φ t₁ = φ 0 + ((1 - (-1 : ℝ) ^ t₁) / 2) • d := by
    intro t₁
    have htel := sum_range_discreteDiff φ t₁
    have hsum : ∑ k ∈ Finset.range t₁, discreteDiff φ k = ((1 - (-1 : ℝ) ^ t₁) / 2) • d := by
      simp_rw [hdiff, ← Finset.sum_smul, sum_range_neg_one_pow]
    rw [hsum] at htel
    exact eq_add_of_sub_eq' htel.symm
  refine ⟨hform, Metric.isBounded_range_iff.mpr ⟨‖d‖ + ‖d‖, fun m n ↦ ?_⟩⟩
  rw [dist_eq_norm, hform m, hform n]
  have hsub : φ 0 + ((1 - (-1 : ℝ) ^ m) / 2) • d - (φ 0 + ((1 - (-1 : ℝ) ^ n) / 2) • d) =
      (((1 - (-1 : ℝ) ^ m) / 2) • d) - (((1 - (-1 : ℝ) ^ n) / 2) • d) := by abel
  rw [hsub]
  have hcoeff : ∀ k : ℕ, |(1 - (-1 : ℝ) ^ k) / 2| ≤ 1 := by
    intro k
    have hk : |(-1 : ℝ) ^ k| = 1 := by simp
    have hle : |1 - (-1 : ℝ) ^ k| ≤ 2 := by
      calc |1 - (-1 : ℝ) ^ k| ≤ |(1 : ℝ)| + |(-1 : ℝ) ^ k| := abs_sub _ _
        _ = 2 := by norm_num [hk]
    linarith [abs_div (1 - (-1 : ℝ) ^ k) (2 : ℝ)]
  calc ‖((1 - (-1 : ℝ) ^ m) / 2) • d - ((1 - (-1 : ℝ) ^ n) / 2) • d‖
      ≤ ‖((1 - (-1 : ℝ) ^ m) / 2) • d‖ + ‖((1 - (-1 : ℝ) ^ n) / 2) • d‖ := norm_sub_le _ _
    _ = |(1 - (-1 : ℝ) ^ m) / 2| * ‖d‖ + |(1 - (-1 : ℝ) ^ n) / 2| * ‖d‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖d‖ + 1 * ‖d‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hcoeff m) (norm_nonneg d))
            (mul_le_mul_of_nonneg_right (hcoeff n) (norm_nonneg d))
    _ = ‖d‖ + ‖d‖ := by ring

/-- If a bounded sequence satisfies `Δφ(t₁) - (-1)^{t₁} • d → c` as `t₁ → +∞`, then the secular
drift `c` vanishes. -/
theorem eq_zero_of_tendsto_discreteDiff_sub_alternating_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℕ → E} {c d : E}
    (hlim : Tendsto (fun t₁ : ℕ ↦ discreteDiff φ t₁ - (-1 : ℝ) ^ t₁ • d) atTop (𝓝 c))
    (hbdd : Bornology.IsBounded (Set.range φ)) : c = 0 := by
  let ψ : ℕ → E := fun t₁ ↦ ((1 - (-1 : ℝ) ^ t₁) / 2) • d
  have hψ_diff : ∀ t₁ : ℕ, discreteDiff ψ t₁ = (-1 : ℝ) ^ t₁ • d := by
    intro t₁
    simp only [ψ, discreteDiff_apply, ← sub_smul, pow_succ]
    congr 1
    ring
  have hψ_bdd : Bornology.IsBounded (Set.range ψ) :=
    (isBounded_of_discreteDiff_eq_alternating hψ_diff).2
  have hsub_bdd : Bornology.IsBounded (Set.range (fun t₁ ↦ φ t₁ - ψ t₁)) := by
    refine (hbdd.sub hψ_bdd).subset ?_
    rintro _ ⟨t₁, rfl⟩
    exact ⟨φ t₁, Set.mem_range_self t₁, ψ t₁, Set.mem_range_self t₁, rfl⟩
  refine eq_zero_of_tendsto_discreteDiff_of_isBounded (φ := fun t₁ ↦ φ t₁ - ψ t₁) ?_ hsub_bdd
  have heq : discreteDiff (fun t₁ ↦ φ t₁ - ψ t₁) =
      fun t₁ ↦ discreteDiff φ t₁ - (-1 : ℝ) ^ t₁ • d := by
    ext t₁
    rw [discreteDiff_sub, hψ_diff]
  rw [heq]
  exact hlim

/-- If a bounded sequence satisfies `Δφ(t₁) = c + (-1)^{t₁} • d`, then `c = 0`. -/
theorem eq_zero_of_discreteDiff_eq_const_add_alternating_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℕ → E} {c d : E}
    (hdiff : ∀ t₁ : ℕ, discreteDiff φ t₁ = c + (-1 : ℝ) ^ t₁ • d)
    (hbdd : Bornology.IsBounded (Set.range φ)) : c = 0 := by
  refine eq_zero_of_tendsto_discreteDiff_sub_alternating_of_isBounded (d := d) ?_ hbdd
  have heq : (fun t₁ : ℕ ↦ discreteDiff φ t₁ - (-1 : ℝ) ^ t₁ • d) = fun _ ↦ c := by
    ext t₁
    rw [hdiff t₁, add_sub_cancel_right]
  rw [heq]
  exact tendsto_const_nhds

/-! ### Forced secular difference equations `(Δ + 2)φ = α + β (-1)^{t₁} + γ(t₁)` -/

/-- Explicit solution profile of the forced secular difference equation
`Δφ(t₁) + 2 φ(t₁) = α + β (-1)^{t₁} + γ(t₁)` indexed by the homogeneous parameter `a : ℝ`. -/
noncomputable def secularSolution (α β a : ℝ) (γ : ℕ → ℝ) (t₁ : ℕ) : ℝ :=
  α / 2 + a * (-1 : ℝ) ^ t₁ - β * (t₁ : ℝ) * (-1 : ℝ) ^ t₁ -
    ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s

/-- Unapplied definitional unfolding of `secularSolution`. -/
theorem secularSolution_def (α β a : ℝ) (γ : ℕ → ℝ) :
    secularSolution α β a γ = fun (t₁ : ℕ) ↦
      α / 2 + a * (-1 : ℝ) ^ t₁ - β * (t₁ : ℝ) * (-1 : ℝ) ^ t₁ -
        ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s := by
  rfl

/-- Pointwise evaluation formula for `secularSolution`. -/
@[simp]
theorem secularSolution_apply (α β a : ℝ) (γ : ℕ → ℝ) (t₁ : ℕ) :
    secularSolution α β a γ t₁ =
      α / 2 + a * (-1 : ℝ) ^ t₁ - β * (t₁ : ℝ) * (-1 : ℝ) ^ t₁ -
        ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s := by
  rfl

private theorem neg_one_pow_mul_self (n : ℕ) :
    (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Complete characterization of all solutions to the forced difference equation
`Δφ(t₁) + 2 φ(t₁) = α + β (-1)^{t₁} + γ(t₁)`. -/
theorem secular_general_iff {φ γ : ℕ → ℝ} {α β : ℝ} :
    (∀ t₁ : ℕ, discreteDiff φ t₁ + 2 * φ t₁ = α + β * (-1 : ℝ) ^ t₁ + γ t₁) ↔
      ∃ a : ℝ, ∀ t₁ : ℕ, φ t₁ = secularSolution α β a γ t₁ := by
  constructor
  · intro hφ
    let A : ℕ → ℝ := fun t₁ ↦ (-1 : ℝ) ^ t₁ * φ t₁
    have hφA : ∀ t₁ : ℕ, φ t₁ = (-1 : ℝ) ^ t₁ * A t₁ := by
      intro t₁
      dsimp only [A]
      rw [← mul_assoc, neg_one_pow_mul_self, one_mul]
    have hAdiff : ∀ t₁ : ℕ, discreteDiff A t₁ = -α * (-1 : ℝ) ^ t₁ - β - (-1 : ℝ) ^ t₁ * γ t₁ := by
      intro t₁
      have hmul := discreteDiff_alternating_mul A t₁
      simp_rw [← hφA] at hmul
      have heq : -((-1 : ℝ) ^ t₁) * discreteDiff A t₁ = α + β * (-1 : ℝ) ^ t₁ + γ t₁ :=
        hmul.symm.trans (hφ t₁)
      calc discreteDiff A t₁
          = (-((-1 : ℝ) ^ t₁)) * (-((-1 : ℝ) ^ t₁) * discreteDiff A t₁) := by
              rw [← mul_assoc, neg_mul_neg, neg_one_pow_mul_self, one_mul]
        _ = (-((-1 : ℝ) ^ t₁)) * (α + β * (-1 : ℝ) ^ t₁ + γ t₁) := by rw [heq]
        _ = -α * (-1 : ℝ) ^ t₁ - β * ((-1 : ℝ) ^ t₁ * (-1 : ℝ) ^ t₁) -
              (-1 : ℝ) ^ t₁ * γ t₁ := by
              ring
        _ = -α * (-1 : ℝ) ^ t₁ - β - (-1 : ℝ) ^ t₁ * γ t₁ := by
              rw [neg_one_pow_mul_self, mul_one]
    refine ⟨φ 0 - α / 2, fun t₁ ↦ ?_⟩
    have htel := sum_range_discreteDiff A t₁
    have hsum : ∑ s ∈ Finset.range t₁, discreteDiff A s =
        -α * ((1 - (-1 : ℝ) ^ t₁) / 2) - β * (t₁ : ℝ) -
          ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ s * γ s := by
      simp_rw [hAdiff, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_range_neg_one_pow,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have hAt : A t₁ = (φ 0 - α / 2) + (α / 2) * (-1 : ℝ) ^ t₁ - β * (t₁ : ℝ) -
        ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ s * γ s := by
      have hA0 : A 0 = φ 0 := by simp [A]
      linarith
    rw [hφA t₁, hAt, secularSolution_apply]
    have hγsum : (-1 : ℝ) ^ t₁ * ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ s * γ s =
        ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_assoc, ← pow_add]
    have hexpand : (-1 : ℝ) ^ t₁ *
          ((φ 0 - α / 2) + α / 2 * (-1 : ℝ) ^ t₁ - β * (t₁ : ℝ) -
            ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ s * γ s) =
        α / 2 * ((-1 : ℝ) ^ t₁ * (-1 : ℝ) ^ t₁) + (φ 0 - α / 2) * (-1 : ℝ) ^ t₁ -
          β * (t₁ : ℝ) * (-1 : ℝ) ^ t₁ -
          (-1 : ℝ) ^ t₁ * ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ s * γ s := by
      ring
    rw [hexpand, neg_one_pow_mul_self, mul_one, hγsum]
  · rintro ⟨a, ha⟩ t₁
    rw [discreteDiff_apply, ha (t₁ + 1), ha t₁]
    simp only [secularSolution_apply, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hsum : ∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + 1 + s) * γ s =
        -(∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hexp : t₁ + 1 + s = (t₁ + s) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    have hdiag : (-1 : ℝ) ^ (t₁ + 1 + t₁) = -1 := by
      have hexp : t₁ + 1 + t₁ = 2 * t₁ + 1 := by omega
      rw [hexp, pow_succ, pow_mul]
      norm_num
    rw [hsum, hdiag, pow_succ]
    ring

private theorem abs_sum_alternating_le_tsum {γ : ℕ → ℝ}
    (hγ : Summable (fun t₁ : ℕ ↦ |γ t₁|)) (t₁ : ℕ) :
    |∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s| ≤ ∑' s : ℕ, |γ s| := by
  calc |∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s|
      ≤ ∑ s ∈ Finset.range t₁, |(-1 : ℝ) ^ (t₁ + s) * γ s| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ Finset.range t₁, |γ s| := by simp [abs_mul]
    _ ≤ ∑' s : ℕ, |γ s| := hγ.sum_le_tsum (Finset.range t₁) (fun s _ ↦ abs_nonneg _)

/-- Any bounded solution of `Δφ(t₁) + 2 φ(t₁) = α + β (-1)^{t₁} + γ(t₁)` with absolutely
summable forcing `γ` forces the resonant coefficient `β` to vanish. -/
theorem beta_eq_zero_of_isBounded_secular_general {φ γ : ℕ → ℝ} {α β : ℝ}
    (hγ : Summable (fun t₁ : ℕ ↦ |γ t₁|))
    (hφ : ∀ t₁ : ℕ, discreteDiff φ t₁ + 2 * φ t₁ = α + β * (-1 : ℝ) ^ t₁ + γ t₁)
    (hbdd : Bornology.IsBounded (Set.range φ)) : β = 0 := by
  obtain ⟨a, ha⟩ := secular_general_iff.mp hφ
  obtain ⟨M, hM⟩ := hbdd.exists_norm_le
  by_contra hβ
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  let C : ℝ := |α / 2| + |a| + (∑' s : ℕ, |γ s|) + M
  obtain ⟨t₁, ht₁⟩ := exists_nat_gt (C / |β|)
  have hgt : C < |β| * (t₁ : ℝ) := (div_lt_iff₀' hβpos).mp ht₁
  have hφt : |φ t₁| ≤ M := by
    simpa [Real.norm_eq_abs] using hM (φ t₁) (Set.mem_range_self t₁)
  have hterm : β * (t₁ : ℝ) * (-1 : ℝ) ^ t₁ =
      (α / 2 + a * (-1 : ℝ) ^ t₁) -
        ((∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s) + φ t₁) := by
    have ht := ha t₁
    rw [secularSolution_apply] at ht
    linarith
  have habs_term : |β * (t₁ : ℝ) * (-1 : ℝ) ^ t₁| = |β| * (t₁ : ℝ) := by
    rw [abs_mul, abs_mul]
    simp [Nat.abs_cast]
  have hle : |β| * (t₁ : ℝ) ≤ C := by
    rw [← habs_term, hterm]
    have h1 : |α / 2 + a * (-1 : ℝ) ^ t₁| ≤ |α / 2| + |a| := by
      calc |α / 2 + a * (-1 : ℝ) ^ t₁|
          ≤ |α / 2| + |a * (-1 : ℝ) ^ t₁| := abs_add_le _ _
        _ = |α / 2| + |a| := by simp [abs_mul]
    have h2 : |(∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s) + φ t₁| ≤
        (∑' s : ℕ, |γ s|) + M :=
      (abs_add_le _ _).trans (add_le_add (abs_sum_alternating_le_tsum hγ t₁) hφt)
    calc |(α / 2 + a * (-1 : ℝ) ^ t₁) -
            ((∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s) + φ t₁)|
        ≤ |α / 2 + a * (-1 : ℝ) ^ t₁| +
            |(∑ s ∈ Finset.range t₁, (-1 : ℝ) ^ (t₁ + s) * γ s) + φ t₁| := abs_sub _ _
      _ ≤ (|α / 2| + |a|) + ((∑' s : ℕ, |γ s|) + M) := add_le_add h1 h2
      _ = C := by ring
  linarith

/-- With absolutely summable forcing `γ`, the difference equation
`Δφ(t₁) + 2 φ(t₁) = α + β (-1)^{t₁} + γ(t₁)` admits a bounded solution if and only if `β = 0`. -/
theorem exists_isBounded_secular_general_iff {γ : ℕ → ℝ} {α β : ℝ}
    (hγ : Summable (fun t₁ : ℕ ↦ |γ t₁|)) :
    (∃ φ : ℕ → ℝ,
      (∀ t₁ : ℕ, discreteDiff φ t₁ + 2 * φ t₁ = α + β * (-1 : ℝ) ^ t₁ + γ t₁) ∧
        Bornology.IsBounded (Set.range φ)) ↔ β = 0 := by
  constructor
  · rintro ⟨φ, hφ, hbdd⟩
    exact beta_eq_zero_of_isBounded_secular_general hγ hφ hbdd
  · rintro rfl
    refine ⟨secularSolution α 0 0 γ, secular_general_iff.mpr ⟨0, fun _ ↦ rfl⟩, ?_⟩
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|α / 2| + ∑' s : ℕ, |γ s|, ?_⟩
    rintro _ ⟨t₁, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, secularSolution_apply,
      zero_mul, sub_zero, add_zero]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sum_alternating_le_tsum hγ t₁))

/-- Complete characterization of all solutions to the unforced-decay secular difference equation
`Δφ(t₁) + 2 φ(t₁) = α + β (-1)^{t₁}`. -/
theorem secular_iff {φ : ℕ → ℝ} {α β : ℝ} :
    (∀ t₁ : ℕ, discreteDiff φ t₁ + 2 * φ t₁ = α + β * (-1 : ℝ) ^ t₁) ↔
      ∃ a : ℝ, ∀ t₁ : ℕ, φ t₁ = α / 2 + a * (-1 : ℝ) ^ t₁ - β * (t₁ : ℝ) * (-1 : ℝ) ^ t₁ := by
  have h := secular_general_iff (φ := φ) (γ := fun _ ↦ 0) (α := α) (β := β)
  simpa [secularSolution_apply] using h

/-- Any bounded solution of `Δφ(t₁) + 2 φ(t₁) = α + β (-1)^{t₁}` forces `β = 0`. -/
theorem beta_eq_zero_of_isBounded_secular {φ : ℕ → ℝ} {α β : ℝ}
    (hφ : ∀ t₁ : ℕ, discreteDiff φ t₁ + 2 * φ t₁ = α + β * (-1 : ℝ) ^ t₁)
    (hbdd : Bornology.IsBounded (Set.range φ)) : β = 0 := by
  refine beta_eq_zero_of_isBounded_secular_general (γ := fun _ ↦ 0) (α := α) ?_ ?_ hbdd
  · simp
  · intro t₁
    simpa using hφ t₁

/-- The difference equation `Δφ(t₁) + 2 φ(t₁) = α + β (-1)^{t₁}` admits a bounded solution if
and only if `β = 0`. -/
theorem exists_isBounded_secular_iff {α β : ℝ} :
    (∃ φ : ℕ → ℝ,
      (∀ t₁ : ℕ, discreteDiff φ t₁ + 2 * φ t₁ = α + β * (-1 : ℝ) ^ t₁) ∧
        Bornology.IsBounded (Set.range φ)) ↔ β = 0 := by
  have h := exists_isBounded_secular_general_iff (γ := fun _ ↦ 0) (α := α) (β := β)
    (by simp)
  simpa using h

/-- Vector-valued non-secularity in a real inner product space: any bounded solution of
`Δφ(t₁) + 2 • φ(t₁) = α + (-1)^{t₁} • β + γ(t₁)` with `∑ ‖γ(t₁)‖ < +∞` satisfies `β = 0`. -/
theorem beta_eq_zero_of_isBounded_secular_euclidean {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {φ γ : ℕ → E} {α β : E}
    (hγ : Summable (fun t₁ : ℕ ↦ ‖γ t₁‖))
    (hφ : ∀ t₁ : ℕ, discreteDiff φ t₁ + (2 : ℝ) • φ t₁ = α + (-1 : ℝ) ^ t₁ • β + γ t₁)
    (hbdd : Bornology.IsBounded (Set.range φ)) : β = 0 := by
  let φ_β : ℕ → ℝ := fun t₁ ↦ ⟪φ t₁, β⟫
  let γ_β : ℕ → ℝ := fun t₁ ↦ ⟪γ t₁, β⟫
  have hγ_β : Summable (fun t₁ : ℕ ↦ |γ_β t₁|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun t₁ ↦ abs_real_inner_le_norm (γ t₁) β) (hγ.mul_right ‖β‖)
  have hφ_β : ∀ t₁ : ℕ,
      discreteDiff φ_β t₁ + 2 * φ_β t₁ = ⟪α, β⟫ + ⟪β, β⟫ * (-1 : ℝ) ^ t₁ + γ_β t₁ := by
    intro t₁
    have ht := congrArg (fun v : E ↦ ⟪v, β⟫) (hφ t₁)
    simp only [discreteDiff_apply, inner_add_left, inner_sub_left, real_inner_smul_left, φ_β,
      γ_β] at ht ⊢
    linarith
  have hbdd_β : Bornology.IsBounded (Set.range φ_β) := by
    obtain ⟨M, hM⟩ := hbdd.exists_norm_le
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max M 0 * ‖β‖, ?_⟩
    rintro _ ⟨t₁, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, φ_β]
    calc |⟪φ t₁, β⟫| ≤ ‖φ t₁‖ * ‖β‖ := abs_real_inner_le_norm (φ t₁) β
      _ ≤ max M 0 * ‖β‖ :=
          mul_le_mul_of_nonneg_right
            ((hM (φ t₁) (Set.mem_range_self t₁)).trans (le_max_left M 0)) (norm_nonneg β)
  have hββ : ⟪β, β⟫ = 0 := beta_eq_zero_of_isBounded_secular_general hγ_β hφ_β hbdd_β
  exact inner_self_eq_zero.mp hββ

/-! ### Period time-averaging, periodic primitives, and long-time ergodic averages -/

/-- Time average `T⁻¹ • ∫ t in 0..T, φ t` of a function `φ : ℝ → E` over `[0, T]`. -/
noncomputable def periodAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (φ : ℝ → E) : E :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, φ t

/-- Unapplied definitional unfolding of `periodAverage`. -/
theorem periodAverage_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) :
    periodAverage (E := E) T = fun φ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, φ t := by
  rfl

/-- Evaluation formula for `periodAverage`. -/
@[simp]
theorem periodAverage_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (φ : ℝ → E) :
    periodAverage T φ = T⁻¹ • ∫ t in (0 : ℝ)..T, φ t := by
  rfl

/-- Additivity of `periodAverage` on interval-integrable functions. -/
theorem periodAverage_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {φ ψ : ℝ → E}
    (hφ : IntervalIntegrable φ volume 0 T) (hψ : IntervalIntegrable ψ volume 0 T) :
    periodAverage T (fun t ↦ φ t + ψ t) = periodAverage T φ + periodAverage T ψ := by
  rw [periodAverage_apply, intervalIntegral.integral_add hφ hψ, smul_add]
  rfl

/-- Subtraction linearity of `periodAverage` on interval-integrable functions. -/
theorem periodAverage_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {φ ψ : ℝ → E}
    (hφ : IntervalIntegrable φ volume 0 T) (hψ : IntervalIntegrable ψ volume 0 T) :
    periodAverage T (fun t ↦ φ t - ψ t) = periodAverage T φ - periodAverage T ψ := by
  rw [periodAverage_apply, intervalIntegral.integral_sub hφ hψ, smul_sub]
  rfl

/-- Real scalar-multiplication linearity of `periodAverage`. -/
theorem periodAverage_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T c : ℝ) (φ : ℝ → E) :
    periodAverage T (fun t ↦ c • φ t) = c • periodAverage T φ := by
  rw [periodAverage_apply, intervalIntegral.integral_smul, smul_comm]
  rfl

/-- Time average of a constant vector over `[0, T]` with `0 < T`. -/
theorem periodAverage_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 < T) (c : E) :
    periodAverage T (fun _ ↦ c) = c := by
  rw [periodAverage_apply, intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ hT.ne', one_smul]

/-- If `K ⊆ E` is closed and convex and `φ(t) ∈ K` on `[0, T]` with `0 < T`, then
`periodAverage T φ ∈ K`. -/
theorem periodAverage_mem_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} {T : ℝ} {φ : ℝ → E}
    (hK_conv : Convex ℝ K) (hK_closed : IsClosed K) (hT : 0 < T)
    (hcont : ContinuousOn φ (Set.Icc 0 T)) (hmem : ∀ t ∈ Set.Icc 0 T, φ t ∈ K) :
    periodAverage T φ ∈ K := by
  have h0 : volume (Set.Ioc 0 T) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hfin : volume (Set.Ioc 0 T) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn φ (Set.Ioc 0 T) volume :=
    (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), φ t ∈ K := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht ↦ hmem t (Set.Ioc_subset_Icc_self ht)
  have havg := hK_conv.set_average_mem hK_closed h0 hfin hae hint
  rw [MeasureTheory.setAverage_eq, Measure.real_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal hT.le, ← intervalIntegral.integral_of_le hT.le] at havg
  exact havg

/-- Predicate asserting that `φ : ℝ → E` has long-time Cesàro integral average `m` as `T → +∞`. -/
def HasErgodicAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (m : E) : Prop :=
  Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, φ t) atTop (𝓝 m)

/-- Unapplied definitional unfolding of `HasErgodicAverage`. -/
theorem HasErgodicAverage_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasErgodicAverage (E := E) =
      fun φ m ↦ Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, φ t) atTop (𝓝 m) := by
  rfl

/-- Equivalence unfolding `HasErgodicAverage φ m` to filter convergence of `(0..T)` averages. -/
@[simp]
theorem hasErgodicAverage_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (m : E) :
    HasErgodicAverage φ m ↔
      Tendsto (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, φ t) atTop (𝓝 m) := by
  rfl

/-- Long-time Cesàro integral average `lim_{T → +∞} T⁻¹ • ∫ t in 0..T, φ t` of `φ : ℝ → E`. -/
noncomputable def ergodicAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) : E :=
  limUnder atTop (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, φ t)

/-- Unapplied definitional unfolding of `ergodicAverage`. -/
theorem ergodicAverage_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ergodicAverage (E := E) =
      fun φ ↦ limUnder atTop (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, φ t) := by
  rfl

/-- Explicit `limUnder` formula for `ergodicAverage`. -/
theorem ergodicAverage_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) :
    ergodicAverage φ = limUnder atTop (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, φ t) := by
  rfl

/-- When `φ` admits the long-time ergodic average `m`, `ergodicAverage φ` equals `m`. -/
theorem HasErgodicAverage.ergodicAverage_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} {m : E}
    (h : HasErgodicAverage φ m) : ergodicAverage φ = m :=
  Tendsto.limUnder_eq h

/-- A constant function `t ↦ c` in a complete normed space has long-time ergodic average `c`. -/
theorem hasErgodicAverage_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : E) :
    HasErgodicAverage (fun _ ↦ c) c := by
  rw [hasErgodicAverage_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  symm
  exact periodAverage_const hT c

/-- Additivity of `HasErgodicAverage` on continuous functions. -/
theorem HasErgodicAverage.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : ℝ → E} {m₁ m₂ : E}
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (hφ : HasErgodicAverage φ m₁) (hψ : HasErgodicAverage ψ m₂) :
    HasErgodicAverage (fun t ↦ φ t + ψ t) (m₁ + m₂) := by
  rw [hasErgodicAverage_iff] at hφ hψ ⊢
  refine (hφ.add hψ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  exact (periodAverage_add (hφ_cont.intervalIntegrable 0 T)
    (hψ_cont.intervalIntegrable 0 T)).symm

/-- Subtraction linearity of `HasErgodicAverage` on continuous functions. -/
theorem HasErgodicAverage.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ ψ : ℝ → E} {m₁ m₂ : E}
    (hφ_cont : Continuous φ) (hψ_cont : Continuous ψ)
    (hφ : HasErgodicAverage φ m₁) (hψ : HasErgodicAverage ψ m₂) :
    HasErgodicAverage (fun t ↦ φ t - ψ t) (m₁ - m₂) := by
  rw [hasErgodicAverage_iff] at hφ hψ ⊢
  refine (hφ.sub hψ).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T _
  exact (periodAverage_sub (hφ_cont.intervalIntegrable 0 T)
    (hψ_cont.intervalIntegrable 0 T)).symm

/-- Real scalar-multiplication linearity of `HasErgodicAverage`. -/
theorem HasErgodicAverage.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E} {m : E} (c : ℝ) (hφ : HasErgodicAverage φ m) :
    HasErgodicAverage (fun t ↦ c • φ t) (c • m) := by
  rw [hasErgodicAverage_iff] at hφ ⊢
  simpa only [← periodAverage_apply, periodAverage_smul] using hφ.const_smul c

private theorem isBounded_range_of_periodic_continuous {E : Type*}
    [SeminormedAddCommGroup E] {φ : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic φ T) (hcont : Continuous φ) :
    Bornology.IsBounded (Set.range φ) := by
  rw [← hper.image_Icc hT 0]
  exact (isCompact_Icc.image hcont).isBounded

/-- Every continuous `T`-periodic function (`0 < T`) admits a long-time ergodic average equal to
its single-period average `periodAverage T φ`. -/
theorem hasErgodicAverage_of_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic φ T) (hcont : Continuous φ) :
    HasErgodicAverage φ (periodAverage T φ) := by
  obtain ⟨M, hM⟩ := (isBounded_range_of_periodic_continuous hT hper hcont).exists_pos_norm_le
  rw [hasErgodicAverage_iff, tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun u : ℝ ↦ (T * ‖periodAverage T φ‖ + M * T) * u⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (T * ‖periodAverage T φ‖ + M * T)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  let n : ℤ := ⌊u / T⌋
  have hn_le : (n : ℝ) * T ≤ u := (le_div_iff₀ hT).mp (Int.floor_le (u / T))
  have hu_lt : u < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (u / T))
  have hsplit : (∫ t in (0 : ℝ)..u, φ t) =
      (∫ t in (0 : ℝ)..((n : ℝ) * T), φ t) + ∫ t in ((n : ℝ) * T)..u, φ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 ((n : ℝ) * T))
      (hcont.intervalIntegrable ((n : ℝ) * T) u)).symm
  have hmult : (∫ t in (0 : ℝ)..((n : ℝ) * T), φ t) = ((n : ℝ) * T) • periodAverage T φ := by
    have hz := hper.intervalIntegral_add_zsmul_eq n 0 (fun a b ↦ hcont.intervalIntegrable a b)
    simp only [zero_add, ← Int.cast_smul_eq_zsmul ℝ n, smul_eq_mul] at hz
    rw [hz, periodAverage_apply, smul_smul, mul_assoc, mul_inv_cancel₀ hT.ne', mul_one]
  have hdiff : u⁻¹ • (∫ t in (0 : ℝ)..u, φ t) - periodAverage T φ =
      -((u - (n : ℝ) * T) * u⁻¹) • periodAverage T φ +
        u⁻¹ • ∫ t in ((n : ℝ) * T)..u, φ t := by
    have hcoef : u⁻¹ * ((n : ℝ) * T) - 1 = -((u - (n : ℝ) * T) * u⁻¹) := by
      field_simp [hu.ne']
      ring
    calc u⁻¹ • (∫ t in (0 : ℝ)..u, φ t) - periodAverage T φ
        = (u⁻¹ * ((n : ℝ) * T)) • periodAverage T φ - (1 : ℝ) • periodAverage T φ +
            u⁻¹ • ∫ t in ((n : ℝ) * T)..u, φ t := by
            rw [hsplit, hmult, smul_add, smul_smul, one_smul]
            abel
      _ = -((u - (n : ℝ) * T) * u⁻¹) • periodAverage T φ +
            u⁻¹ • ∫ t in ((n : ℝ) * T)..u, φ t := by
            rw [← sub_smul, hcoef]
  have hrem_nonneg : 0 ≤ u - (n : ℝ) * T := sub_nonneg.mpr hn_le
  have hrem_le : u - (n : ℝ) * T ≤ T := by linarith
  have hrem_int : ‖∫ t in ((n : ℝ) * T)..u, φ t‖ ≤ M * T := by
    have hb : ‖∫ t in ((n : ℝ) * T)..u, φ t‖ ≤ M * |u - (n : ℝ) * T| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦
        hM.2 (φ t) (Set.mem_range_self t)
    rw [abs_of_nonneg hrem_nonneg] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hrem_le hM.1.le)
  rw [hdiff]
  calc ‖-((u - (n : ℝ) * T) * u⁻¹) • periodAverage T φ +
          u⁻¹ • ∫ t in ((n : ℝ) * T)..u, φ t‖
      ≤ ‖-((u - (n : ℝ) * T) * u⁻¹) • periodAverage T φ‖ +
          ‖u⁻¹ • ∫ t in ((n : ℝ) * T)..u, φ t‖ := norm_add_le _ _
    _ = (u - (n : ℝ) * T) * u⁻¹ * ‖periodAverage T φ‖ +
          u⁻¹ * ‖∫ t in ((n : ℝ) * T)..u, φ t‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (mul_nonneg hrem_nonneg (inv_nonneg.mpr hu.le)),
            abs_of_nonneg (inv_nonneg.mpr hu.le)]
    _ ≤ T * u⁻¹ * ‖periodAverage T φ‖ + u⁻¹ * (M * T) :=
          add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hrem_le (inv_nonneg.mpr hu.le))
              (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hrem_int (inv_nonneg.mpr hu.le))
    _ = (T * ‖periodAverage T φ‖ + M * T) * u⁻¹ := by ring

/-- For a continuous `T`-periodic function (`0 < T`), `ergodicAverage φ` coincides with
`periodAverage T φ`. -/
theorem ergodicAverage_of_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic φ T) (hcont : Continuous φ) :
    ergodicAverage φ = periodAverage T φ :=
  (hasErgodicAverage_of_periodic hT hper hcont).ergodicAverage_eq

/-- If `F : ℝ → E` is bounded on `[0, +∞)` and has continuous derivative `φ`, then the long-time
ergodic average of `φ` is `0`. -/
theorem hasErgodicAverage_deriv_zero_of_isBounded_Ici {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F φ : ℝ → E}
    (hF : ∀ t : ℝ, HasDerivAt F (φ t) t) (hcont : Continuous φ)
    (hbdd : Bornology.IsBounded (F '' Set.Ici 0)) :
    HasErgodicAverage φ 0 := by
  have hsub_bdd : Bornology.IsBounded ((fun t : ℝ ↦ F t - F 0) '' Set.Ici 0) := by
    refine (hbdd.sub (Bornology.isBounded_singleton (x := F 0))).subset ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨F t, ⟨t, ht, rfl⟩, F 0, rfl, rfl⟩
  obtain ⟨M, hM⟩ := hsub_bdd.exists_pos_norm_le
  rw [hasErgodicAverage_iff, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using tendsto_inv_atTop_zero.const_mul M)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hftc : (∫ t in (0 : ℝ)..T, φ t) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
      (hcont.intervalIntegrable 0 T)
  rw [sub_zero, hftc, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hT.le), mul_comm]
  exact mul_le_mul_of_nonneg_right (hM.2 (F T - F 0) ⟨T, hT.le, rfl⟩) (inv_nonneg.mpr hT.le)

/-- If `F : ℝ → E` has bounded range on `ℝ` and has continuous derivative `φ`, then the long-time
ergodic average of `φ` is `0`. -/
theorem hasErgodicAverage_deriv_zero_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F φ : ℝ → E}
    (hF : ∀ t : ℝ, HasDerivAt F (φ t) t) (hcont : Continuous φ)
    (hbdd : Bornology.IsBounded (Set.range F)) :
    HasErgodicAverage φ 0 :=
  hasErgodicAverage_deriv_zero_of_isBounded_Ici hF hcont (hbdd.subset (Set.image_subset_range F _))

/-- If a continuous `T`-periodic function (`0 < T`) admits a primitive `F` that is bounded on
`[0, +∞)`, then its period average vanishes. -/
theorem periodAverage_eq_zero_of_hasDerivAt_of_isBounded_Ici {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F φ : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic φ T) (hcont : Continuous φ)
    (hF : ∀ t : ℝ, HasDerivAt F (φ t) t) (hbdd : Bornology.IsBounded (F '' Set.Ici 0)) :
    periodAverage T φ = 0 :=
  tendsto_nhds_unique (hasErgodicAverage_of_periodic hT hper hcont)
    (hasErgodicAverage_deriv_zero_of_isBounded_Ici hF hcont hbdd)

/-- If a continuous `T`-periodic function (`0 < T`) admits a globally bounded primitive `F`, then
its period average vanishes. -/
theorem periodAverage_eq_zero_of_hasDerivAt_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F φ : ℝ → E} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic φ T) (hcont : Continuous φ)
    (hF : ∀ t : ℝ, HasDerivAt F (φ t) t) (hbdd : Bornology.IsBounded (Set.range F)) :
    periodAverage T φ = 0 :=
  periodAverage_eq_zero_of_hasDerivAt_of_isBounded_Ici hT hper hcont hF
    (hbdd.subset (Set.image_subset_range F _))

/-- The period average over `[0, T]` of the continuous derivative of any `T`-periodic function
vanishes identically. -/
theorem periodAverage_deriv_eq_zero_of_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F φ : ℝ → E} {T : ℝ}
    (hper : Function.Periodic F T) (hF : ∀ t : ℝ, HasDerivAt F (φ t) t) (hcont : Continuous φ) :
    periodAverage T φ = 0 := by
  rw [periodAverage_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t) (hcont.intervalIntegrable 0 T)]
  have hFT : F T = F 0 := by simpa using hper 0
  rw [hFT, sub_self, smul_zero]

/-- Necessary and sufficient condition for a continuous `T`-periodic real function (`0 < T`) to
admit a globally bounded primitive: its period average vanishes. -/
theorem periodic_exists_isBounded_primitive_iff {φ : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hper : Function.Periodic φ T) (hcont : Continuous φ) :
    (∃ F : ℝ → ℝ, (∀ t : ℝ, HasDerivAt F (φ t) t) ∧ Bornology.IsBounded (Set.range F)) ↔
      periodAverage T φ = 0 := by
  constructor
  · rintro ⟨F, hF, hbdd⟩
    exact periodAverage_eq_zero_of_hasDerivAt_of_isBounded hT hper hcont hF hbdd
  · intro havg
    let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φ s
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (φ t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt
    have hint0 : (∫ s in (0 : ℝ)..T, φ s) = 0 := by
      have h := congrArg (fun x : ℝ ↦ T * x) havg
      simpa [periodAverage_apply, mul_inv_cancel_left₀ hT.ne'] using h
    have hF_per : Function.Periodic F T := by
      intro t
      have hadd := hper.intervalIntegral_add_eq_add 0 t (fun a b ↦ hcont.intervalIntegrable a b)
      simpa only [F, zero_add, hint0, add_zero] using hadd
    have hF_cont : Continuous F :=
      continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt
    exact ⟨F, hF_deriv, isBounded_range_of_periodic_continuous hT hF_per hF_cont⟩

/-- Continuous linear maps commute with long-time ergodic averages of continuous curves between
complete normed spaces. -/
theorem ContinuousLinearMap.hasErgodicAverage_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {φ : ℝ → E} {m : E}
    (hcont : Continuous φ) (hφ : HasErgodicAverage φ m) :
    HasErgodicAverage (L ∘ φ) (L m) := by
  rw [hasErgodicAverage_iff] at hφ ⊢
  have hcomm : (fun T : ℝ ↦ T⁻¹ • ∫ t in (0 : ℝ)..T, L (φ t)) =
      fun T : ℝ ↦ L (T⁻¹ • ∫ t in (0 : ℝ)..T, φ t) := by
    ext T
    rw [L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 T), L.map_smul]
  simpa only [Function.comp_def, hcomm] using (L.continuous.tendsto m).comp hφ

/-- Sequential compactness of Cesàro time averages for bounded curves on `[0, +∞)` in a proper
real normed space. -/
theorem exists_seq_tendsto_cesaro_integral_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] {φ : ℝ → E}
    (hbdd : Bornology.IsBounded (φ '' Set.Ici 0)) :
    ∃ (u : ℕ → ℝ) (m : E),
      Tendsto u atTop atTop ∧ (∀ n : ℕ, 0 < u n) ∧
        Tendsto (fun n : ℕ ↦ (u n)⁻¹ • ∫ t in (0 : ℝ)..(u n), φ t) atTop (𝓝 m) := by
  obtain ⟨M, hM⟩ := hbdd.exists_pos_norm_le
  let Tseq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hTpos : ∀ n : ℕ, 0 < Tseq n := fun n ↦ by positivity
  let x : ℕ → E := fun n ↦ (Tseq n)⁻¹ • ∫ t in (0 : ℝ)..(Tseq n), φ t
  have hx_mem : ∀ n : ℕ, x n ∈ Metric.closedBall (0 : E) M := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    have hint : ‖∫ t in (0 : ℝ)..(Tseq n), φ t‖ ≤ M * |Tseq n - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      rw [Set.uIoc_of_le (hTpos n).le] at ht
      exact hM.2 (φ t) ⟨t, ht.1.le, rfl⟩
    rw [sub_zero, abs_of_pos (hTpos n)] at hint
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hTpos n))]
    calc (Tseq n)⁻¹ * ‖∫ t in (0 : ℝ)..(Tseq n), φ t‖
        ≤ (Tseq n)⁻¹ * (M * Tseq n) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (hTpos n).le)
      _ = M := by field_simp [(hTpos n).ne']
  obtain ⟨m, _, k, hk_mono, hk_lim⟩ :=
    (isCompact_closedBall (0 : E) M).tendsto_subseq hx_mem
  refine ⟨fun n ↦ Tseq (k n), m, ?_, fun n ↦ hTpos (k n), hk_lim⟩
  exact (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp
    hk_mono.tendsto_atTop

/-- Sequential compactness of Cesàro time averages in a closed convex set `K` for bounded
continuous curves on `[0, +∞)` valued in `K`. -/
theorem exists_seq_tendsto_cesaro_integral_mem_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {K : Set E} {φ : ℝ → E}
    (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    (hcont : Continuous φ) (hbdd : Bornology.IsBounded (φ '' Set.Ici 0))
    (hmem : ∀ t : ℝ, 0 ≤ t → φ t ∈ K) :
    ∃ (u : ℕ → ℝ) (m : E),
      m ∈ K ∧ Tendsto u atTop atTop ∧ (∀ n : ℕ, 0 < u n) ∧
        Tendsto (fun n : ℕ ↦ (u n)⁻¹ • ∫ t in (0 : ℝ)..(u n), φ t) atTop (𝓝 m) := by
  obtain ⟨u, m, hu_top, hu_pos, hu_lim⟩ :=
    exists_seq_tendsto_cesaro_integral_of_isBounded hbdd
  have hm : m ∈ K := by
    refine hK_closed.mem_of_tendsto hu_lim (Eventually.of_forall fun n ↦ ?_)
    exact periodAverage_mem_of_convex hK_conv hK_closed (hu_pos n) hcont.continuousOn
      fun t ht ↦ hmem t ht.1
  exact ⟨u, m, hm, hu_top, hu_pos, hu_lim⟩

/-- If `L ∘ φ` has ergodic average `w` and the Cesàro integrals of `φ` along a sequence
`u n → +∞` converge to `m`, then `w = L m`. -/
theorem HasErgodicAverage.eq_map_of_tendsto_cesaro_subseq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : E →L[ℝ] F} {φ : ℝ → E} {w : F} {u : ℕ → ℝ} {m : E}
    (hw : HasErgodicAverage (L ∘ φ) w) (hcont : Continuous φ)
    (hu_top : Tendsto u atTop atTop)
    (hu_lim : Tendsto (fun n : ℕ ↦ (u n)⁻¹ • ∫ t in (0 : ℝ)..(u n), φ t) atTop (𝓝 m)) :
    w = L m := by
  have hw_sub : Tendsto (fun n : ℕ ↦ (u n)⁻¹ • ∫ t in (0 : ℝ)..(u n), L (φ t)) atTop (𝓝 w) :=
    hw.comp hu_top
  have hLm : Tendsto (fun n : ℕ ↦ (u n)⁻¹ • ∫ t in (0 : ℝ)..(u n), L (φ t)) atTop (𝓝 (L m)) := by
    have hcomm : (fun n : ℕ ↦ (u n)⁻¹ • ∫ t in (0 : ℝ)..(u n), L (φ t)) =
        fun n : ℕ ↦ L ((u n)⁻¹ • ∫ t in (0 : ℝ)..(u n), φ t) := by
      ext n
      rw [L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 (u n)), L.map_smul]
    rw [hcomm]
    exact (L.continuous.tendsto m).comp hu_lim
  exact tendsto_nhds_unique hw_sub hLm

end Papers.arxiv_2609_01034
