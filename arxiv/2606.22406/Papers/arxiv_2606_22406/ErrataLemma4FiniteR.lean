module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan V. Truong, "Asymptotic Signal Subspace
   Recovery in Softmax Attention Models", arXiv:2606.22406 (v2),
   https://arxiv.org/abs/2606.22406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22406.Model

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2606_22406.ErrataLemma4Helpers
import Papers.arxiv_2606_22406.Landscape
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Counterexample 2: Negative Radial-Slice Derivative at `ρ = -1` (`arXiv:2606.22406v2`)

Formalizes a finite-`R` (`R = 1`) radial-slice counterexample under standard Lean axioms
complementing the spherical asymptotic refutation of Lemma 4
(`AttentionLearningv6.tex:238-240, 1059-1062`) of Lan V. Truong,
*Asymptotic Signal Subspace Recovery in Softmax Attention Models* (`arXiv:2606.22406v2`). For the
asymptotic spherical refutation at arbitrary dimension `d ≥ 1` with `R_m = N_m = m + 1`, see
`Papers/arxiv_2606_22406/ErrataLemma4Asymptotic.lean`.

## Main declarations

* `Papers.arxiv_2606_22406.counterexample_lemma4_negative_deriv_at_neg_one`: proves that on
  `EuclideanSpace ℝ (Fin 1)` with unit signal `ξ` (`‖ξ‖ = 1`), inverse temperature `β = 2`,
  signal strength `θ = 2`, and single-informative-token partition `v` (`v i₀ = 1` and `v j = 0`
  for `j ≠ i₀`), for all sufficiently large token counts `L`, the derivative of the 1D radial
  slice `ρ ↦ J_1(ρ • ξ)` at `ρ = -1` is strictly negative.

## Source correspondence

* `AttentionLearningv6.tex`:
  - Lemma 4 (lines 238–240, and lines 1059–1062):
    `counterexample_lemma4_negative_deriv_at_neg_one`.

## Formalization Notes

Lines 1059–1062 (Eqs. (142)–(143)) in the proof of Lemma 4 differentiate the reduced objective
and drop the signal–noise cross-term `2 θ_d 𝔼[α(q) ∑_{i=1}^L a_i ⟨ξ_d, z_i⟩]`. In dimension
`d = 1` (`‖ξ‖ = 1`) with `β = 2`, `θ = 2`, and `(informativeSet v).card = 1`, at `ρ = -1` the
softmax weights concentrate on the `L - 1` noise tokens (`a_i ∝ exp(2 Z_i)` with
`Z_i = -⟨z_i, ξ⟩ ~ 𝒩(0, 1)`), giving derivative `→ -8 < 0` as `L → ∞` along the 1D radial
slice `ρ ↦ J_1(ρ • ξ)`. For the spherical reduced objective `Ψ_d` (`d ≥ 1`) and spurious
equilibria on `S^{d-1}` (`d ≥ 2`) as `R_m = N_m → ∞`, see `ErrataLemma4Asymptotic.lean` and
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators Real InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2606_22406

/-! ### Counterexample 2: Negative Reduced Derivative at `ρ = -1` in Lemma 4 -/

section CounterexampleLemma4

private noncomputable def negOneWeight {L : ℕ} (v z : Fin L → ℝ) (i : Fin L) : ℝ :=
  Real.exp (-2 * (2 * v i - z i)) / ∑ k : Fin L, Real.exp (-2 * (2 * v k - z k))

private noncomputable def negOneDerivIntegrand {L : ℕ} (v z : Fin L → ℝ) : ℝ :=
  let u : ℝ := ∑ i : Fin L, negOneWeight v z i * (2 * v i - z i)
  let q : ℝ := ∑ i : Fin L, negOneWeight v z i * (2 * v i - z i) ^ 2
  4 * u * (q - u ^ 2)

private lemma negOneWeight_nonneg {L : ℕ} (v z : Fin L → ℝ) (i : Fin L) :
    0 ≤ negOneWeight v z i :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

private lemma sum_negOneWeight_eq_one {L : ℕ} [NeZero L] (v z : Fin L → ℝ) :
    ∑ i : Fin L, negOneWeight v z i = 1 := by
  simp only [negOneWeight, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma negOneWeight_le_one {L : ℕ} [NeZero L] (v z : Fin L → ℝ) (i : Fin L) :
    negOneWeight v z i ≤ 1 := by
  rw [← sum_negOneWeight_eq_one v z]
  exact Finset.single_le_sum (fun k _ ↦ negOneWeight_nonneg v z k) (Finset.mem_univ i)

private lemma continuous_negOneWeight {L : ℕ} [NeZero L] (v : Fin L → ℝ) (i : Fin L) :
    Continuous (negOneWeight v · i) := by
  have hexp : ∀ k : Fin L, Continuous (fun w : Fin L → ℝ ↦ Real.exp (-2 * (2 * v k - w k))) :=
    fun k ↦ Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub (continuous_apply k)))
  exact (hexp i).div (continuous_finsetSum Finset.univ fun k _ ↦ hexp k)
    fun w ↦ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'

private lemma continuous_negOneDerivIntegrand {L : ℕ} [NeZero L] (v : Fin L → ℝ) :
    Continuous (negOneDerivIntegrand v) := by
  have hu : Continuous (fun w : Fin L → ℝ ↦ ∑ i : Fin L, negOneWeight v w i * (2 * v i - w i)) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_negOneWeight v i).mul (continuous_const.sub (continuous_apply i))
  have hq : Continuous (fun w : Fin L → ℝ ↦
      ∑ i : Fin L, negOneWeight v w i * (2 * v i - w i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_negOneWeight v i).mul ((continuous_const.sub (continuous_apply i)).pow 2)
  exact (continuous_const.mul hu).mul (hq.sub (hu.pow 2))

private lemma inner_empiricalGradient_negOne_eq {L : ℕ}
    {v : Fin L → ℝ} {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ‖ξ‖ = 1)
    (z : Fin L → EuclideanSpace ℝ (Fin 1)) :
    let Z : Fin L → ℝ := fun i ↦ -inner ℝ (z i) ξ
    inner ℝ (empiricalGradient 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ z)) ξ =
      negOneDerivIntegrand v Z := by
  intro Z
  have hX_inner : ∀ i : Fin L, inner ℝ (tokenMatrix v 2 ξ z i) ξ = 2 * v i - Z i := fun i ↦ by
    rw [tokenMatrix_apply, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
      hξ, one_pow, mul_one, starRingEnd_apply, star_trivial]
    dsimp [Z]; ring
  have ha_eq : ∀ i : Fin L,
      attentionWeight 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ z) i = negOneWeight v Z i := by
    intro i
    simp only [attentionWeight_def, softmaxDenom_def, negOneWeight]
    have hexp : ∀ k : Fin L,
        Real.exp (2 * inner ℝ (tokenMatrix v 2 ξ z k) ((-1 : ℝ) • ξ)) =
          Real.exp (-2 * (2 * v k - Z k)) := fun k ↦ by
      rw [inner_smul_right, hX_inner k]; congr 1; ring
    simp_rw [hexp]
  have hf_inner :
      inner ℝ (pooledOutput 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ z)) ξ =
        ∑ i : Fin L, negOneWeight v Z i * (2 * v i - Z i) := by
    rw [pooledOutput_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, ha_eq i, hX_inner i]
  have hf_vec : pooledOutput 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ z) =
      (∑ i : Fin L, negOneWeight v Z i * (2 * v i - Z i)) • ξ := by
    rw [oneDim_vec_eq_inner_smul hξ (pooledOutput _ _ _), hf_inner]
  rw [empiricalGradient_def, inner_smul_left, starRingEnd_apply, star_trivial, sum_inner]
  set U : ℝ := ∑ i : Fin L, negOneWeight v Z i * (2 * v i - Z i)
  have hterm : ∀ i : Fin L,
      inner ℝ
        ((attentionWeight 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ z) i *
          inner ℝ (tokenMatrix v 2 ξ z i)
            (pooledOutput 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ z))) •
          (tokenMatrix v 2 ξ z i -
            pooledOutput 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ z))) ξ =
      negOneWeight v Z i * ((2 * v i - Z i) * U) * ((2 * v i - Z i) - U) := fun i ↦ by
    rw [inner_smul_left, starRingEnd_apply, star_trivial, ha_eq i, hf_vec,
      inner_smul_right, hX_inner i, inner_sub_left, inner_smul_left, starRingEnd_apply,
      star_trivial, hX_inner i, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one]
    ring
  simp_rw [hterm]; dsimp [negOneDerivIntegrand]
  have hsum : (∑ i : Fin L, negOneWeight v Z i * ((2 * v i - Z i) * U) * ((2 * v i - Z i) - U)) =
      U * ((∑ i : Fin L, negOneWeight v Z i * (2 * v i - Z i) ^ 2) - U ^ 2) := by
    rw [show (fun i ↦ negOneWeight v Z i * ((2 * v i - Z i) * U) * ((2 * v i - Z i) - U)) =
        fun i ↦ U * (negOneWeight v Z i * (2 * v i - Z i) ^ 2 -
          negOneWeight v Z i * (2 * v i - Z i) * U) from funext fun i ↦ by ring]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp [U]; ring
  rw [hsum]; ring

private lemma hasDerivAt_populationObjective_oneDim {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} [NeZero L]
    (v : Fin L → ℝ) {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ‖ξ‖ = 1)
    {z : Ω → Fin L → EuclideanSpace ℝ (Fin 1)} (hz : IsTokenNoise P z) :
    let Z : Ω → Fin L → ℝ := fun ω i ↦ -inner ℝ (z ω i) ξ
    HasDerivAt
      (fun ρ : ℝ ↦ populationObjective P 2 (fun ω ↦ tokenMatrix v 2 ξ (z ω)) (ρ • ξ))
      (∫ ω, negOneDerivIntegrand v (Z ω) ∂P) (-1 : ℝ) := by
  intro Z
  let X : Ω → Fin L → EuclideanSpace ℝ (Fin 1) := fun ω ↦ tokenMatrix v 2 ξ (z ω)
  have hg := (hasGradientAt_populationObjective 2 v 2 ξ hz ((-1 : ℝ) • ξ)).hasFDerivAt
  have hl : HasDerivAt (fun r : ℝ ↦ r • ξ) ξ (-1 : ℝ) := by
    simpa using (hasDerivAt_id (-1 : ℝ)).smul_const ξ
  have hc := hg.comp_hasDerivAt (-1 : ℝ) hl
  have hg_cont : Continuous (fun w : Fin L → EuclideanSpace ℝ (Fin 1) ↦
      empiricalGradient 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ w)) := by
    have hX_cont : ∀ i : Fin L, Continuous (fun w ↦ tokenMatrix v 2 ξ w i) :=
      fun i ↦ continuous_const.add (continuous_apply i)
    have hden_cont : Continuous
        (fun w ↦ softmaxDenom 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ w)) := by
      simp_rw [softmaxDenom_def]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        Real.continuous_exp.comp (continuous_const.mul ((hX_cont j).inner continuous_const))
    have ha_cont : ∀ i : Fin L, Continuous
        (fun w ↦ attentionWeight 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ w) i) := fun i ↦ by
      simp_rw [attentionWeight_def]
      exact (Real.continuous_exp.comp (continuous_const.mul
        ((hX_cont i).inner continuous_const))).div hden_cont
        fun w ↦ (softmaxDenom_pos 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ w)).ne'
    have hpool_cont : Continuous
        (fun w ↦ pooledOutput 2 ((-1 : ℝ) • ξ) (tokenMatrix v 2 ξ w)) := by
      simp_rw [pooledOutput_def]
      exact continuous_finsetSum Finset.univ fun i _ ↦ (ha_cont i).smul (hX_cont i)
    simp_rw [empiricalGradient_def]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ ((ha_cont i).mul
      ((hX_cont i).inner hpool_cont)).smul ((hX_cont i).sub hpool_cont)).const_smul (2 * (2 : ℝ))
  have hg_int : Integrable (fun ω ↦ empiricalGradient 2 ((-1 : ℝ) • ξ) (X ω)) P :=
    ((hz.integrable_maxTokenNorm_pow v 2 ξ 3).const_mul (4 * |(2 : ℝ)|)).mono'
      (hg_cont.comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ norm_empiricalGradient_le 2 ((-1 : ℝ) • ξ) (X ω))
  have hcomm : inner ℝ (∫ ω, empiricalGradient 2 ((-1 : ℝ) • ξ) (X ω) ∂P) ξ =
      ∫ ω, negOneDerivIntegrand v (Z ω) ∂P := by
    rw [real_inner_comm]
    change (innerSL ℝ ξ) (∫ ω, empiricalGradient 2 ((-1 : ℝ) • ξ) (X ω) ∂P) = _
    rw [← (innerSL ℝ ξ).integral_comp_comm hg_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [innerSL_apply_apply, real_inner_comm]
    exact inner_empiricalGradient_negOne_eq hξ (z ω)
  have hc' : HasDerivAt
      (fun ρ : ℝ ↦ populationObjective P 2 (fun ω ↦ tokenMatrix v 2 ξ (z ω)) (ρ • ξ))
      (inner ℝ (∫ ω, empiricalGradient 2 ((-1 : ℝ) • ξ) (X ω) ∂P) ξ) (-1 : ℝ) := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hc
  exact hcomm ▸ hc'

private lemma negOneDerivIntegrand_le_neg_two_fifths {L : ℕ} (hL : 2 ≤ L)
    {v : Fin L → ℝ} {i₀ : Fin L} (hv_i₀ : v i₀ = 1)
    (hv_other : ∀ j : Fin L, j ≠ i₀ → v j = 0) (z : Fin L → ℝ)
    (hS₀ : |((L - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * z j) -
      Real.exp 2| ≤ Real.exp 2 / 32)
    (hS₁ : |((L - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * z j) * z j -
      2 * Real.exp 2| ≤ Real.exp 2 / 32)
    (hS₂ : |((L - 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * z j) * z j ^ 2 -
      5 * Real.exp 2| ≤ Real.exp 2 / 32)
    (hT₀ : ((L - 1 : ℕ) : ℝ)⁻¹ * Real.exp (-4 + 2 * z i₀) ≤ Real.exp 2 / 32)
    (hT₁ : |((L - 1 : ℕ) : ℝ)⁻¹ * (Real.exp (-4 + 2 * z i₀) * (2 - z i₀))| ≤ Real.exp 2 / 32) :
    negOneDerivIntegrand v z ≤ -(2 / 5 : ℝ) := by
  let N : ℝ := ((L - 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  let e2 : ℝ := Real.exp 2
  have he2_pos : 0 < e2 := Real.exp_pos 2
  let S₀ : ℝ := N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * z j)
  let S₁ : ℝ := N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * z j) * z j
  let S₂ : ℝ := N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * z j) * z j ^ 2
  let T₀ : ℝ := N⁻¹ * Real.exp (-4 + 2 * z i₀)
  let T₁ : ℝ := N⁻¹ * (Real.exp (-4 + 2 * z i₀) * (2 - z i₀))
  let T₂ : ℝ := N⁻¹ * (Real.exp (-4 + 2 * z i₀) * (2 - z i₀) ^ 2)
  have hT₀_nn : 0 ≤ T₀ := by positivity
  have hT₂_nn : 0 ≤ T₂ := by positivity
  have hD_split : (∑ k : Fin L, Real.exp (-2 * (2 * v k - z k))) = N * (T₀ + S₀) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : Real.exp (-2 * (2 * v i₀ - z i₀)) = Real.exp (-4 + 2 * z i₀) := by
      rw [hv_i₀]; congr 1; ring
    have hrest : (∑ k ∈ Finset.univ.erase i₀, Real.exp (-2 * (2 * v k - z k))) =
        ∑ k ∈ Finset.univ.erase i₀, Real.exp (2 * z k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hv_other k (Finset.ne_of_mem_erase hk)]; congr 1; ring
    rw [h0, hrest]; dsimp [T₀, S₀]; rw [← mul_add, mul_inv_cancel_left₀ hN_pos.ne']
  have hU_split : (∑ i : Fin L, negOneWeight v z i * (2 * v i - z i)) =
      (T₁ - S₁) / (T₀ + S₀) := by
    simp only [negOneWeight, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hD_split, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : Real.exp (-2 * (2 * v i₀ - z i₀)) * (2 * v i₀ - z i₀) = N * T₁ := by
      rw [hv_i₀, show -2 * (2 * (1 : ℝ) - z i₀) = -4 + 2 * z i₀ by ring]
      dsimp [T₁]; rw [mul_inv_cancel_left₀ hN_pos.ne']; ring
    have hrest : (∑ i ∈ Finset.univ.erase i₀,
        Real.exp (-2 * (2 * v i - z i)) * (2 * v i - z i)) = -(N * S₁) := by
      dsimp [S₁]; rw [mul_inv_cancel_left₀ hN_pos.ne', ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hv_other i (Finset.ne_of_mem_erase hi), show -2 * (2 * (0 : ℝ) - z i) = 2 * z i by ring]
      ring
    rw [h0, hrest, ← sub_eq_add_neg, ← mul_sub, mul_div_mul_left _ _ hN_pos.ne']
  have hQ_split : (∑ i : Fin L, negOneWeight v z i * (2 * v i - z i) ^ 2) =
      (T₂ + S₂) / (T₀ + S₀) := by
    simp only [negOneWeight, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hD_split, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : Real.exp (-2 * (2 * v i₀ - z i₀)) * (2 * v i₀ - z i₀) ^ 2 = N * T₂ := by
      rw [hv_i₀, show -2 * (2 * (1 : ℝ) - z i₀) = -4 + 2 * z i₀ by ring]
      dsimp [T₂]; rw [mul_inv_cancel_left₀ hN_pos.ne']; ring
    have hrest : (∑ i ∈ Finset.univ.erase i₀,
        Real.exp (-2 * (2 * v i - z i)) * (2 * v i - z i) ^ 2) = N * S₂ := by
      dsimp [S₂]; rw [mul_inv_cancel_left₀ hN_pos.ne']
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hv_other i (Finset.ne_of_mem_erase hi), show -2 * (2 * (0 : ℝ) - z i) = 2 * z i by ring]
      ring
    rw [h0, hrest, ← mul_add, mul_div_mul_left _ _ hN_pos.ne']
  have hS₀_abs := abs_le.mp hS₀; have hS₁_abs := abs_le.mp hS₁
  have hS₂_abs := abs_le.mp hS₂; have hT₁_abs := abs_le.mp hT₁
  have hden_lo : 31 / 32 * e2 ≤ T₀ + S₀ := by linarith [hS₀_abs.1]
  have hden_hi : T₀ + S₀ ≤ 34 / 32 * e2 := by linarith [hS₀_abs.2]
  have hden_pos : 0 < T₀ + S₀ := by positivity
  let U : ℝ := (T₁ - S₁) / (T₀ + S₀)
  let Q : ℝ := (T₂ + S₂) / (T₀ + S₀)
  have hnegU_eq : -U = (S₁ - T₁) / (T₀ + S₀) := by dsimp [U]; ring
  have hnegU_lo : 31 / 17 ≤ -U := by
    have h1 : (62 / 32 * e2) / (34 / 32 * e2) ≤ (S₁ - T₁) / (T₀ + S₀) :=
      div_le_div₀ (by linarith [hS₁_abs.1, hT₁_abs.2]) (by linarith [hS₁_abs.1, hT₁_abs.2])
        hden_pos hden_hi
    have h2 : (62 / 32 * e2) / (34 / 32 * e2) = 31 / 17 := by field_simp [he2_pos.ne']; norm_num
    linarith
  have hnegU_hi : -U ≤ 66 / 31 := by
    have h1 : (S₁ - T₁) / (T₀ + S₀) ≤ (66 / 32 * e2) / (31 / 32 * e2) :=
      div_le_div₀ (by positivity) (by linarith [hS₁_abs.2, hT₁_abs.1]) (by positivity) hden_lo
    have h2 : (66 / 32 * e2) / (31 / 32 * e2) = 66 / 31 := by field_simp [he2_pos.ne']
    linarith
  have hQ_lo : 159 / 34 ≤ Q := by
    have h1 : (159 / 32 * e2) / (34 / 32 * e2) ≤ (T₂ + S₂) / (T₀ + S₀) :=
      div_le_div₀ (by linarith [hS₂_abs.1]) (by linarith [hS₂_abs.1]) hden_pos hden_hi
    have h2 : (159 / 32 * e2) / (34 / 32 * e2) = 159 / 34 := by field_simp [he2_pos.ne']
    linarith
  have hUsq : U ^ 2 ≤ (66 / 31 : ℝ) ^ 2 := by nlinarith [show (-U) ^ 2 = U ^ 2 by ring]
  have hdiff_lo : 1 / 10 ≤ Q - U ^ 2 := by linarith
  have hU_le : U ≤ -1 := by linarith
  dsimp [negOneDerivIntegrand]; rw [hU_split, hQ_split]
  change 4 * U * (Q - U ^ 2) ≤ -(2 / 5 : ℝ); nlinarith

private lemma negOneDerivIntegrand_sq_le {L : ℕ} [NeZero L] (v z : Fin L → ℝ) :
    (negOneDerivIntegrand v z) ^ 2 ≤
      64 * ∑ i : Fin L, negOneWeight v z i * (2 * v i - z i) ^ 6 := by
  dsimp [negOneDerivIntegrand]
  set u : ℝ := ∑ i : Fin L, negOneWeight v z i * (2 * v i - z i)
  set q : ℝ := ∑ i : Fin L, negOneWeight v z i * (2 * v i - z i) ^ 2
  have hq_nn : 0 ≤ q :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (negOneWeight_nonneg v z i) (sq_nonneg _)
  have hu_sq_le_q : u ^ 2 ≤ q := by
    have hnonneg : 0 ≤ ∑ i : Fin L, negOneWeight v z i * ((2 * v i - z i) - u) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (negOneWeight_nonneg v z i) (sq_nonneg _)
    have hexp : (∑ i : Fin L, negOneWeight v z i * ((2 * v i - z i) - u) ^ 2) = q - u ^ 2 := by
      rw [show (fun i ↦ negOneWeight v z i * ((2 * v i - z i) - u) ^ 2) = fun i ↦
          negOneWeight v z i * (2 * v i - z i) ^ 2 -
            2 * u * (negOneWeight v z i * (2 * v i - z i)) + u ^ 2 * negOneWeight v z i from
        funext fun i ↦ by ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_negOneWeight_eq_one]; ring
    linarith
  have hq_cube_le : q ^ 3 ≤ ∑ i : Fin L, negOneWeight v z i * (2 * v i - z i) ^ 6 := by
    have hnonneg : 0 ≤ ∑ i : Fin L, negOneWeight v z i *
        ((2 * v i - z i) ^ 2 - q) ^ 2 * ((2 * v i - z i) ^ 2 + 2 * q) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (negOneWeight_nonneg v z i) (sq_nonneg _)) (by positivity)
    have hexp : (∑ i : Fin L, negOneWeight v z i *
        ((2 * v i - z i) ^ 2 - q) ^ 2 * ((2 * v i - z i) ^ 2 + 2 * q)) =
        (∑ i : Fin L, negOneWeight v z i * (2 * v i - z i) ^ 6) - q ^ 3 := by
      rw [show (fun i ↦ negOneWeight v z i *
            ((2 * v i - z i) ^ 2 - q) ^ 2 * ((2 * v i - z i) ^ 2 + 2 * q)) = fun i ↦
          negOneWeight v z i * (2 * v i - z i) ^ 6 -
            3 * q ^ 2 * (negOneWeight v z i * (2 * v i - z i) ^ 2) +
            2 * q ^ 3 * negOneWeight v z i from funext fun i ↦ by ring]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_negOneWeight_eq_one]; ring
    linarith
  have h1 : (4 * u * (q - u ^ 2)) ^ 2 ≤ 64 * q ^ 3 := by
    have hdiff_sq : (q - u ^ 2) ^ 2 ≤ q ^ 2 := by nlinarith
    calc (4 * u * (q - u ^ 2)) ^ 2 = 16 * u ^ 2 * (q - u ^ 2) ^ 2 := by ring
      _ ≤ 16 * q * q ^ 2 := by nlinarith
      _ = 16 * q ^ 3 := by ring
      _ ≤ 64 * q ^ 3 := by nlinarith [pow_nonneg hq_nn 3]
  linarith

private lemma memLp_two_negOneDerivIntegrand_and_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ} (hL : 4 ≤ L)
    {v : Fin L → ℝ} {i₀ : Fin L} (hv_i₀ : v i₀ = 1)
    (hv_other : ∀ j : Fin L, j ≠ i₀ → v j = 0)
    {Z : Ω → Fin L → ℝ} (hZ_law : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P)
    (hZ_indep : iIndepFun (fun i ω ↦ Z ω i) P) {M : ℝ} (hM_pos : 1 ≤ M)
    (hM_var0 : variance (fun x : ℝ ↦ Real.exp (2 * x)) (gaussianReal 0 1) ≤ M)
    (hM_sub6 : (∫ x : ℝ, (2 - x) ^ 6 ∂(gaussianReal 0 1)) ≤ M)
    (hM_exp6 : (∫ x : ℝ, Real.exp (2 * x) * x ^ 6 ∂(gaussianReal 0 1)) ≤ M)
    (hM_x6 : (∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1)) ≤ M) :
    MemLp (fun ω ↦ negOneDerivIntegrand v (Z ω)) 2 P ∧
      ∫ ω, (negOneDerivIntegrand v (Z ω)) ^ 2 ∂P ≤
        64 * (M + M * (2 / Real.exp 2 + 36 * Real.exp 4 * M)) := by
  have : NeZero L := ⟨by omega⟩
  let N : ℝ := ((L - 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (by omega)
  have hZ_meas : AEMeasurable Z P := aemeasurable_pi_iff.mpr fun k ↦ (hZ_law k).aemeasurable
  have h6_int : ∀ i : Fin L, Integrable (fun ω ↦ (2 * v i - Z ω i) ^ 6) P :=
    fun i ↦ integrable_sub_pow_six_of_hasLaw (hZ_law i) (2 * v i)
  have hterm_int : ∀ i : Fin L,
      Integrable (fun ω ↦ negOneWeight v (Z ω) i * (2 * v i - Z ω i) ^ 6) P := fun i ↦ by
    have hmeas_i : AEStronglyMeasurable
        (fun ω ↦ negOneWeight v (Z ω) i * (2 * v i - Z ω i) ^ 6) P :=
      (((continuous_negOneWeight v i).measurable.comp_aemeasurable hZ_meas).mul
        (((measurable_const.sub measurable_id).pow_const 6).comp_aemeasurable
          (hZ_law i).aemeasurable)).aestronglyMeasurable
    refine (h6_int i).mono' hmeas_i (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (negOneWeight_nonneg _ _ _) (by positivity))]
    exact (mul_le_mul_of_nonneg_right (negOneWeight_le_one _ _ _) (by positivity)).trans_eq
      (one_mul _)
  have hf_meas : AEStronglyMeasurable (fun ω ↦ negOneDerivIntegrand v (Z ω)) P :=
    ((continuous_negOneDerivIntegrand v).measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable
  have hsq_int : Integrable (fun ω ↦ (negOneDerivIntegrand v (Z ω)) ^ 2) P := by
    refine ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul 64).mono'
      (hf_meas.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact negOneDerivIntegrand_sq_le v (Z ω)
  refine ⟨(memLp_two_iff_integrable_sq hf_meas).mpr hsq_int, ?_⟩
  have hint_le : ∫ ω, (negOneDerivIntegrand v (Z ω)) ^ 2 ∂P ≤
      64 * ((∫ ω, negOneWeight v (Z ω) i₀ * (2 * v i₀ - Z ω i₀) ^ 6 ∂P) +
        ∑ j ∈ Finset.univ.erase i₀,
          ∫ ω, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P) := by
    calc ∫ ω, (negOneDerivIntegrand v (Z ω)) ^ 2 ∂P
        ≤ ∫ ω, 64 * ∑ i : Fin L, negOneWeight v (Z ω) i * (2 * v i - Z ω i) ^ 6 ∂P :=
          integral_mono hsq_int
            ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul 64)
            fun ω ↦ negOneDerivIntegrand_sq_le v (Z ω)
      _ = 64 * ∑ i : Fin L, ∫ ω, negOneWeight v (Z ω) i * (2 * v i - Z ω i) ^ 6 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
      _ = _ := by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hi₀_le : (∫ ω, negOneWeight v (Z ω) i₀ * (2 * v i₀ - Z ω i₀) ^ 6 ∂P) ≤ M := by
    calc ∫ ω, negOneWeight v (Z ω) i₀ * (2 * v i₀ - Z ω i₀) ^ 6 ∂P
        ≤ ∫ ω, (2 * v i₀ - Z ω i₀) ^ 6 ∂P := integral_mono (hterm_int i₀) (h6_int i₀) fun ω ↦
          (mul_le_mul_of_nonneg_right (negOneWeight_le_one _ _ _) (by positivity)).trans_eq
            (one_mul _)
      _ = ∫ x : ℝ, (2 - x) ^ 6 ∂(gaussianReal 0 1) := by
          rw [hv_i₀, mul_one]
          exact (hZ_law i₀).integral_comp
            ((measurable_const.sub measurable_id).pow_const 6).aestronglyMeasurable
      _ ≤ M := hM_sub6
  let Z_m : Fin L → Ω → ℝ := fun k ↦ (hZ_law k).aemeasurable.mk (fun ω ↦ Z ω k)
  have hZm_meas : ∀ k, Measurable (Z_m k) := fun k ↦ (hZ_law k).aemeasurable.measurable_mk
  have hZm_ae : ∀ k, (fun ω ↦ Z ω k) =ᵐ[P] Z_m k := fun k ↦ (hZ_law k).aemeasurable.ae_eq_mk
  have hZm_all_ae : ∀ᵐ ω ∂P, ∀ k : Fin L, Z ω k = Z_m k ω := ae_all_iff.mpr hZm_ae
  have hZm_indep : iIndepFun Z_m P := (iIndepFun_congr hZm_ae).mp hZ_indep
  have hj_le : ∀ j ∈ Finset.univ.erase i₀,
      (∫ ω, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P) ≤
        N⁻¹ * (M * (2 / Real.exp 2 + 36 * Real.exp 4 * M)) := by
    intro j hj
    have hvj : v j = 0 := hv_other j (Finset.ne_of_mem_erase hj)
    let S_rem : Finset (Fin L) := (Finset.univ.erase i₀).erase j
    have hS_rem_card : S_rem.card = L - 2 := by
      dsimp [S_rem]
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]; omega
    let B_m : Ω → ℝ := fun ω ↦ ∑ k ∈ S_rem, Real.exp (2 * Z_m k ω)
    have hBm_meas : Measurable B_m := Finset.measurable_fun_sum S_rem fun k _ ↦
      Real.measurable_exp.comp (measurable_const.mul (hZm_meas k))
    let E_lo : Set Ω := {ω | B_m ω < N * Real.exp 2 / 2}
    have hE_meas : MeasurableSet E_lo := measurableSet_lt hBm_meas measurable_const
    rw [← integral_add_compl hE_meas (hterm_int j)]
    have hcompl_bound :
        (∫ ω in E_loᶜ, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P) ≤
          N⁻¹ * (M * (2 / Real.exp 2)) := by
      let g_dom : Ω → ℝ := fun ω ↦ (2 / (N * Real.exp 2)) * (Real.exp (2 * Z ω j) * Z ω j ^ 6)
      have hg_int : Integrable g_dom P :=
        (((hZ_law j).integrable_comp (integrable_pow_mul_exp_gaussianReal 6 2)).const_mul
          (2 / (N * Real.exp 2))).congr (Filter.Eventually.of_forall fun ω ↦ by
            dsimp [g_dom]; ring)
      have hae_le : ∀ᵐ ω ∂P, ω ∈ E_loᶜ →
          negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ≤ g_dom ω := by
        filter_upwards [hZm_all_ae] with ω hω hnot
        simp only [E_lo, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hnot
        have hBm_eq : B_m ω = ∑ k ∈ S_rem, Real.exp (-2 * (2 * v k - Z ω k)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hω k, hv_other k (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))]
            congr 1; ring
        have hdenom_ge : N * Real.exp 2 / 2 ≤ ∑ k : Fin L, Real.exp (-2 * (2 * v k - Z ω k)) :=
          hnot.trans (hBm_eq ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_rem)
            fun _ _ _ ↦ Real.exp_nonneg _)
        have hnum_eq : Real.exp (-2 * (2 * v j - Z ω j)) * (2 * v j - Z ω j) ^ 6 =
            Real.exp (2 * Z ω j) * Z ω j ^ 6 := by
          rw [hvj, show -2 * (2 * (0 : ℝ) - Z ω j) = 2 * Z ω j by ring]; ring
        dsimp [negOneWeight, g_dom]
        rw [div_mul_eq_mul_div, hnum_eq]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_ge).trans_eq
          (by ring)
      calc (∫ ω in E_loᶜ, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P)
          ≤ ∫ ω in E_loᶜ, g_dom ω ∂P := setIntegral_mono_ae_restrict (hterm_int j).integrableOn
            hg_int.integrableOn ((ae_restrict_iff' hE_meas.compl).mpr hae_le)
        _ ≤ ∫ ω, g_dom ω ∂P := setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun ω ↦
            by dsimp [g_dom]; positivity)
        _ = (2 / (N * Real.exp 2)) * ∫ x : ℝ, Real.exp (2 * x) * x ^ 6 ∂(gaussianReal 0 1) := by
            have hint : (∫ ω, Real.exp (2 * Z ω j) * Z ω j ^ 6 ∂P) =
                ∫ x : ℝ, Real.exp (2 * x) * x ^ 6 ∂(gaussianReal 0 1) :=
              (hZ_law j).integral_comp (f := fun x : ℝ ↦ Real.exp (2 * x) * x ^ 6)
                ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
                  (measurable_id.pow_const 6)).aestronglyMeasurable
            dsimp [g_dom]; rw [integral_const_mul, hint]
        _ ≤ (2 / (N * Real.exp 2)) * M := mul_le_mul_of_nonneg_left hM_exp6 (by positivity)
        _ = N⁻¹ * (M * (2 / Real.exp 2)) := by ring
    have hE_indep_int :
        (∫ ω in E_lo, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P) ≤ P.real E_lo * M := by
      have h6_int_j : Integrable (fun ω ↦ Z ω j ^ 6) P :=
        (h6_int j).congr (Filter.Eventually.of_forall fun ω ↦ by simp only [hvj]; ring)
      have h6m_int : Integrable (fun ω ↦ Z_m j ω ^ 6) P :=
        h6_int_j.congr ((hZm_ae j).fun_comp (fun x : ℝ ↦ x ^ 6))
      have hind_sub := hZm_indep.indepFun_finset S_rem {j}
        (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j _)) hZm_meas
      let φ : (S_rem → ℝ) → ℝ := fun u ↦
        (Set.Iio (N * Real.exp 2 / 2)).indicator (1 : ℝ → ℝ) (∑ k : S_rem, Real.exp (2 * u k))
      have hφ_meas : Measurable φ := (measurable_const.indicator measurableSet_Iio).comp
        (Finset.measurable_fun_sum Finset.univ fun k _ ↦
          Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply k)))
      have hind_ind : IndepFun (E_lo.indicator (1 : Ω → ℝ)) (fun ω ↦ Z_m j ω ^ 6) P := by
        have hc := hind_sub.comp hφ_meas
          ((measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩).pow_const 6)
        have hφ_eq : (fun ω ↦ φ (fun i : S_rem ↦ Z_m i ω)) = E_lo.indicator (1 : Ω → ℝ) := by
          ext ω; dsimp [φ, E_lo]
          rw [Finset.sum_attach S_rem (fun k ↦ Real.exp (2 * Z_m k ω))]
          change (Set.Iio (N * Real.exp 2 / 2)).indicator 1 (B_m ω) = _
          by_cases hω : B_m ω < N * Real.exp 2 / 2 <;> simp [hω]
        rwa [← hφ_eq]
      have hmul_eq : (∫ ω, E_lo.indicator (1 : Ω → ℝ) ω * Z_m j ω ^ 6 ∂P) =
          ∫ ω in E_lo, Z_m j ω ^ 6 ∂P := by
        rw [← integral_indicator hE_meas]; congr 1; ext ω; by_cases hω : ω ∈ E_lo <;> simp [hω]
      calc (∫ ω in E_lo, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P)
          ≤ ∫ ω in E_lo, Z ω j ^ 6 ∂P :=
            setIntegral_mono_on (hterm_int j).integrableOn h6_int_j.integrableOn hE_meas
              fun ω _ ↦ by
                rw [hvj, show (2 * (0 : ℝ) - Z ω j) ^ 6 = Z ω j ^ 6 by ring]
                exact (mul_le_mul_of_nonneg_right (negOneWeight_le_one _ _ _)
                  (by positivity)).trans_eq (one_mul _)
        _ = ∫ ω in E_lo, Z_m j ω ^ 6 ∂P := setIntegral_congr_ae hE_meas
            ((hZm_ae j).mono fun ω hω _ ↦ by dsimp only at hω; rw [hω])
        _ = ∫ ω, E_lo.indicator (1 : Ω → ℝ) ω * Z_m j ω ^ 6 ∂P := hmul_eq.symm
        _ = (∫ ω, E_lo.indicator (1 : Ω → ℝ) ω ∂P) * (∫ ω, Z_m j ω ^ 6 ∂P) :=
            hind_ind.integral_fun_mul_eq_mul_integral
              (measurable_const.indicator hE_meas).aestronglyMeasurable h6m_int.aestronglyMeasurable
        _ = P.real E_lo * ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1) := by
            have heq6 : (∫ ω, Z ω j ^ 6 ∂P) = ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1) :=
              (hZ_law j).integral_comp (f := fun x : ℝ ↦ x ^ 6)
                (measurable_id.pow_const 6).aestronglyMeasurable
            have heq_m : (∫ ω, Z_m j ω ^ 6 ∂P) = ∫ ω, Z ω j ^ 6 ∂P :=
              integral_congr_ae
                ((hZm_ae j).symm.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
            rw [integral_indicator_one hE_meas, heq_m, heq6]
        _ ≤ P.real E_lo * M := mul_le_mul_of_nonneg_left hM_x6 measureReal_nonneg
    have hE_prob : P.real E_lo ≤ N⁻¹ * (36 * Real.exp 4 * M) := by
      let c : ℝ := N * Real.exp 2 / 6
      have hc_pos : 0 < c := by positivity
      have hmean : (∫ x : ℝ, Real.exp (2 * x) ∂(gaussianReal 0 1)) = Real.exp 2 := by
        simpa [show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using
          TauCeti.Probability.gaussian_exp_integral 2
      have hcheb := probReal_chebyshev_sum_sub_gt_le hZ_law hZ_indep hZm_ae S_rem 1
        (φ := fun x : ℝ ↦ Real.exp (2 * x))
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))
        (by simpa using memLp_two_pow_mul_exp_gaussianReal 0 2) hc_pos
      rw [hS_rem_card, hmean] at hcheb
      have hsub : E_lo ⊆ {ω | c ≤ |1 * ∑ k ∈ S_rem, Real.exp (2 * Z_m k ω) -
          1 * ((L - 2 : ℕ) : ℝ) * Real.exp 2|} := by
        intro ω hω; simp only [E_lo, B_m, Set.mem_ofPred_eq, one_mul] at hω ⊢
        have hN_le : 2 * N ≤ 3 * ((L - 2 : ℕ) : ℝ) := by
          dsimp [N]; exact_mod_cast (show 2 * (L - 1) ≤ 3 * (L - 2) by omega)
        have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
        have hgap : c ≤ ((L - 2 : ℕ) : ℝ) * Real.exp 2 - ∑ k ∈ S_rem, Real.exp (2 * Z_m k ω) := by
          dsimp [c]; nlinarith
        exact hgap.trans (by linarith [neg_le_abs (∑ k ∈ S_rem, Real.exp (2 * Z_m k ω) -
          ((L - 2 : ℕ) : ℝ) * Real.exp 2)])
      have hL2_le : ((L - 2 : ℕ) : ℝ) ≤ N := by
        dsimp [N]; exact_mod_cast (show L - 2 ≤ L - 1 by omega)
      have he_sq : (Real.exp 2) ^ 2 = Real.exp 4 := by rw [sq, ← Real.exp_add]; congr 1; norm_num
      have hexp4_ge : 1 ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
      calc P.real E_lo
          ≤ (1 ^ 2 * ((L - 2 : ℕ) : ℝ) *
              variance (fun x : ℝ ↦ Real.exp (2 * x)) (gaussianReal 0 1)) / c ^ 2 :=
            (measureReal_mono hsub).trans hcheb
        _ ≤ (N * M) / (N * Real.exp 2 / 6) ^ 2 := div_le_div_of_nonneg_right (by
            rw [one_pow, one_mul]; exact mul_le_mul hL2_le hM_var0 (variance_nonneg _ _) hN_pos.le)
            (sq_nonneg _)
        _ = (36 * M) / (N * Real.exp 4) := by
            rw [div_pow, mul_pow, he_sq]; field_simp [hN_pos.ne', (Real.exp_pos 4).ne']; norm_num
        _ ≤ N⁻¹ * (36 * Real.exp 4 * M) := by
            rw [show (36 * M) / (N * Real.exp 4) = N⁻¹ * (36 * M / Real.exp 4) by ring]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hN_pos.le)
            have hdiv : 36 * M / Real.exp 4 ≤ 36 * M := div_le_self (by positivity) hexp4_ge
            nlinarith [show 0 ≤ 36 * M by positivity]
    calc (∫ ω in E_lo, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P) +
            (∫ ω in E_loᶜ, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P)
        ≤ P.real E_lo * M + N⁻¹ * (M * (2 / Real.exp 2)) := add_le_add hE_indep_int hcompl_bound
      _ ≤ (N⁻¹ * (36 * Real.exp 4 * M)) * M + N⁻¹ * (M * (2 / Real.exp 2)) :=
          add_le_add (mul_le_mul_of_nonneg_right hE_prob (by linarith)) le_rfl
      _ = N⁻¹ * (M * (2 / Real.exp 2 + 36 * Real.exp 4 * M)) := by ring
  have hsum_erase : (∑ j ∈ Finset.univ.erase i₀,
        ∫ ω, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P) ≤
        M * (2 / Real.exp 2 + 36 * Real.exp 4 * M) := by
    calc ∑ j ∈ Finset.univ.erase i₀, ∫ ω, negOneWeight v (Z ω) j * (2 * v j - Z ω j) ^ 6 ∂P
        ≤ ∑ _j ∈ Finset.univ.erase i₀, N⁻¹ * (M * (2 / Real.exp 2 + 36 * Real.exp 4 * M)) :=
          Finset.sum_le_sum hj_le
      _ = N * (N⁻¹ * (M * (2 / Real.exp 2 + 36 * Real.exp 4 * M))) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = M * (2 / Real.exp 2 + 36 * Real.exp 4 * M) := mul_inv_cancel_left₀ hN_pos.ne' _
  linarith

/-- **Counterexample 2** (finite-`R` radial-slice complement to Lemma 4's refutation,
`AttentionLearningv6.tex:238-240, 1059-1062`): in dimension `d = 1` (`ξ : EuclideanSpace ℝ (Fin 1)`
with `‖ξ‖ = 1`) at inverse temperature `β = 2` and signal strength `θ = 2`, there exists `L₀ ≥ 4`
such that for every token count `L ≥ L₀`, every single-informative-token partition `v : Fin L → ℝ`
(`v i₀ = 1` and `v j = 0` for `j ≠ i₀`), and every probability space `(Ω, P)` carrying standard
Gaussian token noise `z`, the derivative of the 1D radial slice `ρ ↦ J_1(ρ • ξ)` at `ρ = -1`
is strictly negative (`deriv (fun ρ ↦ J_1(ρ • ξ)) (-1) < 0`). -/
theorem counterexample_lemma4_negative_deriv_at_neg_one
    {ξ : EuclideanSpace ℝ (Fin 1)} (hξ : ‖ξ‖ = 1) :
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧
      ∀ {L : ℕ}, L₀ ≤ L →
        ∀ (v : Fin L → ℝ) (i₀ : Fin L),
          v i₀ = 1 → (∀ j : Fin L, j ≠ i₀ → v j = 0) →
          ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (z : Ω → Fin L → EuclideanSpace ℝ (Fin 1)),
            IsTokenNoise P z →
            deriv (fun ρ : ℝ ↦ populationObjective P 2
              (fun ω ↦ tokenMatrix v 2 ξ (z ω)) (ρ • ξ)) (-1 : ℝ) < 0 := by
  obtain ⟨M, hM_pos, hM_bounds⟩ := exists_uniform_gaussian_moment_bound
  let e2 : ℝ := Real.exp 2
  let δ : ℝ := e2 / 32
  have hδ_pos : 0 < δ := by positivity
  let C₂ : ℝ := 64 * (M + M * (2 / e2 + 36 * Real.exp 4 * M))
  let C_bad : ℝ := 3 * M / δ ^ 2 + 2 * M / δ
  obtain ⟨K, hK⟩ := exists_nat_gt (max (4 * C_bad) (25 * C_bad * C₂))
  refine ⟨max 4 (K + 1), le_max_left 4 (K + 1), ?_⟩
  intro L hL v i₀ hv_i₀ hv_other Ω _ P _ z hz
  have hL4 : 4 ≤ L := le_trans (le_max_left 4 (K + 1)) hL
  have hKL : K + 1 ≤ L := le_trans (le_max_right 4 (K + 1)) hL
  have : NeZero L := ⟨by omega⟩
  let N : ℝ := ((L - 1 : ℕ) : ℝ)
  have hN_gt : max (4 * C_bad) (25 * C_bad * C₂) < N :=
    lt_of_lt_of_le hK (by dsimp [N]; exact_mod_cast (show K ≤ L - 1 by omega))
  have hN_pos : 0 < N := lt_trans (by positivity) hN_gt
  let Z : Ω → Fin L → ℝ := fun ω i ↦ -inner ℝ (z ω i) ξ
  have hZ_law : ∀ i, HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P :=
    fun i ↦ hasLaw_neg_inner_oneDim hξ (hz.1 i)
  have hZ_indep : iIndepFun (fun i ω ↦ Z ω i) P :=
    (hz.2.comp (fun _ u ↦ -inner ℝ ξ u)
      (fun _ ↦ (innerSL ℝ ξ).continuous.neg.measurable)).congr fun i ↦
      Filter.Eventually.of_forall fun ω ↦ by dsimp [Z]; rw [real_inner_comm]
  rw [(hasDerivAt_populationObjective_oneDim v hξ hz).deriv]
  obtain ⟨hf_memLp, hsq_bound⟩ := memLp_two_negOneDerivIntegrand_and_sq_le hL4 hv_i₀ hv_other
    hZ_law hZ_indep hM_pos hM_bounds.1 hM_bounds.2.2.2.2.2.1 hM_bounds.2.2.2.2.2.2.1
    hM_bounds.2.2.2.2.2.2.2
  have hf_int : Integrable (fun ω ↦ negOneDerivIntegrand v (Z ω)) P :=
    hf_memLp.integrable one_le_two
  have hf_sq_int : Integrable (fun ω ↦ (negOneDerivIntegrand v (Z ω)) ^ 2) P :=
    (memLp_two_iff_integrable_sq hf_memLp.aestronglyMeasurable).mp hf_memLp
  let Z_m : Fin L → Ω → ℝ := fun k ↦ (hZ_law k).aemeasurable.mk (fun ω ↦ Z ω k)
  have hZm_meas : ∀ k, Measurable (Z_m k) := fun k ↦ (hZ_law k).aemeasurable.measurable_mk
  have hZm_ae : ∀ k, (fun ω ↦ Z ω k) =ᵐ[P] Z_m k := fun k ↦ (hZ_law k).aemeasurable.ae_eq_mk
  have hZm_all_ae : ∀ᵐ ω ∂P, ∀ k : Fin L, Z ω k = Z_m k ω := ae_all_iff.mpr hZm_ae
  let S₀_m : Ω → ℝ := fun ω ↦ N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * Z_m j ω)
  let S₁_m : Ω → ℝ := fun ω ↦ N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Z_m j ω * Real.exp (2 * Z_m j ω)
  let S₂_m : Ω → ℝ :=
    fun ω ↦ N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Z_m j ω ^ 2 * Real.exp (2 * Z_m j ω)
  let T₀_m : Ω → ℝ := fun ω ↦ N⁻¹ * Real.exp (-4 + 2 * Z_m i₀ ω)
  let T₁_m : Ω → ℝ := fun ω ↦ N⁻¹ * (Real.exp (-4 + 2 * Z_m i₀ ω) * (2 - Z_m i₀ ω))
  have hS₀_meas : Measurable S₀_m := measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦
    Real.measurable_exp.comp (measurable_const.mul (hZm_meas j)))
  have hS₁_meas : Measurable S₁_m := measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦
    (hZm_meas j).mul (Real.measurable_exp.comp (measurable_const.mul (hZm_meas j))))
  have hS₂_meas : Measurable S₂_m := measurable_const.mul (Finset.measurable_fun_sum _ fun j _ ↦
    ((hZm_meas j).pow_const 2).mul (Real.measurable_exp.comp (measurable_const.mul (hZm_meas j))))
  have hT₀_meas : Measurable T₀_m := measurable_const.mul (Real.measurable_exp.comp
    (measurable_const.add (measurable_const.mul (hZm_meas i₀))))
  have hT₁_meas : Measurable T₁_m := measurable_const.mul ((Real.measurable_exp.comp
    (measurable_const.add (measurable_const.mul (hZm_meas i₀)))).mul
    (measurable_const.sub (hZm_meas i₀)))
  let E₁ : Set Ω := {ω | δ < |S₀_m ω - e2|}
  let E₂ : Set Ω := {ω | δ < |S₁_m ω - 2 * e2|}
  let E₃ : Set Ω := {ω | δ < |S₂_m ω - 5 * e2|}
  let E₄ : Set Ω := {ω | δ < T₀_m ω}
  let E₅ : Set Ω := {ω | δ < |T₁_m ω|}
  let E_bad : Set Ω := E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅
  have hE_bad_meas : MeasurableSet E_bad :=
    ((((measurableSet_lt measurable_const (hS₀_meas.sub measurable_const).norm).union
      (measurableSet_lt measurable_const (hS₁_meas.sub measurable_const).norm)).union
      (measurableSet_lt measurable_const (hS₂_meas.sub measurable_const).norm)).union
      (measurableSet_lt measurable_const hT₀_meas)).union
      (measurableSet_lt measurable_const hT₁_meas.norm)
  have hE₁_prob : P.real E₁ ≤ (M / δ ^ 2) / N :=
    probReal_chebyshev_erase_gt_le (by omega : 2 ≤ L) i₀ hZ_law hZ_indep hZm_ae
      (fun x : ℝ ↦ Real.exp (2 * x)) (Real.measurable_exp.comp (measurable_const.mul measurable_id))
      (by simpa using memLp_two_pow_mul_exp_gaussianReal 0 2)
      (by simpa [e2, show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using
        TauCeti.Probability.gaussian_exp_integral 2)
      hM_bounds.1 hδ_pos
  have hE₂_prob : P.real E₂ ≤ (M / δ ^ 2) / N :=
    probReal_chebyshev_erase_gt_le (by omega : 2 ≤ L) i₀ hZ_law hZ_indep hZm_ae
      (fun x : ℝ ↦ x * Real.exp (2 * x))
      (measurable_id.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
      (by simpa using memLp_two_pow_mul_exp_gaussianReal 1 2)
      (by simpa [e2, show (2 : ℝ) ^ 2 / 2 = 2 by norm_num] using
        TauCeti.Probability.gaussian_x_exp_integral 2)
      hM_bounds.2.1 hδ_pos
  have hE₃_prob : P.real E₃ ≤ (M / δ ^ 2) / N :=
    probReal_chebyshev_erase_gt_le (by omega : 2 ≤ L) i₀ hZ_law hZ_indep hZm_ae
      (fun x : ℝ ↦ x ^ 2 * Real.exp (2 * x))
      ((measurable_id.pow_const 2).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
      (memLp_two_pow_mul_exp_gaussianReal 2 2) integral_sq_mul_exp_two_gaussianReal
      hM_bounds.2.2.1 hδ_pos
  have hE₄_prob : P.real E₄ ≤ (M / δ) / N := by
    have hφ_int : Integrable (fun x : ℝ ↦ Real.exp (-4 + 2 * x)) (gaussianReal 0 1) := by
      rw [show (fun x : ℝ ↦ Real.exp (-4 + 2 * x)) = fun x ↦ Real.exp (-4) * Real.exp (2 * x) from
        funext fun x ↦ Real.exp_add (-4) (2 * x)]
      exact (integrable_exp_mul_gaussianReal 2).const_mul _
    have hM₄ : (∫ x : ℝ, |Real.exp (-4 + 2 * x)| ∂(gaussianReal 0 1)) ≤ M := by
      simpa only [abs_of_pos (Real.exp_pos _)] using hM_bounds.2.2.2.1
    have hsub : E₄ ⊆ {ω | δ < N⁻¹ * |Real.exp (-4 + 2 * Z_m i₀ ω)|} := fun ω hω ↦ by
      simpa only [E₄, T₀_m, Set.mem_ofPred_eq, abs_of_pos (Real.exp_pos _)] using hω
    exact (measureReal_mono hsub).trans (probReal_inv_mul_abs_gt_le (hZ_law i₀) (hZm_ae i₀)
      (Real.measurable_exp.comp (measurable_const.add (measurable_const.mul measurable_id)))
      hφ_int hM₄ hN_pos hδ_pos)
  have hE₅_prob : P.real E₅ ≤ (M / δ) / N := by
    have hφ_int : Integrable (fun x : ℝ ↦ Real.exp (-4 + 2 * x) * (2 - x)) (gaussianReal 0 1) := by
      rw [show (fun x : ℝ ↦ Real.exp (-4 + 2 * x) * (2 - x)) = fun x ↦ Real.exp (-4) *
          (2 * (x ^ 0 * Real.exp (2 * x)) - x ^ 1 * Real.exp (2 * x)) from funext fun x ↦ by
        rw [Real.exp_add]; ring]
      exact (((integrable_pow_mul_exp_gaussianReal 0 2).const_mul 2).sub
        (integrable_pow_mul_exp_gaussianReal 1 2)).const_mul _
    have hsub : E₅ ⊆ {ω | δ < N⁻¹ * |Real.exp (-4 + 2 * Z_m i₀ ω) * (2 - Z_m i₀ ω)|} :=
      fun ω hω ↦ by
        simpa only [E₅, T₁_m, Set.mem_ofPred_eq, abs_mul,
          abs_of_pos (inv_pos.mpr hN_pos)] using hω
    exact (measureReal_mono hsub).trans (probReal_inv_mul_abs_gt_le (hZ_law i₀) (hZm_ae i₀)
      ((Real.measurable_exp.comp (measurable_const.add (measurable_const.mul measurable_id))).mul
        (measurable_const.sub measurable_id)) hφ_int hM_bounds.2.2.2.2.1 hN_pos hδ_pos)
  have hE_bad_prob : P.real E_bad ≤ C_bad / N := by
    have hu : P.real E_bad ≤ P.real E₁ + P.real E₂ + P.real E₃ + P.real E₄ + P.real E₅ := by
      linarith [measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅,
        measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃) E₄,
        measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃, measureReal_union_le (μ := P) E₁ E₂]
    dsimp [C_bad]; linarith [show (3 * M / δ ^ 2 + 2 * M / δ) / N =
      (M / δ ^ 2) / N + (M / δ ^ 2) / N + (M / δ ^ 2) / N + (M / δ) / N + (M / δ) / N by ring]
  have hE_bad_quarter : P.real E_bad ≤ 1 / 4 :=
    hE_bad_prob.trans ((div_le_iff₀ hN_pos).mpr (by linarith [le_trans (le_max_left _ _) hN_gt.le]))
  have hE_bad_sq : P.real E_bad * (∫ ω, (negOneDerivIntegrand v (Z ω)) ^ 2 ∂P) ≤ (1 / 25 : ℝ) := by
    have h25 : 25 * C_bad * C₂ ≤ N := le_trans (le_max_right _ _) hN_gt.le
    calc P.real E_bad * (∫ ω, (negOneDerivIntegrand v (Z ω)) ^ 2 ∂P)
        ≤ (C_bad / N) * C₂ := mul_le_mul hE_bad_prob hsq_bound
          (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = (C_bad * C₂) / N := by ring
      _ ≤ 1 / 25 := (div_le_iff₀ hN_pos).mpr (by linarith)
  have h_bad_int : (∫ ω in E_bad, negOneDerivIntegrand v (Z ω) ∂P) ≤ 1 / 5 :=
    setIntegral_le_one_fifth_of_measureReal_mul_sq_le hE_bad_meas hf_int hf_sq_int hE_bad_sq
  have h_good_ae : ∀ᵐ ω ∂P, ω ∈ E_badᶜ → negOneDerivIntegrand v (Z ω) ≤ -(2 / 5 : ℝ) := by
    filter_upwards [hZm_all_ae] with ω hω hnot
    simp only [E_bad, E₁, E₂, E₃, E₄, E₅, Set.mem_compl_iff, Set.mem_union,
      Set.mem_ofPred_eq, not_or, not_lt] at hnot
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hnot
    rw [show S₀_m ω = N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * Z ω j) by
      dsimp [S₀_m]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]] at h1
    rw [show S₁_m ω = N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * Z ω j) * Z ω j by
      dsimp [S₁_m]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]; ring] at h2
    rw [show S₂_m ω = N⁻¹ * ∑ j ∈ Finset.univ.erase i₀, Real.exp (2 * Z ω j) * Z ω j ^ 2 by
      dsimp [S₂_m]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]; ring] at h3
    rw [show T₀_m ω = N⁻¹ * Real.exp (-4 + 2 * Z ω i₀) by dsimp [T₀_m]; rw [hω i₀]] at h4
    rw [show T₁_m ω = N⁻¹ * (Real.exp (-4 + 2 * Z ω i₀) * (2 - Z ω i₀)) by
      dsimp [T₁_m]; rw [hω i₀]] at h5
    exact negOneDerivIntegrand_le_neg_two_fifths (by omega : 2 ≤ L) hv_i₀ hv_other (Z ω)
      h1 h2 h3 h4 h5
  have h_good_int : (∫ ω in E_badᶜ, negOneDerivIntegrand v (Z ω) ∂P) ≤ -(3 / 10 : ℝ) := by
    have hcompl_ge : (3 / 4 : ℝ) ≤ P.real E_badᶜ := by
      rw [probReal_compl_eq_one_sub hE_bad_meas]; linarith
    calc (∫ ω in E_badᶜ, negOneDerivIntegrand v (Z ω) ∂P)
        ≤ ∫ _ω in E_badᶜ, (-(2 / 5 : ℝ)) ∂P := setIntegral_mono_ae_restrict hf_int.integrableOn
          (integrable_const _).integrableOn ((ae_restrict_iff' hE_bad_meas.compl).mpr h_good_ae)
      _ = P.real E_badᶜ * (-(2 / 5 : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (3 / 4 : ℝ) * (-(2 / 5 : ℝ)) := by nlinarith
      _ = -(3 / 10 : ℝ) := by norm_num
  rw [← integral_add_compl hE_bad_meas hf_int]; linarith

end CounterexampleLemma4

end Papers.arxiv_2606_22406
