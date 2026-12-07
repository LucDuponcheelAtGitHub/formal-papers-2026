module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_11523.UniformPermutation

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic $L_1$ Risk and URP $L_1$-to-$L_2$ Limit (`arXiv:2603.11523v2`)

This module formalizes Theorem `thm:l1_approx` (Section 2.2 / Appendix A.3) and Corollary
`cor:l1_to_l2` (Section 2.6 / Appendix A.3) of Mingen Pan, *"Strict Optimality of Frequency and
Distribution Estimation Under Local Differential Privacy"* (`arXiv:2603.11523v2`):

- `tendsto_sqrt_mul_distL1Loss_linearEstimator` and `tendsto_sqrt_mul_freqL1Loss_linearEstimator`:
  asymptotic $L_1$ risk $\lim_{n \to \infty} \sqrt{n}\,L_1 = \sum_x \sqrt{\frac{2}{\pi}
  n\,\mathrm{Var}(\hat{r}(x))}$ via Lyapunov's central limit theorem and $L^2$-bounded moment
  convergence.
- `tendsto_freqL1Loss_sub_sqrt_var`: universal asymptotic equivalence between $\sqrt{n}\,L_1$
  and $\sum_x \sqrt{\frac{2}{\pi} n\,\mathrm{Var}(\hat{f}(x))}$ for arbitrary dataset sequences.
- `tendsto_sqrt_mul_worstDistL1Loss_urp` and `tendsto_sqrt_mul_worstFreqL1Loss_urp` (with $L_2$
  identifications `tendsto_sqrt_mul_worstDistL1Loss_urp_eq_l2` and
  `tendsto_sqrt_mul_worstFreqL1Loss_urp_eq_l2`): $\lim_{n \to \infty}
  \sqrt{n}\,\mathcal{L}_1(\mathrm{URP}(P, Q), n) = \sqrt{\frac{2d}{\pi} \cdot
  n\,\mathcal{L}_2(\mathrm{URP}(P, Q), n)}$.

## Source correspondence
- `usenix.tex` lines 201–207, 422–428, and 889–910
  (`arXiv:2603.11523v2`).

## Formalization Notes
None.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Convexity TauCeti.Probability
open Filter Topology

namespace Papers.arxiv_2603_11523

section AsymptoticL1CLT

/-- Unified bounded independent triangular-array $L^1$ CLT on product measures over `Fin m`. -/
private lemma tendsto_abs_integral_pi_triangular_array {m : ℕ} (nseq : ℕ → ℕ)
    (hnseq : Tendsto nseq atTop atTop) (ν : (k : ℕ) → Fin (nseq k) → Measure (Fin m))
    [∀ k i, IsProbabilityMeasure (ν k i)] (a : Fin m → ℝ) {v : ℝ}
    (hv : Tendsto (fun k ↦ (1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), Var[a; ν k i])
      atTop (𝓝 v)) :
    Tendsto
      (fun k ↦ √(nseq k : ℝ) * ∫ O : Fin (nseq k) → Fin m,
        |(∑ o : Fin m, a o * responseFreq O o) -
          (1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), ∫ o, a o ∂(ν k i)| ∂Measure.pi (ν k))
      atTop (𝓝 √(2 * v / Real.pi)) := by
  have hv_nonneg : 0 ≤ v := ge_of_tendsto hv (Eventually.of_forall fun k ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ variance_nonneg _ _))
  let v_nn : ℝ≥0 := ⟨v, hv_nonneg⟩
  let P : (k : ℕ) → Measure (Fin (nseq k) → Fin m) := fun k ↦ Measure.pi (ν k)
  let μ_i : (k : ℕ) → Fin (nseq k) → ℝ := fun k i ↦ ∫ o, a o ∂(ν k i)
  let W : (k : ℕ) → Fin (nseq k) → (Fin (nseq k) → Fin m) → ℝ :=
    fun k i O ↦ (√(nseq k : ℝ))⁻¹ * (a (O i) - μ_i k i)
  let Y : (k : ℕ) → ℕ → (Fin (nseq k) → Fin m) → ℝ :=
    fun k j O ↦ if hj : j < nseq k then W k ⟨j, hj⟩ O else 0
  let B : ℝ := ∑ o : Fin m, |a o|
  have hB_le : ∀ o : Fin m, |a o| ≤ B := fun o ↦
    Finset.single_le_sum (fun o' _ ↦ abs_nonneg (a o')) (Finset.mem_univ o)
  have hμ_bound : ∀ k i, |μ_i k i| ≤ B := fun k i ↦
    abs_integral_le_integral_abs.trans ((integral_mono Integrable.of_finite (integrable_const B)
      fun o ↦ hB_le o).trans_eq (by simp))
  have hW_bound : ∀ k i (O : Fin (nseq k) → Fin m), |W k i O| ≤ (√(nseq k : ℝ))⁻¹ * (2 * B) :=
    fun k i O ↦ by
      dsimp only [W]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((abs_sub_le (a (O i)) 0 (μ_i k i)).trans (by
        simpa [two_mul] using add_le_add (hB_le (O i)) (hμ_bound k i)))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hcomp : ∀ k (i : Fin (nseq k)) (f : Fin m → ℝ),
      ∫ O : Fin (nseq k) → Fin m, f (O i) ∂P k = ∫ o : Fin m, f o ∂(ν k i) := fun k i f ↦
    integral_comp_eval (μ := ν k) (i := i) (measurable_of_finite f).aestronglyMeasurable
  have hn_ge1 : ∀ᶠ k in atTop, 1 ≤ nseq k := hnseq (Ici_mem_atTop 1)
  have hlyap : Tendsto
      (fun k ↦ ∑ j ∈ Finset.range (nseq k), ∫ O, |Y k j O| ^ (2 + (2 : ℝ)) ∂(P k))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun k : ℕ ↦ (2 * B) ^ 4 / (nseq k : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (2 * B) ^ 4)).div_atTop
        (tendsto_natCast_atTop_atTop.comp hnseq)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun k ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
    filter_upwards [hn_ge1] with k hk
    have hk_pos : (0 : ℝ) < nseq k := by positivity
    have hterm : ∀ j ∈ Finset.range (nseq k),
        ∫ O, |Y k j O| ^ (2 + (2 : ℝ)) ∂(P k) ≤ (2 * B) ^ 4 / (nseq k : ℝ) ^ 2 := fun j hj ↦ by
      have hj' : j < nseq k := Finset.mem_range.mp hj
      refine (integral_mono Integrable.of_finite
        (integrable_const (((√(nseq k : ℝ))⁻¹ * (2 * B)) ^ 4)) fun O ↦ ?_).trans_eq (by
        rw [integral_const, probReal_univ, one_smul, mul_pow, inv_pow,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hk_pos.le]; field_simp [hk_pos.ne'])
      rw [show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [Y]; rw [dite_eq_left hj']
      exact pow_le_pow_left₀ (abs_nonneg _) (hW_bound k ⟨j, hj'⟩ O) 4
    exact (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk_pos.ne'])
  have hW_indep : ∀ k, iIndepFun (W k) (P k) := fun k ↦
    (iIndepFun_pi (μ := ν k) fun _ ↦ aemeasurable_id).comp
      (fun i o ↦ (√(nseq k : ℝ))⁻¹ * (a o - μ_i k i)) fun _ ↦ measurable_of_finite _
  have hY_indep : ∀ k, iIndepFun ((Finset.range (nseq k)).restrict (Y k)) (P k) := fun k ↦ by
    let ι : ↥(Finset.range (nseq k)) → Fin (nseq k) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hpre := (hW_indep k).precomp (g := ι) fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
    rwa [show (fun (j : ↥(Finset.range (nseq k))) O ↦ W k (ι j) O) =
        (Finset.range (nseq k)).restrict (Y k) from funext fun j ↦ funext fun O ↦ by
      dsimp only [Finset.restrict, Y, ι]; rw [dite_eq_left (Finset.mem_range.mp j.2)]] at hpre
  have hW_mean : ∀ k i, ∫ O, W k i O ∂(P k) = 0 := fun k i ↦ by
    dsimp only [W]
    rw [integral_const_mul, hcomp k i (fun o ↦ a o - μ_i k i),
      integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul]; simp [μ_i]
  have hY_mean : ∀ k, ∀ j < nseq k, ∫ O, Y k j O ∂(P k) = 0 := fun k j hj ↦ by
    rw [show Y k j = W k ⟨j, hj⟩ from funext fun O ↦ dite_eq_left hj]; exact hW_mean k ⟨j, hj⟩
  have hY_var : Tendsto (fun k ↦ ∑ j ∈ Finset.range (nseq k), ∫ O, Y k j O ^ 2 ∂(P k))
      atTop (𝓝 (v_nn : ℝ)) := by
    refine hv.congr' ?_
    filter_upwards [hn_ge1] with k hk
    have hk_pos : (0 : ℝ) < nseq k := by positivity
    rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun O ↦ Y k i.1 O ^ 2) = fun O ↦ (nseq k : ℝ)⁻¹ * (a (O i) - μ_i k i) ^ 2 from
      funext fun O ↦ by dsimp only [Y]; rw [dite_eq_left i.2]; dsimp only [W]; rw [mul_pow,
        inv_pow, Real.sq_sqrt hk_pos.le],
      integral_const_mul, hcomp k i (fun o ↦ (a o - μ_i k i) ^ 2),
      variance_eq_integral (measurable_of_finite _).aemeasurable, one_div]
  have hZ : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v_nn) (gaussianReal 0 v_nn) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hdist : TendstoInDistribution (fun k O ↦ ∑ j ∈ Finset.range (nseq k), Y k j O)
      atTop (id : ℝ → ℝ) P (gaussianReal 0 v_nn) :=
    tendstoInDistribution_sum_of_lyapunov (δ := 2) (by norm_num)
      (fun k j _ ↦ (measurable_of_finite _).aestronglyMeasurable)
      (fun _ _ _ ↦ Integrable.of_finite) hlyap hY_indep hY_mean hY_var hZ
  have hL2 : ∃ C : ℝ, ∀ᶠ k in atTop,
      Integrable (fun O ↦ |∑ j ∈ Finset.range (nseq k), Y k j O| ^ (2 : ℝ)) (P k) ∧
        ∫ O, |∑ j ∈ Finset.range (nseq k), Y k j O| ^ (2 : ℝ) ∂(P k) ≤ C := by
    refine ⟨v + 1, ?_⟩
    filter_upwards [hY_var (Iio_mem_nhds (lt_add_one (v_nn : ℝ)))] with k hvar_le
    have hmean0 : ∫ O, (∑ j ∈ Finset.range (nseq k), Y k j) O ∂(P k) = 0 := by
      simp only [Finset.sum_apply]
      rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_eq_zero fun j hj ↦ hY_mean k j (Finset.mem_range.mp hj)
    refine ⟨Integrable.of_finite, ?_⟩
    rw [show (fun O ↦ |∑ j ∈ Finset.range (nseq k), Y k j O| ^ (2 : ℝ)) =
        fun O ↦ (∑ j ∈ Finset.range (nseq k), Y k j) O ^ 2 from funext fun O ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, Finset.sum_apply],
      ← variance_of_integral_eq_zero (measurable_of_finite _).aemeasurable hmean0,
      IndepFun.variance_sum (fun _ _ ↦ MemLp.of_discrete) fun j₁ hj₁ j₂ hj₂ hne ↦
        (hY_indep k).indepFun (i := ⟨j₁, hj₁⟩) (j := ⟨j₂, hj₂⟩) (fun h ↦
          hne (congrArg Subtype.val h))]
    exact (Finset.sum_congr rfl fun j hj ↦ variance_of_integral_eq_zero
      (measurable_of_finite _).aemeasurable (hY_mean k j (Finset.mem_range.mp hj))) ▸ hvar_le.le
  have hmom := tendsto_integral_abs_rpow_gaussianReal_of_tendstoInDistribution
    (p := 1) (q := 2) zero_lt_one (by norm_num) hdist hZ hL2
  rw [show ∫ x : ℝ, |x| ^ (1 : ℝ) ∂gaussianReal 0 v_nn = √(2 * v / Real.pi) by
    simp_rw [Real.rpow_one]; exact integral_abs_gaussianReal v_nn] at hmom
  refine hmom.congr' ?_
  filter_upwards [hn_ge1] with k hk
  have hk_pos : (0 : ℝ) < nseq k := by positivity
  have hsq : √(nseq k : ℝ) * (1 / (nseq k : ℝ)) = (√(nseq k : ℝ))⁻¹ := by
    rw [one_div, ← div_eq_mul_inv]; nth_rw 2 [← Real.mul_self_sqrt hk_pos.le]
    field_simp [(Real.sqrt_pos.mpr hk_pos).ne']
  have hrew : ∀ O : Fin (nseq k) → Fin m,
      |∑ j ∈ Finset.range (nseq k), Y k j O| ^ (1 : ℝ) = √(nseq k : ℝ) *
        |(∑ o : Fin m, a o * responseFreq O o) -
          (1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), ∫ o, a o ∂(ν k i)| := fun O ↦ by
    have hresp : ∑ o : Fin m, a o * responseFreq O o =
        (1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), a (O i) := by
      simp_rw [responseFreq_eq_sum_indicator, mul_left_comm (a _), Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; simp
    have hY_eq : ∑ j ∈ Finset.range (nseq k), Y k j O = √(nseq k : ℝ) *
        ((1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), a (O i) -
          (1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), μ_i k i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp_rw [show ∀ i : Fin (nseq k), Y k i.1 O = W k i O from fun i ↦ dite_eq_left i.2]
      dsimp only [W]; rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hsq]; ring
    rw [Real.rpow_one, hY_eq, hresp, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [hrew, integral_const_mul]; dsimp only [P]

/-- Subsequence $L^1$ CLT for `freqL1Loss` of `linearEstimator Q` when empirical frequencies
converge coordinatewise along `nseq k → ∞`. -/
private lemma tendsto_sqrt_mul_freqL1Loss_linearEstimator_subseq {d m : ℕ}
    {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q)
    (nseq : ℕ → ℕ) (hnseq : Tendsto nseq atTop atTop)
    (X : (k : ℕ) → Fin (nseq k) → Fin d) (f : Fin d → ℝ)
    (hf : ∀ x : Fin d, Tendsto (fun k ↦ empiricalFreq (X k) x) atTop (𝓝 (f x))) :
    Tendsto (fun k ↦ √(nseq k : ℝ) * freqL1Loss (n := nseq k) hM (linearEstimator Q) (X k))
      atTop (𝓝 (∑ x : Fin d,
        √(2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix M) f x - f x) / Real.pi))) := by
  rw [show (fun k ↦ √(nseq k : ℝ) * freqL1Loss (n := nseq k) hM (linearEstimator Q) (X k)) =
      fun k ↦ ∑ x : Fin d, √(nseq k : ℝ) * ∫ O : Fin (nseq k) → Fin m,
        |linearEstimator Q O x - empiricalFreq (X k) x| ∂clientResponseMeasure hM (X k) from
    funext fun k ↦ by rw [freqL1Loss_def, MeasureTheory.integral_finsetSum Finset.univ
      fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
  have hQP : ∀ x' : Fin d, ∑ o : Fin m, Q x o * M x' o = if x = x' then 1 else 0 := fun x' ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply, perturbMatrix_apply] using
      congr_fun (congr_fun (isUnbiasedRecon_iff.mp hQ) x) x'
  have hint : ∀ x₀ (g : Fin m → ℝ),
      ∫ o : Fin m, g o ∂hM.toMeasure x₀ = ∑ o : Fin m, g o * M x₀ o := fun x₀ g ↦
    (integral_fintype Integrable.of_finite).trans (Finset.sum_congr rfl fun o _ ↦ by
      rw [hM.measureReal_toMeasure_singleton, smul_eq_mul, mul_comm])
  have hsingle : ∀ x₀ : Fin d,
      (∫ o : Fin m, Q x o ∂hM.toMeasure x₀ = if x = x₀ then 1 else 0) ∧
        Var[Q x; hM.toMeasure x₀] =
          ∑ o : Fin m, (Q x o) ^ 2 * M x₀ o - (if x = x₀ then 1 else 0) := fun x₀ ↦ by
    have hsq : (∑ o : Fin m, Q x o * M x₀ o) ^ 2 = if x = x₀ then (1 : ℝ) else 0 := by
      rw [hQP x₀]; by_cases hx : x = x₀ <;> simp [hx]
    refine ⟨(hint x₀ (Q x)).trans (hQP x₀), ?_⟩
    rw [variance_eq_sub MemLp.of_discrete]
    simp only [Pi.pow_apply, hint x₀ (fun o ↦ (Q x o) ^ 2), hint x₀ (Q x), hsq]
  have hvar_eq : ∀ k, (1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), Var[Q x; hM.toMeasure (X k i)] =
      Matrix.mulVec (hadamardSq Q * perturbMatrix M) (empiricalFreq (X k)) x -
        empiricalFreq (X k) x := fun k ↦ by
    simp_rw [fun i ↦ (hsingle (X k i)).2, Finset.sum_sub_distrib, mul_sub]
    congr 1
    · rw [← Finset.sum_fiberwise Finset.univ (X k), Finset.mul_sum, Matrix.mulVec_apply_eq_sum]
      simp only [Matrix.mul_apply, hadamardSq_apply, perturbMatrix_apply]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [(Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]), empiricalFreq_apply]; ring
    · simp_rw [eq_comm (a := x), Finset.sum_boole, empiricalFreq_apply, one_div, div_eq_inv_mul]
  have hvar_lim : Tendsto
      (fun k ↦ (1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), Var[Q x; hM.toMeasure (X k i)])
      atTop (𝓝 (Matrix.mulVec (hadamardSq Q * perturbMatrix M) f x - f x)) := by
    simp_rw [hvar_eq, Matrix.mulVec_apply_eq_sum]
    exact (tendsto_finsetSum Finset.univ fun x' _ ↦ (hf x').const_mul _).sub (hf x)
  refine (tendsto_abs_integral_pi_triangular_array nseq hnseq
    (fun k i ↦ hM.toMeasure (X k i)) (Q x) hvar_lim).congr fun k ↦ ?_
  rw [show (1 / (nseq k : ℝ)) * ∑ i : Fin (nseq k), ∫ o, Q x o ∂hM.toMeasure (X k i) =
      empiricalFreq (X k) x by simp_rw [fun i ↦ (hsingle (X k i)).1, eq_comm (a := x),
        Finset.sum_boole, empiricalFreq_apply, one_div, div_eq_inv_mul],
    clientResponseMeasure_def]
  simp_rw [linearEstimator_apply]

/-- Subsequence $L^1$ CLT for `distL1Loss` of `linearEstimator Q` along any convergent sequence
of simplex parameters `(θ_seq k).weights → θ_lim` as `nseq k → ∞`. -/
lemma tendsto_sqrt_mul_distL1Loss_linearEstimator_subseq {d m : ℕ}
    {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q)
    (nseq : ℕ → ℕ) (hnseq : Tendsto nseq atTop atTop)
    (θ_seq : ℕ → StdSimplex NNReal (Fin d)) (θ_lim : Fin d → ℝ)
    (hθ : ∀ x : Fin d, Tendsto (fun k ↦ ((θ_seq k).weights x : ℝ)) atTop (𝓝 (θ_lim x))) :
    Tendsto (fun k ↦ √(nseq k : ℝ) * distL1Loss (n := nseq k) hM (linearEstimator Q) (θ_seq k))
      atTop (𝓝 (∑ x : Fin d, √(2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix M) θ_lim x -
        (θ_lim x) ^ 2) / Real.pi))) := by
  rw [show (fun k ↦ √(nseq k : ℝ) * distL1Loss (n := nseq k) hM (linearEstimator Q) (θ_seq k)) =
      fun k ↦ ∑ x : Fin d, √(nseq k : ℝ) * ∫ O : Fin (nseq k) → Fin m,
        |linearEstimator Q O x - ((θ_seq k).weights x : ℝ)|
          ∂distResponseMeasure hM (θ_seq k) (nseq k) from
    funext fun k ↦ by rw [distL1Loss_def, MeasureTheory.integral_finsetSum Finset.univ
      fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]]
  refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
  have hQP : ∀ x' : Fin d, ∑ o : Fin m, Q x o * perturbMatrix M o x' = if x = x' then 1 else 0 :=
    fun x' ↦ by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congr_fun (congr_fun (isUnbiasedRecon_iff.mp hQ) x) x'
  have hcat_mean : ∀ θ : StdSimplex NNReal (Fin d),
      ∫ o : Fin m, Q x o ∂categoricalMeasure (pushSimplex hM θ) = (θ.weights x : ℝ) := fun θ ↦ by
    rw [integral_categoricalMeasure]; simp only [smul_eq_mul, pushSimplex_weights, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [show ∀ x' o, perturbMatrix M o x' * (θ.weights x' : ℝ) * Q x o =
      Q x o * perturbMatrix M o x' * (θ.weights x' : ℝ) from fun _ _ ↦ by ring,
      ← Finset.sum_mul, hQP]; simp
  have hcat_var : ∀ θ : StdSimplex NNReal (Fin d),
      Var[Q x; categoricalMeasure (pushSimplex hM θ)] =
        Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun x' ↦ (θ.weights x' : ℝ)) x -
          ((θ.weights x : ℝ)) ^ 2 := fun θ ↦ by
    have h2 : ∫ o : Fin m, (Q x o) ^ 2 ∂categoricalMeasure (pushSimplex hM θ) =
        Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun x' ↦ (θ.weights x' : ℝ)) x := by
      rw [integral_categoricalMeasure, Matrix.mulVec_apply_eq_sum]
      simp only [smul_eq_mul, pushSimplex_weights, Matrix.mul_apply, hadamardSq_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun o _ ↦ by ring
    rw [variance_eq_sub MemLp.of_discrete]; simp only [Pi.pow_apply, h2, hcat_mean θ]
  have hn_ge1 : ∀ᶠ k in atTop, 1 ≤ nseq k := hnseq (Ici_mem_atTop 1)
  have hvar_lim : Tendsto (fun k ↦ (1 / (nseq k : ℝ)) * ∑ _ : Fin (nseq k),
        Var[Q x; categoricalMeasure (pushSimplex hM (θ_seq k))])
      atTop (𝓝 (Matrix.mulVec (hadamardSq Q * perturbMatrix M) θ_lim x - (θ_lim x) ^ 2)) := by
    have hmul : Tendsto (fun k ↦ Matrix.mulVec (hadamardSq Q * perturbMatrix M)
          (fun x' ↦ ((θ_seq k).weights x' : ℝ)) x - ((θ_seq k).weights x : ℝ) ^ 2)
        atTop (𝓝 (Matrix.mulVec (hadamardSq Q * perturbMatrix M) θ_lim x - (θ_lim x) ^ 2)) := by
      simp_rw [Matrix.mulVec_apply_eq_sum]
      exact (tendsto_finsetSum Finset.univ fun x' _ ↦ (hθ x').const_mul _).sub ((hθ x).pow 2)
    refine hmul.congr' ?_
    filter_upwards [hn_ge1] with k hk
    have hk_pos : (0 : ℝ) < nseq k := by positivity
    rw [hcat_var (θ_seq k), Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div]
    field_simp [hk_pos.ne']
  refine (tendsto_abs_integral_pi_triangular_array nseq hnseq
    (fun k _ ↦ categoricalMeasure (pushSimplex hM (θ_seq k))) (Q x) hvar_lim).congr' ?_
  filter_upwards [hn_ge1] with k hk
  have hk_pos : (0 : ℝ) < nseq k := by positivity
  rw [show (1 / (nseq k : ℝ)) * ∑ _ : Fin (nseq k),
        ∫ o, Q x o ∂categoricalMeasure (pushSimplex hM (θ_seq k)) =
      ((θ_seq k).weights x : ℝ) by
    simp_rw [hcat_mean (θ_seq k), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne'], distResponseMeasure_def, sampleMeasure_def]
  simp_rw [linearEstimator_apply]

end AsymptoticL1CLT

section TheoremL1Approx

/-- Theorem (`thm:l1_approx`, `usenix.tex:201-207`, distribution form): for any discrete Markov
kernel `M`, unbiased reconstruction `Q` (`Q P = I`), and categorical distribution `θ`, the
rescaled $L_1$ distribution risk $\sqrt{n}\,L_1(\mathrm{LN}(P, Q), \theta, n)$ converges to
$\sum_x \sqrt{\frac{2}{\pi}[((Q \circ Q) P \theta)_x - \theta_x^2]}$. -/
theorem tendsto_sqrt_mul_distL1Loss_linearEstimator {d m : ℕ} {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (θ : StdSimplex NNReal (Fin d)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * distL1Loss (n := n) hM (linearEstimator Q) θ) atTop
      (𝓝 (∑ x : Fin d, √(2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix M)
        (fun x' ↦ (θ.weights x' : ℝ)) x - ((θ.weights x : ℝ)) ^ 2) / Real.pi))) :=
  tendsto_sqrt_mul_distL1Loss_linearEstimator_subseq hM hQ id tendsto_id (fun _ ↦ θ)
    (fun x ↦ (θ.weights x : ℝ)) (fun _ ↦ tendsto_const_nhds)

/-- Theorem (`thm:l1_approx`, `usenix.tex:201-207`, convergent-frequency form): for any discrete
Markov kernel `M`, unbiased reconstruction `Q`, and sequence of datasets `X n` whose empirical
frequencies converge coordinatewise to `f`, $\sqrt{n}\,L_1(\mathrm{LN}(P, Q), \mathbf{f}(X_n), n)$
converges to $\sum_x \sqrt{\frac{2}{\pi}[((Q \circ Q) P \mathbf{f})_x - f_x]}$. -/
theorem tendsto_sqrt_mul_freqL1Loss_linearEstimator {d m : ℕ} {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (X : (n : ℕ) → Fin n → Fin d) (f : Fin d → ℝ)
    (hf : ∀ x : Fin d, Tendsto (fun n ↦ empiricalFreq (X n) x) atTop (𝓝 (f x))) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * freqL1Loss (n := n) hM (linearEstimator Q) (X n)) atTop
      (𝓝 (∑ x : Fin d,
        √(2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix M) f x - f x) / Real.pi))) :=
  tendsto_sqrt_mul_freqL1Loss_linearEstimator_subseq hM hQ id tendsto_id X f hf

/-- Universal asymptotic $L_1$ equivalence (`thm:l1_approx`, `usenix.tex:201-207`) for arbitrary
(not necessarily convergent) dataset sequences $X : (n : \mathbb{N}) \to \mathrm{Fin}\,n \to
\mathrm{Fin}\,d$. -/
theorem tendsto_freqL1Loss_sub_sqrt_var {d m : ℕ} {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (X : (n : ℕ) → Fin n → Fin d) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * freqL1Loss (n := n) hM (linearEstimator Q) (X n) -
        ∑ x : Fin d, √(2 * (n : ℝ) *
          Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hM (X n)] / Real.pi))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun n ↦ √(n : ℝ) * freqL1Loss (n := n) hM (linearEstimator Q) (X n) -
    ∑ x : Fin d, √(2 * (n : ℝ) *
      Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hM (X n)] / Real.pi)
  change Tendsto g atTop (𝓝 0)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr
    fun N ↦ let ⟨n, hn, hd⟩ := hfreq N; ⟨n, hn, by simpa [Real.dist_eq, sub_zero] using hd⟩)
  have hu : ∀ k x, x ∈ Set.univ → empiricalFreq (X (φ k)) x ∈ Set.Icc (0 : ℝ) 1 :=
    fun k x _ ↦ ⟨empiricalFreq_nonneg _ _, by
      rcases Nat.eq_zero_or_pos (φ k) with h0 | hpos
      · simp [empiricalFreq_apply, h0]
      · exact (Finset.single_le_sum (fun x' _ ↦ empiricalFreq_nonneg (X (φ k)) x')
          (Finset.mem_univ x)).trans_eq (sum_empiricalFreq (X (φ k)) hpos)⟩
  obtain ⟨f, _, ψ, hψ_mono, hf⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).tendsto_subseq hu
  let nseq : ℕ → ℕ := φ ∘ ψ
  have hnseq : Tendsto nseq atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  have hf_coord : ∀ x : Fin d, Tendsto (fun k ↦ empiricalFreq (X (nseq k)) x) atTop (𝓝 (f x)) :=
    fun x ↦ (tendsto_pi_nhds.mp hf) x
  have hL1 := tendsto_sqrt_mul_freqL1Loss_linearEstimator_subseq hM hQ nseq hnseq
    (fun k ↦ X (nseq k)) f hf_coord
  have hvar_lim : Tendsto (fun k ↦ ∑ x : Fin d, √(2 * (nseq k : ℝ) *
        Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hM (X (nseq k))] / Real.pi))
      atTop (𝓝 (∑ x : Fin d,
        √(2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix M) f x - f x) / Real.pi))) := by
    refine tendsto_finsetSum Finset.univ fun x _ ↦ ?_
    have hrad : Tendsto (fun k ↦ 2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix M)
          (empiricalFreq (X (nseq k))) x - empiricalFreq (X (nseq k)) x) / Real.pi) atTop
        (𝓝 (2 * (Matrix.mulVec (hadamardSq Q * perturbMatrix M) f x - f x) / Real.pi)) := by
      simp_rw [Matrix.mulVec_apply_eq_sum]
      exact (((tendsto_finsetSum Finset.univ fun x' _ ↦
        (hf_coord x').const_mul _).sub (hf_coord x)).const_mul 2).div_const Real.pi
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp hrad).congr' ?_
    filter_upwards [hnseq (Ici_mem_atTop 1)] with k (hk : 1 ≤ nseq k)
    have hk_pos : (0 : ℝ) < nseq k := by positivity
    dsimp only [Function.comp_def]
    rw [var_linearEstimator_freq hM hQ (X (nseq k)) hk x, mul_assoc,
      mul_div_cancel₀ _ hk_pos.ne']
  have hev : ∀ᶠ k in atTop, g (nseq k) ∈ Metric.ball (0 : ℝ) ε :=
    (by simpa [g, sub_self] using hL1.sub hvar_lim :
      Tendsto (fun k ↦ g (nseq k)) atTop (𝓝 0)) (Metric.ball_mem_nhds 0 hε)
  obtain ⟨k, hk⟩ := hev.exists
  exact (not_lt_of_ge (hφ_ge (ψ k))) (by
    simpa [nseq, Metric.mem_ball, Real.dist_eq, sub_zero] using hk)

end TheoremL1Approx

section CorollaryL1ToL2

/-- Boundedness of `distL1Loss` for `linearEstimator Q` over `StdSimplex NNReal (Fin d)`. -/
private lemma bddAbove_range_distL1Loss {d m n : ℕ} {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (Q : Matrix (Fin d) (Fin m) ℝ) :
    BddAbove (Set.range fun θ : StdSimplex NNReal (Fin d) ↦
      distL1Loss (n := n) hM (linearEstimator Q) θ) := by
  refine ⟨∑ x : Fin d, (∑ o : Fin m, |Q x o| + 1), ?_⟩
  rintro _ ⟨θ, rfl⟩; dsimp only; rw [distL1Loss_def]
  refine (integral_mono Integrable.of_finite
    (integrable_const (∑ x : Fin d, (∑ o : Fin m, |Q x o| + 1))) fun O ↦
    Finset.sum_le_sum fun x _ ↦ (abs_sub_le _ 0 _).trans (add_le_add ?_ ?_)).trans_eq
    (by simp)
  · rw [linearEstimator_apply, sub_zero]
    refine (Finset.abs_sum_le_sum_abs (fun o ↦ Q x o * responseFreq O o) Finset.univ).trans
      (Finset.sum_le_sum fun o _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (show 0 ≤ responseFreq O o by rw [responseFreq_apply]; positivity),
      responseFreq_apply]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact div_le_one_of_le₀ (by exact_mod_cast
        (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin n)) (by positivity)
  · rw [zero_sub, abs_neg, abs_of_nonneg (θ.weights x).coe_nonneg]
    exact (Finset.single_le_sum (fun x' _ ↦ (θ.weights x').coe_nonneg)
      (Finset.mem_univ x)).trans_eq (by exact_mod_cast θ.total_of_fintype)

/-- Balanced dataset `X_bal n i = i mod d` has empirical frequencies converging to `1 / d`. -/
private lemma tendsto_empiricalFreq_balanced {d : ℕ} (hd : 1 ≤ d) (x : Fin d) :
    Tendsto (fun n : ℕ ↦ empiricalFreq
        (fun i : Fin n ↦ (⟨i.1 % d, Nat.mod_lt _ (by omega)⟩ : Fin d)) x)
      atTop (𝓝 (1 / (d : ℝ))) := by
  let Xbal : (n : ℕ) → Fin n → Fin d := fun _ i ↦ ⟨i.1 % d, Nat.mod_lt _ (by omega)⟩
  change Tendsto (fun n : ℕ ↦ empiricalFreq (Xbal n) x) atTop (𝓝 (1 / (d : ℝ)))
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    (.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [Ici_mem_atTop 1] with n (hn : 1 ≤ n)
  let c : ℕ := (Finset.univ.filter fun i : Fin n ↦ Xbal n i = x).card
  have hlb : n / d ≤ c := by
    let f : Fin (n / d) → {i : Fin n // Xbal n i = x} := fun k ↦
      ⟨⟨k.1 * d + x.1, by
        have := (Nat.mul_le_mul_right d k.2).trans (Nat.div_mul_le_self n d)
        linarith [x.2, show (k.1 + 1) * d = k.1 * d + d by ring]⟩,
        Fin.ext (by dsimp only [Xbal]; rw [Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt x.2])⟩
    simpa [c, Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_injective f
      fun k₁ k₂ h ↦ Fin.ext (Nat.mul_right_cancel (by omega) (Nat.add_right_cancel
        (congrArg (fun z : {i : Fin n // Xbal n i = x} ↦ z.1.1) h)))
  have hub : c ≤ n / d + 1 := by
    let g : {i : Fin n // Xbal n i = x} → Fin (n / d + 1) := fun i ↦
      ⟨i.1.1 / d, Nat.lt_succ_of_le (Nat.div_le_div_right i.1.2.le)⟩
    simpa [c, Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_injective g
      fun i₁ i₂ h ↦ Subtype.ext (Fin.ext (by
        have hq : i₁.1.1 / d = i₂.1.1 / d := congrArg Fin.val h
        have hr₁ : i₁.1.1 % d = x.1 := congrArg Fin.val i₁.2
        have hr₂ : i₂.1.1 % d = x.1 := congrArg Fin.val i₂.2
        have h1 := Nat.div_add_mod i₁.1.1 d; have h2 := Nat.div_add_mod i₂.1.1 d
        rw [hq, hr₁, ← hr₂] at h1; exact h1.symm.trans h2))
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnd : ((n / d : ℕ) : ℝ) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have hlt : (n : ℝ) ≤ ((n / d : ℕ) + 1) * d := by
    exact_mod_cast (by linarith [Nat.mod_lt n (show 0 < d by omega), Nat.div_add_mod n d,
      show (n / d + 1) * d = d * (n / d) + d by ring] : n ≤ (n / d + 1) * d)
  have hcd : |(c : ℝ) * d - n| ≤ d := abs_le.mpr ⟨by
    nlinarith [show ((n / d : ℕ) : ℝ) ≤ c from Nat.cast_le.mpr hlb], by
    nlinarith [show (c : ℝ) ≤ (n / d : ℕ) + 1 from by exact_mod_cast hub]⟩
  rw [Real.dist_eq, empiricalFreq_apply]
  change |(c : ℝ) / (n : ℝ) - 1 / (d : ℝ)| ≤ 1 / (n : ℝ)
  rw [div_sub_div _ _ hn_pos.ne' hd_pos.ne', mul_one, abs_div,
    abs_of_pos (mul_pos hn_pos hd_pos), div_le_div_iff₀ (mul_pos hn_pos hd_pos) hn_pos]
  nlinarith

/-- Shared Cauchy–Schwarz bound: $\sum_x \sqrt{2 w_x / \pi} \le \sqrt{2 d C / \pi}$ whenever
$w_x \ge 0$ and $\sum_x w_x \le C$. -/
private lemma sum_sqrt_two_mul_div_pi_le {d : ℕ} {w : Fin d → ℝ} (hw : ∀ x, 0 ≤ w x) {C : ℝ}
    (hC : ∑ x : Fin d, w x ≤ C) :
    ∑ x : Fin d, √(2 * w x / Real.pi) ≤ √(2 * (d : ℝ) * C / Real.pi) := by
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin d))
    (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ 2 * w x / Real.pi) (fun _ ↦ zero_le_one)
    (fun x ↦ div_nonneg (mul_nonneg (by norm_num) (hw x)) Real.pi_pos.le)
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one] at hcs
  rw [show ∑ x : Fin d, 2 * w x / Real.pi = 2 * (∑ x : Fin d, w x) / Real.pi by
    simp_rw [← Finset.sum_div, ← Finset.mul_sum], ← Real.sqrt_mul (Nat.cast_nonneg d)] at hcs
  refine hcs.trans (Real.sqrt_le_sqrt ?_)
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show (d : ℝ) * (2 * (∑ x : Fin d, w x) / Real.pi) =
    2 * (d : ℝ) * (∑ x : Fin d, w x) / Real.pi by ring]
  gcongr

/-- Shared URP uniform-coordinate sum identity: $d\sqrt{\frac{2}{\pi}\frac{C}{d}} =
\sqrt{\frac{2dC}{\pi}}$ for $d \ge 1$. -/
private lemma card_mul_sqrt_two_mul_div_card {d : ℕ} (hd : 1 ≤ d) (C : ℝ) :
    (∑ _ : Fin d, √(2 * (C / (d : ℝ)) / Real.pi)) = √(2 * (d : ℝ) * C / Real.pi) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  nth_rw 1 [← Real.sqrt_sq hd_pos.le]; rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1; field_simp [hd_pos.ne']

/-- URP second-moment matrix action on the uniform vector `fun _ ↦ 1 / d`. -/
private lemma urp_mulVec_uniform {d m : ℕ} (hd : 2 ≤ d) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (x : Fin d) :
    let P := perturbMatrix M
    Matrix.mulVec (hadamardSq (urpRecon Q) * perturbMatrix (kernelOfMatrix (urpPerturb P)))
      (fun _ ↦ 1 / (d : ℝ)) x = Matrix.trace (Q * avgDiag P * Qᵀ) / (d : ℝ) := by
  intro P
  let A := hadamardSq Q * P
  let α : ℝ := (∑ i : Fin d, A i i) / d
  let β : ℝ := (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j) / (d * (d - 1 : ℕ))
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hMU := urpPerturb_isDiscreteMarkovKernel (P := P)
    (isDiscreteMarkovKernel_perturbMatrix hM)
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (urpPerturb P))) (urpRecon Q) := by
    rw [perturbMatrix_kernelOfMatrix]; exact urp_unbiasedRecon hQ
  have h1 := (expectation_and_var_linearEstimator_dist hMU hQU (uniformSimplex hd1)
    (le_refl 1) x).2
  have h2 := (urp_var_formula hd (le_refl 1) hM hQ).2 (uniformSimplex hd1) x
  have htr := urp_alpha_add_beta_eq_trace hd P Q
  simp only [Nat.cast_one, div_one, uniformSimplex_weights] at h1 h2
  have hlin : Matrix.mulVec
      (hadamardSq (urpRecon Q) * perturbMatrix (kernelOfMatrix (urpPerturb P)))
      (fun _ ↦ 1 / (d : ℝ)) x = (α - β) * (1 / (d : ℝ)) + β := by
    dsimp only [A, α, β] at h2 ⊢; linarith [h1, h2.2]
  dsimp only [A, α, β] at htr hlin
  rw [hlin, ← htr]; field_simp [hd_pos.ne']; ring

/-- Combine `eventually` lower and upper bounds into `Tendsto ... atTop (𝓝 L)`. -/
private lemma tendsto_of_eventually_lt_sub_add {f : ℕ → ℝ} {L : ℝ}
    (h : ∀ ε > 0, (∀ᶠ n in atTop, L - ε < f n) ∧ (∀ᶠ n in atTop, f n < L + ε)) :
    Tendsto f atTop (𝓝 L) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦
    let ⟨N, hN⟩ := Filter.eventually_atTop.mp ((h ε hε).1.and (h ε hε).2)
    ⟨N, fun n hn ↦ by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith [(hN n hn).2],
      by linarith [(hN n hn).1]⟩⟩

/-- Corollary (`cor:l1_to_l2`, `usenix.tex:422-428`, distribution form): for $d \ge 2$,
$\lim_{n \to \infty} \sqrt{n}\,\mathcal{L}_1(\mathrm{URP}(P, Q), n) =
\sqrt{\frac{2d}{\pi}(\mathrm{Tr}(Q \overline{P} Q^T) - \frac{1}{d})}$. -/
theorem tendsto_sqrt_mul_worstDistL1Loss_urp {d m : ℕ} (hd : 2 ≤ d)
    {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel
      (P := P) (isDiscreteMarkovKernel_perturbMatrix hM)
    Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hMU (linearEstimator (urpRecon Q)))
      atTop
      (𝓝 √(2 * (d : ℝ) * (Matrix.trace (Q * avgDiag P * Qᵀ) - 1 / (d : ℝ)) / Real.pi)) := by
  intro P hMU
  let PU := urpPerturb P
  let A := hadamardSq Q * P
  let α : ℝ := (∑ i : Fin d, A i i) / d
  let β : ℝ := (∑ i : Fin d, ∑ j : Fin d, if i = j then 0 else A i j) / (d * (d - 1 : ℕ))
  let L : ℝ := √(2 * (d : ℝ) * (Matrix.trace (Q * avgDiag P * Qᵀ) - 1 / (d : ℝ)) / Real.pi)
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix PU)) (urpRecon Q) := by
    rw [perturbMatrix_kernelOfMatrix]; exact urp_unbiasedRecon hQ
  have hvar_eq : ∀ (θ : StdSimplex NNReal (Fin d)) (x : Fin d),
      Matrix.mulVec (hadamardSq (urpRecon Q) * perturbMatrix (kernelOfMatrix PU))
        (fun x' ↦ (θ.weights x' : ℝ)) x - ((θ.weights x : ℝ)) ^ 2 =
        (α - β) * (θ.weights x : ℝ) + β - ((θ.weights x : ℝ)) ^ 2 := fun θ x ↦ by
    have h1 := (expectation_and_var_linearEstimator_dist hMU hQU θ (le_refl 1) x).2
    have h2 := (urp_var_formula hd (le_refl 1) hM hQ).2 θ x
    simp only [Nat.cast_one, div_one] at h1 h2; exact h1.symm.trans h2.2
  have hunif_lim :
      (∑ x : Fin d, √(2 * (Matrix.mulVec
        (hadamardSq (urpRecon Q) * perturbMatrix (kernelOfMatrix PU))
        (fun x' ↦ ((uniformSimplex hd1).weights x' : ℝ)) x -
        (((uniformSimplex hd1).weights x : ℝ)) ^ 2) / Real.pi)) = L := by
    rw [show (∑ x : Fin d, √(2 * (Matrix.mulVec
          (hadamardSq (urpRecon Q) * perturbMatrix (kernelOfMatrix PU))
          (fun x' ↦ ((uniformSimplex hd1).weights x' : ℝ)) x -
          (((uniformSimplex hd1).weights x : ℝ)) ^ 2) / Real.pi)) =
        (∑ _ : Fin d, √(2 * ((Matrix.trace (Q * avgDiag P * Qᵀ) - 1 / (d : ℝ)) / (d : ℝ)) /
          Real.pi)) from Finset.sum_congr rfl fun x _ ↦ by
      dsimp only [PU, P]; simp_rw [uniformSimplex_weights]
      rw [urp_mulVec_uniform hd hM hQ x]; field_simp [hd_pos.ne']]
    exact card_mul_sqrt_two_mul_div_card hd1 _
  have hlower := tendsto_sqrt_mul_distL1Loss_linearEstimator hMU hQU (uniformSimplex hd1)
  rw [hunif_lim] at hlower
  refine tendsto_of_eventually_lt_sub_add fun ε hε ↦ ⟨?_, ?_⟩
  · filter_upwards [hlower (Ioi_mem_nhds (sub_lt_self L hε))] with n hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (by
      rw [worstDistL1Loss_def]
      exact le_csSup (bddAbove_range_distL1Loss hMU (urpRecon Q)) ⟨uniformSimplex hd1, rfl⟩)
      (Real.sqrt_nonneg _))
  · by_contra hnot
    obtain ⟨φ, hφ_mono, hφ_ge⟩ := Filter.extraction_of_frequently_atTop (by
      rw [Filter.not_eventually] at hnot; exact hnot.mono fun n hn ↦ le_of_not_gt hn)
    have hφ_ge1 : ∀ k, 1 ≤ φ (k + 1) := fun k ↦
      Nat.succ_le_of_lt ((Nat.zero_le (φ 0)).trans_lt (hφ_mono (Nat.zero_lt_succ k)))
    have hex : ∀ k, ∃ θ : StdSimplex NNReal (Fin d),
        L + ε / 2 < √((φ (k + 1) : ℕ) : ℝ) *
          distL1Loss (n := φ (k + 1)) hMU (linearEstimator (urpRecon Q)) θ := fun k ↦ by
      have hpos : 0 < √((φ (k + 1) : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hφ_ge1 k))
      have hlt : (L + ε / 2) / √((φ (k + 1) : ℕ) : ℝ) <
          worstDistL1Loss (n := φ (k + 1)) hMU (linearEstimator (urpRecon Q)) := by
        rw [div_lt_iff₀' hpos]; linarith [hφ_ge (k + 1)]
      rw [worstDistL1Loss_def] at hlt
      obtain ⟨_, ⟨θ, rfl⟩, hy⟩ := (lt_csSup_iff (bddAbove_range_distL1Loss hMU (urpRecon Q))
        ⟨_, ⟨uniformSimplex hd1, rfl⟩⟩).mp hlt
      exact ⟨θ, (div_lt_iff₀' hpos).mp hy⟩
    choose θ_seq hθ_gt using hex
    have hu : ∀ k x, x ∈ Set.univ → ((θ_seq k).weights x : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      fun k x _ ↦ ⟨(θ_seq k).weights x |>.coe_nonneg,
        (Finset.single_le_sum (fun x' _ ↦ ((θ_seq k).weights x').coe_nonneg)
          (Finset.mem_univ x)).trans_eq (by exact_mod_cast (θ_seq k).total_of_fintype)⟩
    obtain ⟨θ_lim, _, ψ, hψ_mono, hθ_lim⟩ :=
      (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc).tendsto_subseq hu
    let nseq : ℕ → ℕ := fun k ↦ φ (ψ k + 1)
    have hθ_coord : ∀ x : Fin d,
        Tendsto (fun k ↦ ((θ_seq (ψ k)).weights x : ℝ)) atTop (𝓝 (θ_lim x)) :=
      fun x ↦ (tendsto_pi_nhds.mp hθ_lim) x
    have hclt := tendsto_sqrt_mul_distL1Loss_linearEstimator_subseq hMU hQU nseq
      ((hφ_mono.comp (hψ_mono.add_const 1)).tendsto_atTop) (fun k ↦ θ_seq (ψ k)) θ_lim hθ_coord
    have hsum_θ : ∑ x : Fin d, θ_lim x = 1 := by
      have hs := tendsto_finsetSum Finset.univ fun x _ ↦ hθ_coord x
      rw [show (fun k ↦ ∑ x : Fin d, ((θ_seq (ψ k)).weights x : ℝ)) = fun _ ↦ 1 from
        funext fun k ↦ by exact_mod_cast (θ_seq (ψ k)).total_of_fintype] at hs
      exact tendsto_nhds_unique hs tendsto_const_nhds
    let w : Fin d → ℝ := fun x ↦ Matrix.mulVec
      (hadamardSq (urpRecon Q) * perturbMatrix (kernelOfMatrix PU)) θ_lim x - (θ_lim x) ^ 2
    have hw_lim : ∀ x : Fin d, Tendsto (fun k ↦ Matrix.mulVec
        (hadamardSq (urpRecon Q) * perturbMatrix (kernelOfMatrix PU))
        (fun x' ↦ ((θ_seq (ψ k)).weights x' : ℝ)) x - ((θ_seq (ψ k)).weights x : ℝ) ^ 2)
        atTop (𝓝 (w x)) := fun x ↦ by
      dsimp only [w]; simp_rw [Matrix.mulVec_apply_eq_sum]
      exact (tendsto_finsetSum Finset.univ fun x' _ ↦
        (hθ_coord x').const_mul _).sub ((hθ_coord x).pow 2)
    have hw_eq : ∀ x : Fin d, w x = (α - β) * θ_lim x + β - (θ_lim x) ^ 2 := fun x ↦
      tendsto_nhds_unique ((funext fun k ↦ hvar_eq (θ_seq (ψ k)) x) ▸ hw_lim x)
        ((((hθ_coord x).const_mul (α - β)).add tendsto_const_nhds).sub ((hθ_coord x).pow 2))
    have hw_nonneg : ∀ x : Fin d, 0 ≤ w x := fun x ↦
      ge_of_tendsto (hw_lim x) (Eventually.of_forall fun k ↦ by
        have h1 := (expectation_and_var_linearEstimator_dist hMU hQU
          (θ_seq (ψ k)) (le_refl 1) x).2
        simp only [Nat.cast_one, div_one] at h1; rw [← h1]; exact variance_nonneg _ _)
    have hsum_w : ∑ x : Fin d, w x ≤ Matrix.trace (Q * avgDiag P * Qᵀ) - 1 / (d : ℝ) := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := θ_lim)
      rw [hsum_θ, Finset.card_fin, one_pow] at hcs
      have hsq_sum : 1 / (d : ℝ) ≤ ∑ x : Fin d, (θ_lim x) ^ 2 := (div_le_iff₀' hd_pos).mpr hcs
      have htr := urp_alpha_add_beta_eq_trace hd P Q
      dsimp only [A, α, β] at htr hw_eq
      simp_rw [hw_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_θ,
        mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      linarith
    have hev : ∀ᶠ k in atTop,
        √(nseq k : ℝ) * distL1Loss (n := nseq k) hMU
          (linearEstimator (urpRecon Q)) (θ_seq (ψ k)) < L + ε / 2 :=
      hclt (Iio_mem_nhds (lt_of_le_of_lt (sum_sqrt_two_mul_div_pi_le hw_nonneg hsum_w)
        (by linarith)))
    obtain ⟨k, hk⟩ := hev.exists
    exact (not_lt_of_ge (hθ_gt (ψ k)).le) hk

/-- Corollary (`cor:l1_to_l2`, `usenix.tex:422-428`, frequency form): for $d \ge 2$,
$\lim_{n \to \infty} \sqrt{n}\,\mathcal{L}_1(\mathrm{URP}(P, Q), n) =
\sqrt{\frac{2d}{\pi}(\mathrm{Tr}(Q \overline{P} Q^T) - 1)}$. -/
theorem tendsto_sqrt_mul_worstFreqL1Loss_urp {d m : ℕ} (hd : 2 ≤ d)
    {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel
      (P := P) (isDiscreteMarkovKernel_perturbMatrix hM)
    Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)))
      atTop
      (𝓝 √(2 * (d : ℝ) * (Matrix.trace (Q * avgDiag P * Qᵀ) - 1) / Real.pi)) := by
  intro P hMU
  let PU := urpPerturb P
  let L : ℝ := √(2 * (d : ℝ) * (Matrix.trace (Q * avgDiag P * Qᵀ) - 1) / Real.pi)
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix PU)) (urpRecon Q) := by
    rw [perturbMatrix_kernelOfMatrix]; exact urp_unbiasedRecon hQ
  let Xbal : (n : ℕ) → Fin n → Fin d := fun _ i ↦ ⟨i.1 % d, Nat.mod_lt _ (by omega)⟩
  have hbal_lim : Tendsto
      (fun n : ℕ ↦ √(n : ℝ) * freqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)) (Xbal n))
      atTop (𝓝 L) := by
    have hclt := tendsto_sqrt_mul_freqL1Loss_linearEstimator hMU hQU Xbal
      (fun _ ↦ 1 / (d : ℝ)) (fun x ↦ tendsto_empiricalFreq_balanced hd1 x)
    have hvec : ∀ x : Fin d,
        Matrix.mulVec (hadamardSq (urpRecon Q) * perturbMatrix (kernelOfMatrix PU))
          (fun _ ↦ 1 / (d : ℝ)) x - 1 / (d : ℝ) =
          (Matrix.trace (Q * avgDiag P * Qᵀ) - 1) / (d : ℝ) := fun x ↦ by
      rw [urp_mulVec_uniform hd hM hQ x, sub_div]
    rwa [show (∑ x : Fin d, √(2 * (Matrix.mulVec (hadamardSq (urpRecon Q) *
        perturbMatrix (kernelOfMatrix PU)) (fun _ ↦ 1 / (d : ℝ)) x - 1 / (d : ℝ)) / Real.pi)) =
      L by simp_rw [hvec]; exact card_mul_sqrt_two_mul_div_card hd1 _] at hclt
  have hmax : ∀ n : ℕ, ∃ X : Fin n → Fin d,
      freqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)) X =
        worstFreqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)) := fun n ↦ by
    obtain ⟨X₀, _, hmax_X⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → Fin d))
      (fun X ↦ freqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)) X)
      ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [worstFreqL1Loss_def]
    exact ⟨X₀, le_antisymm
      (le_csSup (bddAbove_range_freqL1Loss hMU (linearEstimator (urpRecon Q))) ⟨X₀, rfl⟩)
      (csSup_le ⟨_, ⟨X₀, rfl⟩⟩ fun y ⟨X, hy⟩ ↦ hy ▸ hmax_X X (Finset.mem_univ X))⟩
  choose Xmax hXmax using hmax
  have hdiff := tendsto_freqL1Loss_sub_sqrt_var hMU hQU Xmax
  refine tendsto_of_eventually_lt_sub_add fun ε hε ↦ ⟨?_, ?_⟩
  · filter_upwards [hbal_lim (Ioi_mem_nhds (sub_lt_self L hε))] with n hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (by
      rw [worstFreqL1Loss_def]
      exact le_csSup (bddAbove_range_freqL1Loss hMU (linearEstimator (urpRecon Q))) ⟨Xbal n, rfl⟩)
      (Real.sqrt_nonneg _))
  · filter_upwards [Ici_mem_atTop 1, hdiff (Metric.ball_mem_nhds 0 hε)] with n (hn : 1 ≤ n) hdn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hl2 : freqL2Loss (n := n) hMU (linearEstimator (urpRecon Q)) (Xmax n) =
        (Matrix.trace (Q * avgDiag P * Qᵀ) - 1) / (n : ℝ) := urp_freqL2Loss hd hn hM hQ (Xmax n)
    rw [freqL2Loss_eq_sum_var hMU (fun X' x ↦
      linearEstimator_unbiased_freq hMU hQU X' hn x) (Xmax n)] at hl2
    have hsum_le : ∑ x : Fin d, (n : ℝ) *
        Var[fun O ↦ linearEstimator (urpRecon Q) O x; clientResponseMeasure hMU (Xmax n)] ≤
        Matrix.trace (Q * avgDiag P * Qᵀ) - 1 := by
      rw [← Finset.mul_sum, hl2, mul_div_cancel₀ _ hn_pos.ne']
    have hvar_sum_ub : ∑ x : Fin d, √(2 * (n : ℝ) *
        Var[fun O ↦ linearEstimator (urpRecon Q) O x; clientResponseMeasure hMU (Xmax n)] /
          Real.pi) ≤ L := by
      dsimp only [L]
      simpa only [mul_assoc] using sum_sqrt_two_mul_div_pi_le
        (fun x ↦ mul_nonneg hn_pos.le (variance_nonneg _ _)) hsum_le
    have hlt_eps : √(n : ℝ) * freqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)) (Xmax n) -
        ∑ x : Fin d, √(2 * (n : ℝ) * Var[fun O ↦ linearEstimator (urpRecon Q) O x;
          clientResponseMeasure hMU (Xmax n)] / Real.pi) < ε :=
      (le_abs_self _).trans_lt (by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hdn)
    rw [← hXmax n]; linarith

/-- Exact $L_1$-to-$L_2$ identification (`cor:l1_to_l2`, distribution form) for any sample size
$n_0 \ge 1$. -/
theorem tendsto_sqrt_mul_worstDistL1Loss_urp_eq_l2 {d m n₀ : ℕ} (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀)
    {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel
      (P := P) (isDiscreteMarkovKernel_perturbMatrix hM)
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstDistL1Loss (n := n) hMU (linearEstimator (urpRecon Q)))
      atTop (𝓝 √(2 * (d : ℝ) * ((n₀ : ℝ) *
        worstDistL2Loss (n := n₀) hMU (linearEstimator (urpRecon Q))) / Real.pi)) := by
  intro P hMU
  have hn₀_pos : (0 : ℝ) < n₀ := by positivity
  have hl2 := urp_worstDistL2Loss hd hn₀ hM hQ
  rw [show (n₀ : ℝ) * worstDistL2Loss (n := n₀) hMU (linearEstimator (urpRecon Q)) =
      Matrix.trace (Q * avgDiag P * Qᵀ) - 1 / (d : ℝ) by
    dsimp only [P]; rw [hl2]; field_simp [hn₀_pos.ne']]
  exact tendsto_sqrt_mul_worstDistL1Loss_urp hd hM hQ

/-- Exact $L_1$-to-$L_2$ identification (`cor:l1_to_l2`, frequency form) for any sample size
$n_0 \ge 1$. -/
theorem tendsto_sqrt_mul_worstFreqL1Loss_urp_eq_l2 {d m n₀ : ℕ} (hd : 2 ≤ d) (hn₀ : 1 ≤ n₀)
    {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel
      (P := P) (isDiscreteMarkovKernel_perturbMatrix hM)
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * worstFreqL1Loss (n := n) hMU (linearEstimator (urpRecon Q)))
      atTop (𝓝 √(2 * (d : ℝ) * ((n₀ : ℝ) *
        worstFreqL2Loss (n := n₀) hMU (linearEstimator (urpRecon Q))) / Real.pi)) := by
  intro P hMU
  have hn₀_pos : (0 : ℝ) < n₀ := by positivity
  have hl2 := urp_worstFreqL2Loss hd hn₀ hM hQ
  rw [show (n₀ : ℝ) * worstFreqL2Loss (n := n₀) hMU (linearEstimator (urpRecon Q)) =
      Matrix.trace (Q * avgDiag P * Qᵀ) - 1 by
    dsimp only [P]; rw [hl2]; field_simp [hn₀_pos.ne']]
  exact tendsto_sqrt_mul_worstFreqL1Loss_urp hd hM hQ

end CorollaryL1ToL2

end Papers.arxiv_2603_11523
