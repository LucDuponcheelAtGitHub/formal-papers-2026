module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Wenqiang Xu, "Escaping Chaos in Random
   Multiplicative Functions", arXiv:2605.21737, https://arxiv.org/abs/2605.21737. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2605_21737.Defs

import PaperLib.Analysis.Fourier.CompactAbelianProjection.FourierProjection
import PaperLib.NumberTheory.SteinhausMultiplicative.AsymptoticPillars
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proof of Theorem 1: Non-Vanishing Density Implies No Standard-Normalized CLT

This module formalizes **Theorem 1** of Max Wenqiang Xu's paper
*Escaping Chaos in Random Multiplicative Functions* (`arXiv:2605.21737`):

$$\frac{1}{\sqrt{|A_N|}} \sum_{n \in A_N} f(n) \xrightarrow{d} \mathcal{CN}(0, 1)
  \quad\Longrightarrow\quad |A_N| = o(N)$$
for every sequence of subsets $A_N \subseteq \{1, \dots, N\}$ and every Steinhaus random
multiplicative function $f$ (both on the canonical polytorus `steinhausChar` and on any
`IsSteinhausRMF f P`).

The proof follows Section 2 of the paper:
1. Establish general $L^2$ orthogonality `integral_norm_sq_weighted_steinhaus_sum` for arbitrary
   complex-weighted sums $\sum_{n \in J} c(n)\chi_n(z)$.
2. Prove `tendsto_card_atTop_of_tendstoInDistribution_stdComplexGaussian`: any sequence
   $A_N \subseteq \mathbb{N}_+$ with $|A_N|^{-1/2} \sum_{n \in A_N} \chi_n \xrightarrow{d}
   \mathcal{CN}(0, 1)$ automatically satisfies $|A_N| \to \infty$.
3. Assuming $|A_N| / N \not\to 0$, extract a subsequence with density $\rho_k = |A_{N_k}| / N_k \ge
   \rho_0 > 0$, recenter to
   $Y_k = |A_{N_k}|^{-1/2} \sum_{n=1}^{N_k} (1_{A_{N_k}}(n) - \rho_k)\chi_n$,
   and use Harper's full-interval first-moment cancellation
   `SteinhausMultiplicative.tendsto_steinhausIntervalMoment_div_sqrt_zero` plus Markov's inequality
   and Slutsky's theorem (`tendstoInDistribution_of_tendstoInMeasure_sub`) to conclude that
   $Y_k \xrightarrow{d} \mathcal{CN}(0, 1)$.
4. Compute the exact second moment $\mathbb{E}[\|Y_k\|^2] = 1 - \rho_k \le 1 - \rho_0$, while
   truncated bounded continuous moments $\int \min(\|z\|^2, M)\,d\mu_{\mathcal{CN}(0, 1)} \to 1$
   as $M \to \infty$, yielding a contradiction.

## Main declarations

- `Papers.arxiv_2605_21737.integral_norm_sq_weighted_steinhaus_sum`
- `Papers.arxiv_2605_21737.tendsto_card_atTop_of_tendstoInDistribution_stdComplexGaussian`
- `Papers.arxiv_2605_21737.theorem_main_steinhausChar`
- `Papers.arxiv_2605_21737.theorem_main`
- `Papers.arxiv_2605_21737.theorem_main_isLittleO`

## Source correspondence

Corresponds to Theorem 1 (`\label{thm: MAIN}`, `main.tex:169-172`) and its proof in Section 2
(`\label{eqn: nice 2}`, `main.tex:225-236`) of `arXiv:2605.21737`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
  SteinhausMultiplicative
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_21737

/-! ### 1. General Weighted $L^2$ Orthogonality and Complex Gaussian Tail Helpers -/

/-- Exact $L^2$ Parseval identity for arbitrary complex-weighted Steinhaus sums on any finite
subset $J \subseteq \mathbb{N}_+$:
$$\int_{\mathbb{T}^{\mathbb{N}}} \Bigl\|\sum_{n \in J} c(n) \chi_n(z)\Bigr\|^2\,d\mu(z) =
  \sum_{n \in J} \|c(n)\|^2.$$ -/
theorem integral_norm_sq_weighted_steinhaus_sum {J : Finset ℕ} (hJ : ∀ n ∈ J, 1 ≤ n)
    (c : ℕ → ℂ) :
    ∫ z : ℕ → Circle, ‖∑ n ∈ J, c n * (steinhausChar n z : ℂ)‖ ^ 2
        ∂TauCeti.haarProb (ℕ → Circle) =
      ∑ n ∈ J, ‖c n‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (f := fun z : ℕ → Circle ↦
    ‖∑ n ∈ J, c n * (steinhausChar n z : ℂ)‖ ^ 2)]
  have hexp : ∀ z : ℕ → Circle,
      ((‖∑ n ∈ J, c n * (steinhausChar n z : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ J, ∑ n ∈ J,
          star (c m) * c n * (star (steinhausChar m z : ℂ) * (steinhausChar n z : ℂ)) :=
    fun z ↦ by
      set S := ∑ n ∈ J, c n * (steinhausChar n z : ℂ)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj S, mul_comm, ← Complex.star_def]
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul]; ring
  simp_rw [hexp]
  have hint : ∀ m n : ℕ, Integrable
      (fun z : ℕ → Circle ↦
        star (c m) * c n * (star (steinhausChar m z : ℂ) * (steinhausChar n z : ℂ)))
      (TauCeti.haarProb (ℕ → Circle)) := fun m n ↦
    Continuous.integrable_of_hasCompactSupport
      (continuous_const.mul ((continuous_star.comp (continuous_subtype_val.comp
        (map_continuous (steinhausChar m)))).mul
        (continuous_subtype_val.comp (map_continuous (steinhausChar n)))))
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum J fun m _ ↦ integrable_finsetSum J fun n _ ↦ hint m n]
  have hrow : ∀ m ∈ J,
      ∫ z : ℕ → Circle, (∑ n ∈ J,
          star (c m) * c n * (star (steinhausChar m z : ℂ) * (steinhausChar n z : ℂ)))
          ∂TauCeti.haarProb (ℕ → Circle) = ((‖c m‖ ^ 2 : ℝ) : ℂ) := fun m hm ↦ by
    rw [integral_finsetSum J fun n _ ↦ hint m n]
    have hcol : ∀ n ∈ J,
        ∫ z : ℕ → Circle,
            star (c m) * c n * (star (steinhausChar m z : ℂ) * (steinhausChar n z : ℂ))
            ∂TauCeti.haarProb (ℕ → Circle) =
          if m = n then ((‖c m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n hn ↦ by
      rw [MeasureTheory.integral_const_mul, PontryaginDual.integral_conj_mul_eq_ite]
      by_cases heq : m = n
      · subst heq
        simp only [↓reduceIte, mul_one]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · have hne : steinhausChar m ≠ steinhausChar n := fun h ↦
          heq ((steinhausChar_eq_iff (hJ m hm) (hJ n hn)).mp h)
        simp [heq, hne]
    rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq J m]
    simp [hm]
  rw [Finset.sum_congr rfl hrow]
  push_cast
  rfl

private lemma exists_trunc_norm_sq_gt_stdComplexGaussian {t : ℝ} (ht : t < 1) :
    ∃ M : ℝ, 0 < M ∧
      t < ∫ z : ℂ, min (‖z‖ ^ 2) M ∂stdComplexGaussianMeasure := by
  have hint_sq : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) stdComplexGaussianMeasure :=
    integrable_of_integral_eq_one integral_norm_sq_stdComplexGaussianMeasure
  have htend : Tendsto
      (fun k : ℕ ↦ ∫ z : ℂ, min (‖z‖ ^ 2) ((k + 1 : ℕ) : ℝ) ∂stdComplexGaussianMeasure)
      atTop (𝓝 (∫ z : ℂ, ‖z‖ ^ 2 ∂stdComplexGaussianMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun z : ℂ ↦ ‖z‖ ^ 2)
      (fun k ↦ (by fun_prop : Continuous fun z : ℂ ↦
        min (‖z‖ ^ 2) ((k + 1 : ℕ) : ℝ)).measurable.aestronglyMeasurable)
      hint_sq (fun k ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (by positivity))]
      exact min_le_left _ _
    · have hlt : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hlt.eventually_ge_atTop (‖z‖ ^ 2)] with k hk
        exact (min_eq_left hk).symm)
  rw [integral_norm_sq_stdComplexGaussianMeasure] at htend
  obtain ⟨k, hk⟩ := (htend.eventually (eventually_gt_nhds ht)).exists
  exact ⟨((k + 1 : ℕ) : ℝ), by positivity, hk⟩

private def truncNormSqBCF (M : ℝ) (hM : 0 ≤ M) :
    BoundedContinuousFunction ℂ ℝ where
  toFun z := min (‖z‖ ^ 2) M
  continuous_toFun := (continuous_norm.pow 2).min continuous_const
  map_bounded' := ⟨M, fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    have hx0 : 0 ≤ min (‖x‖ ^ 2) M := le_min (sq_nonneg _) hM
    have hy0 : 0 ≤ min (‖y‖ ^ 2) M := le_min (sq_nonneg _) hM
    have hxM : min (‖x‖ ^ 2) M ≤ M := min_le_right _ _
    have hyM : min (‖y‖ ^ 2) M ≤ M := min_le_right _ _
    constructor <;> linarith⟩

private def rampNormSqBCF (B : ℝ) : BoundedContinuousFunction ℂ ℝ where
  toFun z := max 0 (min 1 (‖z‖ ^ 2 - B))
  continuous_toFun := continuous_const.max (continuous_const.min
    ((continuous_norm.pow 2).sub continuous_const))
  map_bounded' := ⟨1, fun x y ↦ by
    rw [Real.dist_eq, abs_le]
    have hx0 : 0 ≤ max 0 (min 1 (‖x‖ ^ 2 - B)) := le_max_left _ _
    have hy0 : 0 ≤ max 0 (min 1 (‖y‖ ^ 2 - B)) := le_max_left _ _
    have hx1 : max 0 (min 1 (‖x‖ ^ 2 - B)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hy1 : max 0 (min 1 (‖y‖ ^ 2 - B)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    constructor <;> linarith⟩

private lemma pos_integral_rampNormSqBCF (B : ℝ) (hB : 0 ≤ B) :
    0 < ∫ z : ℂ, rampNormSqBCF B z ∂stdComplexGaussianMeasure := by
  let S : Set ℂ := {z : ℂ | B + 1 ≤ z.re ^ 2 + z.im ^ 2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)).measurable
  have h_le : ∀ z : ℂ, S.indicator (fun _ ↦ (1 : ℝ)) z ≤ rampNormSqBCF B z := fun z ↦ by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      have hz' : B + 1 ≤ ‖z‖ ^ 2 := hnorm.symm ▸ hz
      have h1 : 1 ≤ min 1 (‖z‖ ^ 2 - B) := le_min le_rfl (by linarith)
      exact le_trans h1 (le_max_right _ _)
    · rw [Set.indicator_of_notMem hz]
      exact le_max_left _ _
  have hint_ramp : Integrable (fun z ↦ rampNormSqBCF B z) stdComplexGaussianMeasure :=
    (rampNormSqBCF B).integrable stdComplexGaussianMeasure
  have hint_ind : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) stdComplexGaussianMeasure :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  have h_int_le : stdComplexGaussianMeasure.real S ≤
      ∫ z : ℂ, rampNormSqBCF B z ∂stdComplexGaussianMeasure := by
    rw [← integral_indicator_one hS_meas]
    exact integral_mono hint_ind hint_ramp h_le
  suffices hS_pos : 0 < stdComplexGaussianMeasure.real S from lt_of_lt_of_le hS_pos h_int_le
  let R : ℝ := √(B + 1) + 1
  let U : Set (ℝ × ℝ) := Set.Ioo R (R + 1) ×ˢ Set.Ioo 0 1
  have hU_sub : U ⊆ {p : ℝ × ℝ | B + 1 ≤ p.1 ^ 2 + p.2 ^ 2} := by
    rintro ⟨x, y⟩ ⟨hx, _⟩
    have hxR : R < x := hx.1
    have hx_sq : B + 1 ≤ x ^ 2 := by
      have hsq : √(B + 1) ≤ x := by linarith
      calc B + 1 = √(B + 1) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ x ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    change B + 1 ≤ x ^ 2 + y ^ 2
    linarith [hx_sq, sq_nonneg y]
  have hvol_U : (volume : Measure (ℝ × ℝ)) U ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    simp only [add_sub_cancel_left, sub_zero, ENNReal.ofReal_one, mul_one, ne_eq, one_ne_zero,
      not_false_eq_true]
  have hgauss_pos : (0 : ℝ≥0∞) <
      ((gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0))) U := by
    have hac1 : volume ≪ gaussianReal 0 (2⁻¹ : ℝ≥0) :=
      gaussianReal_absolutelyContinuous' 0 (by norm_num)
    have hac : (volume : Measure (ℝ × ℝ)) ≪
        (gaussianReal 0 (2⁻¹ : ℝ≥0)).prod (gaussianReal 0 (2⁻¹ : ℝ≥0)) := by
      rw [Measure.volume_eq_prod]
      exact hac1.prod hac1
    exact pos_iff_ne_zero.mpr fun h0 ↦ hvol_U (hac h0)
  have hS_eq : S = (fun z : ℂ ↦ (z.re, z.im)) ⁻¹' {p : ℝ × ℝ | B + 1 ≤ p.1 ^ 2 + p.2 ^ 2} :=
    rfl
  have h_set_meas : MeasurableSet {p : ℝ × ℝ | B + 1 ≤ p.1 ^ 2 + p.2 ^ 2} :=
    measurableSet_le measurable_const
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hS_pos_enn : 0 < stdComplexGaussianMeasure S := by
    rw [hS_eq, ← Measure.map_apply (by fun_prop) h_set_meas, map_re_im_stdComplexGaussianMeasure]
    exact lt_of_lt_of_le hgauss_pos (measure_mono hU_sub)
  exact ENNReal.toReal_pos hS_pos_enn.ne' (measure_ne_top _ _)

/-! ### 2. Automatic Cardinality Growth and Proof of Theorem 1 -/

/-- Any sequence of subsets $A_N \subseteq \mathbb{N}_+$ whose normalized Steinhaus sum
$|A_N|^{-1/2}\sum_{n \in A_N} \chi_n$ converges in distribution to $\mathcal{CN}(0, 1)$
necessarily satisfies $|A_N| \to \infty$ as $N \to \infty$. -/
theorem tendsto_card_atTop_of_tendstoInDistribution_stdComplexGaussian
    {A : ℕ → Finset ℕ}
    (hconv : TendstoInDistribution
      (fun N (z : ℕ → Circle) ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, (steinhausChar n z : ℂ))
      atTop (id : ℂ → ℂ) (fun _ ↦ TauCeti.haarProb (ℕ → Circle)) stdComplexGaussianMeasure) :
    Tendsto (fun N ↦ (A N).card) atTop atTop := by
  by_contra hnot
  rw [tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  have hfreq : ∃ᶠ N in atTop, (A N).card ≤ B :=
    Filter.frequently_atTop.mpr fun m ↦ by
      obtain ⟨N, hNm, hNB⟩ := hB m
      exact ⟨N, hNm, Nat.le_of_lt hNB⟩
  obtain ⟨φ, hφ_mono, hφ_le⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hsub : TendstoInDistribution
      (fun k (z : ℕ → Circle) ↦
        (((A (φ k)).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A (φ k), (steinhausChar n z : ℂ))
      atTop (id : ℂ → ℂ) (fun _ ↦ TauCeti.haarProb (ℕ → Circle)) stdComplexGaussianMeasure :=
    ⟨fun k ↦ hconv.forall_aemeasurable (φ k), hconv.aemeasurable_limit,
      hconv.tendsto.comp hφ_mono.tendsto_atTop⟩
  have htend_bcf :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hsub.tendsto)
      (rampNormSqBCF (B : ℝ))
  have h_rhs_pos : 0 < ∫ z : ℂ, rampNormSqBCF (B : ℝ) z ∂stdComplexGaussianMeasure := by
    simpa [Measure.map_id] using pos_integral_rampNormSqBCF (B : ℝ) (Nat.cast_nonneg B)
  have h_zero_lhs : ∀ k : ℕ,
      ∫ z : ℂ, rampNormSqBCF (B : ℝ) z
        ∂((TauCeti.haarProb (ℕ → Circle)).map
          (fun z : ℕ → Circle ↦
            (((A (φ k)).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A (φ k), (steinhausChar n z : ℂ))) = 0 := by
    intro k
    have haemeas := hsub.forall_aemeasurable k
    rw [integral_map haemeas (rampNormSqBCF (B : ℝ)).continuous.aestronglyMeasurable]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [rampNormSqBCF, ContinuousMap.coe_mk]
    have hnorm_le :
        ‖(((A (φ k)).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A (φ k), (steinhausChar n z : ℂ)‖ ^ 2 ≤
          (B : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      have htri : ‖∑ n ∈ A (φ k), (steinhausChar n z : ℂ)‖ ≤ ((A (φ k)).card : ℝ) := by
        calc ‖∑ n ∈ A (φ k), (steinhausChar n z : ℂ)‖
            ≤ ∑ n ∈ A (φ k), ‖(steinhausChar n z : ℂ)‖ := norm_sum_le _ _
          _ = ((A (φ k)).card : ℝ) := by simp
      have hcard_le : ((A (φ k)).card : ℝ) ≤ B := by exact_mod_cast hφ_le k
      by_cases hc : (A (φ k)).card = 0
      · simp [hc]
      · have hc_pos : (0 : ℝ) < ((A (φ k)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
        have hsq : ‖∑ n ∈ A (φ k), (steinhausChar n z : ℂ)‖ ^ 2 ≤ ((A (φ k)).card : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        calc (((A (φ k)).card : ℝ))⁻¹ * ‖∑ n ∈ A (φ k), (steinhausChar n z : ℂ)‖ ^ 2
            ≤ (((A (φ k)).card : ℝ))⁻¹ * ((A (φ k)).card : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hc_pos.le)
          _ = ((A (φ k)).card : ℝ) := by field_simp [hc_pos.ne']
          _ ≤ B := hcard_le
    have hnonpos : ‖(((A (φ k)).card : ℝ).sqrt)⁻¹ •
        ∑ n ∈ A (φ k), (steinhausChar n z : ℂ)‖ ^ 2 - (B : ℝ) ≤ 0 := sub_nonpos.mpr hnorm_le
    exact max_eq_left (le_trans (min_le_right _ _) hnonpos)
  have hlim_zero :
      Tendsto (fun k : ℕ ↦
        ∫ z : ℂ, rampNormSqBCF (B : ℝ) z
          ∂((TauCeti.haarProb (ℕ → Circle)).map
            (fun z : ℕ → Circle ↦
              (((A (φ k)).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A (φ k), (steinhausChar n z : ℂ))))
        atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun k ↦ (h_zero_lhs k).symm
  have heq_lim : (0 : ℝ) =
      ∫ z : ℂ, rampNormSqBCF (B : ℝ) z ∂(stdComplexGaussianMeasure.map id) :=
    tendsto_nhds_unique hlim_zero htend_bcf
  rw [Measure.map_id] at heq_lim
  linarith

/-- For any sequence of subsets $A_N \subseteq \{1, \dots, N\}$ on the canonical polytorus, if
$\frac{1}{\sqrt{|A_N|}} \sum_{n \in A_N} \chi_n \xrightarrow{d} \mathcal{CN}(0, 1)$, then
$|A_N| / N \to 0$ as $N \to \infty$. -/
theorem theorem_main_steinhausChar {A : ℕ → Finset ℕ}
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N)
    (hconv : TendstoInDistribution
      (fun N (z : ℕ → Circle) ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, (steinhausChar n z : ℂ))
      atTop (id : ℂ → ℂ) (fun _ ↦ TauCeti.haarProb (ℕ → Circle)) stdComplexGaussianMeasure) :
    Tendsto (fun N ↦ ((A N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hcard_top : Tendsto (fun N ↦ (A N).card) atTop atTop :=
    tendsto_card_atTop_of_tendstoInDistribution_stdComplexGaussian hconv
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := hnot
  have hfreq : ∃ᶠ N in atTop,
      16 ≤ N ∧ 1 ≤ (A N).card ∧ ρ₀ ≤ ((A N).card : ℝ) / (N : ℝ) := by
    rw [Filter.frequently_atTop]
    intro M₀
    obtain ⟨M₁, hM₁⟩ := (hcard_top.eventually_ge_atTop 1).exists_forall_of_atTop
    let M : ℕ := max (max M₀ 16) M₁
    obtain ⟨N, hNM, hdist⟩ := hρ₀ M
    have hN16 : 16 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNM
    have hN_card : 1 ≤ (A N).card := hM₁ N (le_trans (le_max_right _ _) hNM)
    have hN_nn : 0 ≤ ((A N).card : ℝ) / (N : ℝ) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hN_nn] at hdist
    exact ⟨N, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNM,
      hN16, hN_card, hdist⟩
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  let μ := TauCeti.haarProb (ℕ → Circle)
  let ρ : ℕ → ℝ := fun k ↦ ((A (φ k)).card : ℝ) / ((φ k : ℕ) : ℝ)
  let X : ℕ → (ℕ → Circle) → ℂ := fun k z ↦
    (((A (φ k)).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A (φ k), (steinhausChar n z : ℂ)
  let Y : ℕ → (ℕ → Circle) → ℂ := fun k z ↦
    (((A (φ k)).card : ℝ).sqrt)⁻¹ • ∑ n ∈ Finset.Icc 1 (φ k),
      (((if n ∈ A (φ k) then (1 : ℝ) else 0) - ρ k) : ℂ) * (steinhausChar n z : ℂ)
  have hsub : TendstoInDistribution X atTop (id : ℂ → ℂ) (fun _ ↦ μ)
      stdComplexGaussianMeasure :=
    ⟨fun k ↦ hconv.forall_aemeasurable (φ k), hconv.aemeasurable_limit,
      hconv.tendsto.comp hφ_top⟩
  have hρ_bounds : ∀ k, ρ₀ ≤ ρ k ∧ ρ k ≤ 1 := fun k ↦ by
    refine ⟨(hφ_prop k).2.2, ?_⟩
    have hN_pos : (0 : ℝ) < ((φ k : ℕ) : ℝ) := by
      have := (hφ_prop k).1; positivity
    have hcard_le : ((A (φ k)).card : ℝ) ≤ ((φ k : ℕ) : ℝ) := by
      have hsub_le := Finset.card_le_card (hA (φ k))
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hsub_le
      exact_mod_cast hsub_le
    exact (div_le_one hN_pos).mpr hcard_le
  have h_diff_eq : ∀ k z,
      X k z - Y k z =
        ((ρ k / √((A (φ k)).card : ℝ)) : ℂ) *
          ∑ n ∈ Finset.Icc 1 (φ k), (steinhausChar n z : ℂ) := fun k z ↦ by
    dsimp only [X, Y]
    have hA_split : ∑ n ∈ A (φ k), (steinhausChar n z : ℂ) =
        ∑ n ∈ Finset.Icc 1 (φ k),
          ((if n ∈ A (φ k) then (1 : ℝ) else 0) : ℂ) * (steinhausChar n z : ℂ) := by
      rw [← Finset.sum_subset (hA (φ k)) (fun n _ hn ↦ by simp [hn])]
      refine Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    rw [Complex.real_smul, Complex.real_smul, hA_split, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ n ∈ Finset.Icc 1 (φ k),
        ((if n ∈ A (φ k) then (1 : ℝ) else 0) : ℂ) * (steinhausChar n z : ℂ) -
          (((if n ∈ A (φ k) then (1 : ℝ) else 0) - ρ k) : ℂ) * (steinhausChar n z : ℂ) =
          (ρ k : ℂ) * (steinhausChar n z : ℂ) := fun n _ ↦ by
      split_ifs <;> push_cast <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    push_cast
    ring
  have h_L1_diff : ∀ k : ℕ,
      ∫ z : ℕ → Circle, ‖Y k z - X k z‖ ∂μ ≤
        steinhausIntervalMoment ((φ k : ℕ) : ℝ) / √((φ k : ℕ) : ℝ) := fun k ↦ by
    have hnorm : ∀ z : ℕ → Circle, ‖Y k z - X k z‖ =
        (ρ k / √((A (φ k)).card : ℝ)) *
          ‖∑ n ∈ Finset.Icc 1 (φ k), (steinhausChar n z : ℂ)‖ := fun z ↦ by
      rw [norm_sub_rev, h_diff_eq, norm_mul, ← Complex.ofReal_div, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (le_trans hρ₀_pos.le (hρ_bounds k).1) (Real.sqrt_nonneg _))]
    simp_rw [hnorm]
    rw [integral_const_mul]
    have hfl : ⌊((φ k : ℕ) : ℝ)⌋₊ = φ k := Nat.floor_natCast (φ k)
    have hmom_eq : ∫ z : ℕ → Circle, ‖∑ n ∈ Finset.Icc 1 (φ k), (steinhausChar n z : ℂ)‖ ∂μ =
        steinhausIntervalMoment ((φ k : ℕ) : ℝ) := by
      rw [steinhausIntervalMoment_def, hfl, steinhausFirstMoment_def]
    rw [hmom_eq]
    have hN_pos : (0 : ℝ) < ((φ k : ℕ) : ℝ) := by
      have := (hφ_prop k).1; positivity
    have hcoef_le : ρ k / √((A (φ k)).card : ℝ) ≤ (√((φ k : ℕ) : ℝ))⁻¹ := by
      have h_id : ρ k / √((A (φ k)).card : ℝ) = √(ρ k) / √((φ k : ℕ) : ℝ) := by
        have h_eq : ((A (φ k)).card : ℝ) = ρ k * ((φ k : ℕ) : ℝ) := by
          dsimp only [ρ]; field_simp [hN_pos.ne']
        rw [h_eq, Real.sqrt_mul (le_trans hρ₀_pos.le (hρ_bounds k).1)]
        have hsqrt_ρ_pos : 0 < √(ρ k) := Real.sqrt_pos.mpr (lt_of_lt_of_le hρ₀_pos (hρ_bounds k).1)
        calc ρ k / (√(ρ k) * √((φ k : ℕ) : ℝ))
            = (√(ρ k) * √(ρ k)) / (√(ρ k) * √((φ k : ℕ) : ℝ)) := by
              rw [Real.mul_self_sqrt (le_trans hρ₀_pos.le (hρ_bounds k).1)]
          _ = √(ρ k) / √((φ k : ℕ) : ℝ) := by
              field_simp [hsqrt_ρ_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
      rw [h_id, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.sqrt_nonneg _))
        (Real.sqrt_le_one.mpr (hρ_bounds k).2)
    have hmom_nn : 0 ≤ steinhausIntervalMoment ((φ k : ℕ) : ℝ) := by
      rw [steinhausIntervalMoment_def]; exact steinhausFirstMoment_nonneg _
    exact (mul_le_mul_of_nonneg_right hcoef_le hmom_nn).trans_eq (by ring)
  have htend_bound : Tendsto
      (fun k : ℕ ↦ steinhausIntervalMoment ((φ k : ℕ) : ℝ) / √((φ k : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_steinhausIntervalMoment_div_sqrt_zero.comp
      (tendsto_natCast_atTop_atTop.comp hφ_top)
  have hY_cont : ∀ k : ℕ, Continuous (Y k) := fun k ↦ by
    dsimp only [Y]
    fun_prop
  have hX_cont : ∀ k : ℕ, Continuous (X k) := fun k ↦ by
    dsimp only [X]
    fun_prop
  have h_in_meas : TendstoInMeasure μ (Y - X) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have htend_div : Tendsto
        (fun k : ℕ ↦
          (steinhausIntervalMoment ((φ k : ℕ) : ℝ) / √((φ k : ℕ) : ℝ)) / ε) atTop (𝓝 0) := by
      simpa using htend_bound.div_const ε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    have hδ_pos : 0 < δ.toReal ∨ δ = ⊤ := by
      rcases eq_or_ne δ ⊤ with rfl | htop
      · exact Or.inr rfl
      · exact Or.inl (ENNReal.toReal_pos hδ.ne' htop)
    rcases hδ_pos with hδ_real | rfl
    · filter_upwards [htend_div.eventually (gt_mem_nhds hδ_real)] with k hk
      have h_int : Integrable (fun z : ℕ → Circle ↦ ‖Y k z - X k z‖) μ :=
        ((hY_cont k).sub (hX_cont k)).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun z ↦ norm_nonneg _)
        h_int ε
      have hmarkov' : ε * μ.real {z : ℕ → Circle | ε ≤ ‖(Y - X) k z - 0‖} ≤
          ∫ z : ℕ → Circle, ‖Y k z - X k z‖ ∂μ := by
        simpa only [Pi.sub_apply, sub_zero] using hmarkov
      have hmeas_le_real : μ.real {z : ℕ → Circle | ε ≤ ‖(Y - X) k z - 0‖} ≤
          (∫ z : ℕ → Circle, ‖Y k z - X k z‖ ∂μ) / ε := by
        rw [le_div_iff₀ hε, mul_comm]
        exact hmarkov'
      have hmeas_lt : μ.real {z : ℕ → Circle | ε ≤ ‖(Y - X) k z - 0‖} < δ.toReal :=
        lt_of_le_of_lt (hmeas_le_real.trans (div_le_div_of_nonneg_right (h_L1_diff k) hε.le)) hk
      have hδ_ne_top : δ ≠ ⊤ := by
        intro htop
        subst htop
        simp at hδ_real
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_toReal hδ_ne_top]
      exact ENNReal.ofReal_le_ofReal hmeas_lt.le
    · filter_upwards with k
      exact le_top
  have hY_conv : TendstoInDistribution Y atTop (id : ℂ → ℂ) (fun _ ↦ μ)
      stdComplexGaussianMeasure :=
    tendstoInDistribution_of_tendstoInMeasure_sub Y id hsub h_in_meas
      fun k ↦ (hY_cont k).measurable.aemeasurable
  have hY_L2 : ∀ k : ℕ, ∫ z : ℕ → Circle, ‖Y k z‖ ^ 2 ∂μ = 1 - ρ k := fun k ↦ by
    let c : ℕ → ℂ := fun n ↦
      ((((A (φ k)).card : ℝ).sqrt)⁻¹ * ((if n ∈ A (φ k) then (1 : ℝ) else 0) - ρ k) : ℝ)
    have hY_eq : ∀ z : ℕ → Circle,
        Y k z = ∑ n ∈ Finset.Icc 1 (φ k), c n * (steinhausChar n z : ℂ) := fun z ↦ by
      dsimp only [Y, c]
      rw [Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      push_cast; ring
    simp_rw [hY_eq]
    rw [integral_norm_sq_weighted_steinhaus_sum (fun _ hn ↦ (Finset.mem_Icc.mp hn).1) c]
    have hc_norm : ∀ n ∈ Finset.Icc 1 (φ k), ‖c n‖ ^ 2 =
        ((A (φ k)).card : ℝ)⁻¹ * ((if n ∈ A (φ k) then (1 : ℝ) else 0) - ρ k) ^ 2 := fun n _ ↦ by
      dsimp only [c]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hc_norm, ← Finset.mul_sum]
    have hsum_sq :
        ∑ n ∈ Finset.Icc 1 (φ k), ((if n ∈ A (φ k) then (1 : ℝ) else 0) - ρ k) ^ 2 =
          ((A (φ k)).card : ℝ) * (1 - ρ k) := by
      have hterm_exp : ∀ n ∈ Finset.Icc 1 (φ k),
          ((if n ∈ A (φ k) then (1 : ℝ) else 0) - ρ k) ^ 2 =
            (1 - 2 * ρ k) * (if n ∈ A (φ k) then (1 : ℝ) else 0) + ρ k ^ 2 := fun n _ ↦ by
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm_exp, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_ite_mem (Finset.Icc 1 (φ k)) (A (φ k)),
        Finset.inter_eq_right.mpr (hA (φ k)), Finset.sum_const, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hN_pos : (0 : ℝ) < ((φ k : ℕ) : ℝ) := by
        have := (hφ_prop k).1; positivity
      have hcard_eq : ((A (φ k)).card : ℝ) = ρ k * ((φ k : ℕ) : ℝ) := by
        dsimp only [ρ]; field_simp [hN_pos.ne']
      calc (1 - 2 * ρ k) * ((A (φ k)).card : ℝ) + ((φ k : ℕ) : ℝ) * ρ k ^ 2
          = (1 - 2 * ρ k) * ((A (φ k)).card : ℝ) + (ρ k * ((φ k : ℕ) : ℝ)) * ρ k := by ring
        _ = (1 - 2 * ρ k) * ((A (φ k)).card : ℝ) + ((A (φ k)).card : ℝ) * ρ k := by rw [hcard_eq]
        _ = ((A (φ k)).card : ℝ) * (1 - ρ k) := by ring
    have hc_pos : (0 : ℝ) < ((A (φ k)).card : ℝ) := Nat.cast_pos.mpr (hφ_prop k).2.1
    rw [hsum_sq]
    field_simp [hc_pos.ne']
  obtain ⟨M, hM_pos, hM_gt⟩ :=
    exists_trunc_norm_sq_gt_stdComplexGaussian (t := 1 - ρ₀) (by linarith)
  have htend_trunc :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hY_conv.tendsto)
      (truncNormSqBCF M hM_pos.le)
  have h_le_lim : ∀ k : ℕ,
      ∫ z : ℂ, truncNormSqBCF M hM_pos.le z ∂(μ.map (Y k)) ≤ 1 - ρ₀ := fun k ↦ by
    rw [integral_map (hY_cont k).measurable.aemeasurable
      (truncNormSqBCF M hM_pos.le).continuous.aestronglyMeasurable]
    have h_int_Y2 : Integrable (fun z : ℕ → Circle ↦ ‖Y k z‖ ^ 2) μ :=
      ((hY_cont k).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h_int_trunc : Integrable (fun z : ℕ → Circle ↦ truncNormSqBCF M hM_pos.le (Y k z)) μ :=
      ((truncNormSqBCF M hM_pos.le).continuous.comp (hY_cont k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ z : ℕ → Circle, truncNormSqBCF M hM_pos.le (Y k z) ∂μ
        ≤ ∫ z : ℕ → Circle, ‖Y k z‖ ^ 2 ∂μ :=
          integral_mono h_int_trunc h_int_Y2 fun z ↦ min_le_left _ _
      _ = 1 - ρ k := hY_L2 k
      _ ≤ 1 - ρ₀ := by linarith [(hρ_bounds k).1]
  have hlim_le : ∫ z : ℂ, truncNormSqBCF M hM_pos.le z
      ∂(stdComplexGaussianMeasure.map id) ≤ 1 - ρ₀ :=
    le_of_tendsto htend_trunc (Eventually.of_forall h_le_lim)
  rw [Measure.map_id] at hlim_le
  exact not_lt_of_ge hlim_le hM_gt

/-- For any probability space `(Ω, P)`, any Steinhaus random multiplicative function `f`
(`IsSteinhausRMF f P`), and any sequence of subsets $A_N \subseteq \{1, \dots, N\}$,
$$\frac{1}{\sqrt{|A_N|}} \sum_{n \in A_N} f(n) \xrightarrow{d} \mathcal{CN}(0, 1)
  \quad\Longrightarrow\quad \lim_{N \to \infty} \frac{|A_N|}{N} = 0.$$ -/
theorem theorem_main {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {A : ℕ → Finset ℕ}
    (hA : ∀ N, A N ⊆ Finset.Icc 1 N)
    (hconv : TendstoInDistribution
      (fun N ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure) :
    Tendsto (fun N ↦ ((A N).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hA_pos : ∀ N, ∀ n ∈ A N, 1 ≤ n := fun N n hn ↦ (Finset.mem_Icc.mp (hA N hn)).1
  let c : ℕ → ℕ → ℂ := fun N _ ↦ ((((A N).card : ℝ).sqrt)⁻¹ : ℝ)
  have hconv_eq : TendstoInDistribution
      (fun N ω ↦ ∑ n ∈ A N, c N n * f n ω) atTop (id : ℂ → ℂ)
      (fun _ ↦ P) stdComplexGaussianMeasure := by
    convert hconv using 1
    ext N ω
    simp only [c, Complex.real_smul, Finset.mul_sum]
  have hchar := (hf.tendstoInDistribution_iff_steinhausChar hA_pos c).mp hconv_eq
  have hchar' : TendstoInDistribution
      (fun N (z : ℕ → Circle) ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, (steinhausChar n z : ℂ))
      atTop (id : ℂ → ℂ) (fun _ ↦ TauCeti.haarProb (ℕ → Circle)) stdComplexGaussianMeasure := by
    convert hchar using 1
    ext N z
    simp only [c, Complex.real_smul, Finset.mul_sum]
  exact theorem_main_steinhausChar hA hchar'

/-- Asymptotic little-$o$ formulation $|A_N| = o(N)$ when the normalized subset sum of a Steinhaus
random multiplicative function converges in distribution to $\mathcal{CN}(0, 1)$. -/
theorem theorem_main_isLittleO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P)
    {A : ℕ → Finset ℕ} (hA : ∀ N, A N ⊆ Finset.Icc 1 N)
    (hconv : TendstoInDistribution
      (fun N ω ↦ (((A N).card : ℝ).sqrt)⁻¹ • ∑ n ∈ A N, f n ω)
      atTop (id : ℂ → ℂ) (fun _ ↦ P) stdComplexGaussianMeasure) :
    (fun N ↦ ((A N).card : ℝ)) =o[atTop] (fun N ↦ (N : ℝ)) := by
  refine (isLittleO_iff_tendsto' (Eventually.of_forall fun N hN ↦ ?_)).mpr
    (theorem_main hf hA hconv)
  have hN0 : N = 0 := Nat.cast_eq_zero.mp hN
  subst hN0
  have hsub := hA 0
  have hcard0 : (A 0).card = 0 := by
    rw [Finset.card_eq_zero]
    exact Finset.subset_empty.mp hsub
  simp [hcard0]

end Papers.arxiv_2605_21737

end
