module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30382.Defs
import Papers.arxiv_2610_30382.AppendixLemmas
import Papers.arxiv_2610_30382.ExponentialAndLuce
import Papers.arxiv_2610_30382.SuperuniformityAndUpperBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Growth Rate, Concentration, Continuous Model Equivalence, and Perturbation Counterexample

This module formalizes the growth-rate theorems and concentration corollaries of Borga and Dubach,
*The longest increasing subsequences of Luce permutations and permutons* (`arXiv:2610.30382`):

* **Corollary 2.14** (`superuniformity_luceMeasure`, `luceExpectedLIS_ge_uniformExpectedLis`,
  `luceExpectedLIS_ge_sqrt`, `luce_lis_ge_two_sqrt_in_prob`): superuniformity of Luce LIS and the
  asymptotic $2\sqrt{n}$ lower bound in probability.
* **Theorem 2.1** (`luceExpectedLIS_le_two_exp_three_halves_mul_growthSum`,
  `exists_const_growthSum_le_luceExpectedLIS`, `luceExpectedLIS_asymp_growthSum`): two-sided order
  of magnitude $\mathbb{E}[\mathrm{LIS}(\tau_n)] \asymp \sum_{k \in \mathbb{Z}} \sqrt{m_k^{(n)}}$.
* **Corollary 2.17** (`mcdiarmid_for_luce`): McDiarmid's concentration inequality for Luce LIS.
* **Corollary 2.18** (`luce_lis_close_to_expectation`): concentration around expectation for
  non-increasing weights.
* **Theorem 1.6** (`intro_growth_rate_theorem`): growth rate in expectation and in probability.
* **Lemma 3.3** (`continuous_luce_expectedLIS_le_psiFn`, `continuous_luce_expectedLIS_ge_psiFn`,
  `continuous_luce_expectedLIS_asymp_psiFn`): continuous Luce model shares the $\psi_f(n)$ growth
  rate.
* **Example 3.5** (`counterexample_sukhatme_perturbed_lis_ge`,
  `counterexample_sukhatme_perturbed_tendsto_one`): perturbed Sukhatme weights with arbitrarily
  large LIS despite identical permuton limit.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators ProbabilityTheory

/-! ### Private Measure-Theoretic Helpers -/

private lemma disc_meas {n : ℕ} (s : Set (Equiv.Perm (Fin n))) :
    @MeasurableSet (Equiv.Perm (Fin n)) ⊤ s := trivial

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨hfa.add hs_int, by rw [integral_add hfa hs_int, hs_eq]⟩

private lemma expMeasure_Iic_eq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    expMeasure r (Iic x) = ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity, withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv hr x]

private lemma expMeasure_Ico_ae_eq_Icc (r c d : ℝ) :
    (Ico c d : Set ℝ) =ᵐ[expMeasure r] Icc c d := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null (t := ∅) (fun x ⟨⟨h1, h2⟩, hn⟩ ↦ hn ⟨h1, h2.le⟩) measure_empty,
    measure_mono_null (t := {d})
      (fun x ⟨⟨h1, h2⟩, hn⟩ ↦ le_antisymm h2 (le_of_not_gt fun hlt ↦ hn ⟨h1, hlt⟩))
      (measure_singleton d)⟩

private lemma expMeasure_Icc_eq {r c d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hcd : c ≤ d) :
    expMeasure r (Icc c d) = ENNReal.ofReal (Real.exp (-(r * c)) - Real.exp (-(r * d))) := by
  have _ := isProbabilityMeasure_expMeasure hr
  have hIoc : (Icc c d : Set ℝ) =ᵐ[expMeasure r] Ioc c d := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (t := {c})
        (fun x ⟨⟨h1, h2⟩, hn⟩ ↦ le_antisymm (le_of_not_gt fun hlt ↦ hn ⟨hlt, h2⟩) h1)
        (measure_singleton c),
      measure_mono_null (t := ∅) (fun x ⟨⟨h1, h2⟩, hn⟩ ↦ hn ⟨h1.le, h2⟩) measure_empty⟩
  rw [measure_congr hIoc, show Ioc c d = Iic d \ Iic c by ext x; simp,
    measure_sdiff (Set.Iic_subset_Iic.mpr hcd) measurableSet_Iic.nullMeasurableSet
      (measure_ne_top _ _),
    expMeasure_Iic_eq hr d, expMeasure_Iic_eq hr c, ite_eq_left (hc.trans hcd), ite_eq_left hc,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
  congr 1; ring

private lemma expMeasure_cond_Ico_eq_Icc (r c d : ℝ) :
    (expMeasure r)[| Ico c d] = (expMeasure r)[| Icc c d] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond,
    measure_congr (expMeasure_Ico_ae_eq_Icc r c d),
    Measure.restrict_congr_set (expMeasure_Ico_ae_eq_Icc r c d)]

private lemma pi_map_restrictTuple {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset (Fin n)) :
    (Measure.pi μ).map (fun y : Fin n → ℝ ↦ restrictTuple y S) =
      Measure.pi fun j : Fin S.card ↦ μ (S.orderEmbOfFin rfl j) := by
  have hfun : (fun y : Fin n → ℝ ↦ restrictTuple y S) =
      fun ω i ↦ Function.eval (S.orderEmbOfFin rfl i) ω :=
    funext fun y ↦ funext fun j ↦ restrictTuple_apply y S j
  rw [hfun]
  exact (((iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)).precomp
    (S.orderEmbOfFin rfl).injective).hasLaw_pi
    (fun j ↦ (measurePreserving_eval μ (S.orderEmbOfFin rfl j)).hasLaw)).map_eq

private lemma measurable_restrictTuple {n : ℕ} (S : Finset (Fin n)) :
    Measurable (fun y : Fin n → ℝ ↦ restrictTuple y S) :=
  measurable_pi_iff.mpr fun j ↦ by
    simp_rw [restrictTuple_apply]
    exact measurable_pi_apply (S.orderEmbOfFin rfl j)

private lemma integrable_seqLIS_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    Integrable (fun y : Fin n → ℝ ↦ (seqLIS y : ℝ)) (Measure.pi μ) :=
  (integrable_const (n : ℝ)).mono'
    (measurable_from_top.comp measurable_seqLIS).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (seqLIS_le_card y))

private lemma integrable_restrictedTupleLIS_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (S : Finset (Fin n)) :
    Integrable (fun y : Fin n → ℝ ↦ (restrictedTupleLIS y S : ℝ)) (Measure.pi μ) := by
  simp_rw [restrictedTupleLIS_def]
  exact (integrable_const (S.card : ℝ)).mono'
    (measurable_from_top.comp (measurable_seqLIS.comp
      (measurable_restrictTuple S))).aestronglyMeasurable
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (seqLIS_le_card _))

private lemma pi_restrict_univ_pi' {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t : Fin n → Set ℝ) :
    (Measure.pi μ).restrict (univ.pi t) = Measure.pi fun i ↦ (μ i).restrict (t i) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hs i)).symm

private lemma pi_smul_eq' {n : ℕ} (c : Fin n → ℝ≥0∞) (μ : Fin n → Measure ℝ)
    [∀ i, IsFiniteMeasure (μ i)] (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i : Fin n, c i) • Measure.pi μ := by
  have _ : ∀ i, IsFiniteMeasure (c i • μ i) := fun i ↦
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (hc i).lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]

/-! ### 1. Corollary 2.14: Superuniformity and $2\sqrt{n}$ Lower Bound for Luce LIS -/

/-- Superuniformity of Luce permutations (Proposition 2.13 combined with Lemma 1.3):
for non-increasing positive weights $\theta$, the LIS of $\tau \sim \mathrm{Luce}(\theta)$
stochastically dominates the LIS of a uniform permutation in $\mathfrak{S}_n$. -/
theorem superuniformity_luceMeasure {n : ℕ} {θ : Fin n → ℝ} (hθ_anti : Antitone θ)
    (hθ_pos : ∀ i, 0 < θ i) :
    @StochDom _ _ ⊤ ⊤ (luceMeasure θ) (fun σ ↦ (σ.lis : ℝ))
      (@Equiv.Perm.uniformMeasure (Fin n) ⊤) (fun σ ↦ (σ.lis : ℝ)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ_pos i)
  rw [stochDom_def]
  intro t
  have hluce_eq : (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ))
      {σ | t ≤ (σ.lis : ℝ)} =
      (Measure.pi fun i : Fin n ↦ expMeasure (θ i)).real {y | t ≤ (seqLIS y : ℝ)} := by
    rw [← map_inducedPerm_expMeasure_pi hθ_pos,
      map_measureReal_apply measurable_inducedPerm (disc_meas _)]
    refine measureReal_congr ?_
    filter_upwards [ae_pos_and_injective_expMeasure_pi hθ_pos] with y hy
    simp [seqLIS_eq_lis_inducedPerm hy.2]
  rw [hluce_eq]
  exact (stochDom_def ..).mp (superuniformity_expMeasure hθ_anti hθ_pos) t

/-- **Corollary 2.14 (expectation comparison)**: for non-increasing positive weights $\theta$,
$\ell_n \le \mathbb{E}[\mathrm{LIS}(\tau_n)]$. -/
theorem luceExpectedLIS_ge_uniformExpectedLis {n : ℕ} {θ : Fin n → ℝ}
    (hθ_anti : Antitone θ) (hθ_pos : ∀ i, 0 < θ i) :
    Equiv.Perm.uniformExpectedLis n ≤ luceExpectedLIS θ := by
  rw [luceExpectedLIS_eq_integral_seqLIS hθ_pos]
  exact integral_seqLIS_ge_uniformExpectedLis_expMeasure hθ_anti hθ_pos

/-- **Corollary 2.14 ($\sqrt{n}$ lower bound)**: for non-increasing positive weights $\theta$,
$\sqrt{n} \le \mathbb{E}[\mathrm{LIS}(\tau_n)]$. -/
theorem luceExpectedLIS_ge_sqrt {n : ℕ} {θ : Fin n → ℝ}
    (hθ_anti : Antitone θ) (hθ_pos : ∀ i, 0 < θ i) :
    Real.sqrt (n : ℝ) ≤ luceExpectedLIS θ :=
  (Equiv.Perm.sqrt_le_uniformExpectedLis n).trans
    (luceExpectedLIS_ge_uniformExpectedLis hθ_anti hθ_pos)

/-- **Corollary 2.14 (`cor: Luce LIS is at least 2 sqrt n`)**: for any sequence of non-increasing
positive weights $\theta^{(n)}$ and any $\varepsilon > 0$,
$\mathbb{P}(\mathrm{LIS}(\tau_n) \le (2 - \varepsilon)\sqrt{n}) \to 0$ as $n \to \infty$. -/
theorem luce_lis_ge_two_sqrt_in_prob (θ : ∀ n, Fin n → ℝ)
    (hθ_anti : ∀ n, Antitone (θ n)) (hθ_pos : ∀ n i, 0 < θ n i)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
        {σ | (σ.lis : ℝ) ≤ (2 - ε) * Real.sqrt (n : ℝ)})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (uniform_lis_tendstoInProb (ε / 2) (half_pos hε))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : IsProbabilityMeasure (luceMeasure (θ n)) :=
    isProbabilityMeasure_luceMeasure (hθ_pos n)
  let t : ℝ := (2 - ε / 2) * Real.sqrt (n : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsub1 : {σ : Equiv.Perm (Fin n) | (σ.lis : ℝ) ≤ (2 - ε) * Real.sqrt (n : ℝ)} ⊆
      {σ : Equiv.Perm (Fin n) | t ≤ (σ.lis : ℝ)}ᶜ := fun σ hσ hge ↦ by
    simp only [mem_ofPred_eq] at hσ hge; dsimp only [t] at hge; nlinarith
  have hdom := (stochDom_def ..).mp (superuniformity_luceMeasure (hθ_anti n) (hθ_pos n)) t
  have hsub2 : {σ : Equiv.Perm (Fin n) | t ≤ (σ.lis : ℝ)}ᶜ ⊆
      {σ : Equiv.Perm (Fin n) | ε / 2 ≤ |(σ.lis : ℝ) / Real.sqrt (n : ℝ) - 2|} := fun σ hσ ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hσ
    simp only [mem_ofPred_eq]
    have hdiv : (σ.lis : ℝ) / Real.sqrt (n : ℝ) < 2 - ε / 2 := (div_lt_iff₀ hsqrt_pos).mpr hσ
    exact (neg_le_abs _).trans' (by linarith)
  calc
    (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
        {σ | (σ.lis : ℝ) ≤ (2 - ε) * Real.sqrt (n : ℝ)}
      ≤ (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
          {σ | t ≤ (σ.lis : ℝ)}ᶜ := measureReal_mono hsub1
    _ = 1 - (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
          {σ | t ≤ (σ.lis : ℝ)} := probReal_compl_eq_one_sub (disc_meas _)
    _ ≤ 1 - (@Measure.real (Equiv.Perm (Fin n)) ⊤ (@Equiv.Perm.uniformMeasure (Fin n) ⊤))
          {σ | t ≤ (σ.lis : ℝ)} := by linarith
    _ = (@Measure.real (Equiv.Perm (Fin n)) ⊤ (@Equiv.Perm.uniformMeasure (Fin n) ⊤))
          {σ | t ≤ (σ.lis : ℝ)}ᶜ := (probReal_compl_eq_one_sub (disc_meas _)).symm
    _ ≤ (@Measure.real (Equiv.Perm (Fin n)) ⊤ (@Equiv.Perm.uniformMeasure (Fin n) ⊤))
          {σ | ε / 2 ≤ |(σ.lis : ℝ) / Real.sqrt (n : ℝ) - 2|} := measureReal_mono hsub2

/-! ### 2. Theorem 2.1: General Growth Rate of Expected Luce LIS -/

private lemma exp_density_props {r : ℝ} (hr : 0 < r) :
    let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then r * Real.exp (-r * x) else 0
    Measurable g ∧ (∀ x, 0 ≤ g x) ∧ ∫ x, g x = 1 ∧
      expMeasure r = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  intro g
  have hmeas : Measurable g :=
    Measurable.ite measurableSet_Ici
      (measurable_const.mul ((measurable_const.mul measurable_id).exp)) measurable_const
  have hnn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp only [g]; split_ifs <;> positivity
  have hwd : expMeasure r = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]
    congr 1; funext x; rw [exponentialPDF_eq]; dsimp only [g]; split_ifs <;> simp [neg_mul]
  have hlint : ∫⁻ x, ENNReal.ofReal (g x) = 1 := by
    have hu := (isProbabilityMeasure_expMeasure hr).measure_univ
    rwa [hwd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  exact ⟨hmeas, hnn, by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas.aestronglyMeasurable,
      hlint, ENNReal.toReal_one], hwd⟩

private lemma weightBucket_bounds {n : ℕ} {θ : Fin n → ℝ} (hθ_pos : ∀ i, 0 < θ i) {k : ℤ}
    {i : Fin n} (hi : i ∈ weightBucket θ k) :
    Real.exp (-(k : ℝ) - 1) < θ i ∧ θ i ≤ Real.exp (-(k : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := mem_weightBucket_iff.mp hi
  exact ⟨by rw [← Real.exp_log (hθ_pos i), Real.exp_lt_exp]; linarith,
    by rw [← Real.exp_log (hθ_pos i), Real.exp_le_exp]; linarith⟩

/-- **Theorem 2.1 (upper bound, `th: LIS growth rate - general`)**: for any positive weights
$\theta_1, \dots, \theta_n > 0$ (not necessarily monotone),
$\mathbb{E}[\mathrm{LIS}(\tau_n)] \le 2 e^{3/2} \sum_{k \in \mathbb{Z}} \sqrt{m_k^{(n)}}$. -/
theorem luceExpectedLIS_le_two_exp_three_halves_mul_growthSum {n : ℕ} {θ : Fin n → ℝ}
    (hθ_pos : ∀ i, 0 < θ i) :
    luceExpectedLIS θ ≤ 2 * Real.exp (3 / 2 : ℝ) * growthSum θ := by
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ_pos i)
  let P : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ expMeasure (θ i)
  rw [luceExpectedLIS_eq_integral_seqLIS hθ_pos, growthSum_eq_sum_activeBuckets, Finset.mul_sum]
  have hpt : ∀ y : Fin n → ℝ,
      (seqLIS y : ℝ) ≤ ∑ k ∈ activeBuckets θ, (restrictedTupleLIS y (weightBucket θ k) : ℝ) := by
    intro y
    exact_mod_cast seqLIS_le_sum_restrictedTupleLIS y (activeBuckets θ) (weightBucket θ) fun i ↦
      ⟨⌊-Real.log (θ i)⌋, activeBuckets_def θ ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
        mem_weightBucket_iff_floor.mpr rfl⟩
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum (activeBuckets θ) (μ := P)
    fun k _ ↦ integrable_restrictedTupleLIS_pi _ (weightBucket θ k)
  calc
    ∫ y, (seqLIS y : ℝ) ∂P
      ≤ ∫ y, (∑ k ∈ activeBuckets θ, (restrictedTupleLIS y (weightBucket θ k) : ℝ)) ∂P :=
          integral_mono (integrable_seqLIS_pi _) hsum_int hpt
    _ = ∑ k ∈ activeBuckets θ, ∫ y, (restrictedTupleLIS y (weightBucket θ k) : ℝ) ∂P := hsum_eq
    _ ≤ ∑ k ∈ activeBuckets θ, 2 * Real.exp (3 / 2 : ℝ) * Real.sqrt (bucketCard θ k : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          let S := weightBucket θ k
          let a : ℝ := Real.exp (-(k : ℝ) - 1)
          have hpush : ∫ y, (restrictedTupleLIS y S : ℝ) ∂P =
              ∫ z, (seqLIS z : ℝ) ∂(Measure.pi fun j : Fin S.card ↦
                expMeasure (θ (S.orderEmbOfFin rfl j))) := by
            rw [← pi_map_restrictTuple (fun i ↦ expMeasure (θ i)) S,
              integral_map (f := fun z ↦ (seqLIS z : ℝ)) (measurable_restrictTuple S).aemeasurable
                (measurable_from_top.comp measurable_seqLIS).aestronglyMeasurable]
            simp only [restrictedTupleLIS_def]
            rfl
          rw [hpush]
          let r : Fin S.card → ℝ := fun j ↦ θ (S.orderEmbOfFin rfl j)
          let g_i : Fin S.card → ℝ → ℝ := fun j x ↦ if 0 ≤ x then r j * Real.exp (-r j * x) else 0
          let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then a * Real.exp (-a * x) else 0
          have hP_wd : (Measure.pi fun j : Fin S.card ↦ expMeasure (r j)) =
              Measure.pi fun j : Fin S.card ↦
                volume.withDensity (fun x ↦ ENNReal.ofReal (g_i j x)) :=
            by congr 1; funext j; exact (exp_density_props (hθ_pos _)).2.2.2
          change ∫ z, (seqLIS z : ℝ) ∂(Measure.pi fun j : Fin S.card ↦ expMeasure (r j)) ≤ _
          rw [hP_wd]
          have hdom : ∀ j x, g_i j x ≤ Real.exp 1 * g x := fun j x ↦ by
            obtain ⟨hlo, hhi⟩ := weightBucket_bounds hθ_pos (Finset.orderEmbOfFin_mem S rfl j)
            dsimp only [g_i, g]
            split_ifs with hx
            · have hre : r j ≤ Real.exp 1 * a :=
                hhi.trans_eq (by rw [← Real.exp_add]; congr 1; ring)
              have hexp : Real.exp (-r j * x) ≤ Real.exp (-a * x) :=
                Real.exp_le_exp.mpr (by nlinarith)
              calc
                r j * Real.exp (-r j * x)
                  ≤ (Real.exp 1 * a) * Real.exp (-a * x) :=
                      mul_le_mul hre hexp (Real.exp_nonneg _) (by positivity)
                _ = Real.exp 1 * (a * Real.exp (-a * x)) := by ring
            · simp
          have hbound := lis_expectation_le_of_density_le (m := S.card) (R := Real.exp 1)
            (Real.one_le_exp zero_le_one)
            (fun j ↦ (exp_density_props (hθ_pos _)).1)
            (fun j ↦ (exp_density_props (hθ_pos _)).2.1)
            (fun j ↦ (exp_density_props (hθ_pos _)).2.2.1)
            (exp_density_props (Real.exp_pos _)).1
            (exp_density_props (Real.exp_pos _)).2.1
            (exp_density_props (Real.exp_pos _)).2.2.1 hdom
          refine hbound.trans_eq ?_
          rw [Real.sqrt_mul (Real.exp_pos 1).le,
            show Real.sqrt (Real.exp 1) = Real.exp (1 / 2 : ℝ) by
              rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos 1).le (Real.exp_pos _).le,
                sq, ← Real.exp_add]; norm_num,
            ← mul_assoc, mul_assoc (2 : ℝ), ← Real.exp_add, bucketCard_def]
          dsimp only [S]; norm_num

private lemma restrict_exp_pushforward {n : ℕ} {θ : Fin n → ℝ} (hθ_pos : ∀ i, 0 < θ i)
    (B S : Finset (Fin n)) {c d : ℝ} (hc : 0 < c) (hcd : c < d) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ expMeasure (θ i)
    let J : Set ℝ := Ico c d
    let A : Set (Fin n → ℝ) := {y | (∀ i ∈ S, y i ∈ J) ∧ (∀ i ∈ B \ S, y i ∉ J)}
    (P.restrict A).map (fun y ↦ restrictTuple y S) =
      (P A) • Measure.pi fun j : Fin S.card ↦
        (expMeasure (θ (S.orderEmbOfFin rfl j)))[| Icc c d] := by
  classical
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ_pos i)
  intro P J A
  let t : Fin n → Set ℝ := fun i ↦ if i ∈ S then J else if i ∈ B then Jᶜ else univ
  have hA_eq : A = univ.pi t := by
    ext y; simp only [A, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, t]
    exact ⟨fun ⟨h1, h2⟩ i ↦ by
        split_ifs with hS hB
        · exact h1 i hS
        · exact h2 i (Finset.mem_sdiff.mpr ⟨hB, hS⟩)
        · trivial,
      fun h ↦ ⟨fun i hS ↦ by simpa [hS] using h i, fun i hBS ↦ by
        obtain ⟨hB, hS⟩ := Finset.mem_sdiff.mp hBS; simpa [hS, hB] using h i⟩⟩
  have hPA : P A = ∏ i : Fin n, expMeasure (θ i) (t i) := by rw [hA_eq]; exact Measure.pi_pi _ t
  have hne_t : ∀ i : Fin n, expMeasure (θ i) (t i) ≠ 0 := fun i ↦ by
    dsimp only [t]; split_ifs
    · rw [measure_congr (expMeasure_Ico_ae_eq_Icc (θ i) c d),
        expMeasure_Icc_eq (hθ_pos i) hc.le hcd.le, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [hθ_pos i]))
    · have hsub : Iic c \ {c} ⊆ Jᶜ := fun x hx hJ ↦ hx.2 (le_antisymm hx.1 hJ.1)
      have hpos : 0 < expMeasure (θ i) (Iic c) := by
        rw [expMeasure_Iic_eq (hθ_pos i) c, ite_eq_left hc.le, ENNReal.ofReal_pos]
        exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hθ_pos i]))
      have hdiff : expMeasure (θ i) (Iic c \ {c}) = expMeasure (θ i) (Iic c) :=
        measure_sdiff_null (measure_singleton c)
      exact ne_of_gt (hpos.trans_le (hdiff ▸ measure_mono hsub))
    · rw [measure_univ]; exact one_ne_zero
  let ν : Fin n → Measure ℝ := fun i ↦ (expMeasure (θ i))[| t i]
  have _ : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦ cond_isProbabilityMeasure (hne_t i)
  have hcoord : (fun i : Fin n ↦ (expMeasure (θ i)).restrict (t i)) =
      fun i ↦ expMeasure (θ i) (t i) • ν i := funext fun i ↦ by
    dsimp only [ν]
    rw [ProbabilityTheory.cond, smul_smul,
      ENNReal.mul_inv_cancel (hne_t i) (measure_ne_top _ _), one_smul]
  rw [hA_eq, pi_restrict_univ_pi', hcoord,
    pi_smul_eq' _ ν (fun i ↦ measure_ne_top _ _), ← hPA,
    Measure.map_smul (hf := (measurable_restrictTuple S).aemeasurable), pi_map_restrictTuple ν S]
  congr 2; funext j
  dsimp only [ν, t]
  rw [ite_eq_left (Finset.orderEmbOfFin_mem S rfl j), expMeasure_cond_Ico_eq_Icc]

private lemma bucket_hit_prob_ge {n : ℕ} {θ : Fin n → ℝ} (hθ_pos : ∀ i, 0 < θ i) {k : ℤ}
    {i : Fin n} (hi : i ∈ weightBucket θ k) :
    (1 / 9 : ℝ) ≤ (expMeasure (θ i)).real (Ico (Real.exp (k : ℝ)) (Real.exp ((k : ℝ) + 1))) := by
  obtain ⟨hlo, hhi⟩ := weightBucket_bounds hθ_pos hi
  have hc : 0 < Real.exp (k : ℝ) := Real.exp_pos _
  have hcd : Real.exp (k : ℝ) ≤ Real.exp ((k : ℝ) + 1) := Real.exp_le_exp.mpr (by linarith)
  rw [Measure.real, measure_congr (expMeasure_Ico_ae_eq_Icc _ _ _),
    expMeasure_Icc_eq (hθ_pos i) hc.le hcd,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hθ_pos i])))]
  let u : ℝ := θ i * Real.exp (k : ℝ)
  have hu_hi : u ≤ 1 :=
    (mul_le_mul_of_nonneg_right hhi hc.le).trans_eq (by rw [← Real.exp_add]; simp)
  have hu_lo : Real.exp (-1) ≤ u := (lt_of_eq_of_lt
    (by rw [← Real.exp_add]; congr 1; ring) (mul_lt_mul_of_pos_right hlo hc)).le
  have hrew : Real.exp (-(θ i * Real.exp (k : ℝ))) - Real.exp (-(θ i * Real.exp ((k : ℝ) + 1))) =
      Real.exp (-u) * (1 - Real.exp (-(Real.exp 1 - 1) * u)) := by
    have h1 : θ i * Real.exp ((k : ℝ) + 1) = Real.exp 1 * u := by
      dsimp only [u]; rw [Real.exp_add]; ring
    rw [h1, mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  rw [hrew]
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he_gt : (2 : ℝ) < Real.exp 1 :=
    (by norm_num : (2 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9
  have h1 : (1 / 3 : ℝ) ≤ Real.exp (-u) :=
    (by rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he_lt.le :
      (1 / 3 : ℝ) ≤ Real.exp (-1)).trans (Real.exp_le_exp.mpr (by linarith))
  have h2 : (1 / 3 : ℝ) ≤ 1 - Real.exp (-(Real.exp 1 - 1) * u) := by
    have harg : (1 / 2 : ℝ) ≤ (Real.exp 1 - 1) * u := by
      have hprod : (Real.exp 1 - 1) * Real.exp (-1) = 1 - Real.exp (-1) := by
        rw [sub_mul, one_mul, ← Real.exp_add]; simp
      have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
        have : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he_gt.le
        linarith
      exact (hprod ▸ hhalf).trans (mul_le_mul_of_nonneg_left hu_lo (by linarith))
    have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg, show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)])
    linarith [Real.exp_le_exp.mpr (show -(Real.exp 1 - 1) * u ≤ -(1 / 2 : ℝ) by linarith)]
  nlinarith

private lemma integrable_sqrt_sum_Iic {m : ℕ} (c : Fin m → ℝ) :
    Integrable (fun u : Fin m → ℝ ↦
        Real.sqrt ((∑ j : Fin m, by classical exact if u j ∈ Iic (c j) then (1 : ℕ) else 0 : ℕ) :
          ℝ)) (Measure.pi fun _ : Fin m ↦ unitUniformMeasure) := by
  classical
  refine (integrable_const (Real.sqrt (m : ℝ))).mono' ?_ (ae_of_all _ fun u ↦ ?_)
  · have hm : Measurable (fun u : Fin m → ℝ ↦
        ∑ j : Fin m, if u j ∈ Iic (c j) then (1 : ℕ) else 0) :=
      Finset.measurable_sum _ fun j _ ↦
        Measurable.ite (measurableSet_Iic.preimage (measurable_pi_apply j))
          measurable_const measurable_const
    exact (Real.continuous_sqrt.measurable.comp (measurable_from_top.comp hm)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt (Nat.cast_le.mpr ?_)
    calc
      ∑ j : Fin m, (if u j ∈ Iic (c j) then (1 : ℕ) else 0)
        ≤ ∑ _j : Fin m, (1 : ℕ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
      _ = m := by simp

private lemma lower_bound_bucket_binomial {n : ℕ} {θ : Fin n → ℝ} (hθ_pos : ∀ i, 0 < θ i)
    (B : Finset (Fin n)) {J : Set ℝ} (hJ : MeasurableSet J)
    (hp : ∀ i ∈ B, (1 / 9 : ℝ) ≤ (expMeasure (θ i)).real J) :
    let P : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ expMeasure (θ i)
    (Real.exp (-12) / 9) * Real.sqrt (B.card : ℝ) ≤
      ∑ S ∈ B.powerset,
        P.real {y | (∀ i ∈ S, y i ∈ J) ∧ (∀ i ∈ B \ S, y i ∉ J)} * Real.sqrt (S.card : ℝ) := by
  classical
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ_pos i)
  intro P
  let m : ℕ := B.card
  let e : Fin m ↪o Fin n := B.orderEmbOfFin rfl
  let q : Fin m → ℝ := fun j ↦ (expMeasure (θ (e j))).real J
  have hq_lo : ∀ j, (1 / 9 : ℝ) ≤ q j := fun j ↦ hp (e j) (Finset.orderEmbOfFin_mem B rfl j)
  have hq_hi : ∀ j, q j ≤ 1 := fun j ↦ measureReal_le_one
  let Q : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ unitUniformMeasure
  let N₁ : (Fin m → ℝ) → ℕ := fun u ↦ ∑ j : Fin m, if u j ∈ Iic (1 / 9 : ℝ) then 1 else 0
  let N₂ : (Fin m → ℝ) → ℕ := fun u ↦ ∑ j : Fin m, if u j ∈ Iic (q j) then 1 else 0
  have hN1_le_N2 : ∀ u, Real.sqrt (N₁ u : ℝ) ≤ Real.sqrt (N₂ u : ℝ) := fun u ↦ by
    refine Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.sum_le_sum fun j _ ↦ ?_))
    by_cases h1 : u j ∈ Iic (1 / 9 : ℝ)
    · have h2 : u j ∈ Iic (q j) := (mem_Iic.mp h1).trans (hq_lo j)
      rw [ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right h1]; exact Nat.zero_le _
  let p₀ : unitInterval := ⟨1 / 9, by norm_num, by norm_num⟩
  have hbinom := (integral_sqrt_sum_indicators_asymp (P := Q)
    (X := fun j (u : Fin m → ℝ) ↦ u j) (fun j ↦ measurable_pi_apply j)
    (iIndepFun_pi (fun _ ↦ aemeasurable_id)) measurableSet_Iic p₀ fun j ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin m ↦ unitUniformMeasure) j
      rw [show {u : Fin m → ℝ | u j ∈ Iic (1 / 9 : ℝ)} = Function.eval j ⁻¹' Iic (1 / 9 : ℝ) from
          rfl, Measure.real, hmp.measure_preimage measurableSet_Iic.nullMeasurableSet,
        ← Measure.real, measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨by norm_num, by norm_num⟩]).1
  have hmin_ge : (1 / 9 : ℝ) * Real.sqrt (m : ℝ) ≤
      min ((m : ℝ) * (p₀ : ℝ)) (Real.sqrt ((m : ℝ) * (p₀ : ℝ))) := by
    rw [le_min_iff]
    change (1 / 9 : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) * (1 / 9 : ℝ) ∧
      (1 / 9 : ℝ) * Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) * (1 / 9 : ℝ))
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with h0 | hp'
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hp'
        have hsq : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        linarith
    · rw [Real.sqrt_mul (Nat.cast_nonneg m),
        show Real.sqrt (1 / 9 : ℝ) = 1 / 3 by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
      linarith [Real.sqrt_nonneg (m : ℝ)]
  let E_U : Finset (Fin m) → Set (Fin m → ℝ) := fun T ↦
    univ.pi fun j ↦ if j ∈ T then Iic (q j) else (Iic (q j))ᶜ
  have hEU_meas : ∀ T, MeasurableSet (E_U T) := fun T ↦
    MeasurableSet.univ_pi fun j ↦ by
      split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Iic.compl
  have hN2_eq_sum : ∀ u : Fin m → ℝ, Real.sqrt (N₂ u : ℝ) =
      ∑ T : Finset (Fin m), (E_U T).indicator (fun _ ↦ Real.sqrt (T.card : ℝ)) u := fun u ↦ by
    let T₀ : Finset (Fin m) := Finset.univ.filter fun j ↦ u j ∈ Iic (q j)
    have hmem : u ∈ E_U T₀ := fun j _ ↦ by
      dsimp only [T₀]; split_ifs with hj
      · exact (Finset.mem_filter.mp hj).2
      · intro hu; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hu⟩)
    rw [Finset.sum_eq_single T₀]
    · rw [Set.indicator_of_mem hmem]; dsimp only [N₂, T₀]; rw [Finset.card_filter]
    · intro T _ hne
      refine Set.indicator_of_notMem (fun hu ↦ hne ?_) _
      ext j; simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and]
      have hj := hu j (mem_univ j)
      dsimp only at hj
      by_cases hT : j ∈ T
      · rw [ite_eq_left hT] at hj; exact iff_of_true hT hj
      · rw [ite_eq_right hT] at hj; exact iff_of_false hT hj
    · intro h; exact absurd (Finset.mem_univ T₀) h
  have hIntN2 : ∫ u, Real.sqrt (N₂ u : ℝ) ∂Q =
      ∑ T : Finset (Fin m), Q.real (E_U T) * Real.sqrt (T.card : ℝ) := by
    simp_rw [hN2_eq_sum]
    rw [(integrable_and_integral_finset_sum Finset.univ fun T _ ↦
      (integrable_const _).indicator (hEU_meas T)).2]
    exact Finset.sum_congr rfl fun T _ ↦ by
      rw [integral_indicator_const _ (hEU_meas T), smul_eq_mul]
  have hprob_eq : ∀ T : Finset (Fin m),
      Q.real (E_U T) =
        P.real {y | (∀ i ∈ T.image e, y i ∈ J) ∧ (∀ i ∈ B \ T.image e, y i ∉ J)} := fun T ↦ by
    have hQ : Q.real (E_U T) = ∏ j : Fin m, if j ∈ T then q j else 1 - q j := by
      rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [← Measure.real,
          measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨measureReal_nonneg, hq_hi j⟩]
      · rw [← Measure.real, probReal_compl_eq_one_sub measurableSet_Iic,
          measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨measureReal_nonneg, hq_hi j⟩]
    let tP : Fin n → Set ℝ := fun i ↦ if i ∈ T.image e then J else if i ∈ B then Jᶜ else univ
    have hsetP : {y : Fin n → ℝ | (∀ i ∈ T.image e, y i ∈ J) ∧ (∀ i ∈ B \ T.image e, y i ∉ J)} =
        univ.pi tP := by
      ext y; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, tP]
      exact ⟨fun ⟨h1, h2⟩ i ↦ by
          split_ifs with h1' h2'
          · exact h1 i h1'
          · exact h2 i (Finset.mem_sdiff.mpr ⟨h2', h1'⟩)
          · trivial,
        fun h ↦ ⟨fun i hi ↦ by simpa [hi] using h i, fun i hi ↦ by
          obtain ⟨hiB, hiT⟩ := Finset.mem_sdiff.mp hi; simpa [hiT, hiB] using h i⟩⟩
    have hP : P.real {y | (∀ i ∈ T.image e, y i ∈ J) ∧ (∀ i ∈ B \ T.image e, y i ∉ J)} =
        ∏ j : Fin m, if j ∈ T then q j else 1 - q j := by
      rw [hsetP, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      have hprod_B : (∏ i : Fin n, (expMeasure (θ i) (tP i)).toReal) =
          ∏ i ∈ B, (expMeasure (θ i) (tP i)).toReal := by
        symm
        refine Finset.prod_subset (Finset.subset_univ B) fun i _ hiB ↦ ?_
        have hiT : i ∉ T.image e := fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨j, _, rfl⟩
          exact hiB (Finset.orderEmbOfFin_mem B rfl j)
        dsimp only [tP]; rw [ite_eq_right hiT, ite_eq_right hiB, measure_univ, ENNReal.toReal_one]
      rw [hprod_B]
      have hB_eq : B = Finset.univ.image e := by
        ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hi ↦ ⟨(B.orderIsoOfFin rfl).symm ⟨i, hi⟩, by
            change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨i, hi⟩) : Fin n) = i; simp⟩,
          fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem B rfl j⟩
      conv_lhs => rw [hB_eq, Finset.prod_image (fun _ _ _ _ h ↦ e.injective h)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hjB : e j ∈ B := Finset.orderEmbOfFin_mem B rfl j
      have hj_iff : e j ∈ T.image e ↔ j ∈ T := by simp [Finset.mem_image, e.injective.eq_iff]
      dsimp only [tP]
      by_cases hj : j ∈ T
      · rw [ite_eq_left (hj_iff.mpr hj), ite_eq_left hj]; rfl
      · rw [ite_eq_right (mt hj_iff.mp hj), ite_eq_left hjB, ite_eq_right hj, ← Measure.real,
          probReal_compl_eq_one_sub hJ]
    rw [hQ, hP]
  have hsum_eq : ∑ T : Finset (Fin m), Q.real (E_U T) * Real.sqrt (T.card : ℝ) =
      ∑ S ∈ B.powerset,
        P.real {y | (∀ i ∈ S, y i ∈ J) ∧ (∀ i ∈ B \ S, y i ∉ J)} * Real.sqrt (S.card : ℝ) := by
    refine Finset.sum_nbij (fun T ↦ T.image e)
      (fun T _ ↦ Finset.mem_powerset.mpr fun i hi ↦ by
        rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; exact Finset.orderEmbOfFin_mem B rfl j)
      (fun T₁ _ T₂ _ h ↦ by
        dsimp only at h; ext j
        have : e j ∈ T₁.image e ↔ e j ∈ T₂.image e := by rw [h]
        simpa [Finset.mem_image, e.injective.eq_iff] using this)
      (fun S hS ↦ by
        have hSB : S ⊆ B := Finset.mem_powerset.mp hS
        refine ⟨Finset.univ.filter fun j : Fin m ↦ e j ∈ S, Finset.mem_univ _, ?_⟩
        ext i; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hjS, hji⟩ ↦ hji ▸ hjS, fun hiS ↦ ?_⟩
        have heq : e ((B.orderIsoOfFin rfl).symm ⟨i, hSB hiS⟩) = i := by
          change ((B.orderIsoOfFin rfl) ((B.orderIsoOfFin rfl).symm ⟨i, hSB hiS⟩) : Fin n) = i
          simp
        exact ⟨(B.orderIsoOfFin rfl).symm ⟨i, hSB hiS⟩, by rwa [heq], heq⟩)
      (fun T _ ↦ by rw [hprob_eq T, Finset.card_image_of_injective T e.injective])
  calc
    (Real.exp (-12) / 9) * Real.sqrt (B.card : ℝ)
      = Real.exp (-12) * ((1 / 9 : ℝ) * Real.sqrt (m : ℝ)) := by ring
    _ ≤ Real.exp (-12) * min ((m : ℝ) * (p₀ : ℝ)) (Real.sqrt ((m : ℝ) * (p₀ : ℝ))) :=
        mul_le_mul_of_nonneg_left hmin_ge (Real.exp_pos _).le
    _ ≤ ∫ u, Real.sqrt (N₁ u : ℝ) ∂Q := hbinom
    _ ≤ ∫ u, Real.sqrt (N₂ u : ℝ) ∂Q :=
        integral_mono (integrable_sqrt_sum_Iic _) (integrable_sqrt_sum_Iic q) hN1_le_N2
    _ = ∑ T : Finset (Fin m), Q.real (E_U T) * Real.sqrt (T.card : ℝ) := hIntN2
    _ = _ := hsum_eq

private lemma exp_neg_twelve_div_nine_mul_growthSum_le_luceExpectedLIS {n : ℕ} {θ : Fin n → ℝ}
    (hθ_anti : Antitone θ) (hθ_pos : ∀ i, 0 < θ i) :
    (Real.exp (-12) / 9) * growthSum θ ≤ luceExpectedLIS θ := by
  classical
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ_pos i)
  let P : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ expMeasure (θ i)
  rw [luceExpectedLIS_eq_integral_seqLIS hθ_pos, growthSum_eq_sum_activeBuckets, Finset.mul_sum]
  let J : ℤ → Set ℝ := fun k ↦ Ico (Real.exp (k : ℝ)) (Real.exp ((k : ℝ) + 1))
  let R : ℤ → (Fin n → ℝ) → Finset (Fin n) := fun k y ↦
    (weightBucket θ k).filter fun i ↦ y i ∈ J k
  let A : ℤ → Finset (Fin n) → Set (Fin n → ℝ) := fun k S ↦
    {y | (∀ i ∈ S, y i ∈ J k) ∧ (∀ i ∈ weightBucket θ k \ S, y i ∉ J k)}
  have hA_meas : ∀ k S, MeasurableSet (A k S) := fun k S ↦ by
    rw [show A k S = (⋂ i ∈ S, (fun y : Fin n → ℝ ↦ y i) ⁻¹' J k) ∩
        (⋂ i ∈ weightBucket θ k \ S, (fun y : Fin n → ℝ ↦ y i) ⁻¹' (J k)ᶜ) by ext y; simp [A]]
    exact (MeasurableSet.biInter S.countable_toSet fun i _ ↦
        measurableSet_Ico.preimage (measurable_pi_apply i)).inter
      (MeasurableSet.biInter (weightBucket θ k \ S).countable_toSet fun i _ ↦
        measurableSet_Ico.compl.preimage (measurable_pi_apply i))
  have hR_eq_sum : ∀ k (y : Fin n → ℝ),
      (restrictedTupleLIS y (R k y) : ℝ) =
        ∑ S ∈ (weightBucket θ k).powerset,
          (A k S).indicator (fun y' ↦ (restrictedTupleLIS y' S : ℝ)) y := fun k y ↦ by
    have hmem : y ∈ A k (R k y) := ⟨fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ by
      obtain ⟨hiB, hiR⟩ := Finset.mem_sdiff.mp hi
      exact fun hJ ↦ hiR (Finset.mem_filter.mpr ⟨hiB, hJ⟩)⟩
    rw [Finset.sum_eq_single (R k y)]
    · rw [Set.indicator_of_mem hmem]
    · intro S hS hne
      refine Set.indicator_of_notMem (fun hy ↦ hne ?_) _
      ext i
      refine ⟨fun hiS ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hS hiS, hy.1 i hiS⟩,
        fun hiR ↦ ?_⟩
      obtain ⟨hiB, hiJ⟩ := Finset.mem_filter.mp hiR
      by_contra hiS; exact hy.2 i (Finset.mem_sdiff.mpr ⟨hiB, hiS⟩) hiJ
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h
  have hR_int : ∀ k, Integrable (fun y ↦ (restrictedTupleLIS y (R k y) : ℝ)) P := fun k ↦ by
    simp_rw [hR_eq_sum k]
    exact (integrable_and_integral_finset_sum _ fun S _ ↦
      (integrable_restrictedTupleLIS_pi _ S).indicator (hA_meas k S)).1
  have hpt : ∀ y : Fin n → ℝ,
      (∑ k ∈ activeBuckets θ, (restrictedTupleLIS y (R k y) : ℝ)) ≤ (seqLIS y : ℝ) := fun y ↦ by
    exact_mod_cast sum_restrictedTupleLIS_le_seqLIS y (activeBuckets θ) (fun k ↦ R k y)
      (fun k _ k' _ hkk' i hi j hj ↦ by
        have hlo := (mem_weightBucket_iff.mp (Finset.mem_filter.mp hj).1).1
        have hhi := (mem_weightBucket_iff.mp (Finset.mem_filter.mp hi).1).2
        have hk_le : (k : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkk'
        have hlt : θ j < θ i := (Real.log_lt_log_iff (hθ_pos j) (hθ_pos i)).mp (by linarith)
        by_contra hge; push Not at hge; exact not_le_of_gt hlt (hθ_anti hge))
      (fun k _ k' _ hkk' i hi j hj ↦ by
        have hk_le : (k : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkk'
        exact (Finset.mem_filter.mp hi).2.2.trans_le
          ((Real.exp_le_exp.mpr hk_le).trans (Finset.mem_filter.mp hj).2.1))
  have hbucket_ge : ∀ k ∈ activeBuckets θ,
      (Real.exp (-12) / 9) * Real.sqrt (bucketCard θ k : ℝ) ≤
        ∫ y, (restrictedTupleLIS y (R k y) : ℝ) ∂P := fun k _ ↦ by
    have hsplit : ∫ y, (restrictedTupleLIS y (R k y) : ℝ) ∂P =
        ∑ S ∈ (weightBucket θ k).powerset, ∫ y in A k S, (restrictedTupleLIS y S : ℝ) ∂P := by
      simp_rw [hR_eq_sum k]
      rw [(integrable_and_integral_finset_sum _ fun S _ ↦
        (integrable_restrictedTupleLIS_pi _ S).indicator (hA_meas k S)).2]
      exact Finset.sum_congr rfl fun S _ ↦ integral_indicator (hA_meas k S)
    rw [hsplit]
    have hpiece : ∀ S ∈ (weightBucket θ k).powerset,
        P.real (A k S) * Real.sqrt (S.card : ℝ) ≤
          ∫ y in A k S, (restrictedTupleLIS y S : ℝ) ∂P := fun S _ ↦ by
      have hc : 0 < Real.exp (k : ℝ) := Real.exp_pos _
      have hcd : Real.exp (k : ℝ) < Real.exp ((k : ℝ) + 1) := Real.exp_lt_exp.mpr (by linarith)
      have hpush := restrict_exp_pushforward hθ_pos (weightBucket θ k) S hc hcd
      have hmap_int : ∫ y in A k S, (restrictedTupleLIS y S : ℝ) ∂P =
          P.real (A k S) * ∫ z, (seqLIS z : ℝ) ∂(Measure.pi fun j : Fin S.card ↦
            (expMeasure (θ (S.orderEmbOfFin rfl j)))[| Icc (Real.exp (k : ℝ))
              (Real.exp ((k : ℝ) + 1))]) := by
        have h1 : ∫ z, (seqLIS z : ℝ) ∂((P.restrict (A k S)).map (fun y ↦ restrictTuple y S)) =
            ∫ y in A k S, (restrictedTupleLIS y S : ℝ) ∂P := by
          rw [integral_map (f := fun z ↦ (seqLIS z : ℝ)) (measurable_restrictTuple S).aemeasurable
            (measurable_from_top.comp measurable_seqLIS).aestronglyMeasurable]
          simp only [restrictedTupleLIS_def]
        rw [← h1, hpush, integral_smul_measure, smul_eq_mul, Measure.real]
      rw [hmap_int]
      have hantiS : Antitone (fun j : Fin S.card ↦ θ (S.orderEmbOfFin rfl j)) :=
        fun a b hab ↦ hθ_anti ((S.orderEmbOfFin rfl).monotone hab)
      exact mul_le_mul_of_nonneg_left
        ((Equiv.Perm.sqrt_le_uniformExpectedLis S.card).trans
          (integral_seqLIS_ge_uniformExpectedLis_finite hantiS (fun j ↦ hθ_pos _) hc.le hcd))
        measureReal_nonneg
    rw [bucketCard_def]
    exact (lower_bound_bucket_binomial hθ_pos (weightBucket θ k) measurableSet_Ico
      (fun i hi ↦ bucket_hit_prob_ge hθ_pos hi)).trans (Finset.sum_le_sum hpiece)
  obtain ⟨hRsum_int, hRsum_eq⟩ := integrable_and_integral_finset_sum (activeBuckets θ)
    fun k _ ↦ hR_int k
  calc
    ∑ k ∈ activeBuckets θ, (Real.exp (-12) / 9) * Real.sqrt (bucketCard θ k : ℝ)
      ≤ ∑ k ∈ activeBuckets θ, ∫ y, (restrictedTupleLIS y (R k y) : ℝ) ∂P :=
          Finset.sum_le_sum hbucket_ge
    _ = ∫ y, (∑ k ∈ activeBuckets θ, (restrictedTupleLIS y (R k y) : ℝ)) ∂P := hRsum_eq.symm
    _ ≤ ∫ y, (seqLIS y : ℝ) ∂P := integral_mono hRsum_int (integrable_seqLIS_pi _) hpt

/-- **Theorem 2.1 (lower bound, `th: LIS growth rate - general`)**: there exists a universal
constant $c > 0$ such that for all $n \in \mathbb{N}$ and all non-increasing positive weights
$\theta : \mathrm{Fin}\, n \to \mathbb{R}$,
$c \sum_{k \in \mathbb{Z}} \sqrt{m_k^{(n)}} \le \mathbb{E}[\mathrm{LIS}(\tau_n)]$. -/
theorem exists_const_growthSum_le_luceExpectedLIS :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (θ : Fin n → ℝ), Antitone θ → (∀ i, 0 < θ i) →
      c * growthSum θ ≤ luceExpectedLIS θ :=
  ⟨Real.exp (-12) / 9, by positivity, fun _ _ hanti hpos ↦
    exp_neg_twelve_div_nine_mul_growthSum_le_luceExpectedLIS hanti hpos⟩

/-- **Theorem 2.1 (`th: LIS growth rate - general`)**: uniformly over all $n \in \mathbb{N}$ and
all non-increasing positive weight vectors $\theta : \mathrm{Fin}\, n \to \mathbb{R}$,
$\mathbb{E}[\mathrm{LIS}(\tau_n)] \asymp \sum_{k \in \mathbb{Z}} \sqrt{m_k^{(n)}}$. -/
theorem luceExpectedLIS_asymp_growthSum :
    AsympEq
      (fun p : Σ n : ℕ, {θ : Fin n → ℝ // Antitone θ ∧ ∀ i, 0 < θ i} ↦
        luceExpectedLIS p.2.1)
      (fun p : Σ n : ℕ, {θ : Fin n → ℝ // Antitone θ ∧ ∀ i, 0 < θ i} ↦
        growthSum p.2.1) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_const_growthSum_le_luceExpectedLIS
  let C : ℝ := max (2 * Real.exp (3 / 2 : ℝ)) c⁻¹
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  rw [asympEq_def]
  refine ⟨C, hC_pos, fun ⟨n, θ, hanti, hpos⟩ ↦ ⟨?_, ?_⟩⟩
  · have hinv : C⁻¹ ≤ c := (inv_anti₀ (inv_pos.mpr hc_pos) (le_max_right _ _)).trans_eq (inv_inv c)
    exact (mul_le_mul_of_nonneg_right hinv (growthSum_nonneg θ)).trans (hc_le n θ hanti hpos)
  · exact (luceExpectedLIS_le_two_exp_three_halves_mul_growthSum hpos).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (growthSum_nonneg θ))

/-! ### 3. Corollaries 2.17–2.18 and Theorem 1.6: Concentration and In-Probability Growth Rate -/

/-- **Corollary 2.17 (`cor: McDiarmid for Luce`)**: for $n \ge 1$, positive weights $\theta$, and
$\lambda > 0$,
$\mathbb{P}(|\mathrm{LIS}(\tau_n) - \mathbb{E}[\mathrm{LIS}(\tau_n)]| > \lambda) \le
2 \exp(-2\lambda^2 / n)$. -/
theorem mcdiarmid_for_luce {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → ℝ} (hθ_pos : ∀ i, 0 < θ i)
    {lam : ℝ} (hlam : 0 < lam) :
    (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ))
        {σ | lam < |(σ.lis : ℝ) - luceExpectedLIS θ|} ≤
      2 * Real.exp (-2 * lam ^ 2 / (n : ℝ)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ_pos i)
  let P : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ expMeasure (θ i)
  have hpush : (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ))
      {σ | lam < |(σ.lis : ℝ) - luceExpectedLIS θ|} =
      P.real {y | lam < |(seqLIS y : ℝ) - ∫ y', (seqLIS y' : ℝ) ∂P|} := by
    rw [← map_inducedPerm_expMeasure_pi hθ_pos,
      map_measureReal_apply measurable_inducedPerm (disc_meas _),
      luceExpectedLIS_eq_integral_seqLIS hθ_pos]
    refine measureReal_congr ?_
    filter_upwards [ae_pos_and_injective_expMeasure_pi hθ_pos] with y hy
    simp [P, seqLIS_eq_lis_inducedPerm hy.2]
  rw [hpush]
  have hmc := mcdiarmid_inequality (P := P) hn
    (Z := fun i (y : Fin n → ℝ) ↦ y i) (fun i ↦ measurable_pi_apply i)
    (iIndepFun_pi (fun _ ↦ aemeasurable_id))
    (h := fun y : Fin n → ℝ ↦ (seqLIS y : ℝ)) (measurable_from_top.comp measurable_seqLIS)
    zero_lt_one (fun i y w ↦ by rw [abs_sub_comm]; exact abs_seqLIS_update_sub_le_one y i w) hlam
  simpa only [one_pow, mul_one] using hmc

private lemma liminf_ge_of_eventually_ge_tendsto {a b : ℕ → ℝ} {L : ℝ}
    (ha_bdd : ∀ n, a n ∈ Icc (0 : ℝ) 1) (hle : ∀ᶠ n in atTop, b n ≤ a n)
    (hb : Tendsto b atTop (𝓝 L)) :
    L ≤ liminf a atTop := by
  have ha_le : IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ (ha_bdd n).2)⟩
  rw [← hb.liminf_eq]
  exact Filter.liminf_le_liminf hle hb.isBoundedUnder_ge ha_le.isCoboundedUnder_ge

private lemma liminf_le_one_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) :
    liminf a atTop ≤ 1 := by
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ha_ge : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ (ha n).1)⟩
  rw [← h1.liminf_eq]
  exact Filter.liminf_le_liminf (Eventually.of_forall fun n ↦ (ha n).2) ha_ge
    h1.isBoundedUnder_le.isCoboundedUnder_ge

/-- **Corollary 2.18 (`cor: LIS is close to expectation if non-increasing weights`)**:
for any sequence of non-increasing positive weights $\theta^{(n)}$,
$\lim_{\lambda \to \infty} \liminf_{n \to \infty}
\mathbb{P}\bigl(\lambda^{-1} \mathbb{E}[\mathrm{LIS}(\tau_n)] \le \mathrm{LIS}(\tau_n)
\le \lambda \mathbb{E}[\mathrm{LIS}(\tau_n)]\bigr) = 1$. -/
theorem luce_lis_close_to_expectation (θ : ∀ n, Fin n → ℝ)
    (hθ_anti : ∀ n, Antitone (θ n)) (hθ_pos : ∀ n i, 0 < θ n i) :
    Tendsto (fun lam : ℝ ↦ liminf (fun n : ℕ ↦
        (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
          {σ | lam⁻¹ * luceExpectedLIS (θ n) ≤ (σ.lis : ℝ) ∧
            (σ.lis : ℝ) ≤ lam * luceExpectedLIS (θ n)}) atTop)
      atTop (𝓝 1) := by
  have hlow_tail := luce_lis_ge_two_sqrt_in_prob θ hθ_anti hθ_pos zero_lt_one
  let L : ℝ → ℝ := fun lam ↦ 1 - 2 * Real.exp (-2 * (lam - 1) ^ 2) - 2 * Real.exp (-lam ^ 2 / 2)
  have hL_tendsto : Tendsto L atTop (𝓝 1) := by
    have h1 : Tendsto (fun lam : ℝ ↦ Real.exp (-2 * (lam - 1) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).const_mul_atTop_of_neg
            (by norm_num : (-2 : ℝ) < 0)).congr fun lam ↦ by
              dsimp only [Function.comp_apply, id_eq]; ring)
    have h2 : Tendsto (fun lam : ℝ ↦ Real.exp (-lam ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg
          (by norm_num : (-1 / 2 : ℝ) < 0)).congr fun lam ↦ by ring)
    have hlim : (1 : ℝ) - 2 * 0 - 2 * 0 = 1 := by ring
    rw [← hlim]
    exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)).sub (tendsto_const_nhds.mul h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with lam hlam
    refine liminf_ge_of_eventually_ge_tendsto (b := fun n ↦ L lam -
        (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
          {σ | (σ.lis : ℝ) ≤ (2 - 1) * Real.sqrt (n : ℝ)})
      (fun n ↦ ⟨measureReal_nonneg, by
        have _ := isProbabilityMeasure_luceMeasure (hθ_pos n); exact measureReal_le_one⟩)
      ?_ (by simpa using tendsto_const_nhds.sub hlow_tail)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    have _ : IsProbabilityMeasure (luceMeasure (θ n)) :=
      isProbabilityMeasure_luceMeasure (hθ_pos n)
    let μ := luceMeasure (θ n)
    let E : ℝ := luceExpectedLIS (θ n)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hE_ge : Real.sqrt (n : ℝ) ≤ E := luceExpectedLIS_ge_sqrt (hθ_anti n) (hθ_pos n)
    have hE_pos : 0 < E := hsqrt_pos.trans_le hE_ge
    have hE_sq : (n : ℝ) ≤ E ^ 2 := by
      have := pow_le_pow_left₀ hsqrt_pos.le hE_ge 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at this
    let G : Set (Equiv.Perm (Fin n)) :=
      {σ | lam⁻¹ * E ≤ (σ.lis : ℝ) ∧ (σ.lis : ℝ) ≤ lam * E}
    have hcompl_sub : Gᶜ ⊆ {σ | lam * E < (σ.lis : ℝ)} ∪ {σ | (σ.lis : ℝ) < lam⁻¹ * E} :=
      fun σ hσ ↦ by
        simp only [G, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hσ
        exact hσ.elim Or.inr Or.inl
    have hup : μ.real {σ | lam * E < (σ.lis : ℝ)} ≤ 2 * Real.exp (-2 * (lam - 1) ^ 2) := by
      have hsub : {σ : Equiv.Perm (Fin n) | lam * E < (σ.lis : ℝ)} ⊆
          {σ | (lam - 1) * E < |(σ.lis : ℝ) - E|} := fun σ hσ ↦ by
        simp only [mem_ofPred_eq] at hσ ⊢; exact (le_abs_self _).trans_lt' (by linarith)
      have hexp_le : -2 * ((lam - 1) * E) ^ 2 / (n : ℝ) ≤ -2 * (lam - 1) ^ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
        nlinarith [sq_nonneg (lam - 1), show ((lam - 1) * E) ^ 2 = (lam - 1) ^ 2 * E ^ 2 by ring]
      exact (measureReal_mono hsub).trans ((mcdiarmid_for_luce hn (hθ_pos n)
        (mul_pos (by linarith) hE_pos)).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))
    have hlo : μ.real {σ | (σ.lis : ℝ) < lam⁻¹ * E} ≤
        2 * Real.exp (-lam ^ 2 / 2) +
          μ.real {σ | (σ.lis : ℝ) ≤ (2 - 1) * Real.sqrt (n : ℝ)} := by
      by_cases hbig : lam * Real.sqrt (n : ℝ) < E
      · have hinv_lt : lam⁻¹ < 1 / 2 := by
          rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
        have hsub : {σ : Equiv.Perm (Fin n) | (σ.lis : ℝ) < lam⁻¹ * E} ⊆
            {σ | (1 / 2 : ℝ) * E < |(σ.lis : ℝ) - E|} := fun σ hσ ↦ by
          simp only [mem_ofPred_eq] at hσ ⊢
          have := mul_lt_mul_of_pos_right hinv_lt hE_pos
          exact (neg_le_abs _).trans_lt' (by linarith)
        have hsq_big : lam ^ 2 * (n : ℝ) ≤ E ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hbig.le 2
          rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at this
        have hexp_le : -2 * ((1 / 2 : ℝ) * E) ^ 2 / (n : ℝ) ≤ -lam ^ 2 / 2 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn) zero_lt_two]; nlinarith
        have hmc := mcdiarmid_for_luce hn (hθ_pos n) (by positivity : 0 < (1 / 2 : ℝ) * E)
        exact ((measureReal_mono hsub).trans (hmc.trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two))).trans
          (le_add_of_nonneg_right measureReal_nonneg)
      · push Not at hbig
        have hinv_le : lam⁻¹ * E ≤ Real.sqrt (n : ℝ) :=
          (inv_mul_le_iff₀ (by linarith)).mpr hbig
        have hsub : {σ : Equiv.Perm (Fin n) | (σ.lis : ℝ) < lam⁻¹ * E} ⊆
            {σ | (σ.lis : ℝ) ≤ (2 - 1) * Real.sqrt (n : ℝ)} := fun σ hσ ↦ by
          simp only [mem_ofPred_eq] at hσ ⊢; linarith
        exact (measureReal_mono hsub).trans (le_add_of_nonneg_left (by positivity))
    have hcomp_le : 1 - μ.real G ≤
        2 * Real.exp (-2 * (lam - 1) ^ 2) + 2 * Real.exp (-lam ^ 2 / 2) +
          μ.real {σ | (σ.lis : ℝ) ≤ (2 - 1) * Real.sqrt (n : ℝ)} := by
      calc
        1 - μ.real G = μ.real Gᶜ := (probReal_compl_eq_one_sub (disc_meas G)).symm
        _ ≤ μ.real ({σ | lam * E < (σ.lis : ℝ)} ∪ {σ | (σ.lis : ℝ) < lam⁻¹ * E}) :=
            measureReal_mono hcompl_sub
        _ ≤ μ.real {σ | lam * E < (σ.lis : ℝ)} + μ.real {σ | (σ.lis : ℝ) < lam⁻¹ * E} :=
            measureReal_union_le _ _
        _ ≤ _ := by linarith
    dsimp only [L]; linarith
  · exact Eventually.of_forall fun lam ↦ liminf_le_one_of_mem_Icc fun n ↦
      ⟨measureReal_nonneg, by
        have _ := isProbabilityMeasure_luceMeasure (hθ_pos n); exact measureReal_le_one⟩

/-- **Theorem 1.6 (`th: intro growth rate`)**: for any sequence of non-increasing positive weights
$\theta^{(n)}$, the LIS of $\tau_n \sim \mathrm{Luce}(\theta^{(n)})$ satisfies both
$\mathbb{E}[\mathrm{LIS}(\tau_n)] \asymp \sum_{k \in \mathbb{Z}} \sqrt{m_k^{(n)}}$ and
$\mathrm{LIS}(\tau_n) \asymp_{\mathbb{P}} \sum_{k \in \mathbb{Z}} \sqrt{m_k^{(n)}}$. -/
theorem intro_growth_rate_theorem (θ : ∀ n, Fin n → ℝ)
    (hθ_anti : ∀ n, Antitone (θ n)) (hθ_pos : ∀ n i, 0 < θ n i) :
    AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (θ n.1))
      (fun n ↦ growthSum (θ n.1)) ∧
    @AsympInProb (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤) (fun n ↦ luceMeasure (θ n))
      (fun _ σ ↦ (σ.lis : ℝ)) (fun n ↦ growthSum (θ n)) := by
  obtain ⟨C, hC_pos, hC⟩ := asympEq_def .. |>.mp luceExpectedLIS_asymp_growthSum
  constructor
  · rw [asympEq_def]
    exact ⟨C, hC_pos, fun n ↦ hC ⟨n.1, ⟨θ n.1, hθ_anti n.1, hθ_pos n.1⟩⟩⟩
  · change Tendsto (fun ε : ℝ ↦ liminf (fun n : ℕ ↦
        (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
          {σ | ε ≤ (σ.lis : ℝ) / growthSum (θ n) ∧
            (σ.lis : ℝ) / growthSum (θ n) ≤ ε⁻¹}) atTop)
      (𝓝[>] (0 : ℝ)) (𝓝 1)
    have hinv_tendsto : Tendsto (fun ε : ℝ ↦ (C * ε)⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
      have hmul : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have h0 : Tendsto (fun ε : ℝ ↦ C * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h := tendsto_const_nhds (x := C) |>.mul
            (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ))))
          simpa using h
        refine ⟨h0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with ε hε; exact mul_pos hC_pos hε
      exact tendsto_inv_nhdsGT_zero.comp hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((luce_lis_close_to_expectation θ hθ_anti hθ_pos).comp hinv_tendsto) tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      have hlam_pos : 0 < (C * ε)⁻¹ := inv_pos.mpr (mul_pos hC_pos hε_pos)
      have hsub_ev : ∀ᶠ n : ℕ in atTop,
          (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
            {σ | ((C * ε)⁻¹)⁻¹ * luceExpectedLIS (θ n) ≤ (σ.lis : ℝ) ∧
              (σ.lis : ℝ) ≤ (C * ε)⁻¹ * luceExpectedLIS (θ n)} ≤
          (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
            {σ | ε ≤ (σ.lis : ℝ) / growthSum (θ n) ∧
              (σ.lis : ℝ) / growthSum (θ n) ≤ ε⁻¹} := by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have _ := isProbabilityMeasure_luceMeasure (hθ_pos n)
        have hG_pos : 0 < growthSum (θ n) :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).trans_le (sqrt_le_growthSum (θ n))
        obtain ⟨hlo, hhi⟩ := hC ⟨n, ⟨θ n, hθ_anti n, hθ_pos n⟩⟩
        refine measureReal_mono (fun σ ⟨hs1, hs2⟩ ↦ ?_) (measure_ne_top _ _)
        simp only [mem_ofPred_eq]; rw [inv_inv] at hs1
        refine ⟨(le_div_iff₀ hG_pos).mpr ?_, (div_le_iff₀ hG_pos).mpr ?_⟩
        · calc
            ε * growthSum (θ n) = (C * ε) * (C⁻¹ * growthSum (θ n)) := by field_simp [hC_pos.ne']
            _ ≤ (C * ε) * luceExpectedLIS (θ n) :=
                mul_le_mul_of_nonneg_left hlo (mul_nonneg hC_pos.le hε_pos.le)
            _ ≤ (σ.lis : ℝ) := hs1
        · calc
            (σ.lis : ℝ) ≤ (C * ε)⁻¹ * luceExpectedLIS (θ n) := hs2
            _ ≤ (C * ε)⁻¹ * (C * growthSum (θ n)) := mul_le_mul_of_nonneg_left hhi hlam_pos.le
            _ = ε⁻¹ * growthSum (θ n) := by field_simp [hC_pos.ne', hε_pos.ne']
      have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦
          (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
            {σ | ((C * ε)⁻¹)⁻¹ * luceExpectedLIS (θ n) ≤ (σ.lis : ℝ) ∧
              (σ.lis : ℝ) ≤ (C * ε)⁻¹ * luceExpectedLIS (θ n)}) :=
        ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_nonneg)⟩
      have hbdd_hi : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
          (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n)))
            {σ | ε ≤ (σ.lis : ℝ) / growthSum (θ n) ∧
              (σ.lis : ℝ) / growthSum (θ n) ≤ ε⁻¹}) :=
        ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦ by
          have _ := isProbabilityMeasure_luceMeasure (hθ_pos n); exact measureReal_le_one)⟩
      exact Filter.liminf_le_liminf hsub_ev hbdd_lo hbdd_hi.isCoboundedUnder_ge
    · exact Eventually.of_forall fun ε ↦ liminf_le_one_of_mem_Icc fun n ↦
        ⟨measureReal_nonneg, by
          have _ := isProbabilityMeasure_luceMeasure (hθ_pos n); exact measureReal_le_one⟩

/-! ### 4. Lemma 3.3: Continuous Luce Model Shares the $\psi_f(n)$ Growth Rate -/

private lemma ae_mem_Ioo_pi_unif {n : ℕ} :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure), ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
      ae_mem_Ioo_unitUniformMeasure

private lemma integrable_luceExpectedLIS_sorted {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) :
    Integrable (fun u : Fin n → ℝ ↦ luceExpectedLIS (fun i ↦ f (u (Tuple.sort u i))))
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hts : Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
    rw [show (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
        (fun τ : Equiv.Perm (Fin n) ↦ τ⁻¹) ∘ inducedPerm from funext fun u ↦ by simp]
    exact measurable_from_top.comp measurable_inducedPerm
  have hsort : ∀ i : Fin n, Measurable (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) := fun i ↦ by
    rw [show (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) = fun u ↦ ∑ τ : Equiv.Perm (Fin n),
        (Tuple.sort ⁻¹' {τ}).indicator (fun u ↦ u (τ i)) u from funext fun u ↦ by
      rw [Finset.sum_eq_single (Tuple.sort u)]
      · simp
      · intro τ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
      · intro h; exact absurd (Finset.mem_univ _) h]
    exact Finset.measurable_sum _ fun τ _ ↦
      (measurable_pi_apply (τ i)).indicator (hts (disc_meas _))
  have hwt : ∀ σ : Equiv.Perm (Fin n),
      Measurable (fun u : Fin n → ℝ ↦ luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ) := fun σ ↦ by
    simp only [luceWeight_def]
    exact Finset.measurable_prod _ fun k _ ↦ (hf_meas.comp (hsort (σ⁻¹ k))).div
      (Finset.measurable_sum _ fun j _ ↦ hf_meas.comp (hsort (σ⁻¹ j)))
  have hmeas_sum : Measurable (fun u : Fin n → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * (σ.lis : ℝ)) :=
    Finset.measurable_sum _ fun σ _ ↦ (hwt σ).mul measurable_const
  have hae_eq : (fun u : Fin n → ℝ ↦
      ∑ σ : Equiv.Perm (Fin n), luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * (σ.lis : ℝ)) =ᵐ[
      Measure.pi fun _ : Fin n ↦ unitUniformMeasure]
      fun u ↦ luceExpectedLIS (fun i ↦ f (u (Tuple.sort u i))) := by
    filter_upwards [ae_mem_Ioo_pi_unif] with u hu
    exact (luceExpectedLIS_eq_sum fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩).symm
  refine (integrable_const (n : ℝ)).mono' (hmeas_sum.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [ae_mem_Ioo_pi_unif] with u hu
  have hθ : ∀ i, 0 < f (u (Tuple.sort u i)) := fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩
  rw [luceExpectedLIS_eq_sum hθ, Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg fun σ _ ↦ mul_nonneg (luceWeight_nonneg hθ σ) (Nat.cast_nonneg _))]
  calc
    ∑ σ : Equiv.Perm (Fin n), luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * (σ.lis : ℝ)
      ≤ ∑ σ : Equiv.Perm (Fin n), luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * (n : ℝ) :=
          Finset.sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr σ.lis_le_card) (luceWeight_nonneg hθ σ)
    _ = (n : ℝ) := by rw [← Finset.sum_mul, sum_luceWeight_eq_one hθ, one_mul]

private lemma measurableSet_levelSet {f : ℝ → ℝ} (hf_meas : Measurable f) (k : ℕ) :
    MeasurableSet (levelSet f k) := by
  rw [show levelSet f k = Ioo (0 : ℝ) 1 ∩ ((fun x ↦ -Real.log (f x)) ⁻¹' Ici (k : ℝ)) ∩
      ((fun x ↦ -Real.log (f x)) ⁻¹' Iio ((k : ℝ) + 1)) by
        ext x; simp [mem_levelSet_iff, and_assoc]]
  have hmlog : Measurable (fun x ↦ -Real.log (f x)) := (Real.measurable_log.comp hf_meas).neg
  exact (measurableSet_Ioo.inter (hmlog measurableSet_Ici)).inter (hmlog measurableSet_Iio)

private lemma levelMeasure_le_one {f : ℝ → ℝ} (k : ℕ) : levelMeasure f k ≤ 1 := by
  rw [levelMeasure_def]
  calc
    volume.real (levelSet f k) ≤ volume.real (Ioo (0 : ℝ) 1) :=
      measureReal_mono (fun _ hx ↦ (mem_levelSet_iff.mp hx).1) measure_Ioo_lt_top.ne
    _ = 1 := by rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

private lemma integral_growthSum_sorted_bounds {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1) (n : ℕ) :
    let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unitUniformMeasure
    Integrable (fun u ↦ growthSum (fun i ↦ f (u (Tuple.sort u i)))) μU ∧
    Real.exp (-12) * psiFn f n ≤ ∫ u, growthSum (fun i ↦ f (u (Tuple.sort u i))) ∂μU ∧
    ∫ u, growthSum (fun i ↦ f (u (Tuple.sort u i))) ∂μU ≤ psiFn f n := by
  classical
  intro μU
  let M : ℕ → (Fin n → ℝ) → ℕ := fun k u ↦
    ∑ i : Fin n, if u i ∈ levelSet f k then (1 : ℕ) else 0
  have hM_meas : ∀ k, Measurable (fun u ↦ Real.sqrt (M k u : ℝ)) := fun k ↦
    Real.continuous_sqrt.measurable.comp (measurable_from_top.comp (Finset.measurable_sum _
      fun i _ ↦ Measurable.ite ((measurableSet_levelSet hf_meas k).preimage (measurable_pi_apply i))
        measurable_const measurable_const))
  have hM_int : ∀ k, Integrable (fun u ↦ Real.sqrt (M k u : ℝ)) μU := fun k ↦
    (integrable_const (Real.sqrt (n : ℝ))).mono' (hM_meas k).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt (Nat.cast_le.mpr ?_)
        calc
          M k u ≤ ∑ _i : Fin n, (1 : ℕ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
          _ = n := by simp)
  have hgrowth_eq_ae : ∀ᵐ u ∂μU,
      ENNReal.ofReal (growthSum (fun i ↦ f (u (Tuple.sort u i)))) =
        ∑' k : ℕ, ENNReal.ofReal (Real.sqrt (M k u : ℝ)) := by
    filter_upwards [ae_mem_Ioo_pi_unif] with u hu
    let θu : Fin n → ℝ := fun i ↦ f (u (Tuple.sort u i))
    have hnonneg_b : ∀ k : ℤ, k < 0 → bucketCard θu k = 0 := fun k hk ↦ by
      rw [bucketCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hm : u (Tuple.sort u i) ∈ Ico (0 : ℝ) 1 := ⟨(hu _).1.le, (hu _).2⟩
      have hlog : 0 ≤ -Real.log (θu i) :=
        neg_nonneg.mpr (Real.log_nonpos (hf_pos _ hm).le (hf_le _ hm))
      have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.mpr hk
      linarith [(mem_weightBucket_iff.mp hi).2]
    have hcard_eq : ∀ k : ℕ, bucketCard θu (k : ℤ) = M k u := fun k ↦ by
      rw [bucketCard_def]; dsimp only [M]; rw [← Finset.card_filter]
      refine Finset.card_bij (fun i _ ↦ Tuple.sort u i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_levelSet_iff.mpr
          ⟨hu _, by simpa [θu] using (mem_weightBucket_iff.mp hi).1,
            by simpa [θu] using (mem_weightBucket_iff.mp hi).2⟩⟩)
        (fun _ _ _ _ h ↦ (Tuple.sort u).injective h)
        (fun j hj ↦ ⟨(Tuple.sort u).symm j, mem_weightBucket_iff.mpr (by
          have hj' := mem_levelSet_iff.mp (Finset.mem_filter.mp hj).2
          simpa [θu] using hj'.2), by simp⟩)
    let S : Finset ℕ := (activeBuckets θu).image Int.toNat
    have hzero_out : ∀ k : ℕ, k ∉ S → M k u = 0 := fun k hk ↦ by
      rw [← hcard_eq k]
      exact bucketCard_eq_zero_of_notMem_activeBuckets fun hm ↦
        hk (Finset.mem_image.mpr ⟨(k : ℤ), hm, rfl⟩)
    have htsum_real : growthSum θu = ∑ k ∈ S, Real.sqrt (M k u : ℝ) := by
      rw [growthSum_eq_sum_activeBuckets]; symm
      refine Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ))
        (fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
          by_cases hz0 : 0 ≤ z
          · simpa [Int.toNat_of_nonneg hz0] using hz
          · rcases Finset.mem_image.mp (activeBuckets_def θu ▸ hz) with ⟨i, _, hi⟩
            have hpos : 0 < bucketCard θu z := by
              rw [bucketCard_def]
              exact Finset.card_pos.mpr ⟨i, mem_weightBucket_iff_floor.mpr hi⟩
            linarith [hnonneg_b z (not_le.mp hz0)])
        (fun _ _ _ _ h ↦ Int.ofNat.inj h)
        (fun z hz ↦ by
          have hz0 : 0 ≤ z := by
            by_contra hlt
            rcases Finset.mem_image.mp (activeBuckets_def θu ▸ hz) with ⟨i, _, hi⟩
            have hpos : 0 < bucketCard θu z := by
              rw [bucketCard_def]
              exact Finset.card_pos.mpr ⟨i, mem_weightBucket_iff_floor.mpr hi⟩
            linarith [hnonneg_b z (not_le.mp hlt)]
          exact ⟨z.toNat, Finset.mem_image.mpr ⟨z, hz, rfl⟩, Int.toNat_of_nonneg hz0⟩)
        (fun k _ ↦ by rw [hcard_eq k])
    have htsum_enn : ∑' k : ℕ, ENNReal.ofReal (Real.sqrt (M k u : ℝ)) =
        ∑ k ∈ S, ENNReal.ofReal (Real.sqrt (M k u : ℝ)) :=
      tsum_eq_sum fun k hk ↦ by
        rw [hzero_out k hk, Nat.cast_zero, Real.sqrt_zero, ENNReal.ofReal_zero]
    rw [htsum_real, htsum_enn, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.sqrt_nonneg _)]
  have hg_int : Integrable (fun u ↦ growthSum (fun i ↦ f (u (Tuple.sort u i)))) μU := by
    have hmeas_enn : Measurable
        (fun u ↦ (∑' k : ℕ, ENNReal.ofReal (Real.sqrt (M k u : ℝ))).toReal) :=
      (Measurable.tsum fun k ↦ (hM_meas k).ennreal_ofReal).ennreal_toReal
    have hae_toReal : (fun u ↦ (∑' k : ℕ, ENNReal.ofReal (Real.sqrt (M k u : ℝ))).toReal) =ᵐ[μU]
        fun u ↦ growthSum (fun i ↦ f (u (Tuple.sort u i))) := by
      filter_upwards [hgrowth_eq_ae] with u henn
      rw [← henn, ENNReal.toReal_ofReal (growthSum_nonneg _)]
    refine (integrable_const (n : ℝ)).mono' (hmeas_enn.aestronglyMeasurable.congr hae_toReal)
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (growthSum_nonneg _), growthSum_eq_sum_activeBuckets]
    have hle_sum : ∑ k ∈ activeBuckets (fun i ↦ f (u (Tuple.sort u i))),
        Real.sqrt (bucketCard (fun i ↦ f (u (Tuple.sort u i))) k : ℝ) ≤
        ∑ k ∈ activeBuckets (fun i ↦ f (u (Tuple.sort u i))),
          (bucketCard (fun i ↦ f (u (Tuple.sort u i))) k : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ by
        rcases Nat.eq_zero_or_pos (bucketCard (fun i ↦ f (u (Tuple.sort u i))) k) with h0 | hp
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ _ := Nat.one_le_cast.mpr hp
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hsum_n : ∑ k ∈ activeBuckets (fun i ↦ f (u (Tuple.sort u i))),
        (bucketCard (fun i ↦ f (u (Tuple.sort u i))) k : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_bucketCard_eq (fun i ↦ f (u (Tuple.sort u i)))
    linarith
  have hterm_bounds : ∀ k : ℕ,
      Real.exp (-12) * min ((n : ℝ) * levelMeasure f k) (Real.sqrt ((n : ℝ) * levelMeasure f k)) ≤
        ∫ u, Real.sqrt (M k u : ℝ) ∂μU ∧
      ∫ u, Real.sqrt (M k u : ℝ) ∂μU ≤
        min ((n : ℝ) * levelMeasure f k) (Real.sqrt ((n : ℝ) * levelMeasure f k)) := fun k ↦ by
    let pk : unitInterval := ⟨levelMeasure f k, levelMeasure_nonneg f k, levelMeasure_le_one k⟩
    exact integral_sqrt_sum_indicators_asymp (P := μU)
      (X := fun i (u : Fin n → ℝ) ↦ u i) (fun i ↦ measurable_pi_apply i)
      (iIndepFun_pi (fun _ ↦ aemeasurable_id)) (measurableSet_levelSet hf_meas k) pk fun i ↦ by
        have hmp := measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i
        have hsub : levelSet f k ⊆ Icc (0 : ℝ) 1 := fun x hx ↦
          ⟨(mem_levelSet_iff.mp hx).1.1.le, (mem_levelSet_iff.mp hx).1.2.le⟩
        rw [show {u : Fin n → ℝ | u i ∈ levelSet f k} = Function.eval i ⁻¹' levelSet f k from rfl,
          Measure.real, hmp.measure_preimage (measurableSet_levelSet hf_meas k).nullMeasurableSet,
          unitUniformMeasure_def, Measure.restrict_apply (measurableSet_levelSet hf_meas k),
          inter_eq_left.mpr hsub]
        dsimp only [pk]; rw [levelMeasure_def, Measure.real]
  have hlint_eq : ∫⁻ u, ENNReal.ofReal (growthSum (fun i ↦ f (u (Tuple.sort u i)))) ∂μU =
      ∑' k : ℕ, ENNReal.ofReal (∫ u, Real.sqrt (M k u : ℝ) ∂μU) := by
    calc
      ∫⁻ u, ENNReal.ofReal (growthSum (fun i ↦ f (u (Tuple.sort u i)))) ∂μU
        = ∫⁻ u, ∑' k : ℕ, ENNReal.ofReal (Real.sqrt (M k u : ℝ)) ∂μU :=
            lintegral_congr_ae hgrowth_eq_ae
      _ = ∑' k : ℕ, ∫⁻ u, ENNReal.ofReal (Real.sqrt (M k u : ℝ)) ∂μU :=
            lintegral_tsum fun k ↦ (hM_meas k).ennreal_ofReal.aemeasurable
      _ = ∑' k : ℕ, ENNReal.ofReal (∫ u, Real.sqrt (M k u : ℝ) ∂μU) :=
            tsum_congr fun k ↦
              (ofReal_integral_eq_lintegral_ofReal (hM_int k)
                (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)).symm
  have hsum_fin : ∑' k : ℕ, ENNReal.ofReal (∫ u, Real.sqrt (M k u : ℝ) ∂μU) ≠ ⊤ := by
    rw [← hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_of_all _ fun _ ↦ growthSum_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hsumm_int : Summable (fun k : ℕ ↦ ∫ u, Real.sqrt (M k u : ℝ) ∂μU) :=
    (ENNReal.summable_toReal hsum_fin).congr fun k ↦
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
  have hsumm_psi : Summable (fun k : ℕ ↦
      min ((n : ℝ) * levelMeasure f k) (Real.sqrt ((n : ℝ) * levelMeasure f k))) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ le_min (mul_nonneg (Nat.cast_nonneg n) (levelMeasure_nonneg f k))
        (Real.sqrt_nonneg _))
      (fun k ↦ ?_) (hsumm_int.mul_left (Real.exp 12))
    have hmul := mul_le_mul_of_nonneg_left (hterm_bounds k).1 (Real.exp_pos 12).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  have hint_eq_tsum : ∫ u, growthSum (fun i ↦ f (u (Tuple.sort u i))) ∂μU =
      ∑' k : ℕ, ∫ u, Real.sqrt (M k u : ℝ) ∂μU := by
    have h1 : ENNReal.ofReal (∫ u, growthSum (fun i ↦ f (u (Tuple.sort u i))) ∂μU) =
        ENNReal.ofReal (∑' k : ℕ, ∫ u, Real.sqrt (M k u : ℝ) ∂μU) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun _ ↦ growthSum_nonneg _),
        hlint_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ Real.sqrt_nonneg _)
          hsumm_int]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ growthSum_nonneg _)
      (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ Real.sqrt_nonneg _)).mp h1
  refine ⟨hg_int, ?_, ?_⟩
  · rw [hint_eq_tsum, psiFn_def, ← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun k ↦ (hterm_bounds k).1) (hsumm_psi.mul_left _) hsumm_int
  · rw [hint_eq_tsum, psiFn_def]
    exact Summable.tsum_le_tsum (fun k ↦ (hterm_bounds k).2) hsumm_int hsumm_psi

/-- **Lemma 3.3 (explicit upper bound)**: for measurable $f$ with $0 < f \le 1$ on $[0, 1)$,
$\mathbb{E}[\mathrm{LIS}(\sigma_{n,\mu_f})] \le 2 e^{3/2} \psi_f(n)$. -/
theorem continuous_luce_expectedLIS_le_psiFn {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1) (n : ℕ) :
    (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      ∫ σ, (σ.lis : ℝ) ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) ≤
      2 * Real.exp (3 / 2 : ℝ) * psiFn f n := by
  rw [lucePermuton_expectedLIS_eq hf_meas hf_pos n]
  obtain ⟨hg_int, _, hg_le⟩ := integral_growthSum_sorted_bounds hf_meas hf_pos hf_le n
  calc
    ∫ u, luceExpectedLIS (fun i ↦ f (u (Tuple.sort u i)))
        ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure)
      ≤ ∫ u, (2 * Real.exp (3 / 2 : ℝ) * growthSum (fun i ↦ f (u (Tuple.sort u i))))
          ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
          refine integral_mono_ae (integrable_luceExpectedLIS_sorted hf_meas hf_pos n)
            (hg_int.const_mul _) ?_
          filter_upwards [ae_mem_Ioo_pi_unif] with u hu
          exact luceExpectedLIS_le_two_exp_three_halves_mul_growthSum
            (fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩)
    _ = 2 * Real.exp (3 / 2 : ℝ) * ∫ u, growthSum (fun i ↦ f (u (Tuple.sort u i)))
          ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := integral_const_mul _ _
    _ ≤ 2 * Real.exp (3 / 2 : ℝ) * psiFn f n := mul_le_mul_of_nonneg_left hg_le (by positivity)

/-- **Lemma 3.3 (explicit lower bound)**: for measurable, positive, non-increasing $f$ on $[0, 1)$
with $f(0) = 1$,
$\frac{e^{-24}}{9} \psi_f(n) \le \mathbb{E}[\mathrm{LIS}(\sigma_{n,\mu_f})]$. -/
theorem continuous_luce_expectedLIS_ge_psiFn {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1) (n : ℕ) :
    (Real.exp (-24) / 9) * psiFn f n ≤
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (σ.lis : ℝ) ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) := by
  have hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1 := fun t ht ↦
    hf0 ▸ hf_anti (left_mem_Ico.mpr zero_lt_one) ht ht.1
  rw [lucePermuton_expectedLIS_eq hf_meas hf_pos n]
  obtain ⟨hg_int, hg_ge, _⟩ := integral_growthSum_sorted_bounds hf_meas hf_pos hf_le n
  have hexp24 : Real.exp (-24) / 9 = (Real.exp (-12) / 9) * Real.exp (-12) := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]; norm_num
  calc
    (Real.exp (-24) / 9) * psiFn f n
      = (Real.exp (-12) / 9) * (Real.exp (-12) * psiFn f n) := by rw [hexp24]; ring
    _ ≤ (Real.exp (-12) / 9) * ∫ u, growthSum (fun i ↦ f (u (Tuple.sort u i)))
          ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) :=
        mul_le_mul_of_nonneg_left hg_ge (by positivity)
    _ = ∫ u, ((Real.exp (-12) / 9) * growthSum (fun i ↦ f (u (Tuple.sort u i))))
          ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := (integral_const_mul _ _).symm
    _ ≤ ∫ u, luceExpectedLIS (fun i ↦ f (u (Tuple.sort u i)))
          ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
        refine integral_mono_ae (hg_int.const_mul _)
          (integrable_luceExpectedLIS_sorted hf_meas hf_pos n) ?_
        filter_upwards [ae_mem_Ioo_pi_unif] with u hu
        have hanti_u : Antitone (fun i : Fin n ↦ f (u (Tuple.sort u i))) := fun a b hab ↦
          hf_anti ⟨(hu _).1.le, (hu _).2⟩ ⟨(hu _).1.le, (hu _).2⟩ (Tuple.monotone_sort u hab)
        exact exp_neg_twelve_div_nine_mul_growthSum_le_luceExpectedLIS hanti_u
          (fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩)

/-- **Lemma 3.3 (`lem: discrete and continuous models share same groth rate`)**:
for measurable, positive, non-increasing $f$ on $[0, 1)$ with $f(0) = 1$,
$\mathbb{E}[\mathrm{LIS}(\sigma_{n,\mu_f})] \asymp \psi_f(n)$. -/
theorem continuous_luce_expectedLIS_asymp_psiFn {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1) :
    AsympEq
      (fun n : {n : ℕ // 1 ≤ n} ↦
        let _ : MeasurableSpace (Equiv.Perm (Fin n.1)) := ⊤
        ∫ σ, (σ.lis : ℝ) ∂(@unitSquareSamplePerm n.1 (lucePermutonMeasure f) ⊤))
      (fun n ↦ psiFn f n.1) := by
  have hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1 := fun t ht ↦
    hf0 ▸ hf_anti (left_mem_Ico.mpr zero_lt_one) ht ht.1
  let C : ℝ := max (2 * Real.exp (3 / 2 : ℝ)) (9 * Real.exp 24)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  rw [asympEq_def]
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hpsi_nn : 0 ≤ psiFn f n.1 := by
    rw [psiFn_def]
    exact tsum_nonneg fun k ↦ le_min (mul_nonneg (Nat.cast_nonneg _) (levelMeasure_nonneg f k))
      (Real.sqrt_nonneg _)
  have hinv : C⁻¹ ≤ Real.exp (-24) / 9 :=
    (inv_anti₀ (by positivity) (le_max_right _ _)).trans_eq (by rw [mul_inv, Real.exp_neg]; ring)
  exact ⟨(mul_le_mul_of_nonneg_right hinv hpsi_nn).trans
      (continuous_luce_expectedLIS_ge_psiFn hf_meas hf_pos hf_anti hf0 n.1),
    (continuous_luce_expectedLIS_le_psiFn hf_meas hf_pos hf_le n.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hpsi_nn)⟩

/-! ### 5. Example 3.5: Perturbed Sukhatme Weights Counterexample -/

private lemma luceMeasure_pair_inversion {n : ℕ} {θ : Fin n → ℝ} (hθ_pos : ∀ i, 0 < θ i)
    {i₀ i₁ : Fin n} (hlt : i₀ < i₁) :
    (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ)) {σ | ¬ (σ i₀ < σ i₁)} =
      θ i₁ / (θ i₀ + θ i₁) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : IsProbabilityMeasure (luceMeasure θ) := isProbabilityMeasure_luceMeasure hθ_pos
  let S : Finset (Fin n) := {i₀, i₁}
  have hScard : S.card = 2 := Finset.card_pair hlt.ne
  let _ : MeasurableSpace (Equiv.Perm (Fin S.card)) := ⊤
  have hsub_law := map_subPerm_luceMeasure hθ_pos S
  let k₀ : Fin S.card := ⟨0, by omega⟩
  let k₁ : Fin S.card := ⟨1, by omega⟩
  have hk_ne : k₀ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; simp [k₀, k₁] at this
  have hlt_e : S.orderEmbOfFin rfl k₀ < S.orderEmbOfFin rfl k₁ :=
    (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr zero_lt_one)
  have he0 : S.orderEmbOfFin rfl k₀ = i₀ := by
    have h0 := Finset.orderEmbOfFin_mem S rfl k₀
    have h1 := Finset.orderEmbOfFin_mem S rfl k₁
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h0 h1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact h0
    · exact h0
    · rw [h0, h1] at hlt_e; exact absurd hlt_e (not_lt_of_gt hlt)
    · rw [h0, h1] at hlt_e; exact absurd hlt_e (lt_irrefl _)
  have he1 : S.orderEmbOfFin rfl k₁ = i₁ := by
    have h1 := Finset.orderEmbOfFin_mem S rfl k₁
    rw [he0] at hlt_e
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · rw [h1] at hlt_e; exact absurd hlt_e (lt_irrefl _)
    · exact h1
  have hpre : {σ : Equiv.Perm (Fin n) | σ i₀ < σ i₁} =
      (fun σ ↦ subPerm σ S) ⁻¹' {(1 : Equiv.Perm (Fin S.card))} := by
    ext σ; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    have hinj : Function.Injective (restrictTuple (fun i ↦ (σ i : ℝ)) S) := fun a b hab ↦ by
      rw [restrictTuple_apply, restrictTuple_apply] at hab
      exact (S.orderEmbOfFin rfl).injective (σ.injective (Fin.ext (Nat.cast_injective hab)))
    rw [subPerm_def, inducedPerm_eq_iff hinj 1]
    simp only [inv_one, Equiv.Perm.coe_one, id_eq]
    constructor
    · intro h a b hab
      have ha_lt := a.isLt; have hb_lt := b.isLt; have hlt_v : a.val < b.val := hab
      have ha : a = k₀ := Fin.ext (by dsimp [k₀]; omega)
      have hb : b = k₁ := Fin.ext (by dsimp [k₁]; omega)
      dsimp only
      rw [ha, hb, restrictTuple_apply, restrictTuple_apply, he0, he1]; exact Nat.cast_lt.mpr h
    · intro h
      have h' := h (Fin.mk_lt_mk.mpr zero_lt_one : k₀ < k₁)
      dsimp only at h'
      rw [restrictTuple_apply, restrictTuple_apply, he0, he1, Nat.cast_lt] at h'
      exact h'
  have hwt1 : luceWeight (fun k ↦ θ (S.orderEmbOfFin rfl k)) 1 = θ i₀ / (θ i₀ + θ i₁) := by
    rw [luceWeight_def]
    have huniv : (Finset.univ : Finset (Fin S.card)) = {k₀, k₁} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hk_lt := k.isLt
      rcases Nat.eq_or_lt_of_le (Nat.zero_le k.val) with h0 | h0
      · exact Or.inl (Fin.ext (by dsimp [k₀]; omega))
      · exact Or.inr (Fin.ext (by dsimp [k₁]; omega))
    have hf0 : Finset.univ.filter (fun j : Fin S.card ↦ k₀ ≤ j) = {k₀, k₁} := by
      rw [← huniv]; ext j; simp [k₀, Fin.le_def]
    have hf1 : Finset.univ.filter (fun j : Fin S.card ↦ k₁ ≤ j) = {k₁} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hj_lt := j.isLt
      exact ⟨fun h ↦ Fin.ext (by have := Fin.le_def.mp h; dsimp [k₁] at this ⊢; omega),
        fun h ↦ h ▸ le_rfl⟩
    have hprod_pair :
        ∏ k : Fin S.card, θ (S.orderEmbOfFin rfl ((1 : Equiv.Perm (Fin S.card))⁻¹ k)) /
          ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ k ≤ j),
            θ (S.orderEmbOfFin rfl ((1 : Equiv.Perm (Fin S.card))⁻¹ j)) =
        (θ (S.orderEmbOfFin rfl ((1 : Equiv.Perm (Fin S.card))⁻¹ k₀)) /
          ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ k₀ ≤ j),
            θ (S.orderEmbOfFin rfl ((1 : Equiv.Perm (Fin S.card))⁻¹ j))) *
        (θ (S.orderEmbOfFin rfl ((1 : Equiv.Perm (Fin S.card))⁻¹ k₁)) /
          ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ k₁ ≤ j),
            θ (S.orderEmbOfFin rfl ((1 : Equiv.Perm (Fin S.card))⁻¹ j))) :=
      (Finset.prod_congr huniv fun _ _ ↦ rfl).trans (Finset.prod_pair hk_ne)
    rw [hprod_pair, hf0, hf1]
    simp only [inv_one, Equiv.Perm.coe_one, id_eq, Finset.sum_pair hk_ne,
      Finset.sum_singleton, he0, he1, div_self (hθ_pos i₁).ne', mul_one]
  have hprob_lt : (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ)) {σ | σ i₀ < σ i₁} =
      θ i₀ / (θ i₀ + θ i₁) := by
    rw [hpre, ← map_measureReal_apply (μ := luceMeasure θ) measurable_from_top (disc_meas _),
      hsub_law, luceMeasure_real_singleton (fun k ↦ hθ_pos _) 1, hwt1]
  rw [show {σ : Equiv.Perm (Fin n) | ¬ (σ i₀ < σ i₁)} = {σ | σ i₀ < σ i₁}ᶜ from rfl,
    probReal_compl_eq_one_sub (disc_meas _), hprob_lt]
  have hsum_pos : 0 < θ i₀ + θ i₁ := add_pos (hθ_pos i₀) (hθ_pos i₁)
  field_simp [hsum_pos.ne']; ring

/-- **Example 3.5 (finite-$n$ lower bound)**: for perturbed Sukhatme weights
$\theta_i^{(n)} = w_n^{h_n - i}$ ($i < h_n$) and $\theta_i^{(n)} = (n - i)/n$ ($i \ge h_n$) with
$h_n \le n$ and $w_n > 0$,
$\mathbb{P}(\mathrm{LIS}(\tau_n) \ge h_n) \ge 1 - \frac{h_n - 1}{w_n + 1}$. -/
theorem counterexample_sukhatme_perturbed_lis_ge {h : ℕ → ℕ} {w : ℕ → ℝ}
    (hh_le : ∀ n, h n ≤ n) (hw : ∀ n, 0 < w n) (n : ℕ) :
    let θ : Fin n → ℝ := fun i ↦
      if i.val < h n then (w n) ^ (h n - i.val) else ((n - i.val : ℕ) : ℝ) / (n : ℝ)
    1 - ((h n - 1 : ℕ) : ℝ) / (w n + 1) ≤
      (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ)) {σ | h n ≤ σ.lis} := by
  intro θ
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hθ_pos : ∀ i : Fin n, 0 < θ i := fun i ↦ by
    dsimp only [θ]; split_ifs with hi
    · exact pow_pos (hw n) _
    · exact div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))
  have _ : IsProbabilityMeasure (luceMeasure θ) := isProbabilityMeasure_luceMeasure hθ_pos
  have hle_n : h n ≤ n := hh_le n
  let E : ℕ → Set (Equiv.Perm (Fin n)) := fun j ↦
    if hj : j + 1 < h n then {σ | ¬ (σ ⟨j, by omega⟩ < σ ⟨j + 1, by omega⟩)} else ∅
  have hsub : {σ : Equiv.Perm (Fin n) | h n ≤ σ.lis}ᶜ ⊆ ⋃ j ∈ Finset.range (h n - 1), E j := by
    intro σ hσ
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hσ
    by_contra hnot
    simp only [mem_iUnion, Finset.mem_range, not_exists] at hnot
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < h n
    have hT_card : T.card = h n := by
      have hbij : T = (Finset.range (h n)).attach.image fun k ↦
          (⟨k.1, (Finset.mem_range.mp k.2).trans_le hle_n⟩ : Fin n) := by
        ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hi ↦ ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨k, hk, hki⟩ ↦ hki ▸ hk⟩
      rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦
        Subtype.ext (congrArg Fin.val hab)), Finset.card_attach, Finset.card_range]
    have hstep : ∀ j : ℕ, (hj : j + 1 < h n) → σ ⟨j, by omega⟩ < σ ⟨j + 1, by omega⟩ := by
      intro j hj
      have hEj := hnot j (by omega)
      simp only [E, dite_eq_left hj, mem_ofPred_eq, not_not] at hEj; exact hEj
    have hmono : ∀ a b : ℕ, (hb : b < h n) → (hab : a < b) →
        σ ⟨a, by omega⟩ < σ ⟨b, by omega⟩ := by
      intro a b hb hab
      induction b with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
        · exact hstep a hb
        · exact (ih (by omega) hlt).trans (hstep k hb)
    have hT_sm : StrictMonoOn σ (T : Set (Fin n)) := fun a ha b hb hab ↦ by
      have hb' : b.val < h n := (Finset.mem_filter.mp hb).2
      simpa using hmono a.val b.val hb' hab
    exact not_le_of_gt hσ (hT_card ▸ Equiv.Perm.card_le_lis hT_sm)
  have hterm : ∀ j ∈ Finset.range (h n - 1),
      (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ)) (E j) = 1 / (w n + 1) := by
    intro j hj
    have hjlt : j + 1 < h n := by have := Finset.mem_range.mp hj; omega
    simp only [E, dite_eq_left hjlt]
    rw [luceMeasure_pair_inversion hθ_pos (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))]
    simp only [θ, ite_eq_left (show j < h n by omega), ite_eq_left hjlt,
      show h n - j = (h n - (j + 1)) + 1 by omega, pow_succ]
    have hpow_pos : 0 < w n ^ (h n - (j + 1)) := pow_pos (hw n) _
    have hden_pos : 0 < w n + 1 := by linarith [hw n]
    field_simp [hpow_pos.ne', hden_pos.ne']
  have hbad : (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ))
      {σ | h n ≤ σ.lis}ᶜ ≤ ((h n - 1 : ℕ) : ℝ) / (w n + 1) := by
    calc
      (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ)) {σ | h n ≤ σ.lis}ᶜ
        ≤ (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ))
            (⋃ j ∈ Finset.range (h n - 1), E j) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ j ∈ Finset.range (h n - 1),
            (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure θ)) (E j) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _j ∈ Finset.range (h n - 1), (1 / (w n + 1)) := Finset.sum_congr rfl hterm
      _ = ((h n - 1 : ℕ) : ℝ) / (w n + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div]
  rw [probReal_compl_eq_one_sub (disc_meas _)] at hbad
  linarith

/-- **Example 3.5 (high-probability limit)**: if $h_n \le n$, $w_n > 0$, and $h_n / w_n \to 0$,
then the perturbed Sukhatme Luce permutations satisfy
$\mathbb{P}(\mathrm{LIS}(\tau_n) \ge h_n) \to 1$. -/
theorem counterexample_sukhatme_perturbed_tendsto_one {h : ℕ → ℕ} {w : ℕ → ℝ}
    (hh_le : ∀ n, h n ≤ n) (hw : ∀ n, 0 < w n)
    (hlim : Tendsto (fun n : ℕ ↦ (h n : ℝ) / w n) atTop (𝓝 0)) :
    let θ : ∀ n, Fin n → ℝ := fun n i ↦
      if i.val < h n then (w n) ^ (h n - i.val) else ((n - i.val : ℕ) : ℝ) / (n : ℝ)
    Tendsto (fun n : ℕ ↦
        (@Measure.real (Equiv.Perm (Fin n)) ⊤ (luceMeasure (θ n))) {σ | h n ≤ σ.lis})
      atTop (𝓝 1) := by
  intro θ
  have hratio : Tendsto (fun n : ℕ ↦ ((h n - 1 : ℕ) : ℝ) / (w n + 1)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (by linarith [hw n])) (fun n ↦
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by linarith [hw n])).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hw n) (by linarith))) hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hratio)
    tendsto_const_nhds (fun n ↦ counterexample_sukhatme_perturbed_lis_ge hh_le hw n) (fun n ↦ ?_)
  have _ : IsProbabilityMeasure (luceMeasure (θ n)) := isProbabilityMeasure_luceMeasure fun i ↦ by
    dsimp only [θ]; split_ifs with hi
    · exact pow_pos (hw n) _
    · exact div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt i.isLt))
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))
  exact measureReal_le_one

end Papers.arxiv_2610_30382
