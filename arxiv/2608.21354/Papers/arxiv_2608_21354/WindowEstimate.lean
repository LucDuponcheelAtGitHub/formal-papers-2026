module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21354.StoppedEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries

/-!
# Stopped Consecutive-Window Estimate (Section 4, Lemma 4.1)

This module proves Lemma 4.1 (`lemma_windows`, `main.tex:1055-1225`) of William Verreault,
*"Almost sure upper bound for sums of random multiplicative functions and critical chaos"*
(`arXiv:2608.21354v2`), under standard Lean axioms:

* Conditional `m`-th moment bounds (`eq:conditional-layer-moments`) via the weighted `ℓ²`-valued
  Doob maximal inequality (`lemma_vector_doob_integral`) and monotone convergence;
* Conditional exponential moment bound for each stopped layer energy and backward iteration over
  subsets of `{1, ..., J}` (`eq:window-exponential`);
* Main consecutive-window tail estimate (`lemma_windows` and `lemma_windows_finset`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-! ### Conditional `m`-th moments and conditional MGF of `stoppedLayerEnergy` -/

private lemma stoppedLayerEnergy_partial_moment_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {C_cf : ℝ} (hC_cf : 0 < C_cf)
    (hCf_ub : ∀ ⦃y : ℝ⦄, 2 ≤ y → RandomMultiplicative.eulerMeanSq μ f y ≤ C_cf * Real.log y)
    {N₀ N_J U₀ U₁ : ℕ} (hN₀2 : 2 ≤ N₀) (hN : N₀ ≤ N_J)
    (hU₀ : N₀ ≤ U₀) (hU : U₀ ≤ U₁)
    {y_curr : ℝ} (hy_curr2 : 2 ≤ y_curr) (hfl1 : ⌊y_curr⌋₊ = U₁)
    {a : ℝ} (ha : 0 < a)
    (hopt_n : ∀ n : ℕ,
      (∀ M ≥ N₀, Measurable[RandomMultiplicative.primeSigma f (M : ℝ)]
        (stoppedSmoothSumNat μ f N₀ N_J a n M)) ∧
      (∀ M ≥ N₀, Integrable (stoppedSmoothSumNat μ f N₀ N_J a n M) μ) ∧
      (∀ V₀ V₁ : ℕ, N₀ ≤ V₀ → V₀ ≤ V₁ →
        μ[stoppedSmoothSumNat μ f N₀ N_J a n V₁ |
            RandomMultiplicative.primeSigma f (V₀ : ℝ)] =ᵐ[μ]
          stoppedSmoothSumNat μ f N₀ N_J a n V₀))
    {A : Set Ω} (hA_U0 : MeasurableSet[RandomMultiplicative.primeSigma f (U₀ : ℝ)] A)
    {m : ℕ} (hm2 : 2 ≤ m) (R : ℕ) :
    ∫⁻ ω in A, ENNReal.ofReal
        ((∑ k ∈ Finset.range R,
          ((1 / Real.log y_curr) * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))) *
            stoppedLayerSupSqNat μ f N₀ N_J U₀ U₁ hU a (k + 1) ω) ^ m) ∂μ ≤
      ENNReal.ofReal ((24 * C_cf * (m : ℝ) * a) ^ m) * μ A := by
  have := hf.isProbabilityMeasure
  have hlog_yc_pos : 0 < Real.log y_curr := Real.log_pos (by linarith)
  have hA_mΩ : MeasurableSet A :=
    RandomMultiplicative.primeSigma_le hf.measurable (U₀ : ℝ) A hA_U0
  let w : ℕ → ℝ := fun k ↦
    (1 / Real.log y_curr) * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))
  let S_part : Ω → ℝ := fun ω ↦
    ∑ k ∈ Finset.range R, w k * stoppedLayerSupSqNat μ f N₀ N_J U₀ U₁ hU a (k + 1) ω
  have hS_nn : ∀ ω, 0 ≤ S_part ω := fun ω ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by dsimp [w]; positivity)
      ((sq_nonneg _).trans (Finset.le_sup'
        (fun M ↦ ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) M ω‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, hU⟩)))
  let N_step := U₁ - U₀
  let 𝒢 : Filtration ℕ mΩ :=
    { seq := fun i ↦ RandomMultiplicative.primeSigma f ((min (U₀ + i) U₁ : ℕ) : ℝ)
      mono' := fun i j hij ↦ RandomMultiplicative.primeSigma_mono f
        (Nat.cast_le.mpr (min_le_min_right U₁ (by omega)))
      le' := fun _ ↦ RandomMultiplicative.primeSigma_le hf.measurable _ }
  have hr_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  let X : ℕ → Ω → ℂ := fun k ↦ A.indicator (stoppedSmoothSumNat μ f N₀ N_J a (k + 1) U₁)
  have hX_lp : ∀ k ∈ Finset.range R, MemLp (X k) (ENNReal.ofReal (2 * (m : ℝ))) μ := by
    intro k _
    have hmX : Measurable (X k) :=
      (((hopt_n (k + 1)).1 U₁ (hU₀.trans hU)).mono
        (RandomMultiplicative.primeSigma_le hf.measurable _) le_rfl).indicator hA_mΩ
    exact MemLp.of_bound hmX.aestronglyMeasurable ((k + 1 : ℕ) : ℝ)
      (Eventually.of_forall fun ω ↦ by
        dsimp [X]
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]
          exact norm_stoppedSmoothSumNat_le hf N₀ N_J a (k + 1) U₁ ω
        · rw [Set.indicator_of_notMem hω, norm_zero]; positivity)
  have hdoob := lemma_vector_doob_integral (μ := μ) (𝒢 := 𝒢) hr_gt1 (Finset.range R)
    (w := w) (fun k _ ↦ by dsimp [w]; positivity) N_step hX_lp
  have hae_ce : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range R, ∀ i ∈ Finset.Iic N_step,
      μ[X k | 𝒢 i] ω =
        A.indicator (stoppedSmoothSumNat μ f N₀ N_J a (k + 1) (U₀ + i)) ω := by
    rw [Finset.eventually_all]
    intro k _
    rw [Finset.eventually_all]
    intro i hi
    have hi_le : i ≤ U₁ - U₀ := Finset.mem_Iic.mp hi
    have hmin_eq : min (U₀ + i) U₁ = U₀ + i := Nat.min_eq_left (by omega)
    have h𝒢i : 𝒢 i = RandomMultiplicative.primeSigma f ((U₀ + i : ℕ) : ℝ) := by
      change RandomMultiplicative.primeSigma f ((min (U₀ + i) U₁ : ℕ) : ℝ) = _
      rw [hmin_eq]
    rw [h𝒢i]
    have hA_i : MeasurableSet[RandomMultiplicative.primeSigma f ((U₀ + i : ℕ) : ℝ)] A :=
      RandomMultiplicative.primeSigma_mono f (Nat.cast_le.mpr (by omega)) A hA_U0
    refine (condExp_indicator ((hopt_n (k + 1)).2.1 U₁ (hU₀.trans hU)) hA_i).trans ?_
    filter_upwards [(hopt_n (k + 1)).2.2 (U₀ + i) U₁ (by omega) (by omega)] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, Set.indicator_of_mem hωA, hω]
    · rw [Set.indicator_of_notMem hωA, Set.indicator_of_notMem hωA]
  let lhs_fn : Ω → ℝ := fun ω ↦
    (∑ k ∈ Finset.range R,
      w k * (partialSups (fun i ω' ↦ ‖μ[X k | 𝒢 i] ω'‖) N_step ω) ^ 2) ^ (m : ℝ)
  have hlhs_nn : ∀ ω, 0 ≤ lhs_fn ω := fun ω ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by dsimp [w]; positivity)
      (sq_nonneg _)) _
  have hlhs_meas : Measurable lhs_fn := by
    refine (Finset.measurable_sum _ fun k _ ↦ ?_).pow_const (m : ℝ)
    simp_rw [ProbabilityTheory.partialSups_norm_condExp_eq_sup'_Iic μ 𝒢 (X k) N_step]
    exact ((measurable_sup'_sub (Finset.Iic N_step) Finset.nonempty_Iic fun i _ ↦
      ((stronglyMeasurable_condExp.mono (𝒢.le i)).measurable).norm).pow_const 2).const_mul _
  have hlhs_bdd : ∃ B_R : ℝ, ∀ᵐ ω ∂μ, lhs_fn ω ≤ B_R := by
    refine ⟨(∑ k ∈ Finset.range R, w k * ((k + 1 : ℕ) : ℝ) ^ 2) ^ (m : ℝ), ?_⟩
    filter_upwards [hae_ce] with ω hω
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by dsimp [w]; positivity) (sq_nonneg _))
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (by dsimp [w]; positivity))
      (Nat.cast_nonneg m)
    rw [ProbabilityTheory.partialSups_norm_condExp_eq_sup'_Iic]
    have hle_k : (Finset.Iic N_step).sup' Finset.nonempty_Iic (fun i ↦ ‖μ[X k | 𝒢 i] ω‖) ≤
        ((k + 1 : ℕ) : ℝ) := by
      refine Finset.sup'_le _ _ fun i hi ↦ ?_
      rw [hω k hk i hi]
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA]
        exact norm_stoppedSmoothSumNat_le hf N₀ N_J a (k + 1) (U₀ + i) ω
      · rw [Set.indicator_of_notMem hωA, norm_zero]; positivity
    exact pow_le_pow_left₀
      ((norm_nonneg _).trans (Finset.le_sup' (fun i ↦ ‖μ[X k | 𝒢 i] ω‖)
        (Finset.mem_Iic.mpr (Nat.zero_le _)))) hle_k 2
  obtain ⟨B_R, hB_R⟩ := hlhs_bdd
  have hlhs_int : Integrable lhs_fn μ :=
    Integrable.of_bound hlhs_meas.aestronglyMeasurable B_R
      (by filter_upwards [hB_R] with ω hω; rwa [Real.norm_of_nonneg (hlhs_nn ω)])
  have hae_on_A : ∀ᵐ ω ∂(μ.restrict A),
      ENNReal.ofReal ((S_part ω) ^ m) ≤ ENNReal.ofReal (lhs_fn ω) := by
    filter_upwards [ae_restrict_of_ae hae_ce, ae_restrict_mem hA_mΩ] with ω hω hωA
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.rpow_natCast (S_part ω) m]
    refine Real.rpow_le_rpow (hS_nn ω) (Finset.sum_le_sum fun k hk ↦ ?_) (Nat.cast_nonneg m)
    refine mul_le_mul_of_nonneg_left ?_ (by dsimp [w]; positivity)
    rw [ProbabilityTheory.partialSups_norm_condExp_eq_sup'_Iic,
      sup'_sq_eq_sq_sup'_of_nonneg _ _ (fun _ _ ↦ norm_nonneg _)]
    refine Finset.sup'_le _ _ fun M hM ↦ ?_
    rcases Finset.mem_Icc.mp hM with ⟨hM0, hM1⟩
    have hi_mem : M - U₀ ∈ Finset.Iic N_step := Finset.mem_Iic.mpr (by omega)
    have hce_eq := hω k hk (M - U₀) hi_mem
    rw [Set.indicator_of_mem hωA, show U₀ + (M - U₀) = M by omega] at hce_eq
    rw [← hce_eq]
    exact Finset.le_sup' (fun i ↦ ‖μ[X k | 𝒢 i] ω‖ ^ 2) hi_mem
  have hlint_lhs : ∫⁻ ω in A, ENNReal.ofReal ((S_part ω) ^ m) ∂μ ≤
      ENNReal.ofReal (∫ ω, lhs_fn ω ∂μ) := by
    calc ∫⁻ ω in A, ENNReal.ofReal ((S_part ω) ^ m) ∂μ
        ≤ ∫⁻ ω in A, ENNReal.ofReal (lhs_fn ω) ∂μ := lintegral_mono_ae hae_on_A
      _ ≤ ∫⁻ ω, ENNReal.ofReal (lhs_fn ω) ∂μ := setLIntegral_le_lintegral A _
      _ = ENNReal.ofReal (∫ ω, lhs_fn ω ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall hlhs_nn)).symm
  let rhs_fn : Ω → ℝ := fun ω ↦ (∑ k ∈ Finset.range R, w k * ‖X k ω‖ ^ 2) ^ (m : ℝ)
  have hrhs_pt : ∀ ω, rhs_fn ω ≤ A.indicator (fun _ ↦ (6 * C_cf * a) ^ m) ω := fun ω ↦ by
    dsimp [rhs_fn, X]
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, ← Real.rpow_natCast _ m]
      simp_rw [Set.indicator_of_mem hωA]
      have hterm_le := stopped_terminal_partial_sum_le hf hC_cf hCf_ub
        hN₀2 hN (hU₀.trans hU) hy_curr2 hfl1 ha R ω
      have hsum_eq : (∑ k ∈ Finset.range R,
            w k * ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) U₁ ω‖ ^ 2) =
          (1 / Real.log y_curr) * ∑ k ∈ Finset.range R,
            ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) U₁ ω‖ ^ 2 /
              (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) := by
        dsimp [w]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq]
      exact Real.rpow_le_rpow (by positivity) hterm_le (Nat.cast_nonneg m)
    · simp_rw [Set.indicator_of_notMem hωA, norm_zero, sq, mul_zero]
      rw [Finset.sum_const_zero, Real.zero_rpow (by exact_mod_cast (show m ≠ 0 by omega))]
  have hrhs_meas : Measurable rhs_fn :=
    (Finset.measurable_sum _ fun k _ ↦
      ((((((hopt_n (k + 1)).1 U₁ (hU₀.trans hU)).mono
        (RandomMultiplicative.primeSigma_le hf.measurable _) le_rfl).indicator
        hA_mΩ).norm.pow_const 2).const_mul _)).pow_const _
  have hrhs_int : Integrable rhs_fn μ :=
    ((integrable_const ((6 * C_cf * a) ^ m)).indicator hA_mΩ).mono'
      hrhs_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ rhs_fn ω := Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by dsimp [w]; positivity) (sq_nonneg _)) _
        rw [Real.norm_of_nonneg hnn]
        exact hrhs_pt ω)
  have hrhs_int_le : ∫ ω, rhs_fn ω ∂μ ≤ (6 * C_cf * a) ^ m * μ.real A := by
    calc ∫ ω, rhs_fn ω ∂μ
        ≤ ∫ ω, A.indicator (fun _ ↦ (6 * C_cf * a) ^ m) ω ∂μ :=
          integral_mono hrhs_int
            ((integrable_const ((6 * C_cf * a) ^ m)).indicator hA_mΩ) hrhs_pt
      _ = (6 * C_cf * a) ^ m * μ.real A := by
          rw [integral_indicator hA_mΩ, setIntegral_const, smul_eq_mul, mul_comm]
  have htot_real : ∫ ω, lhs_fn ω ∂μ ≤ (24 * C_cf * (m : ℝ) * a) ^ m * μ.real A := by
    calc ∫ ω, lhs_fn ω ∂μ
        ≤ (4 * (m : ℝ)) ^ (m : ℝ) * ∫ ω, rhs_fn ω ∂μ := hdoob
      _ ≤ (4 * (m : ℝ)) ^ (m : ℝ) * ((6 * C_cf * a) ^ m * μ.real A) :=
          mul_le_mul_of_nonneg_left hrhs_int_le (by positivity)
      _ = (24 * C_cf * (m : ℝ) * a) ^ m * μ.real A := by
          rw [Real.rpow_natCast, ← mul_assoc, ← mul_pow]; congr 2; ring
  calc ∫⁻ ω in A, ENNReal.ofReal ((S_part ω) ^ m) ∂μ
      ≤ ENNReal.ofReal (∫ ω, lhs_fn ω ∂μ) := hlint_lhs
    _ ≤ ENNReal.ofReal ((24 * C_cf * (m : ℝ) * a) ^ m * μ.real A) :=
        ENNReal.ofReal_le_ofReal htot_real
    _ = ENNReal.ofReal ((24 * C_cf * (m : ℝ) * a) ^ m) * μ A := by
        rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ A)]

private lemma stoppedLayerEnergy_meas_and_mgf {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {C_cf : ℝ} (hC_cf : 0 < C_cf)
    (hCf_ub : ∀ ⦃y : ℝ⦄, 2 ≤ y → RandomMultiplicative.eulerMeanSq μ f y ≤ C_cf * Real.log y)
    {N₀ N_J U₀ U₁ : ℕ} (hN₀2 : 2 ≤ N₀) (hN : N₀ ≤ N_J)
    (hU₀ : N₀ ≤ U₀) (hU : U₀ ≤ U₁) (hU₁ : U₁ ≤ N_J)
    {y_prev y_curr : ℝ} (hy_prev2 : 2 ≤ y_prev) (hy_le : y_prev ≤ y_curr)
    (hfl0 : ⌊y_prev⌋₊ = U₀) (hfl1 : ⌊y_curr⌋₊ = U₁)
    {a : ℝ} (ha : 0 < a) :
    let θ : ℝ := 1 / (96 * Real.exp 1 * C_cf)
    let U_stop := stoppedLayerEnergy μ f N₀ N_J U₀ U₁ hU y_curr a
    Measurable[RandomMultiplicative.primeSigma f y_curr] U_stop ∧
      (∀ ω, 0 ≤ U_stop ω) ∧
      ∀ A : Set Ω, MeasurableSet[RandomMultiplicative.primeSigma f y_prev] A →
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp ((θ / a) * U_stop ω)) ∂μ ≤ 2 * μ A := by
  have := hf.isProbabilityMeasure
  intro θ U_stop
  have hy_curr2 : 2 ≤ y_curr := hy_prev2.trans hy_le
  have hlog_yc_pos : 0 < Real.log y_curr := Real.log_pos (by linarith)
  have hbase_m0 : MeasurableSet[RandomMultiplicative.primeSigma f (N₀ : ℝ)]
      (baseGoodEvent μ f N₀ a) := by
    have hm := hf.measurable_criticalEnergy_primeSigma
      (by exact_mod_cast (show 1 ≤ N₀ by omega) : (1 : ℝ) ≤ (N₀ : ℝ))
    exact measurableSet_le_const_sub hm a
  have hopt_n : ∀ n : ℕ,
      (∀ M ≥ N₀, Measurable[RandomMultiplicative.primeSigma f (M : ℝ)]
        (stoppedSmoothSumNat μ f N₀ N_J a n M)) ∧
      (∀ M ≥ N₀, Integrable (stoppedSmoothSumNat μ f N₀ N_J a n M) μ) ∧
      (∀ V₀ V₁ : ℕ, N₀ ≤ V₀ → V₀ ≤ V₁ →
        μ[stoppedSmoothSumNat μ f N₀ N_J a n V₁ |
            RandomMultiplicative.primeSigma f (V₀ : ℝ)] =ᵐ[μ]
          stoppedSmoothSumNat μ f N₀ N_J a n V₀) := by
    intro n
    have hraw := optional_sampling_nat (μ := μ) hf.measurable
      (Y := fun M ↦ RandomMultiplicative.smoothSum f (n : ℝ) (M : ℝ))
      (τ := stoppedCutoffNat μ f N₀ N_J a)
      (fun ω ↦ (stoppedCutoffNat_bounds μ f hN a ω).1)
      (fun M hM ↦ measurableSet_succ_le_stoppedCutoffNat hf hN₀2 hN hM a)
      (fun M _ ↦ hf.measurable_smoothSum_primeSigma (n : ℝ) (M : ℝ))
      (fun M _ ↦ by
        have heq : RandomMultiplicative.smoothSum f (n : ℝ) (M : ℝ) =
            fun ω ↦ ∑ k ∈ (Finset.Icc 1 n).filter
              (fun k ↦ (RandomMultiplicative.largestPrimeFactor k : ℝ) ≤ (M : ℝ)), f k ω :=
          funext fun ω ↦ by rw [RandomMultiplicative.smoothSum_def, Nat.floor_natCast]
        rw [heq]
        exact integrable_finsetSum _ fun _ _ ↦ hf.integrable _)
      (fun M _ ↦ hf.condExp_smoothSum_primeSigma (n : ℝ)
        (by exact_mod_cast (show 1 ≤ M by omega)) (Nat.cast_le.mpr (by omega)))
    have hB_meas : ∀ M ≥ N₀, MeasurableSet[RandomMultiplicative.primeSigma f (M : ℝ)]
        (baseGoodEvent μ f N₀ a) := fun M hM ↦
      RandomMultiplicative.primeSigma_mono f (Nat.cast_le.mpr hM) _ hbase_m0
    have hB_mΩ : MeasurableSet (baseGoodEvent μ f N₀ a) :=
      RandomMultiplicative.primeSigma_le hf.measurable (N₀ : ℝ) _ hbase_m0
    refine ⟨fun M hM ↦ measurable_indicator_sub (hB_meas M hM) (hraw.1 M hM),
      fun M hM ↦ (hraw.2.1 M hM).indicator hB_mΩ,
      fun V₀ V₁ hV₀ hV₀₁ ↦ ?_⟩
    · refine (condExp_indicator (hraw.2.1 V₁ (hV₀.trans hV₀₁)) (hB_meas V₀ hV₀)).trans ?_
      filter_upwards [hraw.2.2 V₀ V₁ hV₀ hV₀₁] with ω hω
      rw [stoppedSmoothSumNat_apply]
      by_cases hb : ω ∈ baseGoodEvent μ f N₀ a
      · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, hω]
      · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]
  have hsumm_stop : ∀ ω, Summable (fun k : ℕ ↦
      stoppedLayerSupSqNat μ f N₀ N_J U₀ U₁ hU a (k + 1) ω /
        (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) := fun ω ↦ by
    have hN₀1 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (show 1 ≤ N₀ by omega)
    have hdom := summable_layerSupNormSq_div hf hN₀1 (Nat.cast_le.mpr hN) ω
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg
      ((sq_nonneg _).trans (Finset.le_sup'
        (fun M ↦ ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) M ω‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, hU⟩))) (by positivity)) (fun k ↦ ?_) hdom
    exact div_le_div_of_nonneg_right
      (stoppedLayerSupSqNat_le_layerSupNormSq μ f (by omega) hN hU₀ hU hU₁ a (k + 1) ω)
      (by positivity)
  have hsup_meas_U1 : ∀ k : ℕ, Measurable[RandomMultiplicative.primeSigma f (U₁ : ℝ)]
      (stoppedLayerSupSqNat μ f N₀ N_J U₀ U₁ hU a (k + 1)) := fun k ↦ by
    refine measurable_sup'_sub (Finset.Icc U₀ U₁) (Finset.nonempty_Icc.mpr hU) fun M hM ↦ ?_
    rcases Finset.mem_Icc.mp hM with ⟨hM0, hM1⟩
    have hm_M := ((hopt_n (k + 1)).1 M (hU₀.trans hM0)).mono
      (RandomMultiplicative.primeSigma_mono f (Nat.cast_le.mpr hM1)) le_rfl
    exact measurable_norm_sq_sub hm_M
  have hU_stop_meas_yc : Measurable[RandomMultiplicative.primeSigma f y_curr] U_stop := by
    rw [primeSigma_eq_floor f (by linarith : 0 ≤ y_curr), hfl1]
    exact measurable_tsum_sub (1 / Real.log y_curr)
      (fun k ↦ measurable_div_const_sub (hsup_meas_U1 k) _)
      hsumm_stop
  have hU_stop_mΩ : Measurable U_stop :=
    hU_stop_meas_yc.mono (RandomMultiplicative.primeSigma_le hf.measurable y_curr) le_rfl
  have hU_stop_nn : ∀ ω, 0 ≤ U_stop ω := fun ω ↦
    mul_nonneg (by positivity) (tsum_nonneg fun k ↦ div_nonneg
      ((sq_nonneg _).trans (Finset.le_sup'
        (fun M ↦ ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) M ω‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, hU⟩))) (by positivity))
  refine ⟨hU_stop_meas_yc, hU_stop_nn, fun A hA_prev ↦ ?_⟩
  have hA_U0 : MeasurableSet[RandomMultiplicative.primeSigma f (U₀ : ℝ)] A := by
    rwa [primeSigma_eq_floor f (by linarith : 0 ≤ y_prev), hfl0] at hA_prev
  let w : ℕ → ℝ := fun k ↦
    (1 / Real.log y_curr) * (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)))
  let S_part : ℕ → Ω → ℝ := fun R ω ↦
    ∑ k ∈ Finset.range R, w k * stoppedLayerSupSqNat μ f N₀ N_J U₀ U₁ hU a (k + 1) ω
  have hS_meas : ∀ R : ℕ, Measurable (S_part R) := fun R ↦
    Finset.measurable_sum _ fun k _ ↦
      ((hsup_meas_U1 k).mono
        (RandomMultiplicative.primeSigma_le hf.measurable _) le_rfl).const_mul _
  have hS_nn : ∀ R ω, 0 ≤ S_part R ω := fun R ω ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (by dsimp [w]; positivity)
      ((sq_nonneg _).trans (Finset.le_sup'
        (fun M ↦ ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) M ω‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, hU⟩)))
  have hS_mono : Monotone S_part := fun R₁ R₂ hR ω ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR) fun k _ _ ↦
      mul_nonneg (by dsimp [w]; positivity) ((sq_nonneg _).trans (Finset.le_sup'
        (fun M ↦ ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) M ω‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨le_rfl, hU⟩)))
  have hmom_ge2 : ∀ m : ℕ, 2 ≤ m →
      ∫⁻ ω in A, ENNReal.ofReal ((U_stop ω) ^ m) ∂μ ≤
        ENNReal.ofReal ((24 * C_cf * (m : ℝ) * a) ^ m) * μ A := by
    intro m hm2
    have hR_le : ∀ R : ℕ,
        ∫⁻ ω in A, ENNReal.ofReal ((S_part R ω) ^ m) ∂μ ≤
          ENNReal.ofReal ((24 * C_cf * (m : ℝ) * a) ^ m) * μ A := fun R ↦
      stoppedLayerEnergy_partial_moment_le hf hC_cf hCf_ub hN₀2 hN hU₀ hU
        hy_curr2 hfl1 ha hopt_n hA_U0 hm2 R
    have hiSup_pow : ∀ ω, (⨆ R : ℕ, ENNReal.ofReal ((S_part R ω) ^ m)) =
        ENNReal.ofReal ((U_stop ω) ^ m) := fun ω ↦ by
      have heq_fn : (fun R ↦ S_part R ω) = fun R ↦
          (1 / Real.log y_curr) * ∑ k ∈ Finset.range R,
            stoppedLayerSupSqNat μ f N₀ N_J U₀ U₁ hU a (k + 1) ω /
              (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) :=
        funext fun R ↦ by
          dsimp [S_part, w]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have htend_S : Tendsto (fun R ↦ (S_part R ω) ^ m) atTop (𝓝 ((U_stop ω) ^ m)) := by
        have ht1 : Tendsto (fun R ↦ S_part R ω) atTop (𝓝 (U_stop ω)) := by
          rw [heq_fn]
          exact (hsumm_stop ω).hasSum.tendsto_sum_nat.const_mul _
        exact ht1.pow m
      exact tendsto_nhds_unique
        (tendsto_atTop_ciSup
          (fun i j hij ↦ ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (hS_nn i ω) (hS_mono hij ω) m))
          ⟨ENNReal.ofReal ((U_stop ω) ^ m), by
            rintro _ ⟨R, rfl⟩
            have hle_U : S_part R ω ≤ U_stop ω := by
              rw [congr_fun heq_fn R]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (hsumm_stop ω).sum_le_tsum (Finset.range R) fun k _ ↦ div_nonneg
                ((sq_nonneg _).trans (Finset.le_sup'
                  (fun M ↦ ‖stoppedSmoothSumNat μ f N₀ N_J a (k + 1) M ω‖ ^ 2)
                  (Finset.mem_Icc.mpr ⟨le_rfl, hU⟩))) (by positivity)
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hS_nn R ω) hle_U m)⟩)
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_S)
    have hfun_eq : (fun ω ↦ ENNReal.ofReal ((U_stop ω) ^ m)) =
        fun ω ↦ ⨆ R : ℕ, ENNReal.ofReal ((S_part R ω) ^ m) :=
      funext fun ω ↦ (hiSup_pow ω).symm
    rw [hfun_eq, lintegral_iSup (f := fun R ω ↦ ENNReal.ofReal ((S_part R ω) ^ m))
      (fun R ↦ ENNReal.measurable_ofReal.comp ((hS_meas R).pow_const m))
      (fun i j hij ω ↦ ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (hS_nn i ω) (hS_mono hij ω) m))]
    exact iSup_le hR_le
  set C₂ : ℝ := 48 * C_cf
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hmom_all : ∀ m : ℕ, 1 ≤ m →
      ∫⁻ ω in A, ENNReal.ofReal ((U_stop ω) ^ m) ∂μ ≤
        ENNReal.ofReal ((C₂ * (m : ℝ) * a) ^ m) * μ A := by
    intro m hm1
    rcases eq_or_lt_of_le hm1 with rfl | hgt1
    · simp_rw [pow_one, Nat.cast_one, mul_one]
      have hpt_amgm : ∀ ω, ENNReal.ofReal (U_stop ω) ≤
          ENNReal.ofReal (1 / (2 * C₂ * a)) * ENNReal.ofReal ((U_stop ω) ^ 2) +
            ENNReal.ofReal ((C₂ / 2) * a) := fun ω ↦ by
        have hreal : U_stop ω ≤ (1 / (2 * C₂ * a)) * (U_stop ω) ^ 2 + (C₂ / 2) * a := by
          have hc_pos : 0 < C₂ * a := mul_pos hC₂_pos ha
          have hsq : 0 ≤ (U_stop ω - C₂ * a) ^ 2 := sq_nonneg _
          have hdiv := div_nonneg hsq (mul_pos zero_lt_two hc_pos).le
          have halg : (1 / (2 * C₂ * a)) * (U_stop ω) ^ 2 + (C₂ / 2) * a - U_stop ω =
              (U_stop ω - C₂ * a) ^ 2 / (2 * (C₂ * a)) := by
            field_simp [hc_pos.ne']; ring
          linarith
        calc ENNReal.ofReal (U_stop ω)
            ≤ ENNReal.ofReal ((1 / (2 * C₂ * a)) * (U_stop ω) ^ 2 + (C₂ / 2) * a) :=
              ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal (1 / (2 * C₂ * a)) * ENNReal.ofReal ((U_stop ω) ^ 2) +
                ENNReal.ofReal ((C₂ / 2) * a) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by positivity)]
      have hm2_bound := hmom_ge2 2 le_rfl
      have h24_eq : 24 * C_cf * ((2 : ℕ) : ℝ) * a = C₂ * a := by
        simp only [C₂, Nat.cast_ofNat]; ring
      rw [h24_eq] at hm2_bound
      calc ∫⁻ ω in A, ENNReal.ofReal (U_stop ω) ∂μ
          ≤ ∫⁻ ω in A, (ENNReal.ofReal (1 / (2 * C₂ * a)) * ENNReal.ofReal ((U_stop ω) ^ 2) +
              ENNReal.ofReal ((C₂ / 2) * a)) ∂μ := lintegral_mono hpt_amgm
        _ = ENNReal.ofReal (1 / (2 * C₂ * a)) * (∫⁻ ω in A, ENNReal.ofReal ((U_stop ω) ^ 2) ∂μ) +
              ENNReal.ofReal ((C₂ / 2) * a) * μ A := by
            rw [lintegral_add_right _ measurable_const,
              lintegral_const_mul _ (show Measurable (fun ω ↦ ENNReal.ofReal ((U_stop ω) ^ 2)) from
                ENNReal.measurable_ofReal.comp (hU_stop_mΩ.pow_const 2)),
              lintegral_const, Measure.restrict_apply_univ]
        _ ≤ ENNReal.ofReal (1 / (2 * C₂ * a)) * (ENNReal.ofReal ((C₂ * a) ^ 2) * μ A) +
              ENNReal.ofReal ((C₂ / 2) * a) * μ A :=
            add_le_add (mul_le_mul_of_nonneg_left hm2_bound zero_le) le_rfl
        _ = ENNReal.ofReal (C₂ * a) * μ A := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2
            have hc_ne : C₂ * a ≠ 0 := (mul_pos hC₂_pos ha).ne'
            field_simp [hC₂_pos.ne', ha.ne', hc_ne]; ring
    · refine (hmom_ge2 m hgt1).trans
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
      refine pow_le_pow_left₀ (by positivity) ?_ m
      dsimp [C₂]; nlinarith [mul_pos hC_cf ha, (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1)]
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hexp_fn : (fun ω ↦ ENNReal.ofReal (Real.exp ((θ / a) * U_stop ω))) =
      fun ω ↦ ∑' m : ℕ, ENNReal.ofReal (((θ / a) * U_stop ω) ^ m / (m.factorial : ℝ)) :=
    funext fun ω ↦ exp_ennreal_eq_tsum (mul_nonneg (div_nonneg hθ_pos.le ha.le) (hU_stop_nn ω))
  rw [hexp_fn, lintegral_tsum
    (f := fun m ω ↦ ENNReal.ofReal (((θ / a) * U_stop ω) ^ m / (m.factorial : ℝ)))
    fun m ↦ (show Measurable
        (fun ω ↦ ENNReal.ofReal (((θ / a) * U_stop ω) ^ m / (m.factorial : ℝ))) from
      ENNReal.measurable_ofReal.comp
        ((((hU_stop_mΩ.const_mul (θ / a)).pow_const m).div_const _))).aemeasurable]
  have hterm_le : ∀ m : ℕ,
      (∫⁻ ω in A, ENNReal.ofReal (((θ / a) * U_stop ω) ^ m / (m.factorial : ℝ)) ∂μ) ≤
        ((1 / 2 : ℝ≥0∞) ^ m) * μ A := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hpull : (fun ω ↦ ENNReal.ofReal (((θ / a) * U_stop ω) ^ m / (m.factorial : ℝ))) =
          fun ω ↦ ENNReal.ofReal ((θ / a) ^ m / (m.factorial : ℝ)) *
            ENNReal.ofReal ((U_stop ω) ^ m) :=
        funext fun ω ↦ by
          rw [mul_pow, mul_div_right_comm, ENNReal.ofReal_mul (by positivity)]
      rw [hpull, lintegral_const_mul _
        (show Measurable (fun ω ↦ ENNReal.ofReal ((U_stop ω) ^ m)) from
          ENNReal.measurable_ofReal.comp (hU_stop_mΩ.pow_const m))]
      refine (mul_le_mul_of_nonneg_left (hmom_all m hm1) zero_le).trans ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      have hcoef : ((θ / a) ^ m / (m.factorial : ℝ)) * (C₂ * (m : ℝ) * a) ^ m ≤
          (1 / 2 : ℝ) ^ m := by
        have hsimp : ((θ / a) ^ m / (m.factorial : ℝ)) * (C₂ * (m : ℝ) * a) ^ m =
            (θ * C₂) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
          have h1 : (θ / a) ^ m * (C₂ * (m : ℝ) * a) ^ m =
              (θ * C₂ * (m : ℝ)) ^ m := by
            rw [← mul_pow]; congr 1; field_simp [ha.ne']
          calc ((θ / a) ^ m / (m.factorial : ℝ)) * (C₂ * (m : ℝ) * a) ^ m
              = ((θ / a) ^ m * (C₂ * (m : ℝ) * a) ^ m) / (m.factorial : ℝ) :=
                div_mul_eq_mul_div _ _ _
            _ = (θ * C₂ * (m : ℝ)) ^ m / (m.factorial : ℝ) := by rw [h1]
            _ = (θ * C₂) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
                rw [mul_pow, mul_div_assoc]
        rw [hsimp]
        have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hm_fac : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m :=
          (div_le_iff₀ hfac_pos).mpr (pow_self_le_exp_pow_mul_factorial m)
        have hθC : θ * C₂ * Real.exp 1 = 1 / 2 := by
          dsimp [θ, C₂]; field_simp [hC_cf.ne', (Real.exp_pos 1).ne']; ring
        calc (θ * C₂) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ))
            ≤ (θ * C₂) ^ m * (Real.exp 1) ^ m :=
              mul_le_mul_of_nonneg_left hm_fac (by positivity)
          _ = (θ * C₂ * Real.exp 1) ^ m := (mul_pow _ _ _).symm
          _ = (1 / 2 : ℝ) ^ m := by rw [hθC]
      calc ENNReal.ofReal (((θ / a) ^ m / (m.factorial : ℝ)) * (C₂ * (m : ℝ) * a) ^ m)
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := ENNReal.ofReal_le_ofReal hcoef
        _ = (1 / 2 : ℝ≥0∞) ^ m := by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos two_pos,
              ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hgeom2 : (∑' m : ℕ, ((1 / 2 : ℝ≥0∞) ^ m)) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      apply ENNReal.sub_eq_of_eq_add (by simp)
      rw [← two_mul, one_div, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
    rw [hsub, one_div, inv_inv]
  calc (∑' m : ℕ, ∫⁻ ω in A,
          ENNReal.ofReal (((θ / a) * U_stop ω) ^ m / (m.factorial : ℝ)) ∂μ)
      ≤ ∑' m : ℕ, ((1 / 2 : ℝ≥0∞) ^ m) * μ A := tsum_le_tsum hterm_le
    _ = (∑' m : ℕ, ((1 / 2 : ℝ≥0∞) ^ m)) * μ A := ENNReal.tsum_mul_right
    _ = 2 * μ A := by rw [hgeom2]

/-! ### Backward MGF iteration over subsets of `{1, ..., J}` -/

private lemma y_mono_on_Iic {J : ℕ} {y : ℕ → ℝ} (hy_strict : ∀ j < J, y j < y (j + 1)) :
    ∀ ⦃i j : ℕ⦄, i ≤ J → j ≤ J → i ≤ j → y i ≤ y j := by
  intro i j _ hjJ hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (Nat.le_add_right i d)
    have h2 := (hy_strict (i + d) (by omega)).le
    rw [show i + (d + 1) = i + d + 1 by omega]
    exact h1.trans h2

private lemma stoppedWindow_mgf_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℂ} (hf_m : ∀ n, Measurable (f n))
    {J : ℕ} {y : ℕ → ℝ} (hy_strict : ∀ j < J, y j < y (j + 1))
    {U_j : ℕ → Ω → ℝ} {c : ℝ}
    (hU_meas : ∀ j ∈ Finset.Icc 1 J, Measurable[RandomMultiplicative.primeSigma f (y j)] (U_j j))
    (hU_mgf : ∀ j ∈ Finset.Icc 1 J,
      ∀ A : Set Ω, MeasurableSet[RandomMultiplicative.primeSigma f (y (j - 1))] A →
        ∫⁻ ω in A, ENNReal.ofReal (Real.exp (c * U_j j ω)) ∂μ ≤ 2 * μ A) :
    ∀ (n : ℕ) (I : Finset ℕ), I.card = n → I ⊆ Finset.Icc 1 J →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (c * ∑ j ∈ I, U_j j ω)) ∂μ ≤ (2 : ℝ≥0∞) ^ n := by
  have hymono := y_mono_on_Iic hy_strict
  intro n
  induction n with
  | zero =>
    intro I hcard _
    rw [Finset.card_eq_zero.mp hcard]
    simp [measure_univ]
  | succ n ih =>
    intro I hcard hI_sub
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    set j_max := I.max' hI_ne
    set I' := I.erase j_max
    have hj_mem : j_max ∈ I := Finset.max'_mem I hI_ne
    have hj_Icc : j_max ∈ Finset.Icc 1 J := hI_sub hj_mem
    have hjJ : j_max ≤ J := (Finset.mem_Icc.mp hj_Icc).2
    have hI'_sub : I' ⊆ Finset.Icc 1 J := (Finset.erase_subset j_max I).trans hI_sub
    have hI'_card : I'.card = n := by
      dsimp [I']
      rw [Finset.card_erase_of_mem hj_mem]
      omega
    let G : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (c * ∑ i ∈ I', U_j i ω))
    let F : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (c * U_j j_max ω))
    have hG_meas_prev : @Measurable Ω ℝ≥0∞
        (RandomMultiplicative.primeSigma f (y (j_max - 1))) _ G := by
      let _ : MeasurableSpace Ω := RandomMultiplicative.primeSigma f (y (j_max - 1))
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      refine (Finset.measurable_sum I' fun i hi ↦ ?_).const_mul c
      have hi_mem : i ∈ I := Finset.mem_of_mem_erase hi
      have hi_ne : i ≠ j_max := Finset.ne_of_mem_erase hi
      have hi_lt : i < j_max := lt_of_le_of_ne (Finset.le_max' I i hi_mem) hi_ne
      have hy_le_prev : y i ≤ y (j_max - 1) :=
        hymono (by omega) (by omega) (by omega)
      exact (hU_meas i (hI_sub hi_mem)).mono
        (RandomMultiplicative.primeSigma_mono f hy_le_prev) le_rfl
    have hF_mΩ : Measurable F :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (((hU_meas j_max hj_Icc).mono
          (RandomMultiplicative.primeSigma_le hf_m _) le_rfl).const_mul c))
    have hG_mΩ : Measurable G :=
      hG_meas_prev.mono (RandomMultiplicative.primeSigma_le hf_m _) le_rfl
    have hprod_eq : (fun ω ↦ ENNReal.ofReal (Real.exp (c * ∑ j ∈ I, U_j j ω))) =
        fun ω ↦ G ω * F ω := funext fun ω ↦ by
      have hins : I = insert j_max I' := (Finset.insert_erase hj_mem).symm
      rw [hins, Finset.sum_insert (Finset.notMem_erase j_max I), mul_add, add_comm,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hstep := lintegral_mul_le_of_setLIntegral_le (F := F) (G := G) (H := fun _ ↦ (2 : ℝ≥0∞))
      (RandomMultiplicative.primeSigma_le hf_m (y (j_max - 1))) hF_mΩ measurable_const
      hG_meas_prev (fun A hA ↦ by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact hU_mgf j_max hj_Icc A hA)
    have hmul2 : (∫⁻ ω, G ω * (2 : ℝ≥0∞) ∂μ) = 2 * ∫⁻ ω, G ω ∂μ := by
      simp_rw [mul_comm _ (2 : ℝ≥0∞)]
      exact lintegral_const_mul 2 hG_mΩ
    rw [hprod_eq]
    calc ∫⁻ ω, G ω * F ω ∂μ
        ≤ 2 * ∫⁻ ω, G ω ∂μ := hstep.trans_eq hmul2
      _ ≤ 2 * (2 : ℝ≥0∞) ^ n := mul_le_mul_of_nonneg_left (ih I' hI'_card hI'_sub) zero_le
      _ = (2 : ℝ≥0∞) ^ (n + 1) := (pow_succ' _ _).symm

/-! ### Main stopped consecutive-window theorem (Lemma 4.1) -/

/-- **Stopped subset-window estimate (generalized Lemma 4.1).** There exists an absolute constant
`C > 0` (independent of `(Ω, μ, f)` and all parameters) such that for every Steinhaus or
Rademacher RMF `f`, every `2 ≤ y_0 < ⋯ < y_J`, every nonempty family `ℐ` of subsets of
`{1, ..., J}` each of cardinality at most `L ≥ 1`, and every `0 < q < 1`, `a > 0`, and `s ≥ 0`,
`μ.real {ω | C * a * (L + log |ℐ| + s) < max_{I ∈ ℐ} ∑_{j ∈ I} 𝓤_j(ω)}`
`≤ a^{-q} 𝔼[Z_{y_0}^q] + exp(-s)`. -/
theorem lemma_windows_finset :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        RandomMultiplicative.IsRandomMultiplicative μ f →
        ∀ {J L : ℕ} {y : ℕ → ℝ} {ℐ : Finset (Finset ℕ)}
          (hℐ_ne : ℐ.Nonempty) {q a s : ℝ},
          2 ≤ y 0 → (∀ j < J, y j < y (j + 1)) → 1 ≤ L →
          (∀ I ∈ ℐ, I ⊆ Finset.Icc 1 J ∧ I.card ≤ L) →
          0 < q → q < 1 → 0 < a → 0 ≤ s →
          μ.real {ω | C * a * ((L : ℝ) + Real.log (ℐ.card : ℝ) + s) <
              ℐ.sup' hℐ_ne (fun I ↦ ∑ j ∈ I, layerMaxEnergy f (y (j - 1)) (y j) ω)} ≤
            a ^ (-q) * (∫ ω, (RandomMultiplicative.criticalEnergy μ f (y 0) ω) ^ q ∂μ) +
              Real.exp (-s) := by
  obtain ⟨C_cf, hC_cf, hCf_ub⟩ := eulerMeanSq_le_univ_mul_log
  set C_win : ℝ := 96 * Real.exp 1 * C_cf
  have hC_win_pos : 0 < C_win := by dsimp [C_win]; positivity
  refine ⟨C_win, hC_win_pos,
    fun {Ω} _ {μ f} hf {J L y ℐ} hℐ_ne {q a s} hy0 hys hL1 hℐ hq0 hq1 ha hs ↦ ?_⟩
  have := hf.isProbabilityMeasure
  have hcard_pos : (0 : ℝ) < (ℐ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℐ_ne
  have hcard_ge1 : (1 : ℝ) ≤ (ℐ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℐ_ne
  have hlog_card_nn : 0 ≤ Real.log (ℐ.card : ℝ) := Real.log_nonneg hcard_ge1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  rcases eq_or_ne J 0 with rfl | hJ0
  · have hemp : {ω | C_win * a * ((L : ℝ) + Real.log (ℐ.card : ℝ) + s) <
        ℐ.sup' hℐ_ne (fun I ↦ ∑ j ∈ I, layerMaxEnergy f (y (j - 1)) (y j) ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine Finset.sup'_le _ _ fun I hI ↦ ?_
      have hI_emp : I = ∅ := Finset.subset_empty.mp (by simpa using (hℐ I hI).1)
      rw [hI_emp, Finset.sum_empty]
      positivity
    rw [hemp, measureReal_empty]
    have hnn_int : 0 ≤ ∫ ω, (RandomMultiplicative.criticalEnergy μ f (y 0) ω) ^ q ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg
        (RandomMultiplicative.criticalEnergy_nonneg _ _ _ _) _
    positivity
  · have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ0
    have hymono := y_mono_on_Iic hys
    set N₀ : ℕ := ⌊y 0⌋₊
    set N_J : ℕ := ⌊y J⌋₊
    have hN₀2 : 2 ≤ N₀ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; exact hy0)
    have hN : N₀ ≤ N_J := Nat.floor_mono (hymono (Nat.zero_le J) le_rfl (Nat.zero_le J))
    have hU_le : ∀ j : ℕ, ⌊y (min j J - 1)⌋₊ ≤ ⌊y (min j J)⌋₊ := fun j ↦
      Nat.floor_mono (hymono (by omega) (min_le_right j J) (Nat.sub_le _ 1))
    let U_stop_fn : ℕ → Ω → ℝ := fun j ↦
      stoppedLayerEnergy μ f N₀ N_J ⌊y (min j J - 1)⌋₊ ⌊y (min j J)⌋₊ (hU_le j) (y (min j J)) a
    set θ : ℝ := 1 / (96 * Real.exp 1 * C_cf)
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hC_θ : C_win = 1 / θ := by dsimp [C_win, θ]; field_simp [hC_cf.ne', (Real.exp_pos 1).ne']
    have hj_props : ∀ j ∈ Finset.Icc 1 J,
        Measurable[RandomMultiplicative.primeSigma f (y j)] (U_stop_fn j) ∧
          (∀ ω, 0 ≤ U_stop_fn j ω) ∧
          ∀ A : Set Ω, MeasurableSet[RandomMultiplicative.primeSigma f (y (j - 1))] A →
            ∫⁻ ω in A, ENNReal.ofReal (Real.exp ((θ / a) * U_stop_fn j ω)) ∂μ ≤ 2 * μ A := by
      intro j hj
      have hjJ : j ≤ J := (Finset.mem_Icc.mp hj).2
      have hmin_eq : min j J = j := Nat.min_eq_left hjJ
      have hy_prev2 : 2 ≤ y (j - 1) :=
        hy0.trans (hymono (Nat.zero_le J) (by omega) (Nat.zero_le _))
      have hy_step : y (j - 1) ≤ y j := hymono (by omega) hjJ (Nat.sub_le j 1)
      have hU0_ge : N₀ ≤ ⌊y (j - 1)⌋₊ :=
        Nat.floor_mono (hymono (Nat.zero_le J) (by omega) (Nat.zero_le _))
      have hU1_le : ⌊y j⌋₊ ≤ N_J := Nat.floor_mono (hymono hjJ le_rfl hjJ)
      have hmgf := stoppedLayerEnergy_meas_and_mgf (μ := μ) hf hC_cf (hCf_ub hf)
        hN₀2 hN hU0_ge (Nat.floor_mono hy_step) hU1_le hy_prev2 hy_step rfl rfl ha
      have hfn_eq : U_stop_fn j =
          stoppedLayerEnergy μ f N₀ N_J ⌊y (j - 1)⌋₊ ⌊y j⌋₊ (Nat.floor_mono hy_step) (y j) a := by
        dsimp only [U_stop_fn]
        congr 1 <;> simp [hmin_eq]
      rwa [hfn_eq]
    have hwin_mgf : ∀ I ∈ ℐ,
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / a) * ∑ j ∈ I, U_stop_fn j ω)) ∂μ ≤
          (2 : ℝ≥0∞) ^ L := by
      intro I hI
      have h1 := stoppedWindow_mgf_le (μ := μ) hf.measurable hys
        (fun j hj ↦ (hj_props j hj).1) (fun j hj ↦ (hj_props j hj).2.2)
        I.card I rfl (hℐ I hI).1
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (hℐ I hI).2)
    set T : ℝ := (a / θ) * ((L : ℝ) * Real.log 2 + Real.log (ℐ.card : ℝ) + s)
    have hT_le_thr : T ≤ C_win * a * ((L : ℝ) + Real.log (ℐ.card : ℝ) + s) := by
      have hlog2_le1 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
      rw [hC_θ]
      have heq : (1 / θ) * a * ((L : ℝ) + Real.log (ℐ.card : ℝ) + s) =
          (a / θ) * ((L : ℝ) * 1 + Real.log (ℐ.card : ℝ) + s) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (by linarith [mul_le_mul_of_nonneg_left hlog2_le1 hL_pos.le]) (by positivity)
    have hI_tail : ∀ I ∈ ℐ,
        μ.real {ω | T < ∑ j ∈ I, U_stop_fn j ω} ≤ Real.exp (-s) / (ℐ.card : ℝ) := by
      intro I hI
      have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ I, U_stop_fn j ω) :=
        Finset.measurable_sum I fun j hj ↦
          ((hj_props j ((hℐ I hI).1 hj)).1).mono
            (RandomMultiplicative.primeSigma_le hf.measurable _) le_rfl
      have hsub_T : {ω | T < ∑ j ∈ I, U_stop_fn j ω} ⊆
          {ω | ENNReal.ofReal (Real.exp ((θ / a) * T)) ≤
            ENNReal.ofReal (Real.exp ((θ / a) * ∑ j ∈ I, U_stop_fn j ω))} :=
        fun ω hω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (le_of_lt hω) (by positivity)))
      have h2L_eq : ((2 : ℝ≥0∞) ^ L) = ENNReal.ofReal (Real.exp ((L : ℝ) * Real.log 2)) := by
        rw [mul_comm (L : ℝ), ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast,
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
        (f := fun ω ↦ ENNReal.ofReal (Real.exp ((θ / a) * ∑ j ∈ I, U_stop_fn j ω)))
        (ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (hsum_meas.const_mul (θ / a)))).aemeasurable
        (ENNReal.ofReal (Real.exp ((θ / a) * T)))
      have henn : ENNReal.ofReal
            (Real.exp ((θ / a) * T) * μ.real {ω | T < ∑ j ∈ I, U_stop_fn j ω}) ≤
          ENNReal.ofReal (Real.exp ((L : ℝ) * Real.log 2)) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top μ _), ← h2L_eq]
        exact (mul_le_mul_of_nonneg_left (measure_mono hsub_T) zero_le).trans
          (hmarkov.trans (hwin_mgf I hI))
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le measureReal_nonneg),
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
      have hexp_T : Real.exp ((θ / a) * T) =
          Real.exp ((L : ℝ) * Real.log 2) * (ℐ.card : ℝ) * Real.exp s := by
        have hθT : (θ / a) * T = (L : ℝ) * Real.log 2 + Real.log (ℐ.card : ℝ) + s := by
          dsimp [T]; field_simp [ha.ne', hθ_pos.ne']
        rw [hθT, Real.exp_add, Real.exp_add, Real.exp_log hcard_pos]
      rw [hexp_T] at hto
      rw [le_div_iff₀ hcard_pos]
      have hexp_s_pos : 0 < Real.exp s := Real.exp_pos s
      have hexp_L_pos : 0 < Real.exp ((L : ℝ) * Real.log 2) := Real.exp_pos _
      have hprod_pos : 0 < Real.exp ((L : ℝ) * Real.log 2) * Real.exp s :=
        mul_pos hexp_L_pos hexp_s_pos
      calc μ.real {ω | T < ∑ j ∈ I, U_stop_fn j ω} * (ℐ.card : ℝ)
          = (Real.exp ((L : ℝ) * Real.log 2) * (ℐ.card : ℝ) * Real.exp s *
              μ.real {ω | T < ∑ j ∈ I, U_stop_fn j ω}) /
              (Real.exp ((L : ℝ) * Real.log 2) * Real.exp s) := by
            have hnum : Real.exp ((L : ℝ) * Real.log 2) * (ℐ.card : ℝ) * Real.exp s *
                μ.real {ω | T < ∑ j ∈ I, U_stop_fn j ω} =
                (Real.exp ((L : ℝ) * Real.log 2) * Real.exp s) *
                  (μ.real {ω | T < ∑ j ∈ I, U_stop_fn j ω} * (ℐ.card : ℝ)) := by ring
            rw [hnum, mul_div_cancel_left₀ _ hprod_pos.ne']
        _ ≤ Real.exp ((L : ℝ) * Real.log 2) /
              (Real.exp ((L : ℝ) * Real.log 2) * Real.exp s) :=
            div_le_div_of_nonneg_right hto hprod_pos.le
        _ = Real.exp (-s) := by
            rw [div_mul_eq_div_div, div_self hexp_L_pos.ne', one_div, ← Real.exp_neg]
    let bad_Z : Set Ω := {ω | a < RandomMultiplicative.criticalEnergy μ f
      ((stoppedCutoffNat μ f N₀ N_J a ω : ℕ) : ℝ) ω}
    let bad_win : Set Ω := ⋃ I ∈ ℐ, {ω | T < ∑ j ∈ I, U_stop_fn j ω}
    have htarget_sub : {ω | C_win * a * ((L : ℝ) + Real.log (ℐ.card : ℝ) + s) <
        ℐ.sup' hℐ_ne (fun I ↦ ∑ j ∈ I, layerMaxEnergy f (y (j - 1)) (y j) ω)} ⊆
        bad_Z ∪ bad_win := by
      intro ω hω
      by_cases hgood : ∀ M ∈ Finset.Icc N₀ N_J,
          RandomMultiplicative.criticalEnergy μ f (M : ℝ) ω ≤ a
      · right
        have hlt_sup : T < ℐ.sup' hℐ_ne
            (fun I ↦ ∑ j ∈ I, layerMaxEnergy f (y (j - 1)) (y j) ω) :=
          hT_le_thr.trans_lt hω
        obtain ⟨I, hI_mem, hlt_I⟩ := (Finset.lt_sup'_iff hℐ_ne).mp hlt_sup
        refine Set.mem_biUnion hI_mem ?_
        have hsum_eq : (∑ j ∈ I, U_stop_fn j ω) =
            ∑ j ∈ I, layerMaxEnergy f (y (j - 1)) (y j) ω := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_Icc : j ∈ Finset.Icc 1 J := (hℐ I hI_mem).1 hj
          have hjJ : j ≤ J := (Finset.mem_Icc.mp hj_Icc).2
          have hmin_eq : min j J = j := Nat.min_eq_left hjJ
          have hy_prev1 : 1 ≤ y (j - 1) := by
            have hy0_prev : y 0 ≤ y (j - 1) :=
              hymono (Nat.zero_le J) (show j - 1 ≤ J by omega) (Nat.zero_le _)
            linarith
          have hy_step : y (j - 1) ≤ y j :=
            hymono (show j - 1 ≤ J by omega) hjJ (Nat.sub_le j 1)
          have hU1_le : ⌊y j⌋₊ ≤ N_J := Nat.floor_mono (hymono hjJ le_rfl hjJ)
          have hfn_eq : U_stop_fn j ω =
              stoppedLayerEnergy μ f N₀ N_J ⌊y (j - 1)⌋₊ ⌊y j⌋₊
                (Nat.floor_mono hy_step) (y j) a ω := by
            dsimp only [U_stop_fn]; congr 1 <;> simp [hmin_eq]
          rw [hfn_eq]
          exact stoppedLayerEnergy_eq_on_good hf hN (Nat.floor_mono hy_step) hU1_le
            hy_prev1 hy_step rfl rfl a hgood
        change T < ∑ j ∈ I, U_stop_fn j ω
        rwa [hsum_eq]
      · left
        exact gt_stopped_criticalEnergy_of_not_good μ f a hgood
    have hbiUnion_le : ∀ (S : Finset (Finset ℕ)) (B : Finset ℕ → Set Ω),
        μ.real (⋃ I ∈ S, B I) ≤ ∑ I ∈ S, μ.real (B I) := by
      intro S B
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert I₀ t hI₀ ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hI₀]
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
    have hbad_win_le : μ.real bad_win ≤ Real.exp (-s) := by
      calc μ.real bad_win
          ≤ ∑ I ∈ ℐ, μ.real {ω | T < ∑ j ∈ I, U_stop_fn j ω} := hbiUnion_le ℐ _
        _ ≤ ∑ _I ∈ ℐ, (Real.exp (-s) / (ℐ.card : ℝ)) := Finset.sum_le_sum hI_tail
        _ = (ℐ.card : ℝ) * (Real.exp (-s) / (ℐ.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = Real.exp (-s) := mul_div_cancel₀ _ hcard_pos.ne'
    have hbad_Z_le := stopped_criticalEnergy_tail_le hf hN₀2 hN hy0 rfl hq0 hq1 ha
    calc μ.real {ω | C_win * a * ((L : ℝ) + Real.log (ℐ.card : ℝ) + s) <
            ℐ.sup' hℐ_ne (fun I ↦ ∑ j ∈ I, layerMaxEnergy f (y (j - 1)) (y j) ω)}
        ≤ μ.real (bad_Z ∪ bad_win) := measureReal_mono htarget_sub
      _ ≤ μ.real bad_Z + μ.real bad_win := measureReal_union_le _ _
      _ ≤ a ^ (-q) * (∫ ω, (RandomMultiplicative.criticalEnergy μ f (y 0) ω) ^ q ∂μ) +
            Real.exp (-s) := add_le_add hbad_Z_le hbad_win_le

/-- **Stopped consecutive-window estimate (Lemma 4.1, `main.tex:1055-1068`).**
There exists an absolute constant `C > 0` such that for every Steinhaus or Rademacher RMF `f`,
every `2 ≤ y_0 < ⋯ < y_J`, every nonempty deterministic family `ℐ` of intervals in `{1, ..., J}`
each containing at most `L ≥ 1` indices, and every `0 < q < 1`, `a > 0`, and `s ≥ 0`,
`μ.real {ω | C * a * (L + log |ℐ| + s) < max_{I ∈ ℐ} ∑_{j ∈ I} 𝓤_j(ω)}`
`≤ a^{-q} 𝔼[Z_{y_0}^q] + exp(-s)`. -/
theorem lemma_windows :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ},
        RandomMultiplicative.IsRandomMultiplicative μ f →
        ∀ {J L : ℕ} {y : ℕ → ℝ} {ℐ : Finset (Finset ℕ)}
          (hℐ_ne : ℐ.Nonempty) {q a s : ℝ},
          2 ≤ y 0 → (∀ j < J, y j < y (j + 1)) → 1 ≤ L →
          (∀ I ∈ ℐ, (∃ u v : ℕ, I = Finset.Icc u v) ∧ I ⊆ Finset.Icc 1 J ∧ I.card ≤ L) →
          0 < q → q < 1 → 0 < a → 0 ≤ s →
          μ.real {ω | C * a * ((L : ℝ) + Real.log (ℐ.card : ℝ) + s) <
              ℐ.sup' hℐ_ne (fun I ↦ ∑ j ∈ I, layerMaxEnergy f (y (j - 1)) (y j) ω)} ≤
            a ^ (-q) * (∫ ω, (RandomMultiplicative.criticalEnergy μ f (y 0) ω) ^ q ∂μ) +
              Real.exp (-s) := by
  obtain ⟨C, hC, hwin⟩ := lemma_windows_finset
  exact ⟨C, hC, fun {Ω} _ {μ f} hf {J L y ℐ} hℐ_ne {q a s} hy0 hys hL1 hℐ hq0 hq1 ha hs ↦
    hwin hf hℐ_ne hy0 hys hL1 (fun I hI ↦ (hℐ I hI).2) hq0 hq1 ha hs⟩

end Papers.arxiv_2608_21354

end
