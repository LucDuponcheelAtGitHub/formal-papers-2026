module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Muon Converges under
   Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization", arXiv:2603.15059
   (v2), https://arxiv.org/abs/2603.15059. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2603_15059.MuonDescent
public import Papers.arxiv_2603_15059.StepSizeSchedules

/-!
# Muon Optimizer with Momentum: Almost Sure Convergence and Convergence Rates (`arXiv:2603.15059v2`)

Formalizes the almost sure stationarity convergence, Cesàro upper and lower convergence rate bounds,
and polynomial step-size rate analysis for the Muon optimizer with momentum $\beta \in [0, 1)$ from
Section 1.3.3 (`L144–169`) and Section 5.2–5.3 (`L1236–1337`) of Hideaki Iiduka's *"Muon Converges
under Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization"*
(`arXiv:2603.15059v2`) under standard Lean axioms:

- **Almost sure convergence (`\label{thm:muon_convergence}`, `L1239–1259`)**: proves via the
  Robbins–Siegmund theorem (`MeasureTheory.IsAlmostSupermartingale`) along `pastFiltration ℱ`
  (`muon_isAlmostSupermartingale`, `muon_almost_sure_convergence`) that under
  `\eqref{muon_condition}`, `∑ η_t ‖∇f(W_t)‖_F < ∞`, `f(W_t) - f^\star` converges to a finite
  nonnegative limit, and `liminf_{t → ∞} ‖∇f(W_t)‖_F = 0` almost surely (in both `ℝ≥0∞` and
  bounded/cobounded-guarded `ℝ`, together with an explicit vanishing gradient subsequence).
- **Upper convergence bounds and `O(1 / T^{1 - a})` rate
  (`\label{thm:muon_convergence_rate_upper}`, `L144–169`, `L1265–1321`)**:
  proves the finite-horizon and Cesàro upper bounds from both `M_{-1}` and `𝔼[‖M_0 - ∇f(W_0)‖]`
  with the sharp `2 ^ (2 / p)` noise constant (`muon_weighted_sum_grad_norm_le`,
  `muon_cesaro_grad_norm_upper_bound`, `muon_cesaro_grad_norm_upper_bound_of_M0`), convergence of
  the Cesàro mean to `0` (`muon_cesaro_grad_norm_tendsto_zero`), the polynomial step-size
  `O(1 / T^{1 - a})` Cesàro and best-iterate rate under geometric batch growth
  (`muon_polynomial_step_rate`), and the strict rate-exponent improvement `(1 - a) / 2 < 1 - a`
  over mini-batch SGD (`muon_rate_exponent_gt_sgd`).
- **Lower convergence bound (`\label{thm:muon_convergence_rate_lower}`, `L1326–1336`)**: proves
  both the finite-horizon expected objective-gap lower bound and the infimal `C₆` Cesàro lower
  bound (`muon_cesaro_grad_norm_lower_bound`) under `LocalConvexDescentAssumption`.

## Main declarations

- `muon_isAlmostSupermartingale`, `muon_almost_sure_convergence`
- `muon_weighted_sum_grad_norm_le`, `muon_cesaro_grad_norm_upper_bound`,
  `muon_cesaro_grad_norm_upper_bound_of_M0`, `muon_cesaro_grad_norm_tendsto_zero`,
  `muon_polynomial_step_rate`, `muon_rate_exponent_gt_sgd`
- `muon_cesaro_grad_norm_lower_bound`

## Source correspondence

- `\label{sec:1.3.3}` (`L144–169`), `\label{thm:muon_convergence}` (`L1239–1259`),
  `\eqref{muon_condition}`, `\label{thm:muon_convergence_rate_upper}` (`L1265–1321`), and
  `\label{thm:muon_convergence_rate_lower}` (`L1326–1336`) in
  `iiduka2026_v1.tex` (`arXiv:2603.15059v2`).

## Formalization Notes

- In `\label{thm:muon_convergence_rate_upper}` (`L1284–1286`), unrolling from random `M_0` takes
  the expectation `𝔼[‖M_0 - ∇f(W_0)‖_F]` (or deterministic `‖M_{-1} - ∇f(W_0)‖_F` with
  `β ^ (t + 1)`), and `2 * 2 ^ ((2 - p) / p)` simplifies to `2 ^ (2 / p)` rather than
  `2 ^ ((3 - p) / p)`. In `\label{thm:muon_convergence_rate_lower}` (`L1335`), `t = t₂` belongs to
  `{t | t ≥ t₂}`, forcing `C₆ = 0` under `C₆ ≥ 0`; both the explicit telescoping gap lower bound
  and the `C₆` bound are proved below (see `README.md#formalization-notes` and
  `Papers/arxiv_2603_15059/Counterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Frobenius Papers.arxiv_2603_15059

/-! ### Almost sure convergence via Robbins–Siegmund -/

section AlmostSureConvergence

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n]
variable {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

/-- Along `pastFiltration ℱ`, the shifted risk `erm f (W t ·) - avgLowerBound fStar`, zero
growth `0`, gradient dissipation `η t * ‖ermGrad grad (W t ·)‖`, and conditional momentum/curvature
perturbation form a Robbins–Siegmund `IsAlmostSupermartingale` quadruple. -/
theorem muon_isAlmostSupermartingale {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) :
    IsAlmostSupermartingale
      (fun t ω ↦ erm f (W t ω) - avgLowerBound fStar)
      0
      (fun t ω ↦ η t * ‖ermGrad grad (W t ω)‖)
      (fun t ω ↦ 2 * Real.sqrt (Fintype.card n) * η t *
          μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω +
        avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν))
      (pastFiltration ℱ) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  rw [MeasureTheory.isAlmostSupermartingale_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact ((hA.continuous_erm.measurable.comp (hP.measurable_W_past t)).stronglyMeasurable).sub
      stronglyMeasurable_const
  · intro _; exact stronglyMeasurable_const
  · intro t
    exact (stronglyMeasurable_of_measurable_matrix
      (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past t))).norm.const_mul (η t)
  · intro t
    exact (stronglyMeasurable_condExp.const_mul _).add stronglyMeasurable_const
  · intro t
    exact (muon_integrable_erm hA hP hη hO hW t).sub (integrable_const _)
  · intro t
    exact ae_of_all μ fun ω ↦ sub_nonneg.mpr (hA.avgLowerBound_le (W t ω))
  · intro _; exact EventuallyLE.rfl
  · intro t
    exact ae_of_all μ fun ω ↦ mul_nonneg (hη t).le (norm_nonneg _)
  · intro t
    have h1ν : 0 < 1 + ν := by linarith [hA.nu_pos]
    have hL : 0 ≤ avgHolderConst L := hA.avgHolderConst_pos.le
    have hc_nn : 0 ≤ avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) *
        (η t) ^ (1 + ν) / (1 + ν) :=
      div_nonneg (mul_nonneg (mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg (hη t).le _)) h1ν.le
    have hcond_nn : 0 ≤ᵐ[μ] μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] :=
      condExp_nonneg (ae_of_all μ fun _ ↦ norm_nonneg _)
    filter_upwards [hcond_nn] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    have hmul : 0 ≤ 2 * Real.sqrt (Fintype.card n) * η t *
        μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω :=
      mul_nonneg (mul_nonneg (by positivity) (hη t).le) hω
    linarith
  · intro t
    simp only [pastFiltration_apply]
    have _ : IsFiniteMeasure (μ.trim (pastSigma_le ℱ t)) := isFiniteMeasure_trim (pastSigma_le ℱ t)
    have hcongr : μ[fun ω ↦ erm f (W (t + 1) ω) - avgLowerBound fStar | pastSigma ℱ t] =ᵐ[μ]
        μ[(fun ω ↦ erm f (W (t + 1) ω)) - fun _ ↦ avgLowerBound fStar | pastSigma ℱ t] :=
      condExp_congr_ae (ae_of_all μ fun _ ↦ rfl)
    have hsub := condExp_sub (muon_integrable_erm hA hP hη hO hW (t + 1))
      (integrable_const (avgLowerBound fStar)) (pastSigma ℱ t)
    have hconst := condExp_const (pastSigma_le ℱ t) (avgLowerBound fStar) (μ := μ)
    have hdesc := muon_condExp_erm_succ_le hA hP hcard hη hM hO hW t
    filter_upwards [hcongr, hsub, hdesc] with ω hω_c hω_sub hω_desc
    rw [hω_c, hω_sub, Pi.sub_apply, hconst]
    simp only [Pi.zero_apply, add_zero, one_mul]
    linarith

/-- Almost sure stationarity convergence of Muon with momentum `β ∈ [0, 1)`: under the five series
conditions on step sizes `η_t` and batch sizes `b_t`, almost surely `∑ η_t ‖∇f(W_t)‖ < ∞`,
`f(W_t) - f^\star` converges to a finite nonnegative limit, `liminf ‖∇f(W_t)‖ = 0` (both in
`ℝ≥0∞` and bounded/cobounded-guarded in `ℝ`), and a subsequence of `∇f(W_t)` converges to `0`. -/
theorem muon_almost_sure_convergence {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    (hη_div : ¬ Summable η)
    (hsum_eta_rpow : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hsum_eta_beta : Summable (fun t ↦ η t * β ^ t))
    (hsum_double_eta : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν))
    (hsum_double_batch : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) :
    ∀ᵐ ω ∂μ,
      Summable (fun t ↦ η t * ‖ermGrad grad (W t ω)‖) ∧
        (∃ v ≥ 0, Tendsto (fun t ↦ erm f (W t ω) - avgLowerBound fStar) atTop (𝓝 v)) ∧
        Filter.liminf (fun t ↦ ENNReal.ofReal ‖ermGrad grad (W t ω)‖) atTop = 0 ∧
        (Filter.IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖ermGrad grad (W t ω)‖) ∧
          Filter.IsBoundedUnder (· ≥ ·) atTop (fun t ↦ ‖ermGrad grad (W t ω)‖) ∧
          Filter.liminf (fun t ↦ ‖ermGrad grad (W t ω)‖) atTop = 0) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ ermGrad grad (W (φ k) ω)) atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
  have hp_pos : 0 < p := zero_lt_one.trans (hP.coord_assum 0).one_lt_p
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hasm := muon_isAlmostSupermartingale hA hP hcard hη hM hO hW
  let ξ_err : ℕ → Ω → ℝ := fun t ω ↦
    2 * Real.sqrt (Fintype.card n) * η t *
      μ[fun ω' ↦ ‖M t ω' - ermGrad grad (W t ω')‖ | pastSigma ℱ t] ω +
    avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν)
  have hξ_int : ∀ t : ℕ, Integrable (ξ_err t) μ := fun t ↦
    (integrable_condExp.const_mul _).add (integrable_const _)
  have hpow2 : (2 : ℝ) * (2 : ℝ) ^ ((2 - p) / p) = (2 : ℝ) ^ (2 / p) := by
    have h1 : (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((2 - p) / p) = (2 : ℝ) ^ (2 / p) := by
      rw [← Real.rpow_add zero_lt_two]; congr 1; field_simp [hp_pos.ne']; ring
    simpa only [Real.rpow_one] using h1
  have hcard_pow : Real.sqrt (Fintype.card n) * (Fintype.card n : ℝ) ^ (ν / 2) =
      (Fintype.card n : ℝ) ^ ((1 + ν) / 2) := by
    rcases Nat.eq_zero_or_pos (Fintype.card n) with hzero | hpos
    · rw [hzero, Nat.cast_zero, Real.sqrt_zero, zero_mul,
        Real.zero_rpow (by linarith : (1 + ν) / 2 ≠ 0)]
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr hpos)]; congr 1; ring
  have hξ_sum : Summable (fun t ↦ ∫ ω, ξ_err t ω ∂μ) := by
    let maj : ℕ → ℝ := fun t ↦
      (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)) * (η t) ^ (1 + ν) +
      (2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖ * β) * (η t * β ^ t) +
      (2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2)) *
        (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
      ((2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ) *
        (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))
    have hmaj_sum : Summable maj :=
      (((hsum_eta_rpow.mul_left _).add (hsum_eta_beta.mul_left _)).add
        (hsum_double_eta.mul_left _)).add (hsum_double_batch.mul_left _)
    refine Summable.of_nonneg_of_le
      (fun t ↦ integral_nonneg_of_ae (hasm.ae_nonneg_ξ t))
      (fun t ↦ ?_) hmaj_sum
    have hint_eq : ∫ ω, ξ_err t ω ∂μ =
        2 * Real.sqrt (Fintype.card n) * η t *
          (∫ ω, ‖M t ω - ermGrad grad (W t ω)‖ ∂μ) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) := by
      dsimp only [ξ_err]
      rw [integral_add (integrable_condExp.const_mul _) (integrable_const _),
        integral_const_mul, integral_condExp (pastSigma_le ℱ t),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hint_eq]
    have herr := mul_le_mul_of_nonneg_left
      (muon_integral_momentum_error_le hA hP hW₀ hβ₀ hβ₁ hη hM hO hW t)
      (mul_nonneg (by positivity) (hη t).le : 0 ≤ 2 * Real.sqrt (Fintype.card n) * η t)
    have halg : 2 * Real.sqrt (Fintype.card n) * η t *
        (β ^ (t + 1) * ‖M_neg1 - ermGrad grad W₀‖ +
          avgHolderConst L * (Fintype.card n : ℝ) ^ (ν / 2) *
            (∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
          (1 - β) * (2 : ℝ) ^ ((2 - p) / p) * σ *
            (∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) +
        avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) =
        maj t := by
      dsimp only [maj]
      rw [← hcard_pow, ← hpow2, pow_succ]
      ring
    linarith
  have hrs := hasm.ae_summable_and_exists_tendsto_of_summable_integral
    (fun _ ↦ integrable_zero _ _ _) hξ_int
    (by simp) hξ_sum
  filter_upwards [hrs.2.2.1, hrs.2.2.2] with ω hD_sum hV_lim
  obtain ⟨h_enn, h_real, h_sub⟩ :=
    liminf_and_subseq_norm_zero_of_summable_mul hη hη_div hD_sum
  exact ⟨hD_sum, hV_lim, h_enn, h_real, h_sub⟩

end AlmostSureConvergence

/-! ### Cesàro upper convergence bounds and polynomial step-size rate -/

section ConvergenceRateUpper

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n]
variable {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

/-- Finite-horizon weighted gradient-norm sum upper bound for Muon unrolled from `M_{-1}`:
bounds `∑_{t=0}^{T-1} η_t 𝔼[‖∇f(W_t)‖]` before passing to infinite series. -/
theorem muon_weighted_sum_grad_norm_le {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω) (T : ℕ) :
    ∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
      (erm f W₀ - avgLowerBound fStar) +
        (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)) *
          (∑ t ∈ Finset.range T, (η t) ^ (1 + ν)) +
        (2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖) *
          (∑ t ∈ Finset.range T, η t * β ^ (t + 1)) +
        (2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2)) *
          (∑ t ∈ Finset.range T, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        ((2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ) *
          (∑ t ∈ Finset.range T,
            η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  let C₂ : ℝ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
  let C₃ : ℝ := 2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖
  let C₄ : ℝ := 2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2)
  let C₅ : ℝ := (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ
  have hstep : ∀ t : ℕ, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
      ((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) +
        C₂ * (η t) ^ (1 + ν) + C₃ * (η t * β ^ (t + 1)) +
        C₄ * (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        C₅ * (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) :=
    fun t ↦ by
      have h := muon_descent_integral_le hA hP hcard hW₀ hβ₀ hβ₁ hη hM hO hW t
      have hc2 : C₂ * (η t) ^ (1 + ν) =
          avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) := by
        dsimp only [C₂]; ring
      dsimp only [C₃, C₄, C₅]; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele : ∑ t ∈ Finset.range T,
      ((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) =
      (∫ ω, erm f (W 0 ω) ∂μ) - (∫ ω, erm f (W T ω) ∂μ) :=
    Finset.sum_range_sub' (fun t ↦ ∫ ω, erm f (W t ω) ∂μ) T
  have hW0_int : (∫ ω, erm f (W 0 ω) ∂μ) = erm f W₀ := by
    have heq : (fun ω ↦ erm f (W 0 ω)) = fun _ ↦ erm f W₀ := funext fun ω ↦ by rw [hW₀ ω]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hWT_low : avgLowerBound fStar ≤ ∫ ω, erm f (W T ω) ∂μ := by
    have h1 := integral_mono (integrable_const (avgLowerBound fStar))
      (muon_integrable_erm hA hP hη hO hW T) (fun ω ↦ hA.avgLowerBound_le (W T ω))
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  rw [htele, hW0_int] at hsum
  dsimp only [C₂, C₃, C₄, C₅] at hsum
  linarith

/-- Cesàro upper convergence bound for Muon unrolled from `M_{-1}` (`1 ≤ T`), proving both the
tight `∑' t, η_t β^(t + 1)` bound and its majorant `∑' t, η_t β^t` with the sharp `2 ^ (2 / p)`
noise constant `C₅`. -/
theorem muon_cesaro_grad_norm_upper_bound {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    (hsum_eta_rpow : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hsum_eta_beta : Summable (fun t ↦ η t * β ^ t))
    (hsum_double_eta : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν))
    (hsum_double_batch : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)))
    {T : ℕ} (hT : 1 ≤ T) :
    let Sη := ∑ t ∈ Finset.range T, η t
    let C₁ := erm f W₀ - avgLowerBound fStar
    let C₂ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
    let C₃ := 2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖
    let C₄ := 2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2)
    let C₅ := (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ
    0 < Sη ∧
      (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) / Sη ≤
        C₁ / Sη + (C₂ / Sη) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
          (C₃ / Sη) * (∑' t : ℕ, η t * β ^ (t + 1)) +
          (C₄ / Sη) * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
          (C₅ / Sη) *
            (∑' t : ℕ,
              η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) ∧
      (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) / Sη ≤
        C₁ / Sη + (C₂ / Sη) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
          (C₃ / Sη) * (∑' t : ℕ, η t * β ^ t) +
          (C₄ / Sη) * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
          (C₅ / Sη) *
            (∑' t : ℕ,
              η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  intro Sη C₁ C₂ C₃ C₄ C₅
  have hSη_pos : 0 < Sη :=
    Finset.sum_pos (fun t _ ↦ hη t) (Finset.nonempty_range_iff.mpr (by omega))
  have h1ν : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hσ_nn : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
  have hC2_nn : 0 ≤ C₂ :=
    div_nonneg (mul_nonneg hA.avgHolderConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h1ν.le
  have hC3_nn : 0 ≤ C₃ := by positivity
  have hC4_nn : 0 ≤ C₄ := mul_nonneg (mul_nonneg zero_le_two hA.avgHolderConst_pos.le)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hC5_nn : 0 ≤ C₅ := by positivity
  have hsum_beta_succ : Summable (fun t ↦ η t * β ^ (t + 1)) :=
    Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hη t).le (pow_nonneg hβ₀ _))
      (fun t ↦ mul_le_mul_of_nonneg_left
        (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hβ₀ t) hβ₁.le) (hη t).le)
      hsum_eta_beta
  have hs1 : ∑ t ∈ Finset.range T, (η t) ^ (1 + ν) ≤ ∑' t : ℕ, (η t) ^ (1 + ν) :=
    hsum_eta_rpow.sum_le_tsum (Finset.range T) fun t _ ↦ Real.rpow_nonneg (hη t).le _
  have hs2 : ∑ t ∈ Finset.range T, η t * β ^ (t + 1) ≤ ∑' t : ℕ, η t * β ^ (t + 1) :=
    hsum_beta_succ.sum_le_tsum (Finset.range T) fun t _ ↦ mul_nonneg (hη t).le (pow_nonneg hβ₀ _)
  have hs2_maj : ∑' t : ℕ, η t * β ^ (t + 1) ≤ ∑' t : ℕ, η t * β ^ t :=
    hsum_beta_succ.tsum_le_tsum
      (fun t ↦ mul_le_mul_of_nonneg_left
        (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hβ₀ t) hβ₁.le) (hη t).le)
      hsum_eta_beta
  have hs3 : ∑ t ∈ Finset.range T, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν ≤
      ∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν :=
    hsum_double_eta.sum_le_tsum (Finset.range T) fun t _ ↦
      mul_nonneg (hη t).le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (pow_nonneg hβ₀ i) (Real.rpow_nonneg (hη _).le _))
  have hs4 : ∑ t ∈ Finset.range T,
        η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p) ≤
      ∑' t : ℕ, η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p) :=
    hsum_double_batch.sum_le_tsum (Finset.range T) fun t _ ↦
      mul_nonneg (hη t).le (Finset.sum_nonneg fun i _ ↦
        div_nonneg (pow_nonneg hβ₀ i) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hfin := muon_weighted_sum_grad_norm_le hA hP hcard hW₀ hβ₀ hβ₁ hη hM hO hW T
  have hnum1 : ∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
      C₁ + C₂ * (∑' t : ℕ, (η t) ^ (1 + ν)) + C₃ * (∑' t : ℕ, η t * β ^ (t + 1)) +
        C₄ * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        C₅ * (∑' t : ℕ,
          η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    have m1 := mul_le_mul_of_nonneg_left hs1 hC2_nn
    have m2 := mul_le_mul_of_nonneg_left hs2 hC3_nn
    have m3 := mul_le_mul_of_nonneg_left hs3 hC4_nn
    have m4 := mul_le_mul_of_nonneg_left hs4 hC5_nn
    dsimp only [C₁, C₂, C₃, C₄, C₅] at m1 m2 m3 m4 ⊢
    linarith
  have hdiv1 : (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) / Sη ≤
      C₁ / Sη + (C₂ / Sη) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
        (C₃ / Sη) * (∑' t : ℕ, η t * β ^ (t + 1)) +
        (C₄ / Sη) * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (C₅ / Sη) * (∑' t : ℕ,
          η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    refine (div_le_div_of_nonneg_right hnum1 hSη_pos.le).trans_eq ?_
    ring
  have hdiv2 : (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) / Sη ≤
      C₁ / Sη + (C₂ / Sη) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
        (C₃ / Sη) * (∑' t : ℕ, η t * β ^ t) +
        (C₄ / Sη) * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (C₅ / Sη) * (∑' t : ℕ,
          η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    have hm := mul_le_mul_of_nonneg_left hs2_maj (div_nonneg hC3_nn hSη_pos.le)
    linarith
  exact ⟨hSη_pos, hdiv1, hdiv2⟩

/-- Cesàro upper convergence bound for Muon unrolled from `𝔼[‖M_0 - ∇f(W_0)‖]` (`1 ≤ T`), with
`C₃' = 2 √n 𝔼[‖M_0 - ∇f(W_0)‖]` and `C₅ = 2^(2 / p) (1 - β) √n σ`. -/
theorem muon_cesaro_grad_norm_upper_bound_of_M0 {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {W₀ M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hW₀ : ∀ ω : Ω, W 0 ω = W₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    (hsum_eta_rpow : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hsum_eta_beta : Summable (fun t ↦ η t * β ^ t))
    (hsum_double_eta : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν))
    (hsum_double_batch : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)))
    {T : ℕ} (hT : 1 ≤ T) :
    let Sη := ∑ t ∈ Finset.range T, η t
    let C₁ := erm f W₀ - avgLowerBound fStar
    let C₂ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
    let C₃' := 2 * Real.sqrt (Fintype.card n) * (∫ ω, ‖M 0 ω - ermGrad grad W₀‖ ∂μ)
    let C₄ := 2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2)
    let C₅ := (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ
    (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) / Sη ≤
      C₁ / Sη + (C₂ / Sη) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
        (C₃' / Sη) * (∑' t : ℕ, η t * β ^ t) +
        (C₄ / Sη) * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        (C₅ / Sη) *
          (∑' t : ℕ,
            η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  intro Sη C₁ C₂ C₃' C₄ C₅
  have hSη_pos : 0 < Sη :=
    Finset.sum_pos (fun t _ ↦ hη t) (Finset.nonempty_range_iff.mpr (by omega))
  have h1ν : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hσ_nn : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
  have hC2_nn : 0 ≤ C₂ :=
    div_nonneg (mul_nonneg hA.avgHolderConst_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h1ν.le
  have hC3_nn : 0 ≤ C₃' := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hC4_nn : 0 ≤ C₄ := mul_nonneg (mul_nonneg zero_le_two hA.avgHolderConst_pos.le)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hC5_nn : 0 ≤ C₅ := by positivity
  have hstep : ∀ t : ℕ, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
      ((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) +
        C₂ * (η t) ^ (1 + ν) + C₃' * (η t * β ^ t) +
        C₄ * (η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        C₅ * (η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) :=
    fun t ↦ by
      have h := muon_descent_integral_le_of_M0 hA hP hcard hW₀ hβ₀ hβ₁ hη hM hO hW t
      have hc2 : C₂ * (η t) ^ (1 + ν) =
          avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) * (η t) ^ (1 + ν) / (1 + ν) := by
        dsimp only [C₂]; ring
      dsimp only [C₃', C₄, C₅]; linarith
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hstep t
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have htele : ∑ t ∈ Finset.range T,
      ((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) =
      (∫ ω, erm f (W 0 ω) ∂μ) - (∫ ω, erm f (W T ω) ∂μ) :=
    Finset.sum_range_sub' (fun t ↦ ∫ ω, erm f (W t ω) ∂μ) T
  have hW0_int : (∫ ω, erm f (W 0 ω) ∂μ) = erm f W₀ := by
    have heq : (fun ω ↦ erm f (W 0 ω)) = fun _ ↦ erm f W₀ := funext fun ω ↦ by rw [hW₀ ω]
    rw [heq, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hWT_low : avgLowerBound fStar ≤ ∫ ω, erm f (W T ω) ∂μ := by
    have h1 := integral_mono (integrable_const (avgLowerBound fStar))
      (muon_integrable_erm hA hP hη hO hW T) (fun ω ↦ hA.avgLowerBound_le (W T ω))
    rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  rw [htele, hW0_int] at hsum
  have hs1 := mul_le_mul_of_nonneg_left
    (hsum_eta_rpow.sum_le_tsum (Finset.range T) fun t _ ↦ Real.rpow_nonneg (hη t).le _) hC2_nn
  have hs2 := mul_le_mul_of_nonneg_left
    (hsum_eta_beta.sum_le_tsum (Finset.range T) fun t _ ↦ mul_nonneg (hη t).le (pow_nonneg hβ₀ _))
    hC3_nn
  have hs3 := mul_le_mul_of_nonneg_left
    (hsum_double_eta.sum_le_tsum (Finset.range T) fun t _ ↦
      mul_nonneg (hη t).le (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (pow_nonneg hβ₀ i) (Real.rpow_nonneg (hη _).le _))) hC4_nn
  have hs4 := mul_le_mul_of_nonneg_left
    (hsum_double_batch.sum_le_tsum (Finset.range T) fun t _ ↦
      mul_nonneg (hη t).le (Finset.sum_nonneg fun i _ ↦
        div_nonneg (pow_nonneg hβ₀ i) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hC5_nn
  have hnum : ∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤
      C₁ + C₂ * (∑' t : ℕ, (η t) ^ (1 + ν)) + C₃' * (∑' t : ℕ, η t * β ^ t) +
        C₄ * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
        C₅ * (∑' t : ℕ,
          η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    dsimp only [C₁] at *; linarith
  refine (div_le_div_of_nonneg_right hnum hSη_pos.le).trans_eq ?_
  ring

/-- Under all five series conditions (including `¬ Summable η`), the Cesàro mean of the expected
gradient norm `(∑_{t=0}^{T-1} η_t 𝔼[‖∇f(W_t)‖]) / (∑_{t=0}^{T-1} η_t)` converges to `0` as
`T → ∞`. -/
theorem muon_cesaro_grad_norm_tendsto_zero {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β : ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hη : ∀ t : ℕ, 0 < η t)
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    (hη_div : ¬ Summable η)
    (hsum_eta_rpow : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hsum_eta_beta : Summable (fun t ↦ η t * β ^ t))
    (hsum_double_eta : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν))
    (hsum_double_batch : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))) :
    Tendsto (fun T : ℕ ↦
      (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) /
        (∑ t ∈ Finset.range T, η t)) atTop (𝓝 0) := by
  obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
  let K_tot : ℝ := (erm f W₀ - avgLowerBound fStar) +
    (avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)) *
      (∑' t : ℕ, (η t) ^ (1 + ν)) +
    (2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖) *
      (∑' t : ℕ, η t * β ^ t) +
    (2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2)) *
      (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
    ((2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ) *
      (∑' t : ℕ, η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p))
  have hS_atTop : Tendsto (fun T : ℕ ↦ ∑ t ∈ Finset.range T, η t) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    by_contra hno
    push Not at hno
    have hbdd : ∀ T : ℕ, ∑ t ∈ Finset.range T, η t ≤ B := fun T ↦ by
      obtain ⟨T', hTT', hlt⟩ := hno T
      have hmono : ∑ t ∈ Finset.range T, η t ≤ ∑ t ∈ Finset.range T', η t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hTT') fun t _ _ ↦ (hη t).le
      exact hmono.trans hlt.le
    exact hη_div (summable_of_sum_range_le (fun t ↦ (hη t).le) hbdd)
  have hmaj_tend : Tendsto (fun T : ℕ ↦ K_tot / ∑ t ∈ Finset.range T, η t) atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := K_tot)).mul (tendsto_inv_atTop_zero.comp hS_atTop)
    rw [mul_zero] at hmul
    exact hmul.congr fun T ↦ by simp [Function.comp_apply, div_eq_mul_inv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_tend
    (Eventually.of_forall fun T ↦ div_nonneg
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hη t).le (integral_nonneg fun _ ↦ norm_nonneg _))
      (Finset.sum_nonneg fun t _ ↦ (hη t).le)) ?_
  rw [eventually_atTop]
  refine ⟨1, fun T hT ↦ ?_⟩
  have hup := (muon_cesaro_grad_norm_upper_bound hA hP hcard hW₀ hβ₀ hβ₁ hη hM hO hW
    hsum_eta_rpow hsum_eta_beta hsum_double_eta hsum_double_batch hT).2.2
  refine hup.trans_eq ?_
  dsimp only [K_tot]; ring

/-- Polynomial step-size `O(1 / T^{1 - a})` rate for Muon with momentum `β ∈ [0, 1)` under
`η_t = η₀ / (t + 1)^a` (`a ∈ (0, 1)`, `1 < (1 + ν) * a`) and geometric batch growth
`(b₀ : ℝ) * δ ^ t ≤ b t` (`1 ≤ b₀`, `1 < δ`): there exists `C > 0` such that for all `T ≥ 1`,
both the Cesàro mean and `min_{0 ≤ t < T} 𝔼[‖∇f(W_t)‖]` are at most `C / T^{1 - a}`. -/
theorem muon_polynomial_step_rate {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {M_neg1 : Matrix m n ℝ} {β η₀ a δ : ℝ} {b₀ : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hcard : Fintype.card n ≤ Fintype.card m)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (hη₀ : 0 < η₀) (ha₀ : 0 < a) (ha₁ : a < 1) (hc : 1 < (1 + ν) * a)
    (hb₀ : 1 ≤ b₀) (hδ : 1 < δ) (hb_geom : ∀ t : ℕ, (b₀ : ℝ) * δ ^ t ≤ (b t : ℝ))
    (hM : ∀ (t : ℕ) (ω : Ω),
      M t ω = β • (if t = 0 then M_neg1 else M (t - 1) ω) +
        (1 - β) • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - (η₀ / (t + 1 : ℝ) ^ a) • O t ω) :
    ∃ C > 0, ∀ T ≥ 1,
      (∑ t ∈ Finset.range T,
          (η₀ / (t + 1 : ℝ) ^ a) * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) /
        (∑ t ∈ Finset.range T, (η₀ / (t + 1 : ℝ) ^ a)) ≤ C / (T : ℝ) ^ (1 - a) ∧
      ∃ t ∈ Finset.range T, (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤ C / (T : ℝ) ^ (1 - a) := by
  obtain ⟨W₀, hW₀⟩ := hP.W_zero_const
  let η : ℕ → ℝ := fun t ↦ η₀ / (t + 1 : ℝ) ^ a
  have hη : ∀ t : ℕ, 0 < η t := fun t ↦ div_pos hη₀ (Real.rpow_pos_of_pos (by positivity) a)
  have hp1 : 1 < p := (hP.coord_assum 0).one_lt_p
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hσ_nn : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁.le
  have hser := appendix_muon_series_conditions hη₀ ha₀.le ha₁.le hA.nu_pos.le hc hp1 hb₀ hδ hβ₀ hβ₁
  have hsum_batch : Summable
      (fun t ↦ η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (hη t).le (Finset.sum_nonneg fun i _ ↦
        div_nonneg (pow_nonneg hβ₀ i) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
      (fun t ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (hη t).le)
      hser.2.2.2.2
    have hb0_pos : 0 < (b₀ : ℝ) * δ ^ (t - i) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (zero_lt_one.trans hδ) _)
    have hq_nn : 0 ≤ (p - 1) / p := div_nonneg (sub_nonneg.mpr hp1.le) hp_pos.le
    exact div_le_div_of_nonneg_left (pow_nonneg hβ₀ i)
      (Real.rpow_pos_of_pos hb0_pos _)
      (Real.rpow_le_rpow hb0_pos.le (hb_geom (t - i)) hq_nn)
  let C₁ : ℝ := erm f W₀ - avgLowerBound fStar
  let C₂ : ℝ := avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2) / (1 + ν)
  let C₃ : ℝ := 2 * Real.sqrt (Fintype.card n) * ‖M_neg1 - ermGrad grad W₀‖
  let C₄ : ℝ := 2 * avgHolderConst L * (Fintype.card n : ℝ) ^ ((1 + ν) / 2)
  let C₅ : ℝ := (2 : ℝ) ^ (2 / p) * (1 - β) * Real.sqrt (Fintype.card n) * σ
  let K_num : ℝ := C₁ + C₂ * (∑' t : ℕ, (η t) ^ (1 + ν)) + C₃ * (∑' t : ℕ, η t * β ^ t) +
    C₄ * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
    C₅ * (∑' t : ℕ, η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) + 1
  have hK_pos : 0 < K_num := by
    have hC1_nn : 0 ≤ C₁ := sub_nonneg.mpr (hA.avgLowerBound_le W₀)
    have h1ν : 0 < 1 + ν := by linarith [hA.nu_pos]
    have h2_nn : 0 ≤ C₂ * (∑' t : ℕ, (η t) ^ (1 + ν)) :=
      mul_nonneg (div_nonneg (mul_nonneg hA.avgHolderConst_pos.le
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h1ν.le)
        (tsum_nonneg fun t ↦ Real.rpow_nonneg (hη t).le _)
    have h3_nn : 0 ≤ C₃ * (∑' t : ℕ, η t * β ^ t) :=
      mul_nonneg (by positivity) (tsum_nonneg fun t ↦ mul_nonneg (hη t).le (pow_nonneg hβ₀ _))
    have h4_nn : 0 ≤ C₄ * (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hA.avgHolderConst_pos.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (tsum_nonneg fun t ↦ mul_nonneg (hη t).le (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (pow_nonneg hβ₀ i) (Real.rpow_nonneg (hη _).le _)))
    have h5_nn : 0 ≤ C₅ * (∑' t : ℕ,
        η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) :=
      mul_nonneg (by positivity) (tsum_nonneg fun t ↦ mul_nonneg (hη t).le
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hβ₀ i)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    dsimp only [K_num]; linarith
  let c_den : ℝ := η₀ * (1 - (2 : ℝ) ^ (a - 1)) / (1 - a)
  have hc_den_pos : 0 < c_den := by
    have h2lt : (2 : ℝ) ^ (a - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    exact div_pos (mul_pos hη₀ (sub_pos.mpr h2lt)) (sub_pos.mpr ha₁)
  refine ⟨K_num / c_den, div_pos hK_pos hc_den_pos, fun T hT ↦ ?_⟩
  have hup := muon_cesaro_grad_norm_upper_bound hA hP hcard hW₀ hβ₀ hβ₁ hη hM hO hW
    hser.2.1 hser.2.2.1 hser.2.2.2.1 hsum_batch hT
  have hSη_pos : 0 < ∑ t ∈ Finset.range T, η t := hup.1
  have hT_rpow_pos : 0 < (T : ℝ) ^ (1 - a) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hden_ge : c_den * (T : ℝ) ^ (1 - a) ≤ ∑ t ∈ Finset.range T, η t :=
    appendix_sum_eta_ge_rpow_theta hη₀.le ha₀.le ha₁ hT
  have hcesaro : (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) /
      (∑ t ∈ Finset.range T, η t) ≤ (K_num / c_den) / (T : ℝ) ^ (1 - a) := by
    have h1 : (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) /
        (∑ t ∈ Finset.range T, η t) ≤ K_num / (∑ t ∈ Finset.range T, η t) := by
      have h1_eq : C₁ / (∑ t ∈ Finset.range T, η t) +
          (C₂ / ∑ t ∈ Finset.range T, η t) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
          (C₃ / ∑ t ∈ Finset.range T, η t) * (∑' t : ℕ, η t * β ^ t) +
          (C₄ / ∑ t ∈ Finset.range T, η t) *
            (∑' t : ℕ, η t * ∑ i ∈ Finset.Icc 1 t, β ^ i * (η (t - i)) ^ ν) +
          (C₅ / ∑ t ∈ Finset.range T, η t) *
            (∑' t : ℕ,
              η t * ∑ i ∈ Finset.range (t + 1), β ^ i / (b (t - i) : ℝ) ^ ((p - 1) / p)) =
          (K_num - 1) / (∑ t ∈ Finset.range T, η t) := by
        dsimp only [K_num]; ring
      refine hup.2.2.trans ?_
      dsimp only [C₁, C₂, C₃, C₄, C₅] at h1_eq ⊢
      rw [h1_eq]
      exact div_le_div_of_nonneg_right (by linarith) hSη_pos.le
    calc (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) /
          (∑ t ∈ Finset.range T, η t)
        ≤ K_num / (∑ t ∈ Finset.range T, η t) := h1
      _ ≤ K_num / (c_den * (T : ℝ) ^ (1 - a)) :=
          div_le_div_of_nonneg_left hK_pos.le (mul_pos hc_den_pos hT_rpow_pos) hden_ge
      _ = (K_num / c_den) / (T : ℝ) ^ (1 - a) := (div_div K_num c_den _).symm
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨t_min, ht_mem, ht_min⟩ :=
    Finset.exists_min_image (Finset.range T) (fun t ↦ ∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) hne
  have hmin_le : (∫ ω, ‖ermGrad grad (W t_min ω)‖ ∂μ) ≤
      (∑ t ∈ Finset.range T, η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) /
        (∑ t ∈ Finset.range T, η t) := by
    rw [le_div_iff₀ hSη_pos, Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (ht_min t ht) (hη t).le
  exact ⟨hcesaro, ⟨t_min, ht_mem, hmin_le.trans hcesaro⟩⟩

end ConvergenceRateUpper

section RateComparison

/-- Exponent comparison between Muon's `O(T^{-(1 - a)})` best-iterate rate and mini-batch SGD's
`O(T^{-(1 - a) / 2})` rate for `a < 1` and `2 ≤ T`: `(1 - a) / 2 < 1 - a` and
`(T : ℝ) ^ (-(1 - a)) < (T : ℝ) ^ (-((1 - a) / 2))`. -/
theorem muon_rate_exponent_gt_sgd {a : ℝ} (ha₁ : a < 1) {T : ℕ} (hT : 2 ≤ T) :
    (1 - a) / 2 < 1 - a ∧
      (T : ℝ) ^ (-(1 - a)) < (T : ℝ) ^ (-((1 - a) / 2)) := by
  have hexp : (1 - a) / 2 < 1 - a := half_lt_self (sub_pos.mpr ha₁)
  have h1T : (1 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 < T by omega)
  exact ⟨hexp, Real.rpow_lt_rpow_of_exponent_lt h1T (neg_lt_neg hexp)⟩

end RateComparison

/-! ### Local-convexity Cesàro lower bound -/

section ConvergenceRateLower

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
variable {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]

/-- Cesàro lower convergence bound for Muon under `HolderErmAssumption` and
`LocalConvexDescentAssumption`: for `1 ≤ T`, proves both the finite-horizon expected objective-gap
lower bound and `(∑_{t = t₂}^{T + t₂ - 1} η_t 𝔼[‖∇f(W_t)‖]) / (∑_{t = t₂}^{T + t₂ - 1} η_t) ≥
C₆ / (∑_{t = t₂}^{T + t₂ - 1} η_t)` with `C₆ ≥ 0`. -/
theorem muon_cesaro_grad_norm_lower_bound {N : ℕ} {ν : ℝ} {L : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {fStar : Fin N → ℝ} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {g : Ξ → Matrix m n ℝ → Matrix m n ℝ} {W M O : ℕ → Ω → Matrix m n ℝ}
    {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {η : ℕ → ℝ} {t₂ : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hL : LocalConvexDescentAssumption μ (erm f) W t₂)
    (hη : ∀ t : ℕ, 0 < η t)
    (hO : ∀ (t : ℕ) (ω : Ω),
      O t ω ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet m n) (M t ω))
    (hW : ∀ (t : ℕ) (ω : Ω), W (t + 1) ω = W t ω - η t • O t ω)
    {T : ℕ} (hT : 1 ≤ T) :
    let C₆ := (1 / Real.sqrt (Fintype.card n)) *
      sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧
        x = (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)}
    let Sη := ∑ t ∈ Finset.Ico t₂ (T + t₂), η t
    0 < Sη ∧ 0 ≤ C₆ ∧
      (((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
          Real.sqrt (Fintype.card n)) / Sη ≤
        (∑ t ∈ Finset.Ico t₂ (T + t₂), η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) / Sη ∧
      C₆ / Sη ≤
        (∑ t ∈ Finset.Ico t₂ (T + t₂), η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) / Sη := by
  intro C₆ Sη
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card n) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hne_Ico : (Finset.Ico t₂ (T + t₂)).Nonempty :=
    Finset.nonempty_Ico.mpr (by omega)
  have hSη_pos : 0 < Sη := Finset.sum_pos (fun t _ ↦ hη t) hne_Ico
  have hC6_nn : 0 ≤ C₆ := mul_nonneg (by positivity) hL.inf_diff_nonneg
  have hstep : ∀ t : ℕ, t₂ ≤ t →
      (∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ) ≤
        Real.sqrt (Fintype.card n) * (η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ)) :=
    fun t ht ↦ by
      have hae : ∀ᵐ ω ∂μ,
          erm f (W t ω) - Real.sqrt (Fintype.card n) * (η t * ‖ermGrad grad (W t ω)‖) ≤
            erm f (W (t + 1) ω) := by
        filter_upwards [hL.ae_erm_succ_ge hA ht] with ω hconv
        have hdiff : W (t + 1) ω - W t ω = (-η t) • O t ω := by
          rw [hW t ω, sub_sub_cancel_left, neg_smul]
        have hinner : ⟪ermGrad grad (W t ω), W (t + 1) ω - W t ω⟫_ℝ =
            -η t * ⟪ermGrad grad (W t ω), O t ω⟫_ℝ := by
          rw [hdiff, frobenius_inner_smul_right]
        have hcs : ⟪ermGrad grad (W t ω), O t ω⟫_ℝ ≤
            Real.sqrt (Fintype.card n) * ‖ermGrad grad (W t ω)‖ := by
          calc ⟪ermGrad grad (W t ω), O t ω⟫_ℝ
              ≤ ‖ermGrad grad (W t ω)‖ * ‖O t ω‖ := real_inner_le_norm _ _
            _ = Real.sqrt (Fintype.card n) * ‖ermGrad grad (W t ω)‖ := by
                rw [muon_norm_O_eq_sqrt hO t ω, mul_comm]
        have hmul := mul_le_mul_of_nonneg_left hcs (hη t).le
        have hmul' : η t * (Real.sqrt (Fintype.card n) * ‖ermGrad grad (W t ω)‖) =
            Real.sqrt (Fintype.card n) * (η t * ‖ermGrad grad (W t ω)‖) := by ring
        rw [hinner] at hconv
        linarith
      have hint_erm0 := muon_integrable_erm hA hP hη hO hW t
      have hint_erm1 := muon_integrable_erm hA hP hη hO hW (t + 1)
      have hgrad_int := muon_integrable_ermGrad hA hP hη hO hW t
      have hint_lhs := hint_erm0.sub
        ((hgrad_int.norm.const_mul (η t)).const_mul (Real.sqrt (Fintype.card n)))
      have hint_le := integral_mono_ae hint_lhs hint_erm1 hae
      simp only [Pi.sub_apply] at hint_le
      rw [integral_sub hint_erm0
        ((hgrad_int.norm.const_mul (η t)).const_mul (Real.sqrt (Fintype.card n))),
        integral_const_mul, integral_const_mul] at hint_le
      linarith
  have hsum_Ico : ∑ t ∈ Finset.Ico t₂ (T + t₂),
      ((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) ≤
      Real.sqrt (Fintype.card n) *
        ∑ t ∈ Finset.Ico t₂ (T + t₂), η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_Ico.mp ht).1
  have htele : ∑ t ∈ Finset.Ico t₂ (T + t₂),
      ((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) =
      (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ) := by
    rw [Finset.sum_Ico_eq_sum_range, show T + t₂ - t₂ = T by omega]
    have hshift := Finset.sum_range_sub' (fun k ↦ ∫ ω, erm f (W (t₂ + k) ω) ∂μ) T
    simpa only [Nat.add_zero, Nat.add_comm t₂ T, add_assoc] using hshift
  have hgap_le_sum :
      ((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
        Real.sqrt (Fintype.card n) ≤
      ∑ t ∈ Finset.Ico t₂ (T + t₂), η t * (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) := by
    rw [div_le_iff₀' hsqrt_pos]
    linarith
  have hinf_le : sInf {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧
      x = (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)} ≤
      (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ) :=
    csInf_le hL.diff_bddBelow ⟨T + t₂, Nat.le_add_left t₂ T, rfl⟩
  have hC6_le_gap : C₆ ≤
      ((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) /
        Real.sqrt (Fintype.card n) := by
    dsimp only [C₆]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hinf_le hsqrt_pos.le
  exact ⟨hSη_pos, hC6_nn, div_le_div_of_nonneg_right hgap_le_sum hSη_pos.le,
    div_le_div_of_nonneg_right (hC6_le_gap.trans hgap_le_sum) hSη_pos.le⟩

end ConvergenceRateLower

end Papers.arxiv_2603_15059

end
