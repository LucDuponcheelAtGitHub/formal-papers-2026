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
public import Papers.arxiv_2603_15059.MiniBatchSGDDescent
public import Papers.arxiv_2603_15059.StepSizeSchedules

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Mini-Batch SGD Almost-Sure Stationarity and Convergence Rates (`arXiv:2603.15059v2`)

Formalizes Sections 3.2–3.3 and the mini-batch SGD convergence rate in Section 1.3.3 (`L164`) of
Hideaki Iiduka's *"Muon Converges under Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk
Minimization"* (`arXiv:2603.15059v2`) under standard Lean axioms:

- **Step-size threshold extraction** (`sgd_exists_step_threshold_of_tendsto`,
  `sgd_exists_step_threshold`): extracts `t₁ : ℕ` and `ηBar > 0` satisfying
  `(η t) ^ ν ≤ ηBar ^ ν < 2 / avgHolderConst L` for all `t ≥ t₁`.
- **Almost-sure stationarity (`\label{thm:sgd_convergence}`, `\eqref{sgd_condition}`, `L603–627`)**
  (`sgd_ae_convergence`): applies the Robbins–Siegmund almost-supermartingale convergence theorem on
  the shifted tail filtration to establish almost-sure summability of `η_t ‖∇f(W_t)‖_F^2`,
  almost-sure convergence of `f(W_t) - f^\star`, `liminf ‖∇f(W_t)‖_F = 0` (both in `ℝ≥0∞` and
  coboundedness-guarded `ℝ`), and an almost-sure vanishing gradient subsequence.
- **Upper Cesàro convergence rate (`\label{thm:sgd_convergence_rate_upper}`, `L633–694`) and
  polynomial schedule rate (`L164`)** (`sgd_convergence_rate_upper`,
  `sgd_convergence_rate_upper_avgLowerBound`, `sgd_min_expected_grad_norm_rate`): proves the exact
  `O(1 / ∑ η_t)` upper bounds with constants `C₁, C₂, C₃` (finite-horizon, tail-series, and
  full-series forms) and the `O(1 / T^{(1 - a) / 2})` minimum expected gradient norm bound.
- **Lower Cesàro convergence rate (`\label{thm:sgd_convergence_rate_lower}`, `L714–749`)**
  (`sgd_convergence_rate_lower`): proves both the finite-horizon telescoping lower bound and the
  `C₄ / ∑ η_t` lower bound under local convexity (`LocalConvexDescentAssumption`) without requiring
  `1 + ν ≤ p`.

## Main declarations

- `sgd_exists_step_threshold_of_tendsto`, `sgd_exists_step_threshold`
- `sgd_ae_convergence`
- `sgd_convergence_rate_upper`, `sgd_convergence_rate_upper_avgLowerBound`,
  `sgd_exists_convergence_rate_upper`, `sgd_min_expected_grad_norm_rate`
- `sgd_convergence_rate_lower`

## Source correspondence

- Section 1.3.3 (`L148–168`), `\label{thm:sgd_convergence}` (`L603–627`),
  `\eqref{sgd_condition}` (`L605–609`), `\label{thm:sgd_convergence_rate_upper}` (`L633–694`),
  `\label{assum:2}` (`L699–707`), and `\label{thm:sgd_convergence_rate_lower}` (`L714–749`) in
  `iiduka2026_v1.tex` (`arXiv:2603.15059v2`).

## Formalization Notes

- In `\label{assum:2}`(A4) (`L705`) and `\label{thm:sgd_convergence_rate_lower}` (`L714–725`),
  including `t = t₂` in `{𝔼[f(W_{t₂})] - 𝔼[f(W_t)] | t ≥ t₂}` forces `C₄ = 0` when `C₄ ≥ 0`; both
  the sharp finite-horizon telescoping bound `(𝔼[f(W_{t₂})] - 𝔼[f(W_{T + t₂})]) / ∑ η_t` and the
  `C₄ / ∑ η_t` bound are proved here.
- In Section 1.3.3 (`L159`), the lower sum-integral comparison omits `- 1` on
  `((T + 1)^{1 - a} - 1) / (1 - a)`; `sgd_min_expected_grad_norm_rate` proves the exact
  `O(1 / T^{(1 - a) / 2})` rate (`L164`) for all `T ≥ 1`. See `README.md#formalization-notes`
  and `Papers/arxiv_2603_15059/Counterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped Papers.arxiv_2603_15059

/-! ### Step-size threshold extraction and finite-sum / expectation helpers -/

section Helpers

private lemma sum_Ico_eq_sum_range_add {α : Type*} [AddCommMonoid α] (g : ℕ → α) (s T : ℕ) :
    ∑ t ∈ Finset.Ico s (T + s), g t = ∑ k ∈ Finset.range T, g (k + s) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.succ_add, Finset.sum_Ico_succ_top (Nat.le_add_left s T), ih, Finset.sum_range_succ]

private lemma sum_Ico_sub_succ (u : ℕ → ℝ) (s T : ℕ) :
    ∑ t ∈ Finset.Ico s (T + s), (u t - u (t + 1)) = u s - u (T + s) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.succ_add, Finset.sum_Ico_succ_top (Nat.le_add_left s T), ih]; ring

private lemma sum_Ico_eta_pos {η : ℕ → ℝ} (hη : ∀ t : ℕ, 0 < η t) (s : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    0 < ∑ t ∈ Finset.Ico s (T + s), η t :=
  Finset.sum_pos (fun t _ ↦ hη t) ⟨s, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

private lemma sq_integral_le_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → ℝ} (hu : Integrable u μ)
    (hsq : Integrable (fun ω ↦ (u ω) ^ 2) μ) :
    (∫ ω, u ω ∂μ) ^ 2 ≤ ∫ ω, (u ω) ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, u ω ∂μ
  have hsub : Integrable (fun ω ↦ (u ω) ^ 2 - 2 * m * u ω) μ :=
    hsq.sub (hu.const_mul (2 * m))
  have hnn : 0 ≤ ∫ ω, ((u ω) ^ 2 - 2 * m * u ω + m ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ by
      calc (0 : ℝ) ≤ (u ω - m) ^ 2 := sq_nonneg _
        _ = (u ω) ^ 2 - 2 * m * u ω + m ^ 2 := by ring
  rw [integral_add hsub (integrable_const (m ^ 2)),
    integral_sub hsq (hu.const_mul (2 * m)), integral_const_mul, integral_const, probReal_univ,
    one_smul, show 2 * m * ∫ ω, u ω ∂μ = 2 * m ^ 2 by dsimp only [m]; ring] at hnn
  linarith

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Extracts a step-size threshold `t₁ : ℕ` and upper bound `ηBar > 0` from `η t > 0` and
`η t → 0` under `HolderErmAssumption`, satisfying `ηBar ^ ν < 2 / avgHolderConst L` and
`(η t) ^ ν ≤ ηBar ^ ν` for all `t ≥ t₁`. -/
theorem sgd_exists_step_threshold_of_tendsto {N : ℕ} {ν : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar) (hη : ∀ t : ℕ, 0 < η t)
    (hη_zero : Tendsto η atTop (𝓝 0)) :
    ∃ (t₁ : ℕ) (ηBar : ℝ),
      0 < ηBar ∧ ηBar ^ ν < 2 / avgHolderConst L ∧ ∀ t ≥ t₁, (η t) ^ ν ≤ ηBar ^ ν := by
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  have hν_pos : 0 < ν := hA.nu_pos
  let ηBar : ℝ := (1 / avgHolderConst L) ^ (1 / ν)
  have hηBar_pos : 0 < ηBar := Real.rpow_pos_of_pos (one_div_pos.mpr hL_pos) _
  have hηBar_nu : ηBar ^ ν = 1 / avgHolderConst L := by
    dsimp only [ηBar]
    rw [← Real.rpow_mul (one_div_nonneg.mpr hL_pos.le), one_div_mul_cancel hν_pos.ne',
      Real.rpow_one]
  have hηBar_lt : ηBar ^ ν < 2 / avgHolderConst L := by
    rw [hηBar_nu]; exact div_lt_div_of_pos_right one_lt_two hL_pos
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.mp (hη_zero.eventually (Iio_mem_nhds hηBar_pos))
  exact ⟨t₁, ηBar, hηBar_pos, hηBar_lt,
    fun t ht ↦ Real.rpow_le_rpow (hη t).le (ht₁ t ht).le hν_pos.le⟩

/-- Extracts a step-size threshold `t₁ : ℕ` and upper bound `ηBar > 0` from `η t > 0` and
`Summable (fun t ↦ (η t) ^ (1 + ν))` under `HolderErmAssumption`, satisfying
`ηBar ^ ν < 2 / avgHolderConst L` and `(η t) ^ ν ≤ ηBar ^ ν` for all `t ≥ t₁`. -/
theorem sgd_exists_step_threshold {N : ℕ} {ν : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ} {η : ℕ → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar) (hη : ∀ t : ℕ, 0 < η t)
    (hη_rpow_sum : Summable (fun t ↦ (η t) ^ (1 + ν))) :
    ∃ (t₁ : ℕ) (ηBar : ℝ),
      0 < ηBar ∧ ηBar ^ ν < 2 / avgHolderConst L ∧ ∀ t ≥ t₁, (η t) ^ ν ≤ ηBar ^ ν := by
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hexp_pos : 0 < 1 / (1 + ν) := one_div_pos.mpr h1ν_pos
  have hc := ((Real.continuous_rpow_const hexp_pos.le).tendsto 0).comp
    hη_rpow_sum.tendsto_atTop_zero
  rw [Real.zero_rpow hexp_pos.ne'] at hc
  have hη_zero : Tendsto η atTop (𝓝 0) := hc.congr fun t ↦ by
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (hη t).le, mul_one_div_cancel h1ν_pos.ne', Real.rpow_one]
  exact sgd_exists_step_threshold_of_tendsto hA hη hη_zero

end Helpers

/-! ### Almost-sure convergence of mini-batch SGD -/

section AlmostSureConvergence

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n]

/-- **Theorem 3.1**: under `HolderErmAssumption`,
`StochasticBatchProcess`, mini-batch SGD recursion `\eqref{SGD}`, `0 < η t`, `1 + ν ≤ p`, and the
series conditions `\eqref{sgd_condition}` (`¬ Summable η`, `Summable (fun t ↦ (η t) ^ (1 + ν))`,
and `Summable (fun t ↦ (η t) ^ (1 + ν) / (b t) ^ (p - 1))`), almost surely:
1. `∑_t η_t ‖∇f(W_t)‖_F^2 < ∞`,
2. `f(W_t) - f^\star` converges to a finite nonnegative limit,
3. `liminf_{t → ∞} ‖∇f(W_t)‖_F = 0` (both in `ℝ≥0∞` and coboundedness-guarded `ℝ`), and
4. there exists a strictly monotone index subsequence `φ` with `∇f(W_{φ(k)}) → 0`. -/
theorem sgd_ae_convergence {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t) (h1νp : 1 + ν ≤ p)
    (hη_not_sum : ¬ Summable η)
    (hη_rpow_sum : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hbatch_sum : Summable (fun t ↦ (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1))) :
    ∀ᵐ ω ∂μ,
      Summable (fun t ↦ η t * ‖ermGrad grad (W t ω)‖ ^ 2) ∧
      (∃ v ≥ 0, Tendsto (fun t ↦ erm f (W t ω) - avgLowerBound fStar) atTop (𝓝 v)) ∧
      Filter.liminf (fun t ↦ ENNReal.ofReal ‖ermGrad grad (W t ω)‖) atTop = 0 ∧
      (Filter.IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ‖ermGrad grad (W t ω)‖) ∧
        Filter.IsBoundedUnder (· ≥ ·) atTop (fun t ↦ ‖ermGrad grad (W t ω)‖) ∧
        Filter.liminf (fun t ↦ ‖ermGrad grad (W t ω)‖) atTop = 0) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ ermGrad grad (W (φ k) ω)) atTop (𝓝 0)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  have hσ_nn : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  obtain ⟨t₁, ηBar, _, hηBar_lt, hη_le⟩ := sgd_exists_step_threshold hA hη hη_rpow_sum
  let cMin : ℝ := (2 - avgHolderConst L * ηBar ^ ν) / 2
  have hcMin_pos : 0 < cMin := by
    dsimp only [cMin]; linarith [(lt_div_iff₀' hL_pos).mp hηBar_lt]
  have hcoef_ge : ∀ k : ℕ, cMin ≤ 1 - avgHolderConst L * (η (k + t₁)) ^ ν / 2 := fun k ↦ by
    dsimp only [cMin]
    have hle := mul_le_mul_of_nonneg_left (hη_le (k + t₁) (Nat.le_add_left t₁ k)) hL_pos.le
    linarith
  let ℱ_tail : Filtration ℕ mΩ :=
    { seq := fun k ↦ pastFiltration ℱ (k + t₁)
      mono' := fun _ _ hij ↦ (pastFiltration ℱ).mono (Nat.add_le_add_right hij t₁)
      le' := fun k ↦ (pastFiltration ℱ).le (k + t₁) }
  let V : ℕ → Ω → ℝ := fun k ω ↦ erm f (W (k + t₁) ω) - avgLowerBound fStar
  let β_proc : ℕ → Ω → ℝ := 0
  let D_proc : ℕ → Ω → ℝ := fun k ω ↦
    η (k + t₁) * (1 - avgHolderConst L * (η (k + t₁)) ^ ν / 2) *
      ‖ermGrad grad (W (k + t₁) ω)‖ ^ 2
  let c₁ : ℝ := (1 - ν) * avgHolderConst L / (2 * (1 + ν))
  let c₂ : ℝ := 2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p / (1 + ν)
  let ξ_det : ℕ → ℝ := fun k ↦
    c₁ * (η (k + t₁)) ^ (1 + ν) + c₂ * ((η (k + t₁)) ^ (1 + ν) / (b (k + t₁) : ℝ) ^ (p - 1))
  let ξ_proc : ℕ → Ω → ℝ := fun k _ ↦ ξ_det k
  have hc₁_nn : 0 ≤ c₁ := by
    dsimp only [c₁]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hA.nu_le_one) hL_pos.le)
      (by positivity)
  have hc₂_nn : 0 ≤ c₂ := by dsimp only [c₂]; positivity
  have hASM : IsAlmostSupermartingale V β_proc D_proc ξ_proc ℱ_tail μ := by
    rw [isAlmostSupermartingale_iff]
    refine ⟨?_, stronglyAdapted_zero ℝ ℱ_tail, ?_, fun _ ↦ stronglyMeasurable_const,
      fun k ↦ ((sgd_integrable_erm_and_grad hA hP hW h1νp (k + t₁)).1).sub (integrable_const _),
      fun k ↦ ae_of_all μ fun ω ↦ sub_nonneg.mpr (hA.avgLowerBound_le (W (k + t₁) ω)),
      fun _ ↦ EventuallyLE.rfl, ?_, ?_, fun k ↦ ?_⟩
    · intro k
      exact ((hA.continuous_erm.measurable.comp
        (hP.measurable_W_past (k + t₁))).stronglyMeasurable).sub stronglyMeasurable_const
    · intro k
      exact stronglyMeasurable_const.mul ((stronglyMeasurable_of_measurable_matrix
        (hA.continuous_ermGrad.measurable.comp (hP.measurable_W_past (k + t₁)))).norm.pow 2)
    · intro k
      refine ae_of_all μ fun ω ↦ mul_nonneg (mul_nonneg (hη (k + t₁)).le ?_) (sq_nonneg _)
      exact hcMin_pos.le.trans (hcoef_ge k)
    · intro k
      refine ae_of_all μ fun _ ↦ add_nonneg (mul_nonneg hc₁_nn (Real.rpow_nonneg (hη _).le _))
        (mul_nonneg hc₂_nn (div_nonneg (Real.rpow_nonneg (hη _).le _) ?_))
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · have hV_succ : V (k + 1) =
          fun ω ↦ erm f (W ((k + t₁) + 1) ω) - avgLowerBound fStar := by
        ext ω; dsimp only [V]; rw [Nat.succ_add]
      rw [hV_succ]
      have herm_int := (sgd_integrable_erm_and_grad hA hP hW h1νp ((k + t₁) + 1)).1
      have hsub := condExp_sub herm_int (integrable_const (avgLowerBound fStar))
        (pastSigma ℱ (k + t₁))
      have hconst := condExp_const (pastSigma_le ℱ (k + t₁)) (avgLowerBound fStar) (μ := μ)
      have hdesc := sgd_condExp_erm_succ_le hA hP hW hη h1νp (k + t₁)
      have hb_ne : (b (k + t₁) : ℝ) ^ (p - 1) ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hP.b_pos (k + t₁))) _).ne'
      have hξ_eq : (1 - ν) * avgHolderConst L * (η (k + t₁)) ^ (1 + ν) / (2 * (1 + ν)) +
          2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p * (η (k + t₁)) ^ (1 + ν) /
            ((1 + ν) * (b (k + t₁) : ℝ) ^ (p - 1)) = ξ_det k := by
        dsimp only [ξ_det, c₁, c₂]; field_simp [h1ν_pos.ne', hb_ne]
      filter_upwards [hsub, hdesc] with ω hsubω hdescω
      change μ[(fun ω' ↦ erm f (W ((k + t₁) + 1) ω')) - fun _ ↦ avgLowerBound fStar |
        pastSigma ℱ (k + t₁)] ω ≤ (1 + 0) * V k ω - D_proc k ω + ξ_det k
      simp only [Pi.sub_apply] at hsubω
      have hcval : μ[fun _ : Ω ↦ avgLowerBound fStar | pastSigma ℱ (k + t₁)] ω =
          avgLowerBound fStar := congr_fun hconst ω
      rw [hsubω, hcval]
      dsimp only [V, D_proc]
      linarith
  have hξ_sum : Summable ξ_det :=
    (((summable_nat_add_iff t₁).mpr hη_rpow_sum).mul_left c₁).add
      (((summable_nat_add_iff t₁).mpr hbatch_sum).mul_left c₂)
  obtain ⟨hD_ae, hV_ae⟩ := hASM.ae_summable_and_exists_tendsto
    (ae_of_all μ fun _ ↦ summable_zero) (ae_of_all μ fun _ ↦ hξ_sum)
  filter_upwards [hD_ae, hV_ae] with ω hD_sum ⟨v, hv_nn, hV_tend⟩
  have htail_sum : Summable (fun k ↦ η (k + t₁) * ‖ermGrad grad (W (k + t₁) ω)‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hη (k + t₁)).le (sq_nonneg _)) (fun k ↦ ?_)
      (hD_sum.mul_left cMin⁻¹)
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcoef_ge k) (hη (k + t₁)).le)
      (sq_nonneg ‖ermGrad grad (W (k + t₁) ω)‖)
    calc η (k + t₁) * ‖ermGrad grad (W (k + t₁) ω)‖ ^ 2
        = cMin⁻¹ * (η (k + t₁) * cMin * ‖ermGrad grad (W (k + t₁) ω)‖ ^ 2) := by
            field_simp [hcMin_pos.ne']
      _ ≤ cMin⁻¹ * D_proc k ω :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcMin_pos.le)
  have hfull_sum : Summable (fun t ↦ η t * ‖ermGrad grad (W t ω)‖ ^ 2) :=
    (summable_nat_add_iff t₁).mp htail_sum
  have hfull_tend : Tendsto (fun t ↦ erm f (W t ω) - avgLowerBound fStar) atTop (𝓝 v) :=
    (tendsto_add_atTop_iff_nat (f := fun t ↦ erm f (W t ω) - avgLowerBound fStar) t₁).mp hV_tend
  obtain ⟨hlim_enn, hlim_real, hsubseq⟩ :=
    liminf_and_subseq_norm_zero_of_summable_mul_sq hη hη_not_sum hfull_sum
  exact ⟨hfull_sum, ⟨v, hv_nn, hfull_tend⟩, hlim_enn, hlim_real, hsubseq⟩

end AlmostSureConvergence

/-! ### Upper Cesàro convergence rate and polynomial step-size rate
(`\label{thm:sgd_convergence_rate_upper}`, Section 1.3.3 `L164`) -/

section UpperConvergenceRate

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n]

private lemma sgd_expected_step_bound {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t) (h1νp : 1 + ν ≤ p)
    {ηBar : ℝ} {t : ℕ} (hη_le : (η t) ^ ν ≤ ηBar ^ ν) :
    ((2 - avgHolderConst L * ηBar ^ ν) / 2) *
        (η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) ≤
      ((∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ)) +
        ((1 - ν) * avgHolderConst L / (2 * (1 + ν))) * (η t) ^ (1 + ν) +
        (2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p / (1 + ν)) *
          ((η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  obtain ⟨herm_t, hsq_t, _⟩ := sgd_integrable_erm_and_grad hA hP hW h1νp t
  have herm_t1 := (sgd_integrable_erm_and_grad hA hP hW h1νp (t + 1)).1
  have hcond_int : Integrable (μ[fun ω ↦ erm f (W (t + 1) ω) | pastFiltration ℱ t]) μ :=
    integrable_condExp
  let err : ℝ := (1 - ν) * avgHolderConst L * (η t) ^ (1 + ν) / (2 * (1 + ν)) +
    2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p * (η t) ^ (1 + ν) /
      ((1 + ν) * (b t : ℝ) ^ (p - 1))
  let cStep : ℝ := η t * (1 - avgHolderConst L * (η t) ^ ν / 2)
  have hsub_int : Integrable (fun ω ↦ erm f (W t ω) - cStep * ‖ermGrad grad (W t ω)‖ ^ 2) μ :=
    herm_t.sub (hsq_t.const_mul cStep)
  have hrhs_int : Integrable
      (fun ω ↦ erm f (W t ω) - cStep * ‖ermGrad grad (W t ω)‖ ^ 2 + err) μ :=
    hsub_int.add (integrable_const err)
  have hae_le : μ[fun ω ↦ erm f (W (t + 1) ω) | pastFiltration ℱ t] ≤ᵐ[μ]
      fun ω ↦ erm f (W t ω) - cStep * ‖ermGrad grad (W t ω)‖ ^ 2 + err := by
    simpa only [pastFiltration_apply] using
      (sgd_condExp_erm_succ_le hA hP hW hη h1νp t).trans_eq
        (ae_of_all μ fun ω ↦ by dsimp only [cStep, err]; ring)
  have hint_le := integral_mono_ae hcond_int hrhs_int hae_le
  rw [integral_condExp ((pastFiltration ℱ).le t),
    integral_add hsub_int (integrable_const err),
    integral_sub herm_t (hsq_t.const_mul cStep), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hint_le
  have hcoef : (2 - avgHolderConst L * ηBar ^ ν) / 2 ≤ 1 - avgHolderConst L * (η t) ^ ν / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hη_le hL_pos.le
    linarith
  have hdrop : ((2 - avgHolderConst L * ηBar ^ ν) / 2) *
      (η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) ≤
      cStep * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ := by
    dsimp only [cStep]
    have hnn : 0 ≤ η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ :=
      mul_nonneg (hη t).le (integral_nonneg fun _ ↦ sq_nonneg _)
    calc ((2 - avgHolderConst L * ηBar ^ ν) / 2) * (η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ)
        ≤ (1 - avgHolderConst L * (η t) ^ ν / 2) * (η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_right hcoef hnn
      _ = η t * (1 - avgHolderConst L * (η t) ^ ν / 2) * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ := by
            ring
  have hb_ne : (b t : ℝ) ^ (p - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hP.b_pos t)) _).ne'
  have herr_eq : err = ((1 - ν) * avgHolderConst L / (2 * (1 + ν))) * (η t) ^ (1 + ν) +
      (2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p / (1 + ν)) *
        ((η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) := by
    dsimp only [err]; field_simp [h1ν_pos.ne', hb_ne]
  linarith

/-- **Theorem 3.2**: Cesàro upper convergence rate bound
for mini-batch SGD over `t ∈ Finset.Ico t₁ (T + t₁)` (`1 ≤ T`) with exact constants `C₁, C₂, C₃`
(`L647–649`) for any global lower bound `fStar₀ ≤ erm f W`, in finite-sum, tail-series
(`∑'_{k=0}^∞ ... (k + t₁)`), and full-series (`∑'_{t=0}^∞ ...`) forms. -/
theorem sgd_convergence_rate_upper {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t) (h1νp : 1 + ν ≤ p)
    (hη_rpow_sum : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hbatch_sum : Summable (fun t ↦ (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)))
    {t₁ : ℕ} {ηBar : ℝ} (hηBar_lt : ηBar ^ ν < 2 / avgHolderConst L)
    (hη_le : ∀ t ≥ t₁, (η t) ^ ν ≤ ηBar ^ ν)
    {fStar₀ : ℝ} (hfStar₀ : ∀ M : Matrix m n ℝ, fStar₀ ≤ erm f M)
    {T : ℕ} (hT : 1 ≤ T) :
    let S := ∑ t ∈ Finset.Ico t₁ (T + t₁), η t
    let C₁ := 2 * ((∫ ω, erm f (W t₁ ω) ∂μ) - fStar₀) / (2 - avgHolderConst L * ηBar ^ ν)
    let C₂ := (1 - ν) * avgHolderConst L / ((1 + ν) * (2 - avgHolderConst L * ηBar ^ ν))
    let C₃ := 2 ^ (4 - (ν + p)) * avgHolderConst L * σ ^ p /
      ((1 + ν) * (2 - avgHolderConst L * ηBar ^ ν))
    0 < S ∧
      (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ≤
        C₁ / S + (C₂ / S) * (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν)) +
          (C₃ / S) * (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) ∧
      (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ≤
        C₁ / S + (C₂ / S) * (∑' k : ℕ, (η (k + t₁)) ^ (1 + ν)) +
          (C₃ / S) * (∑' k : ℕ, (η (k + t₁)) ^ (1 + ν) / (b (k + t₁) : ℝ) ^ (p - 1)) ∧
      (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ≤
        C₁ / S + (C₂ / S) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
          (C₃ / S) * (∑' t : ℕ, (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  have hσ_nn : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  have hden_pos : 0 < 2 - avgHolderConst L * ηBar ^ ν := by
    linarith [(lt_div_iff₀' hL_pos).mp hηBar_lt]
  intro S C₁ C₂ C₃
  have hS_pos : 0 < S := sum_Ico_eta_pos hη t₁ hT
  have hsum_step : ((2 - avgHolderConst L * ηBar ^ ν) / 2) *
      (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) ≤
      ((∫ ω, erm f (W t₁ ω) ∂μ) - fStar₀) +
        ((1 - ν) * avgHolderConst L / (2 * (1 + ν))) *
          (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν)) +
        (2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p / (1 + ν)) *
          (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) := by
    have hle := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico t₁ (T + t₁)) ↦
      sgd_expected_step_bound hA hP hW hη h1νp (hη_le t (Finset.mem_Ico.mp ht).1)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_Ico_sub_succ (fun t ↦ ∫ ω, erm f (W t ω) ∂μ) t₁ T] at hle
    have hf_end : fStar₀ ≤ ∫ ω, erm f (W (T + t₁) ω) ∂μ := by
      have hc := integral_mono (integrable_const fStar₀)
        (sgd_integrable_erm_and_grad hA hP hW h1νp (T + t₁)).1
        (fun ω ↦ hfStar₀ (W (T + t₁) ω))
      rwa [integral_const, probReal_univ, one_smul] at hc
    linarith
  have h2pow : (2 : ℝ) * 2 ^ (3 - (ν + p)) = 2 ^ (4 - (ν + p)) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_add zero_lt_two 1 (3 - (ν + p))).symm.trans (by congr 1; ring)
  have hfin : (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ≤
      C₁ / S + (C₂ / S) * (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν)) +
        (C₃ / S) * (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_step
      (div_nonneg zero_le_two (mul_pos hden_pos hS_pos).le)
    have hlhs : (2 / ((2 - avgHolderConst L * ηBar ^ ν) * S)) *
        (((2 - avgHolderConst L * ηBar ^ ν) / 2) *
          ∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) =
        (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S := by
      field_simp [hden_pos.ne', hS_pos.ne']
    have hrhs : (2 / ((2 - avgHolderConst L * ηBar ^ ν) * S)) *
        (((∫ ω, erm f (W t₁ ω) ∂μ) - fStar₀) +
          ((1 - ν) * avgHolderConst L / (2 * (1 + ν))) *
            (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν)) +
          (2 ^ (3 - (ν + p)) * avgHolderConst L * σ ^ p / (1 + ν)) *
            (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1))) =
        C₁ / S + (C₂ / S) * (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν)) +
          (C₃ / S) * (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) := by
      dsimp only [C₁, C₂, C₃]
      rw [← h2pow]
      field_simp [hden_pos.ne', hS_pos.ne', h1ν_pos.ne']
    rwa [hlhs, hrhs] at hmul
  have hC₂_nn : 0 ≤ C₂ / S := by
    dsimp only [C₂]
    exact div_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hA.nu_le_one) hL_pos.le)
      (mul_pos h1ν_pos hden_pos).le) hS_pos.le
  have hC₃_nn : 0 ≤ C₃ / S := by dsimp only [C₃]; positivity
  have htail1 : ∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) ≤
      ∑' k : ℕ, (η (k + t₁)) ^ (1 + ν) := by
    rw [sum_Ico_eq_sum_range_add (fun t ↦ (η t) ^ (1 + ν)) t₁ T]
    exact ((summable_nat_add_iff t₁).mpr hη_rpow_sum).sum_le_tsum (Finset.range T)
      fun k _ ↦ Real.rpow_nonneg (hη (k + t₁)).le _
  have htail2 : ∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1) ≤
      ∑' k : ℕ, (η (k + t₁)) ^ (1 + ν) / (b (k + t₁) : ℝ) ^ (p - 1) := by
    rw [sum_Ico_eq_sum_range_add (fun t ↦ (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) t₁ T]
    exact ((summable_nat_add_iff t₁).mpr hbatch_sum).sum_le_tsum (Finset.range T)
      fun k _ ↦ div_nonneg (Real.rpow_nonneg (hη (k + t₁)).le _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hfull1 : ∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) ≤ ∑' t : ℕ, (η t) ^ (1 + ν) :=
    hη_rpow_sum.sum_le_tsum _ fun t _ ↦ Real.rpow_nonneg (hη t).le _
  have hfull2 : ∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1) ≤
      ∑' t : ℕ, (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1) :=
    hbatch_sum.sum_le_tsum _ fun t _ ↦ div_nonneg (Real.rpow_nonneg (hη t).le _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨hS_pos, hfin, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left htail1 hC₂_nn, mul_le_mul_of_nonneg_left htail2 hC₃_nn]
  · linarith [mul_le_mul_of_nonneg_left hfull1 hC₂_nn, mul_le_mul_of_nonneg_left hfull2 hC₃_nn]

/-- Specialization of `sgd_convergence_rate_upper` to
the canonical lower bound `fStar₀ = avgLowerBound fStar`. -/
theorem sgd_convergence_rate_upper_avgLowerBound {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t) (h1νp : 1 + ν ≤ p)
    (hη_rpow_sum : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hbatch_sum : Summable (fun t ↦ (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)))
    {t₁ : ℕ} {ηBar : ℝ} (hηBar_lt : ηBar ^ ν < 2 / avgHolderConst L)
    (hη_le : ∀ t ≥ t₁, (η t) ^ ν ≤ ηBar ^ ν)
    {T : ℕ} (hT : 1 ≤ T) :
    let S := ∑ t ∈ Finset.Ico t₁ (T + t₁), η t
    let C₁ := 2 * ((∫ ω, erm f (W t₁ ω) ∂μ) - avgLowerBound fStar) /
      (2 - avgHolderConst L * ηBar ^ ν)
    let C₂ := (1 - ν) * avgHolderConst L / ((1 + ν) * (2 - avgHolderConst L * ηBar ^ ν))
    let C₃ := 2 ^ (4 - (ν + p)) * avgHolderConst L * σ ^ p /
      ((1 + ν) * (2 - avgHolderConst L * ηBar ^ ν))
    0 < S ∧
      (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ≤
        C₁ / S + (C₂ / S) * (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν)) +
          (C₃ / S) * (∑ t ∈ Finset.Ico t₁ (T + t₁), (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) ∧
      (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ≤
        C₁ / S + (C₂ / S) * (∑' k : ℕ, (η (k + t₁)) ^ (1 + ν)) +
          (C₃ / S) * (∑' k : ℕ, (η (k + t₁)) ^ (1 + ν) / (b (k + t₁) : ℝ) ^ (p - 1)) ∧
      (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ≤
        C₁ / S + (C₂ / S) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
          (C₃ / S) * (∑' t : ℕ, (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) :=
  sgd_convergence_rate_upper hA hP hW hη h1νp hη_rpow_sum hbatch_sum hηBar_lt hη_le
    hA.avgLowerBound_le hT

/-- Existential form of **Theorem 3.2** (`\label{thm:sgd_convergence_rate_upper}`, `L633–654`):
from `0 < η t`, `1 + ν ≤ p`, `Summable (fun t ↦ (η t) ^ (1 + ν))`, and
`Summable (fun t ↦ (η t) ^ (1 + ν) / (b t) ^ (p - 1))`, constructs `t₁ : ℕ` and `ηBar > 0`
satisfying `(η t) ^ ν ≤ ηBar ^ ν < 2 / avgHolderConst L` for all `t ≥ t₁` such that the Cesàro
upper rate bound holds uniformly for all `T ≥ 1`. -/
theorem sgd_exists_convergence_rate_upper {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t) (h1νp : 1 + ν ≤ p)
    (hη_rpow_sum : Summable (fun t ↦ (η t) ^ (1 + ν)))
    (hbatch_sum : Summable (fun t ↦ (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1))) :
    ∃ (t₁ : ℕ) (ηBar : ℝ),
      0 < ηBar ∧ ηBar ^ ν < 2 / avgHolderConst L ∧ (∀ t ≥ t₁, (η t) ^ ν ≤ ηBar ^ ν) ∧
      ∀ ⦃T : ℕ⦄, 1 ≤ T →
        let S := ∑ t ∈ Finset.Ico t₁ (T + t₁), η t
        let C₁ := 2 * ((∫ ω, erm f (W t₁ ω) ∂μ) - avgLowerBound fStar) /
          (2 - avgHolderConst L * ηBar ^ ν)
        let C₂ := (1 - ν) * avgHolderConst L / ((1 + ν) * (2 - avgHolderConst L * ηBar ^ ν))
        let C₃ := 2 ^ (4 - (ν + p)) * avgHolderConst L * σ ^ p /
          ((1 + ν) * (2 - avgHolderConst L * ηBar ^ ν))
        0 < S ∧
          (∑ t ∈ Finset.Ico t₁ (T + t₁), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ≤
            C₁ / S + (C₂ / S) * (∑' k : ℕ, (η (k + t₁)) ^ (1 + ν)) +
              (C₃ / S) * (∑' k : ℕ, (η (k + t₁)) ^ (1 + ν) / (b (k + t₁) : ℝ) ^ (p - 1)) := by
  obtain ⟨t₁, ηBar, hηBar_pos, hηBar_lt, hη_le⟩ := sgd_exists_step_threshold hA hη hη_rpow_sum
  refine ⟨t₁, ηBar, hηBar_pos, hηBar_lt, hη_le, fun {T} hT ↦ ?_⟩
  obtain ⟨hS, _, htail, _⟩ := sgd_convergence_rate_upper_avgLowerBound hA hP hW hη h1νp
    hη_rpow_sum hbatch_sum hηBar_lt hη_le hT
  exact ⟨hS, htail⟩

/-- **Section 1.3.3 (`L164`)**: under polynomial step sizes `η t = η₀ / (t + 1) ^ a` (`0 < η₀`,
`0 < a < 1`, `1 < (1 + ν) * a`), `1 + ν ≤ p`, and geometric batch-size growth
`(b₀ : ℝ) * δ ^ t ≤ b t` (`1 ≤ b₀`, `1 < δ`), mini-batch SGD achieves the `O(1 / T^{(1 - a) / 2})`
minimum expected gradient norm rate
`∃ C > 0, ∀ T ≥ 1, ∃ t ∈ Finset.range T, ∫ ω, ‖∇f(W_t(ω))‖_F ∂μ ≤ C / T ^ ((1 - a) / 2)`. -/
theorem sgd_min_expected_grad_norm_rate {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (h1νp : 1 + ν ≤ p)
    {η₀ a : ℝ} (hη₀ : 0 < η₀) (ha₀ : 0 < a) (ha₁ : a < 1) (hc : 1 < (1 + ν) * a)
    (hη_eq : ∀ t : ℕ, η t = η₀ / (t + 1 : ℝ) ^ a)
    {b₀ : ℕ} {δ : ℝ} (hb₀ : 1 ≤ b₀) (hδ : 1 < δ)
    (hb_ge : ∀ t : ℕ, (b₀ : ℝ) * δ ^ t ≤ (b t : ℝ)) :
    ∃ C > 0, ∀ T ≥ 1, ∃ t ∈ Finset.range T,
      (∫ ω, ‖ermGrad grad (W t ω)‖ ∂μ) ≤ C / (T : ℝ) ^ ((1 - a) / 2) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  have hp_gt : 1 < p := (hP.coord_assum 0).one_lt_p
  have hσ_nn : 0 ≤ σ := (hP.coord_assum 0).sigma_nonneg
  have hη : ∀ t : ℕ, 0 < η t := fun t ↦ by
    rw [hη_eq t]; exact div_pos hη₀ (Real.rpow_pos_of_pos (by positivity) a)
  have hη_rpow_sum : Summable (fun t : ℕ ↦ (η t) ^ (1 + ν)) :=
    (appendix_summable_eta_rpow hη₀.le h1ν_pos.le hc).congr fun t ↦ by rw [hη_eq t]
  have hbatch_sum : Summable (fun t : ℕ ↦ (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) := by
    refine Summable.of_nonneg_of_le
      (fun t ↦ div_nonneg (Real.rpow_nonneg (hη t).le _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun t ↦ ?_)
      (appendix_summable_eta_rpow_div_batch hη₀.le ha₀.le h1ν_pos.le hp_gt hb₀ hδ)
    rw [hη_eq t]
    have hb0_pos : 0 < (b₀ : ℝ) * δ ^ t :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos (zero_lt_one.trans hδ) t)
    exact div_le_div_of_nonneg_left
      (Real.rpow_nonneg (div_nonneg hη₀.le (Real.rpow_nonneg (by positivity) a)) _)
      (Real.rpow_pos_of_pos hb0_pos _)
      (Real.rpow_le_rpow hb0_pos.le (hb_ge t) (sub_nonneg.mpr hp_gt.le))
  obtain ⟨t₁, ηBar, _, hηBar_lt, hη_le⟩ := sgd_exists_step_threshold hA hη hη_rpow_sum
  have hden_pos : 0 < 2 - avgHolderConst L * ηBar ^ ν := by
    linarith [(lt_div_iff₀' hL_pos).mp hηBar_lt]
  let C₁ : ℝ := 2 * ((∫ ω, erm f (W t₁ ω) ∂μ) - avgLowerBound fStar) /
    (2 - avgHolderConst L * ηBar ^ ν)
  let C₂ : ℝ := (1 - ν) * avgHolderConst L / ((1 + ν) * (2 - avgHolderConst L * ηBar ^ ν))
  let C₃ : ℝ := 2 ^ (4 - (ν + p)) * avgHolderConst L * σ ^ p /
    ((1 + ν) * (2 - avgHolderConst L * ηBar ^ ν))
  let M_num : ℝ := C₁ + C₂ * (∑' t : ℕ, (η t) ^ (1 + ν)) +
    C₃ * (∑' t : ℕ, (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1))
  let M_pos : ℝ := max M_num 0 + 1
  have hM_pos : 0 < M_pos := by dsimp only [M_pos]; positivity
  let C_tail : ℝ := Real.sqrt (2 * M_pos / η₀)
  let C_init : ℝ := ((∫ ω, ‖ermGrad grad (W 0 ω)‖ ∂μ) + 1) * (2 * t₁ + 1 : ℝ) ^ ((1 - a) / 2)
  let C : ℝ := max C_tail C_init
  have hC_tail_pos : 0 < C_tail := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C, hC_tail_pos.trans_le (le_max_left _ _), fun T hT ↦ ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_nn : 0 ≤ (1 - a) / 2 := div_nonneg (sub_nonneg.mpr ha₁.le) zero_le_two
  by_cases hlarge : 2 * t₁ + 1 ≤ T
  · let K : ℕ := T - t₁
    have hK1 : 1 ≤ K := by omega
    have hKT : K + t₁ = T := Nat.sub_add_cancel (by omega)
    have hK_half : (T : ℝ) / 2 ≤ (K : ℝ) := by
      have h2K : T ≤ 2 * K := by omega
      have hcast : (T : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast h2K
      linarith
    obtain ⟨_, _, _, hfull⟩ := sgd_convergence_rate_upper_avgLowerBound hA hP hW hη h1νp
      hη_rpow_sum hbatch_sum hηBar_lt hη_le hK1
    rw [hKT] at hfull
    let S : ℝ := ∑ t ∈ Finset.Ico t₁ T, η t
    have hS_ge : (η₀ / 2) * (T : ℝ) ^ (1 - a) ≤ S := by
      have hterm : ∀ t ∈ Finset.Ico t₁ T, η₀ / (T : ℝ) ^ a ≤ η t := fun t ht ↦ by
        rw [hη_eq t]
        have ht1_le : (t + 1 : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast (Finset.mem_Ico.mp ht).2
        exact div_le_div_of_nonneg_left hη₀.le
          (Real.rpow_pos_of_pos (by positivity) a)
          (Real.rpow_le_rpow (by positivity) ht1_le ha₀.le)
      have hcard : ((Finset.Ico t₁ T).card : ℝ) = (K : ℝ) := by
        rw [Nat.card_Ico]
      have hT_split : (T : ℝ) / (T : ℝ) ^ a = (T : ℝ) ^ (1 - a) := by
        have h1 : (T : ℝ) ^ (1 - a) * (T : ℝ) ^ a = (T : ℝ) := by
          rw [← Real.rpow_add hT_pos, sub_add_cancel, Real.rpow_one]
        exact (div_eq_iff (Real.rpow_pos_of_pos hT_pos a).ne').mpr h1.symm
      calc (η₀ / 2) * (T : ℝ) ^ (1 - a)
          = ((T : ℝ) / 2) * (η₀ / (T : ℝ) ^ a) := by rw [← hT_split]; ring
        _ ≤ (K : ℝ) * (η₀ / (T : ℝ) ^ a) :=
            mul_le_mul_of_nonneg_right hK_half (by positivity)
        _ = ∑ _ ∈ Finset.Ico t₁ T, (η₀ / (T : ℝ) ^ a) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ S := Finset.sum_le_sum hterm
    have hS_pos : 0 < S := lt_of_lt_of_le
      (mul_pos (div_pos hη₀ zero_lt_two) (Real.rpow_pos_of_pos hT_pos _)) hS_ge
    obtain ⟨t_min, ht_mem, ht_min⟩ := Finset.exists_min_image (Finset.Ico t₁ T)
      (fun t ↦ ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) ⟨t₁, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hmin_le_avg : (∫ ω, ‖ermGrad grad (W t_min ω)‖ ^ 2 ∂μ) ≤
        (∑ t ∈ Finset.Ico t₁ T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S := by
      rw [le_div_iff₀' hS_pos]
      calc S * ∫ ω, ‖ermGrad grad (W t_min ω)‖ ^ 2 ∂μ
          = ∑ t ∈ Finset.Ico t₁ T, η t * ∫ ω, ‖ermGrad grad (W t_min ω)‖ ^ 2 ∂μ :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ t ∈ Finset.Ico t₁ T, η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ :=
            Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (ht_min t ht) (hη t).le
    have havg_eq : C₁ / S + (C₂ / S) * (∑' t : ℕ, (η t) ^ (1 + ν)) +
        (C₃ / S) * (∑' t : ℕ, (η t) ^ (1 + ν) / (b t : ℝ) ^ (p - 1)) = M_num / S := by
      dsimp only [M_num]; ring
    have hsq_bound : ∫ ω, ‖ermGrad grad (W t_min ω)‖ ^ 2 ∂μ ≤
        (C_tail / (T : ℝ) ^ ((1 - a) / 2)) ^ 2 := by
      have h1 : ∫ ω, ‖ermGrad grad (W t_min ω)‖ ^ 2 ∂μ ≤ M_pos / S := by
        calc ∫ ω, ‖ermGrad grad (W t_min ω)‖ ^ 2 ∂μ
            ≤ M_num / S := hmin_le_avg.trans (hfull.trans_eq havg_eq)
          _ ≤ M_pos / S := div_le_div_of_nonneg_right
              ((le_max_left M_num 0).trans (by dsimp only [M_pos]; linarith)) hS_pos.le
      have h2 : M_pos / S ≤ M_pos / ((η₀ / 2) * (T : ℝ) ^ (1 - a)) :=
        div_le_div_of_nonneg_left hM_pos.le
          (mul_pos (div_pos hη₀ zero_lt_two) (Real.rpow_pos_of_pos hT_pos _)) hS_ge
      have h3 : (C_tail / (T : ℝ) ^ ((1 - a) / 2)) ^ 2 =
          M_pos / ((η₀ / 2) * (T : ℝ) ^ (1 - a)) := by
        dsimp only [C_tail]
        rw [div_pow, Real.sq_sqrt (by positivity), ← Real.rpow_two ((T : ℝ) ^ ((1 - a) / 2)),
          ← Real.rpow_mul hT_pos.le, show ((1 - a) / 2) * 2 = 1 - a by ring]
        field_simp [hη₀.ne', (Real.rpow_pos_of_pos hT_pos (1 - a)).ne']
      exact (h1.trans h2).trans_eq h3.symm
    obtain ⟨_, hsq_int, hgr_int⟩ := sgd_integrable_erm_and_grad hA hP hW h1νp t_min
    have hcs := (sq_integral_le_integral_sq hgr_int.norm hsq_int).trans hsq_bound
    have hrhs_nn : 0 ≤ C_tail / (T : ℝ) ^ ((1 - a) / 2) :=
      div_nonneg hC_tail_pos.le (Real.rpow_nonneg hT_pos.le _)
    have hlhs_nn : 0 ≤ ∫ ω, ‖ermGrad grad (W t_min ω)‖ ∂μ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    refine ⟨t_min, Finset.mem_range.mpr (Finset.mem_Ico.mp ht_mem).2, ?_⟩
    have hle_tail : ∫ ω, ‖ermGrad grad (W t_min ω)‖ ∂μ ≤ C_tail / (T : ℝ) ^ ((1 - a) / 2) := by
      nlinarith
    exact hle_tail.trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hT_pos.le _))
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    have hT_le : (T : ℝ) ≤ 2 * (t₁ : ℝ) + 1 := by
      have h1 : T ≤ 2 * t₁ + 1 := by omega
      exact_mod_cast h1
    have hrpow_le : (T : ℝ) ^ ((1 - a) / 2) ≤ (2 * (t₁ : ℝ) + 1) ^ ((1 - a) / 2) :=
      Real.rpow_le_rpow hT_pos.le hT_le hexp_nn
    have hg0_nn : 0 ≤ ∫ ω, ‖ermGrad grad (W 0 ω)‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hTp_pos : 0 < (T : ℝ) ^ ((1 - a) / 2) := Real.rpow_pos_of_pos hT_pos _
    have hle_init : ∫ ω, ‖ermGrad grad (W 0 ω)‖ ∂μ ≤ C_init / (T : ℝ) ^ ((1 - a) / 2) := by
      rw [le_div_iff₀ hTp_pos]
      dsimp only [C_init]
      have hmul := mul_le_mul_of_nonneg_left hrpow_le (by linarith : 0 ≤
        (∫ ω, ‖ermGrad grad (W 0 ω)‖ ∂μ) + 1)
      linarith
    exact hle_init.trans (div_le_div_of_nonneg_right (le_max_right _ _) hTp_pos.le)

end UpperConvergenceRate

/-! ### Lower Cesàro convergence rate -/

section LowerConvergenceRate

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n]

private lemma localConvex_integrable_erm_and_grad {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ} {t₂ t : ℕ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hL : LocalConvexDescentAssumption μ (erm f) W t₂) (ht : t₂ ≤ t) :
    Integrable (fun ω ↦ erm f (W t ω)) μ ∧
      Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have h1ν_pos : 0 < 1 + ν := by linarith [hA.nu_pos]
  have hL_pos : 0 < avgHolderConst L := hA.avgHolderConst_pos
  obtain ⟨WStar, B, hB_pos, _, hmem⟩ := hL.local_convex
  let M_up : ℝ := erm f WStar + ‖ermGrad grad WStar‖ * B +
    (avgHolderConst L / (1 + ν)) * B ^ (1 + ν)
  let M_bd : ℝ := max |avgLowerBound fStar| |M_up|
  have herm_int : Integrable (fun ω ↦ erm f (W t ω)) μ := by
    refine Integrable.mono' (integrable_const M_bd)
      (hA.continuous_erm.measurable.comp
        (hP.measurable_W t)).stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards [hmem t ht] with ω hω
    have hnorm_le : ‖W t ω - WStar‖ ≤ B := mem_closedBall_iff_norm.mp hω
    have hlo : avgLowerBound fStar ≤ erm f (W t ω) := hA.avgLowerBound_le (W t ω)
    have hdesc := erm_descent_ineq hA (W t ω) WStar
    have hinner : ⟪ermGrad grad WStar, W t ω - WStar⟫_ℝ ≤ ‖ermGrad grad WStar‖ * B :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg _)))
    have hcurv : (avgHolderConst L / (1 + ν)) * ‖W t ω - WStar‖ ^ (1 + ν) ≤
        (avgHolderConst L / (1 + ν)) * B ^ (1 + ν) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hnorm_le h1ν_pos.le) (by positivity)
    have hhi : erm f (W t ω) ≤ M_up := by dsimp only [M_up]; linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_abs_self (-avgLowerBound fStar), abs_neg (avgLowerBound fStar),
      le_max_left |avgLowerBound fStar| |M_up|],
      by linarith [le_abs_self M_up, le_max_right |avgLowerBound fStar| |M_up|]⟩
  let C_sq : ℝ := ((1 + ν) / ν) * (avgHolderConst L) ^ (1 / ν)
  have hdom_sq : Integrable
      (fun ω ↦ (1 : ℝ) + C_sq * (erm f (W t ω) - avgLowerBound fStar)) μ :=
    (integrable_const 1).add ((herm_int.sub (integrable_const _)).const_mul C_sq)
  have hsq_int : Integrable (fun ω ↦ ‖ermGrad grad (W t ω)‖ ^ 2) μ := by
    refine Integrable.mono' hdom_sq
      ((stronglyMeasurable_of_measurable_matrix
        (hA.continuous_ermGrad.measurable.comp (hP.measurable_W t))).norm.pow
        2).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact ermGrad_norm_sq_le hA (W t ω)
  exact ⟨herm_int, hsq_int⟩

/-- **Theorem 3.3**: Cesàro lower convergence rate bound
for mini-batch SGD over `t ∈ Finset.Ico t₂ (T + t₂)` (`1 ≤ T`) under `HolderErmAssumption`,
`StochasticBatchProcess`, and `LocalConvexDescentAssumption` (without requiring `1 + ν ≤ p`),
establishing both the finite-horizon telescoping lower bound and the `C₄ / ∑ η_t` lower bound. -/
theorem sgd_convergence_rate_lower {N : ℕ} {ν p σ : ℝ} {L fStar : Fin N → ℝ}
    {f : Fin N → Matrix m n ℝ → ℝ} {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ}
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {b : ℕ → ℕ} {η : ℕ → ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hP : StochasticBatchProcess μ ℱ p σ b (ermGrad grad) g W ξ)
    (hW : ∀ t : ℕ, ∀ ω : Ω,
      W (t + 1) ω = W t ω - η t • miniBatchGrad (b t) g (ξ t ω) (W t ω))
    (hη : ∀ t : ℕ, 0 < η t)
    {t₂ : ℕ} (hL : LocalConvexDescentAssumption μ (erm f) W t₂)
    {T : ℕ} (hT : 1 ≤ T) :
    let S := ∑ t ∈ Finset.Ico t₂ (T + t₂), η t
    let C₄ := sInf
      {x : ℝ | ∃ t : ℕ, t₂ ≤ t ∧ x = (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W t ω) ∂μ)}
    0 < S ∧
      ((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) / S ≤
        (∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S ∧
      C₄ / S ≤
        (∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  intro S C₄
  have hS_pos : 0 < S := sum_Ico_eta_pos hη t₂ hT
  have hstep : ∀ t : ℕ, t₂ ≤ t →
      (∫ ω, erm f (W t ω) ∂μ) - (∫ ω, erm f (W (t + 1) ω) ∂μ) ≤
        η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ := fun t ht ↦ by
    obtain ⟨herm_t, hsq_t⟩ := localConvex_integrable_erm_and_grad hA hP hL ht
    have herm_t1 := (localConvex_integrable_erm_and_grad hA hP hL (ht.trans (Nat.le_succ t))).1
    let I_fn : Ω → ℝ := fun ω ↦ ⟪ermGrad grad (W t ω), -miniBatchGrad (b t) g (ξ t ω) (W t ω)⟫_ℝ
    have hI_int : Integrable I_fn μ := sgd_descent_dir_integrable hP t hsq_t
    have hae : ∀ᵐ ω ∂μ, erm f (W t ω) + η t * I_fn ω ≤ erm f (W (t + 1) ω) := by
      filter_upwards [hL.ae_erm_succ_ge hA ht] with ω hω
      have hsub : W (t + 1) ω - W t ω = η t • (-miniBatchGrad (b t) g (ξ t ω) (W t ω)) := by
        rw [hW t ω, sub_sub_cancel_left, smul_neg]
      rw [hsub, frobenius_inner_smul_right] at hω
      exact hω
    have hImul : Integrable (fun ω ↦ η t * I_fn ω) μ := hI_int.const_mul (η t)
    have hint_le : (∫ ω, (erm f (W t ω) + η t * I_fn ω) ∂μ) ≤ ∫ ω, erm f (W (t + 1) ω) ∂μ :=
      integral_mono_ae (herm_t.add hImul) herm_t1 hae
    rw [integral_add herm_t hImul, integral_const_mul] at hint_le
    have hI_eval : ∫ ω, I_fn ω ∂μ = -∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ := by
      have hm_le : pastSigma ℱ t ≤ mΩ := by
        simpa only [pastFiltration_apply] using (pastFiltration ℱ).le t
      rw [← integral_condExp hm_le]
      exact (integral_congr_ae (sgd_descent_dir_condExp hP t hsq_t)).trans (integral_neg _)
    rw [hI_eval] at hint_le
    linarith
  have hsum_le : (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ) ≤
      ∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ := by
    rw [← sum_Ico_sub_succ (fun t ↦ ∫ ω, erm f (W t ω) ∂μ) t₂ T]
    exact Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_Ico.mp ht).1
  have htel_div : ((∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ)) / S ≤
      (∑ t ∈ Finset.Ico t₂ (T + t₂), η t * ∫ ω, ‖ermGrad grad (W t ω)‖ ^ 2 ∂μ) / S :=
    div_le_div_of_nonneg_right hsum_le hS_pos.le
  have hc4_le : C₄ ≤ (∫ ω, erm f (W t₂ ω) ∂μ) - (∫ ω, erm f (W (T + t₂) ω) ∂μ) :=
    csInf_le hL.diff_bddBelow ⟨T + t₂, Nat.le_add_left t₂ T, rfl⟩
  exact ⟨hS_pos, htel_div, (div_le_div_of_nonneg_right hc4_le hS_pos.le).trans htel_div⟩

end LowerConvergenceRate

end Papers.arxiv_2603_15059

end
