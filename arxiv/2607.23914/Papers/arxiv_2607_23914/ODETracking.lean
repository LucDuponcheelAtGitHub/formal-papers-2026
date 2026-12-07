module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Papers.arxiv_2607_23914.FiltrationAndProb
public import Papers.arxiv_2607_23914.ParametersAndODE
public import Papers.arxiv_2607_23914.ComponentIndependence
public import Papers.arxiv_2607_23914.MainRecursion
public import Papers.arxiv_2607_23914.SphericalRecursion

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Logistic ODE Tracking and Supercritical Lyapunov Energy Drift

Deterministic ODE tracking (`lemma:ode_tracking`) and supercritical squared-overlap energy drift
estimates (`thm:supercritical`) for both ordinary Oja's algorithm and spherical Oja's algorithm in
Apratim Dey, *The Phase Transition in Online PCA Depends on $n/d\log(d)$, not $n/d$*
(`arXiv:2607.23914v2`).

## Main declarations

* `oja_ode_tracking_step`, `spherical_ode_tracking_step`: general $k$-step $L^1$ tracking error
  bounds against `logisticOdeSol (alpha θ δ) (beta θ δ)`.
* `lemma_ode_tracking`, `lemma_ode_tracking_of_le_mul`, `spherical_ode_tracking`,
  `spherical_ode_tracking_of_le_mul`: horizon bounds for $k \le 2 t_d d$ and $k \le M_t d$.
* `tendsto_log_log_ode_error`: vanishing of the ODE tracking error bound for $t_d = \log\log d$.
* `oja_supercritical_energy_drift`, `spherical_supercritical_energy_drift`: supercritical Lyapunov
  energy drift bounds $\mathbb{E}[(\rho_k^2 - \rho_*^2)^2] \le \mathbb{E}[(\rho_l^2 - \rho_*^2)^2]
  + C (k - l) / d^2$ for all $l \le k$.

## Source correspondence

* `sections/proofs.tex` (`lemma:ode_tracking`, lines 374–424; proof of `thm:supercritical`,
  lines 500–515; spherical counterparts via `lemma:BAGJ_recursion` in `thm:BAGJ`).

## Formalization Notes

None in the results of this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology MeasureTheory

namespace Papers.arxiv_2607_23914

/-! ### 1. Private Probability, Martingale, and ODE Tracking Helpers -/

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf1 : Integrable (fun ω ↦ |f ω|) P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 + 2 * t * (∫ ω, |f ω| ∂P) + ∫ ω, f ω ^ 2 ∂P := fun t ↦ by
    have h1 : Integrable (fun ω ↦ t ^ 2 + 2 * t * |f ω|) P :=
      (integrable_const (t ^ 2)).add (hf1.const_mul (2 * t))
    have hnn : 0 ≤ ∫ ω, (t ^ 2 + 2 * t * |f ω| + f ω ^ 2) ∂P := integral_nonneg fun ω ↦ by
      rw [show t ^ 2 + 2 * t * |f ω| + f ω ^ 2 = (t + |f ω|) ^ 2 by rw [← sq_abs (f ω)]; ring]
      exact sq_nonneg _
    rw [integral_add h1 hf2, integral_add (integrable_const (t ^ 2)) (hf1.const_mul (2 * t)),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hnn
    exact hnn
  exact Real.le_sqrt_of_sq_le (by linarith [hquad (-(∫ ω, |f ω| ∂P))])

private lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  have hdom : Integrable (fun ω ↦ f ω ^ 2 + g ω ^ 2) P := hf2.add hg2
  refine hdom.mono' (hf_m.mul hg_m).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]

private lemma integrable_pow_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {m n : ℕ} (hf_m : Measurable f) (hmn : m ≤ n)
    (hfn : Integrable (fun ω ↦ |f ω| ^ n) P) :
    Integrable (fun ω ↦ |f ω| ^ m) P := by
  have hdom : Integrable (fun ω ↦ (1 : ℝ) + |f ω| ^ n) P := (integrable_const (1 : ℝ)).add hfn
  refine hdom.mono' ((continuous_abs.measurable.comp hf_m).pow_const m).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) m)]
  rcases le_or_gt |f ω| 1 with hle | hgt
  · have : |f ω| ^ m ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hle m
    linarith [pow_nonneg (abs_nonneg (f ω)) n]
  · linarith [pow_le_pow_right₀ hgt.le hmn]

private lemma measurable_ojaOverlap_streaming {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j)) (j : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas j]
      (fun ω ↦ ojaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) j) := by
  rw [show (fun ω ↦ ojaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) j) = fun ω ↦
      ⟪(ojaIterate δ (vHat₀ ω) (fun m ↦ X m ω) j : EuclideanSpace ℝ (Fin d)), v₀⟫ from
    funext fun ω ↦ ojaOverlap_def δ v₀ _ _ j]
  exact continuous_inner.measurable.comp ((continuous_subtype_val.measurable.comp
    (measurable_ojaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas j)).prodMk
    measurable_const)

private lemma measurable_sphericalOjaOverlap_streaming {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (δ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d))
    {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hvHat₀_meas : Measurable vHat₀) (hX_meas : ∀ j, Measurable (X j)) (j : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀_meas hX_meas j]
      (fun ω ↦ sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) j) := by
  rw [show (fun ω ↦ sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun m ↦ X m ω) j) = fun ω ↦
      ⟪(sphericalOjaIterate δ (vHat₀ ω) (fun m ↦ X m ω) j : EuclideanSpace ℝ (Fin d)), v₀⟫ from
    funext fun ω ↦ sphericalOjaOverlap_def δ v₀ _ _ j]
  exact continuous_inner.measurable.comp ((continuous_subtype_val.measurable.comp
    (measurable_sphericalOjaIterate_streamingFiltration δ vHat₀ X hvHat₀_meas hX_meas j)).prodMk
    measurable_const)

private lemma integral_sq_sum_martingale_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {M : ℕ → Ω → ℝ} {C : ℝ}
    (hM_adapt : ∀ k, Measurable[ℱ (k + 1)] (M k))
    (hM_sq : ∀ k, Integrable (fun ω ↦ M k ω ^ 2) P ∧ ∫ ω, M k ω ^ 2 ∂P ≤ C)
    (hM_zero : ∀ k, P[M k | ℱ k] =ᵐ[P] 0) (n₀ K : ℕ) :
    Integrable (fun ω ↦ (∑ l ∈ Finset.range K, M (n₀ + l) ω) ^ 2) P ∧
      ∫ ω, (∑ l ∈ Finset.range K, M (n₀ + l) ω) ^ 2 ∂P ≤ C * (K : ℝ) := by
  have hM_meas : ∀ k, Measurable (M k) := fun k ↦ (hM_adapt k).mono (ℱ.le (k + 1)) le_rfl
  have hM_int : ∀ k, Integrable (M k) P := fun k ↦
    (integrable_pow_of_le (hM_meas k) (by norm_num : 1 ≤ 2)
      (by simpa only [sq_abs] using (hM_sq k).1)).mono' (hM_meas k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, pow_one])
  induction K with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih =>
    set S : Ω → ℝ := fun ω ↦ ∑ l ∈ Finset.range k, M (n₀ + l) ω
    have hS_F : Measurable[ℱ (n₀ + k)] S := Finset.measurable_sum (Finset.range k) fun l hl ↦
      (hM_adapt (n₀ + l)).mono (ℱ.mono (by have := Finset.mem_range.mp hl; omega)) le_rfl
    have hSM_int : Integrable (fun ω ↦ S ω * M (n₀ + k) ω) P :=
      integrable_mul_of_sq (hS_F.mono (ℱ.le (n₀ + k)) le_rfl) (hM_meas (n₀ + k)) ih.1
        (hM_sq (n₀ + k)).1
    have hSM_zero : ∫ ω, S ω * M (n₀ + k) ω ∂P = 0 := by
      have hpull := condExp_mul_of_stronglyMeasurable_left hS_F.stronglyMeasurable hSM_int
        (hM_int (n₀ + k))
      have hzero : P[S * M (n₀ + k) | ℱ (n₀ + k)] =ᵐ[P] 0 := by
        filter_upwards [hpull, hM_zero (n₀ + k)] with ω h1 h2
        simpa [Pi.mul_apply, Pi.zero_apply, h2] using h1
      calc ∫ ω, S ω * M (n₀ + k) ω ∂P = ∫ ω, P[S * M (n₀ + k) | ℱ (n₀ + k)] ω ∂P :=
            (integral_condExp (ℱ.le (n₀ + k))).symm
        _ = ∫ _ : Ω, (0 : ℝ) ∂P := integral_congr_ae hzero
        _ = 0 := integral_zero _ _
    have hEq : (fun ω ↦ (∑ l ∈ Finset.range (k + 1), M (n₀ + l) ω) ^ 2) =
        fun ω ↦ S ω ^ 2 + 2 * (S ω * M (n₀ + k) ω) + M (n₀ + k) ω ^ 2 :=
      funext fun ω ↦ by rw [Finset.sum_range_succ]; dsimp only [S]; ring
    have hint12 : Integrable (fun ω ↦ S ω ^ 2 + 2 * (S ω * M (n₀ + k) ω)) P :=
      ih.1.add (hSM_int.const_mul 2)
    refine ⟨hEq ▸ hint12.add (hM_sq (n₀ + k)).1, ?_⟩
    rw [hEq, integral_add hint12 (hM_sq (n₀ + k)).1, integral_add ih.1 (hSM_int.const_mul 2),
      integral_const_mul, hSM_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, mul_add,
      mul_one]
    exact add_le_add ih.2 (hM_sq (n₀ + k)).2

private lemma alpha_le_beta {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) : alpha θ δ ≤ beta θ δ := by
  rw [alpha_def, beta_def]
  linarith [show 0 ≤ δ * θ ^ 2 * (δ / 2) by positivity, show 0 ≤ δ * (δ / 2) by positivity]

private lemma unfolded_ode_error {α β dR : ℝ} (hα : 0 < α) (hd : dR ≠ 0) {ρ M R : ℕ → ℝ} (n₀ : ℕ)
    (hrec : ∀ k, ρ (k + 1) = (1 + α / dR) * ρ k - β * ρ k ^ 3 / dR + M k / dR + R k / dR ^ 2)
    (j : ℕ) :
    let φ : ℝ → ℝ := logisticOdeSol α β (ρ n₀)
    ρ (n₀ + j) - φ ((j : ℝ) / dR) =
      (1 / dR) * ∑ l ∈ Finset.range j, (logisticDrift α β (ρ (n₀ + l)) -
        logisticDrift α β (φ ((l : ℝ) / dR))) +
      (1 / dR) * ∑ l ∈ Finset.range j, M (n₀ + l) +
      (1 / dR ^ 2) * ∑ l ∈ Finset.range j, R (n₀ + l) -
      ∑ l ∈ Finset.range j, (φ (((l + 1 : ℕ) : ℝ) / dR) - φ ((l : ℝ) / dR) -
        (1 / dR) * logisticDrift α β (φ ((l : ℝ) / dR))) := by
  dsimp only; set φ : ℝ → ℝ := logisticOdeSol α β (ρ n₀)
  induction j with
  | zero => simp [φ, zero_div, logisticOdeSol_zero hα]
  | succ j ih =>
    have hstep : ρ (n₀ + (j + 1)) = ρ (n₀ + j) + (1 / dR) * logisticDrift α β (ρ (n₀ + j)) +
        (1 / dR) * M (n₀ + j) + (1 / dR ^ 2) * R (n₀ + j) := by
      rw [show n₀ + (j + 1) = (n₀ + j) + 1 by omega, hrec (n₀ + j), logisticDrift_def]
      field_simp [hd]; ring
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    linarith [ih]

private lemma abstract_ode_tracking_step {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {θ δ CM CR : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) (hCM : 0 < CM) (hCR : 0 < CR)
    {d : ℕ} (hd : 2 ≤ d) {ρ M R : ℕ → Ω → ℝ}
    (hρ_meas : ∀ k, Measurable (ρ k)) (hρ_le : ∀ k ω, |ρ k ω| ≤ 1)
    (hM_adapt : ∀ k, Measurable[ℱ (k + 1)] (M k))
    (hM_sq : ∀ k, Integrable (fun ω ↦ M k ω ^ 2) P ∧ ∫ ω, M k ω ^ 2 ∂P ≤ CM)
    (hM_zero : ∀ k, P[M k | ℱ k] =ᵐ[P] 0)
    (hR_abs : ∀ k, Integrable (fun ω ↦ |R k ω|) P ∧ ∫ ω, |R k ω| ∂P ≤ CR)
    (hrec : ∀ k ω, ρ (k + 1) ω = (1 + alpha θ δ / (d : ℝ)) * ρ k ω -
      beta θ δ * ρ k ω ^ 3 / (d : ℝ) + M k ω / (d : ℝ) + R k ω / (d : ℝ) ^ 2)
    (n₀ K : ℕ) :
    let α := alpha θ δ
    let β := beta θ δ
    let CT := (α + 3 * β) * (α + β) / 2
    let C := max (max (Real.sqrt CM) (CR + CT)) (α + 3 * β)
    ∫ ω, |ρ (n₀ + K) ω - logisticOdeSol α β (ρ n₀ ω) ((K : ℝ) / (d : ℝ))| ∂P ≤
      C * (Real.sqrt (K : ℝ) / (d : ℝ) + (K : ℝ) / (d : ℝ) ^ 2) *
        Real.exp (C * ((K : ℝ) / (d : ℝ))) := by
  dsimp only
  set α := alpha θ δ; set β := beta θ δ; set CT := (α + 3 * β) * (α + β) / 2
  set C := max (max (Real.sqrt CM) (CR + CT)) (α + 3 * β); set dR : ℝ := (d : ℝ)
  have hα : 0 < α := alpha_pos hδ hδ2; have hβ : 0 < β := beta_pos hθ hδ
  have hαβ : α ≤ β := alpha_le_beta hθ hδ
  have hd_pos : 0 < dR := by change (0 : ℝ) < (d : ℝ); exact_mod_cast (by omega : 0 < d)
  set φ : Ω → ℝ → ℝ := fun ω t ↦ logisticOdeSol α β (ρ n₀ ω) t
  set e : ℕ → Ω → ℝ := fun j ω ↦ ρ (n₀ + j) ω - φ ω ((j : ℝ) / dR)
  have hφ_meas : ∀ t : ℝ, Measurable fun ω ↦ φ ω t := fun t ↦ by
    have hEq : (fun ω ↦ φ ω t) = fun ω ↦ Real.sqrt α * ρ n₀ ω * Real.exp (α * t) /
        Real.sqrt (α + β * ρ n₀ ω ^ 2 * (Real.exp (2 * α * t) - 1)) :=
      funext fun ω ↦ logisticOdeSol_def α β (ρ n₀ ω) t
    rw [hEq]; have hρ0 := hρ_meas n₀; fun_prop
  have hφ_le : ∀ {t : ℝ}, 0 ≤ t → ∀ ω, |φ ω t| ≤ 1 := fun ht ω ↦
    abs_logisticOdeSol_le_one hα hαβ (hρ_le n₀ ω) ht
  have he_int : ∀ j, Integrable (fun ω ↦ |e j ω|) P := fun j ↦
    Integrable.of_bound
      (continuous_abs.measurable.comp ((hρ_meas (n₀ + j)).sub (hφ_meas _))).aestronglyMeasurable 2
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans <| by
          linarith [hρ_le (n₀ + j) ω, hφ_le (div_nonneg (Nat.cast_nonneg j) hd_pos.le) ω])
  have hM_meas : ∀ k, Measurable (M k) := fun k ↦ (hM_adapt k).mono (ℱ.le (k + 1)) le_rfl
  set a : ℝ := Real.sqrt CM * Real.sqrt (K : ℝ) / dR + (CR + CT) * (K : ℝ) / dR ^ 2
  set b : ℝ := (α + 3 * β) / dR
  have hrec_m : ∀ j ≤ K, ∫ ω, |e j ω| ∂P ≤ a + b * ∑ l ∈ Finset.range j, ∫ ω, |e l ω| ∂P := by
    intro j hjK
    set S_M : Ω → ℝ := fun ω ↦ ∑ l ∈ Finset.range j, M (n₀ + l) ω
    have hSM_sq := integral_sq_sum_martingale_le ℱ hM_adapt hM_sq hM_zero n₀ j
    have hSM_abs_int : Integrable (fun ω ↦ |S_M ω|) P := by
      simpa only [pow_one] using integrable_pow_of_le
        (Finset.measurable_sum (Finset.range j) fun l _ ↦ hM_meas (n₀ + l)) (by norm_num : 1 ≤ 2)
        (by simpa only [sq_abs] using hSM_sq.1)
    have hSM_bd : (1 / dR) * ∫ ω, |S_M ω| ∂P ≤ Real.sqrt CM * Real.sqrt (K : ℝ) / dR := by
      have hcs : ∫ ω, |S_M ω| ∂P ≤ Real.sqrt CM * Real.sqrt (K : ℝ) :=
        ((integral_abs_le_sqrt_integral_sq hSM_abs_int hSM_sq.1).trans
          (Real.sqrt_le_sqrt hSM_sq.2)).trans <| by
            rw [Real.sqrt_mul hCM.le]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hjK))
              (Real.sqrt_nonneg CM)
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
    set f1 : Ω → ℝ := fun ω ↦ b * ∑ l ∈ Finset.range j, |e l ω|
    set f2 : Ω → ℝ := fun ω ↦ (1 / dR) * |S_M ω|
    set f3 : Ω → ℝ := fun ω ↦ (1 / dR ^ 2) * ∑ l ∈ Finset.range j, |R (n₀ + l) ω|
    set c4 : ℝ := CT * (j : ℝ) / dR ^ 2
    have hf1_int : Integrable f1 P :=
      (integrable_finsetSum (Finset.range j) fun l _ ↦ he_int l).const_mul b
    have hf2_int : Integrable f2 P := hSM_abs_int.const_mul (1 / dR)
    have hf3_int : Integrable f3 P :=
      (integrable_finsetSum (Finset.range j) fun l _ ↦ (hR_abs (n₀ + l)).1).const_mul (1 / dR ^ 2)
    have hpt : ∀ ω, |e j ω| ≤ f1 ω + f2 ω + f3 ω + c4 := fun ω ↦ by
      have hunf := unfolded_ode_error hα hd_pos.ne' (ρ := fun k ↦ ρ k ω) (M := fun k ↦ M k ω)
        (R := fun k ↦ R k ω) n₀ (fun k ↦ hrec k ω) j
      dsimp only at hunf
      set t1 := (1 / dR) * ∑ l ∈ Finset.range j, (logisticDrift α β (ρ (n₀ + l) ω) -
        logisticDrift α β (φ ω ((l : ℝ) / dR)))
      set t2 := (1 / dR) * S_M ω
      set t3 := (1 / dR ^ 2) * ∑ l ∈ Finset.range j, R (n₀ + l) ω
      set t4 := ∑ l ∈ Finset.range j, (φ ω (((l + 1 : ℕ) : ℝ) / dR) - φ ω ((l : ℝ) / dR) -
        (1 / dR) * logisticDrift α β (φ ω ((l : ℝ) / dR)))
      have hd1 : |t1| ≤ f1 ω := by
        dsimp only [t1]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / dR)]
        calc _ ≤ (1 / dR) * ∑ l ∈ Finset.range j, (α + 3 * β) * |e l ω| :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun l _ ↦ logisticDrift_lipschitz hα hβ (hρ_le (n₀ + l) ω)
                  (hφ_le (div_nonneg (Nat.cast_nonneg l) hd_pos.le) ω))) (by positivity)
          _ = f1 ω := by dsimp only [f1, b]; rw [← Finset.mul_sum]; ring
      have hd2 : |t2| = f2 ω := by
        dsimp only [t2, f2]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / dR)]
      have hd3 : |t3| ≤ f3 ω := by
        dsimp only [t3, f3]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / dR ^ 2)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      have hd4 : |t4| ≤ c4 := by
        have hterm : ∀ l ∈ Finset.range j,
            |φ ω (((l + 1 : ℕ) : ℝ) / dR) - φ ω ((l : ℝ) / dR) -
              (1 / dR) * logisticDrift α β (φ ω ((l : ℝ) / dR))| ≤ CT * (1 / dR) ^ 2 := fun l _ ↦ by
          rw [show (((l + 1 : ℕ) : ℝ) / dR) = (l : ℝ) / dR + 1 / dR by
            rw [Nat.cast_add, Nat.cast_one, add_div]]
          exact abs_logisticOdeSol_taylor_sub_le hα hαβ (hρ_le n₀ ω)
            (div_nonneg (Nat.cast_nonneg l) hd_pos.le) (by positivity)
        exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans_eq <| by
          dsimp only [c4]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      rw [show e j ω = t1 + t2 + t3 - t4 from hunf]
      linarith [abs_sub (t1 + t2 + t3) t4, abs_add_le (t1 + t2) t3, abs_add_le t1 t2]
    have hf12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := hf1_int.add hf2_int
    have hf123 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω) P := hf12.add hf3_int
    have hf1234 : Integrable (fun ω ↦ f1 ω + f2 ω + f3 ω + c4) P := hf123.add (integrable_const c4)
    have hG_eval : ∫ ω, (f1 ω + f2 ω + f3 ω + c4) ∂P =
        b * (∑ l ∈ Finset.range j, ∫ ω, |e l ω| ∂P) + (1 / dR) * (∫ ω, |S_M ω| ∂P) +
        (1 / dR ^ 2) * (∑ l ∈ Finset.range j, ∫ ω, |R (n₀ + l) ω| ∂P) + c4 := by
      rw [integral_add hf123 (integrable_const c4), integral_add hf12 hf3_int,
        integral_add hf1_int hf2_int, integral_const, probReal_univ, one_smul]
      dsimp only [f1, f2, f3]
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum (Finset.range j) (fun l _ ↦ he_int l),
        integral_finsetSum (Finset.range j) (fun l _ ↦ (hR_abs (n₀ + l)).1)]
    have hR_sum : (1 / dR ^ 2) * (∑ l ∈ Finset.range j, ∫ ω, |R (n₀ + l) ω| ∂P) ≤
        CR * (K : ℝ) / dR ^ 2 := by
      have h1 : ∑ l ∈ Finset.range j, ∫ ω, |R (n₀ + l) ω| ∂P ≤ (K : ℝ) * CR :=
        (Finset.sum_le_sum fun l _ ↦ (hR_abs (n₀ + l)).2).trans <| by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjK) hCR.le
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have hCT_le : c4 ≤ CT * (K : ℝ) / dR ^ 2 := by
      have hjK_r : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hjK
      have hCT_nn : 0 ≤ CT := by dsimp only [CT]; positivity
      dsimp only [c4]; gcongr
    have hmono := integral_mono (he_int j) hf1234 hpt
    rw [hG_eval] at hmono; dsimp only [a]
    linarith [show (CR + CT) * (K : ℝ) / dR ^ 2 = CR * (K : ℝ) / dR ^ 2 + CT * (K : ℝ) / dR ^ 2
      by ring]
  have hgron : ∫ ω, |e K ω| ∂P ≤ a * Real.exp (b * (K : ℝ)) :=
    discrete_gronwall_le_of_le (m := fun j ↦ ∫ ω, |e j ω| ∂P)
      (by dsimp only [a, CT]; positivity) (by dsimp only [b]; positivity) hrec_m le_rfl
  have hC1 : Real.sqrt CM ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : CR + CT ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : α + 3 * β ≤ C := le_max_right _ _
  have ha_le : a ≤ C * (Real.sqrt (K : ℝ) / dR + (K : ℝ) / dR ^ 2) := by
    dsimp only [a]
    linarith [show Real.sqrt CM * Real.sqrt (K : ℝ) / dR ≤ C * (Real.sqrt (K : ℝ) / dR) by
        rw [mul_div_assoc]; gcongr,
      show (CR + CT) * (K : ℝ) / dR ^ 2 ≤ C * ((K : ℝ) / dR ^ 2) by rw [mul_div_assoc]; gcongr]
  have hexp_le : Real.exp (b * (K : ℝ)) ≤ Real.exp (C * ((K : ℝ) / dR)) :=
    Real.exp_le_exp.mpr <| by dsimp only [b]; rw [div_mul_eq_mul_div, ← mul_div_assoc]; gcongr
  exact hgron.trans (mul_le_mul ha_le hexp_le (Real.exp_pos _).le (by dsimp only [C]; positivity))

private lemma ode_tracking_step_to_mul {C : ℝ} (hC : 0 < C) {d k : ℕ} (hd : 2 ≤ d)
    {Mt : ℝ} (hMt : 0 ≤ Mt) (hk : (k : ℝ) ≤ Mt * (d : ℝ)) :
    C * (Real.sqrt (k : ℝ) / (d : ℝ) + (k : ℝ) / (d : ℝ) ^ 2) *
        Real.exp (C * ((k : ℝ) / (d : ℝ))) ≤
      C * (Real.sqrt (Mt / (d : ℝ)) + Mt / (d : ℝ)) * Real.exp (C * Mt) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hkd : (k : ℝ) / (d : ℝ) ≤ Mt := (div_le_iff₀ hd_pos).mpr hk
  have hsqrt : Real.sqrt (k : ℝ) / (d : ℝ) ≤ Real.sqrt (Mt / (d : ℝ)) :=
    (show Real.sqrt (k : ℝ) / (d : ℝ) ≤ Real.sqrt (Mt * (d : ℝ)) / (d : ℝ) by gcongr).trans_eq <| by
      rw [Real.sqrt_mul hMt, Real.sqrt_div hMt]
      have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      field_simp [hs]; rw [Real.sq_sqrt hd_pos.le]
  have hlin : (k : ℝ) / (d : ℝ) ^ 2 ≤ Mt / (d : ℝ) := by
    rw [show (k : ℝ) / (d : ℝ) ^ 2 = ((k : ℝ) / (d : ℝ)) / (d : ℝ) by ring]; gcongr
  have hexp : Real.exp (C * ((k : ℝ) / (d : ℝ))) ≤ Real.exp (C * Mt) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkd hC.le)
  have hnn1 : 0 ≤ C * (Real.sqrt (k : ℝ) / (d : ℝ) + (k : ℝ) / (d : ℝ) ^ 2) := by positivity
  have hnn2 : 0 ≤ Real.exp (C * ((k : ℝ) / (d : ℝ))) := (Real.exp_pos _).le
  gcongr

private lemma ode_tracking_mul_to_two {C : ℝ} (hC : 0 < C) {d : ℕ} {td : ℝ} :
    C * (Real.sqrt (2 * td / (d : ℝ)) + 2 * td / (d : ℝ)) * Real.exp (C * (2 * td)) ≤
      (2 * C) * (Real.sqrt (td / (d : ℝ)) + td / (d : ℝ)) * Real.exp ((2 * C) * td) := by
  have hsqrt2 : Real.sqrt (2 * td / (d : ℝ)) ≤ 2 * Real.sqrt (td / (d : ℝ)) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
      (Real.sqrt_nonneg _)
  have hadd : Real.sqrt (2 * td / (d : ℝ)) + 2 * td / (d : ℝ) ≤
      2 * (Real.sqrt (td / (d : ℝ)) + td / (d : ℝ)) := by
    linarith [show 2 * td / (d : ℝ) = 2 * (td / (d : ℝ)) by ring]
  have hfac : C * (Real.sqrt (2 * td / (d : ℝ)) + 2 * td / (d : ℝ)) ≤
      (2 * C) * (Real.sqrt (td / (d : ℝ)) + td / (d : ℝ)) := by nlinarith
  rw [show C * (2 * td) = (2 * C) * td by ring]
  exact mul_le_mul_of_nonneg_right hfac (Real.exp_pos _).le

/-! ### 2. ODE Tracking Theorems for Ordinary and Spherical Oja (`lemma:ode_tracking`) -/

/-- General $k$-step ODE tracking bound for ordinary Oja's algorithm (`lemma:ode_tracking`):
for fixed $\theta > 0$ and $0 < \delta < 2\theta^2$, there exists $C > 0$ independent of the
dimension $d \ge 2$, probability space, initial step $n_0$, and horizon $k$ such that
$\mathbb{E}|\rho_{n_0 + k} - \rho_{\mathrm{ODE}}(k / d)| \le C(\sqrt{k}/d + k/d^2)e^{Ck/d}$. -/
theorem oja_ode_tracking_step.{u} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 2 ≤ d → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ j, Measurable (X j)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
      ∀ n₀ k : ℕ,
        ∫ ω, |ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) (n₀ + k) -
          logisticOdeSol (alpha θ δ) (beta θ δ)
            (ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) n₀) ((k : ℝ) / (d : ℝ))| ∂P ≤
        C * (Real.sqrt (k : ℝ) / (d : ℝ) + (k : ℝ) / (d : ℝ) ^ 2) *
          Real.exp (C * ((k : ℝ) / (d : ℝ))) := by
  obtain ⟨CM, hCM_pos, hCM⟩ := ojaMartingaleDiff_moment_bound.{u} θ δ 2
  obtain ⟨CR, hCR_pos, hCR⟩ := ojaRemainder_moment_bound.{u} θ hδ.le 1
  set CT := (alpha θ δ + 3 * beta θ δ) * (alpha θ δ + beta θ δ) / 2
  set C : ℝ := max (max (Real.sqrt CM) (CR + CT)) (alpha θ δ + 3 * beta θ δ)
  refine ⟨C, lt_of_lt_of_le (by have := alpha_pos hδ hδ2; have := beta_pos hθ hδ; positivity)
      (le_max_right _ _),
    fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law
      n₀ k ↦ ?_⟩
  let ℱ := streamingFiltration vHat₀ X hvHat₀_meas hX_meas
  exact abstract_ode_tracking_step ℱ hθ hδ hδ2 hCM_pos hCR_pos hd
    (fun j ↦ (measurable_ojaOverlap_streaming δ v₀ hvHat₀_meas hX_meas j).mono (ℱ.le j) le_rfl)
    (fun j ω ↦ abs_ojaOverlap_le_one δ hv₀ _ _ j)
    (fun j ↦ measurable_ojaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas j)
    (fun j ↦ by
      simpa only [sq_abs] using hCM hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep j (hX_law j))
    (fun j ↦ condExp_ojaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep
      (hX_law j))
    (fun j ↦ by
      simpa only [pow_one] using hCR hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep j (hX_law j))
    (fun j ω ↦ ojaOverlap_main_recursion hd θ δ v₀ (vHat₀ ω) (fun m ↦ X m ω) j) n₀ k

/-- Horizon ODE tracking bound for ordinary Oja's algorithm with arbitrary multiplier
$k \le M_t d$. -/
theorem lemma_ode_tracking_of_le_mul.{u} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 2 ≤ d → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ j, Measurable (X j)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
      ∀ (n₀ k : ℕ) {Mt : ℝ}, 0 ≤ Mt → (k : ℝ) ≤ Mt * (d : ℝ) →
        ∫ ω, |ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) (n₀ + k) -
          logisticOdeSol (alpha θ δ) (beta θ δ)
            (ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) n₀) ((k : ℝ) / (d : ℝ))| ∂P ≤
        C * (Real.sqrt (Mt / (d : ℝ)) + Mt / (d : ℝ)) * Real.exp (C * Mt) := by
  obtain ⟨C, hC_pos, hC⟩ := oja_ode_tracking_step.{u} hθ hδ hδ2
  exact ⟨C, hC_pos, fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep
      hv₀_indep hX_law n₀ k {Mt} hMt hk ↦
    (hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law n₀ k).trans
      (ode_tracking_step_to_mul hC_pos hd hMt hk)⟩

/-- Formalization of `lemma:ode_tracking` (`sections/proofs.tex:374-382`) for ordinary Oja's
algorithm: for any $t_d \ge 0$ and $k \le 2 t_d d$,
$\mathbb{E}|\rho_{n_0 + k} - \rho_{\mathrm{ODE}}(k / d)| \le
C (\sqrt{t_d / d} + t_d / d) e^{C t_d}$. -/
theorem lemma_ode_tracking.{u} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 2 ≤ d → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ j, Measurable (X j)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
      ∀ (n₀ k : ℕ) {td : ℝ}, 0 ≤ td → (k : ℝ) ≤ 2 * td * (d : ℝ) →
        ∫ ω, |ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) (n₀ + k) -
          logisticOdeSol (alpha θ δ) (beta θ δ)
            (ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) n₀) ((k : ℝ) / (d : ℝ))| ∂P ≤
        C * (Real.sqrt (td / (d : ℝ)) + td / (d : ℝ)) * Real.exp (C * td) := by
  obtain ⟨C, hC_pos, hC⟩ := lemma_ode_tracking_of_le_mul.{u} hθ hδ hδ2
  exact ⟨2 * C, by linarith, fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas
      hX_indep hv₀_indep hX_law n₀ k {td} htd hk ↦
    (hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law n₀ k (by linarith) hk).trans
      (ode_tracking_mul_to_two hC_pos)⟩

/-- General $k$-step ODE tracking bound for spherical Oja's algorithm. -/
theorem spherical_ode_tracking_step.{u} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 2 ≤ d → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ j, Measurable (X j)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
      ∀ n₀ k : ℕ,
        ∫ ω, |sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) (n₀ + k) -
          logisticOdeSol (alpha θ δ) (beta θ δ)
            (sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) n₀) ((k : ℝ) / (d : ℝ))| ∂P ≤
        C * (Real.sqrt (k : ℝ) / (d : ℝ) + (k : ℝ) / (d : ℝ) ^ 2) *
          Real.exp (C * ((k : ℝ) / (d : ℝ))) := by
  obtain ⟨CM, hCM_pos, hCM⟩ := sphericalOjaMartingaleDiff_moment_bound.{u} θ δ 2
  obtain ⟨CR, hCR_pos, hCR⟩ := sphericalOjaRemainder_moment_bound.{u} θ δ 1
  set CT := (alpha θ δ + 3 * beta θ δ) * (alpha θ δ + beta θ δ) / 2
  set C : ℝ := max (max (Real.sqrt CM) (CR + CT)) (alpha θ δ + 3 * beta θ δ)
  refine ⟨C, lt_of_lt_of_le (by have := alpha_pos hδ hδ2; have := beta_pos hθ hδ; positivity)
      (le_max_right _ _),
    fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law
      n₀ k ↦ ?_⟩
  let ℱ := streamingFiltration vHat₀ X hvHat₀_meas hX_meas
  exact abstract_ode_tracking_step ℱ hθ hδ hδ2 hCM_pos hCR_pos hd
    (fun j ↦ (measurable_sphericalOjaOverlap_streaming δ v₀ hvHat₀_meas hX_meas j).mono (ℱ.le j)
      le_rfl)
    (fun j ω ↦ abs_sphericalOjaOverlap_le_one δ hv₀ _ _ j)
    (fun j ↦ measurable_sphericalOjaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas j)
    (fun j ↦ by
      simpa only [sq_abs] using hCM hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law j))
    (fun j ↦ condExp_sphericalOjaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas hX_indep
      hv₀_indep (hX_law j))
    (fun j ↦ by
      simpa only [pow_one] using hCR hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law j))
    (fun j ω ↦ sphericalOjaOverlap_main_recursion hd θ δ v₀ (vHat₀ ω) (fun m ↦ X m ω) j) n₀ k

/-- Horizon ODE tracking bound for spherical Oja's algorithm with arbitrary multiplier
$k \le M_t d$. -/
theorem spherical_ode_tracking_of_le_mul.{u} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 2 ≤ d → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ j, Measurable (X j)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
      ∀ (n₀ k : ℕ) {Mt : ℝ}, 0 ≤ Mt → (k : ℝ) ≤ Mt * (d : ℝ) →
        ∫ ω, |sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) (n₀ + k) -
          logisticOdeSol (alpha θ δ) (beta θ δ)
            (sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) n₀) ((k : ℝ) / (d : ℝ))| ∂P ≤
        C * (Real.sqrt (Mt / (d : ℝ)) + Mt / (d : ℝ)) * Real.exp (C * Mt) := by
  obtain ⟨C, hC_pos, hC⟩ := spherical_ode_tracking_step.{u} hθ hδ hδ2
  exact ⟨C, hC_pos, fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep
      hv₀_indep hX_law n₀ k {Mt} hMt hk ↦
    (hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law n₀ k).trans
      (ode_tracking_step_to_mul hC_pos hd hMt hk)⟩

/-- Spherical Oja counterpart of `lemma:ode_tracking`: for any $t_d \ge 0$ and $k \le 2 t_d d$,
$\mathbb{E}|\rho_{n_0 + k}^{\mathrm{sph}} - \rho_{\mathrm{ODE}}(k / d)| \le
C (\sqrt{t_d / d} + t_d / d) e^{C t_d}$. -/
theorem spherical_ode_tracking.{u} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 2 ≤ d → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ j, Measurable (X j)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
      ∀ (n₀ k : ℕ) {td : ℝ}, 0 ≤ td → (k : ℝ) ≤ 2 * td * (d : ℝ) →
        ∫ ω, |sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) (n₀ + k) -
          logisticOdeSol (alpha θ δ) (beta θ δ)
            (sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) n₀) ((k : ℝ) / (d : ℝ))| ∂P ≤
        C * (Real.sqrt (td / (d : ℝ)) + td / (d : ℝ)) * Real.exp (C * td) := by
  obtain ⟨C, hC_pos, hC⟩ := spherical_ode_tracking_of_le_mul.{u} hθ hδ hδ2
  exact ⟨2 * C, by linarith, fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas
      hX_indep hv₀_indep hX_law n₀ k {td} htd hk ↦
    (hC hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law n₀ k (by linarith) hk).trans
      (ode_tracking_mul_to_two hC_pos)⟩

/-! ### 3. Vanishing of the ODE Tracking Error for $t_d = \log \log d$ -/

/-- For any constant $C \in \mathbb{R}$, the ODE tracking error bound with $t_d = \log \log d$
vanishes as $d \to \infty$. -/
theorem tendsto_log_log_ode_error (C : ℝ) :
    Tendsto (fun d : ℕ ↦
      C * (Real.sqrt (Real.log (Real.log (d : ℝ)) / (d : ℝ)) +
        Real.log (Real.log (d : ℝ)) / (d : ℝ)) *
        Real.exp (C * Real.log (Real.log (d : ℝ)))) atTop (𝓝 0) := by
  have hdom : Tendsto (fun x : ℝ ↦ (Real.log x) ^ (|C| + 1) / x ^ ((1 : ℝ) / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (|C| + 1) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hdom_nat : Tendsto (fun d : ℕ ↦
      (2 * |C|) * ((Real.log (d : ℝ)) ^ (|C| + 1) / (d : ℝ) ^ ((1 : ℝ) / 2))) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun d : ℕ ↦ (Real.log (d : ℝ)) ^ (|C| + 1) / (d : ℝ) ^ ((1 : ℝ) / 2))
        atTop (𝓝 0) := hdom.comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using hcomp.const_mul (2 * |C|)
  have hlog_ge : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ Real.log (d : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  have hll_ge : ∀ᶠ d : ℕ in atTop, (0 : ℝ) ≤ Real.log (Real.log (d : ℝ)) :=
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop 0
  have hd_ge : ∀ᶠ d : ℕ in atTop, (1 : ℝ) ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop 1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom_nat
  filter_upwards [hlog_ge, hll_ge, hd_ge] with d hlog hll hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog_pos : (0 : ℝ) < Real.log (d : ℝ) := by linarith
  have hll_le : Real.log (Real.log (d : ℝ)) ≤ Real.log (d : ℝ) :=
    (Real.log_le_sub_one_of_pos hlog_pos).trans (by linarith)
  have hdiv_le : Real.log (Real.log (d : ℝ)) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr <|
    hll_le.trans ((Real.log_le_sub_one_of_pos hd_pos).trans (by linarith))
  have hdiv_nn : 0 ≤ Real.log (Real.log (d : ℝ)) / (d : ℝ) := div_nonneg hll hd_pos.le
  have hlin_le : Real.log (Real.log (d : ℝ)) / (d : ℝ) ≤
      Real.sqrt (Real.log (Real.log (d : ℝ)) / (d : ℝ)) :=
    (Real.mul_self_sqrt hdiv_nn).symm.trans_le
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hdiv_le) (Real.sqrt_nonneg _)).trans_eq
        (mul_one _))
  have hsqrt_le : Real.sqrt (Real.log (Real.log (d : ℝ)) / (d : ℝ)) ≤
      Real.log (d : ℝ) / (d : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_div hll, ← Real.sqrt_eq_rpow]
    have hlog_sqrt : Real.sqrt (Real.log (Real.log (d : ℝ))) ≤ Real.log (d : ℝ) :=
      (Real.sqrt_le_sqrt hll_le).trans <| ((mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hlog) (Real.sqrt_nonneg _))).trans_eq
          (Real.mul_self_sqrt hlog_pos.le)
    gcongr
  have hexp_le : Real.exp (C * Real.log (Real.log (d : ℝ))) ≤ (Real.log (d : ℝ)) ^ |C| :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self C) hll)).trans_eq <| by
      rw [mul_comm, Real.rpow_def_of_pos hlog_pos]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hdiv_nn)]
  have hsum_le : Real.sqrt (Real.log (Real.log (d : ℝ)) / (d : ℝ)) +
      Real.log (Real.log (d : ℝ)) / (d : ℝ) ≤ 2 * (Real.log (d : ℝ) / (d : ℝ) ^ ((1 : ℝ) / 2)) := by
    linarith
  calc |C| * (Real.sqrt (Real.log (Real.log (d : ℝ)) / (d : ℝ)) +
          Real.log (Real.log (d : ℝ)) / (d : ℝ)) * Real.exp (C * Real.log (Real.log (d : ℝ)))
      ≤ |C| * (2 * (Real.log (d : ℝ) / (d : ℝ) ^ ((1 : ℝ) / 2))) * (Real.log (d : ℝ)) ^ |C| := by
        gcongr
    _ = (2 * |C|) * ((Real.log (d : ℝ)) ^ (|C| + 1) / (d : ℝ) ^ ((1 : ℝ) / 2)) := by
        rw [Real.rpow_add hlog_pos, Real.rpow_one]; ring

/-! ### 4. Supercritical Lyapunov Energy Drift (`sections/proofs.tex:500-515`) -/

private lemma energy_one_step_algebra {α β ρs dR r m rem : ℝ}
    (hd : dR ≠ 0) (hρs : ρs ^ 2 = α / β) (hβ : β ≠ 0) :
    let e := r ^ 2 - ρs ^ 2
    let g := r * (α - β * r ^ 2)
    let rNext := (1 + α / dR) * r - β * r ^ 3 / dR + m / dR + rem / dR ^ 2
    let W := 2 * r * rem + (g + m + rem / dR) ^ 2
    let Z := 2 * e * W + (2 * r * (g + m) + W / dR) ^ 2
    (rNext ^ 2 - ρs ^ 2) ^ 2 =
      e ^ 2 - (4 * β / dR) * r ^ 2 * e ^ 2 + (4 / dR) * (e * r) * m + Z / dR ^ 2 := by
  dsimp only
  have hα : α = β * ρs ^ 2 := by rw [hρs]; field_simp [hβ]
  have hlin : (1 + α / dR) * r - β * r ^ 3 / dR + m / dR + rem / dR ^ 2 =
      r + (r * (α - β * r ^ 2) + m + rem / dR) / dR := by field_simp [hd]; ring
  rw [hlin, hα]; field_simp [hd]; ring

private lemma energy_Z_abs_bound {α β ρs dR r m rem : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hρs_le : ρs ^ 2 ≤ 1) (hd : 2 ≤ dR) (hr : |r| ≤ 1) :
    let e := r ^ 2 - ρs ^ 2
    let g := r * (α - β * r ^ 2)
    let W := 2 * r * rem + (g + m + rem / dR) ^ 2
    let Z := 2 * e * W + (2 * r * (g + m) + W / dR) ^ 2
    |Z| ≤ 64 * ((α + β) ^ 4 + 1) * (1 + |m| ^ 4 + |rem| ^ 4) := by
  dsimp only
  set e := r ^ 2 - ρs ^ 2; set g := r * (α - β * r ^ 2)
  set W := 2 * r * rem + (g + m + rem / dR) ^ 2; set L : ℝ := α + β
  have hr2 : r ^ 2 ≤ 1 := by
    rw [← sq_abs r]; simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have he : |e| ≤ 1 := abs_le.mpr ⟨by linarith [sq_nonneg r], by linarith [sq_nonneg ρs]⟩
  have hg2 : g ^ 2 ≤ L ^ 2 := by
    have hfac : |α - β * r ^ 2| ≤ L := (abs_sub α (β * r ^ 2)).trans <| by
      rw [abs_of_pos hα, abs_of_nonneg (mul_nonneg hβ.le (sq_nonneg r))]
      dsimp only [L]; linarith [mul_le_of_le_one_right hβ.le hr2]
    have hg : |g| ≤ L := by
      rw [show g = r * (α - β * r ^ 2) from rfl, abs_mul]
      exact (mul_le_mul hr hfac (abs_nonneg _) zero_le_one).trans_eq (one_mul L)
    rw [← sq_abs g]; exact pow_le_pow_left₀ (abs_nonneg g) hg 2
  have hdiv_sq : ∀ x : ℝ, (x / dR) ^ 2 ≤ x ^ 2 / 4 := fun x ↦ by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num)
      (by linarith [mul_le_mul hd hd (by norm_num) (by linarith), show dR * dR = dR ^ 2 by ring])
  have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
    linarith [sq_nonneg (a - b), show 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 = (a - b) ^ 2 by ring]
  have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c ↦ by
    linarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a),
      show 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 =
        (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 by ring]
  have hsq4 : ∀ a b c u : ℝ, (a + b + c + u) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + u ^ 2) :=
    fun a b c u ↦ by
      linarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - u), sq_nonneg (b - c),
        sq_nonneg (b - u), sq_nonneg (c - u),
        show 4 * (a ^ 2 + b ^ 2 + c ^ 2 + u ^ 2) - (a + b + c + u) ^ 2 = (a - b) ^ 2 +
          (a - c) ^ 2 + (a - u) ^ 2 + (b - c) ^ 2 + (b - u) ^ 2 + (c - u) ^ 2 by ring]
  have hW_le : |W| ≤ 2 * |rem| + 3 * L ^ 2 + 3 * m ^ 2 + rem ^ 2 := by
    have h1 : |2 * r * rem| ≤ 2 * |rem| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
        (abs_nonneg rem)).trans (by linarith)
    exact (abs_add_le _ _).trans <| by
      rw [abs_of_nonneg (sq_nonneg (g + m + rem / dR))]
      linarith [hsq3 g m (rem / dR), hg2, hdiv_sq rem, sq_nonneg rem]
  have h2W : |2 * e * W| ≤ 4 * |rem| + 6 * L ^ 2 + 6 * m ^ 2 + 2 * rem ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)) (abs_nonneg W)]
  have hW2 : W ^ 2 ≤ 16 * rem ^ 2 + 36 * L ^ 4 + 36 * m ^ 4 + 4 * rem ^ 4 := by
    have h1 : W ^ 2 ≤ (2 * |rem| + 3 * L ^ 2 + 3 * m ^ 2 + rem ^ 2) ^ 2 := by
      rw [← sq_abs W]; exact pow_le_pow_left₀ (abs_nonneg W) hW_le 2
    have h2 := hsq4 (2 * |rem|) (3 * L ^ 2) (3 * m ^ 2) (rem ^ 2)
    rw [show (2 * |rem|) ^ 2 = 4 * rem ^ 2 by rw [mul_pow, sq_abs]; norm_num,
      show (3 * L ^ 2) ^ 2 = 9 * L ^ 4 by ring, show (3 * m ^ 2) ^ 2 = 9 * m ^ 4 by ring,
      show (rem ^ 2) ^ 2 = rem ^ 4 by ring] at h2
    linarith
  have hgm_sq : (2 * r * (g + m)) ^ 2 ≤ 8 * (L ^ 2 + m ^ 2) := by
    rw [show (2 * r * (g + m)) ^ 2 = 4 * r ^ 2 * (g + m) ^ 2 by ring]
    linarith [mul_le_mul_of_nonneg_right (show 4 * r ^ 2 ≤ 4 * 1 by linarith) (sq_nonneg (g + m)),
      hsq2 g m]
  have hZ_raw : |2 * e * W + (2 * r * (g + m) + W / dR) ^ 2| ≤
      4 * |rem| + 22 * L ^ 2 + 22 * m ^ 2 + 10 * rem ^ 2 +
        18 * L ^ 4 + 18 * m ^ 4 + 2 * rem ^ 4 :=
    (abs_add_le _ _).trans <| by
      rw [abs_of_nonneg (sq_nonneg (2 * r * (g + m) + W / dR))]
      linarith [hsq2 (2 * r * (g + m)) (W / dR), hgm_sq, hdiv_sq W, hW2]
  have hsq_le_4 : ∀ x : ℝ, x ^ 2 ≤ x ^ 4 + 1 := fun x ↦ by
    linarith [sq_nonneg (x ^ 2 - 1 / 2),
      show x ^ 4 + 1 - x ^ 2 = (x ^ 2 - 1 / 2) ^ 2 + 3 / 4 by ring]
  have habs_le_4 : |rem| ≤ |rem| ^ 4 + 1 := by
    linarith [sq_nonneg (|rem| - 1 / 2), sq_nonneg (|rem| ^ 2 - 1 / 2),
      show |rem| ^ 2 + 1 / 4 - |rem| = (|rem| - 1 / 2) ^ 2 by ring,
      show |rem| ^ 4 + 1 / 4 - |rem| ^ 2 = (|rem| ^ 2 - 1 / 2) ^ 2 by ring]
  have hpow4 : ∀ x : ℝ, x ^ 4 = |x| ^ 4 := fun x ↦ by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring
  have hlin_bd : 4 * |rem| + 22 * L ^ 2 + 22 * m ^ 2 + 10 * rem ^ 2 +
      18 * L ^ 4 + 18 * m ^ 4 + 2 * rem ^ 4 ≤ 58 + 40 * L ^ 4 + 40 * |m| ^ 4 + 16 * |rem| ^ 4 := by
    rw [hpow4 m, hpow4 rem]
    linarith [hsq_le_4 L, show m ^ 2 ≤ |m| ^ 4 + 1 by rw [← sq_abs m]; exact hsq_le_4 |m|,
      habs_le_4, show rem ^ 2 ≤ |rem| ^ 4 + 1 by rw [← sq_abs rem]; exact hsq_le_4 |rem|]
  have hprod_ge : 58 + 40 * L ^ 4 + 40 * |m| ^ 4 + 16 * |rem| ^ 4 ≤
      64 * (L ^ 4 + 1) * (1 + |m| ^ 4 + |rem| ^ 4) := by
    have hexp : 64 * (L ^ 4 + 1) * (1 + |m| ^ 4 + |rem| ^ 4) = 64 + 64 * L ^ 4 + 64 * |m| ^ 4 +
        64 * |rem| ^ 4 + 64 * (L ^ 4 * |m| ^ 4) + 64 * (L ^ 4 * |rem| ^ 4) := by ring
    linarith [show 0 ≤ L ^ 4 * |m| ^ 4 by positivity, show 0 ≤ L ^ 4 * |rem| ^ 4 by positivity,
      show 0 ≤ L ^ 4 by positivity, show 0 ≤ |m| ^ 4 by positivity,
      show 0 ≤ |rem| ^ 4 by positivity]
  exact hZ_raw.trans (hlin_bd.trans hprod_ge)

private lemma abstract_supercritical_energy_drift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {θ δ CM4 CR4 : ℝ}
    (hθ : 0 < θ) (hδ : 0 < δ) (hδ2 : δ < 2 * θ ^ 2)
    {d : ℕ} (hd : 2 ≤ d) {ρ M R : ℕ → Ω → ℝ}
    (hρ_adapt : ∀ k, Measurable[ℱ k] (ρ k)) (hρ_le : ∀ k ω, |ρ k ω| ≤ 1)
    (hM_adapt : ∀ k, Measurable[ℱ (k + 1)] (M k))
    (hM4 : ∀ k, Integrable (fun ω ↦ |M k ω| ^ 4) P ∧ ∫ ω, |M k ω| ^ 4 ∂P ≤ CM4)
    (hM_zero : ∀ k {Z : Ω → ℝ}, Measurable[ℱ k] Z → (∃ B, ∀ ω, |Z ω| ≤ B) →
      ∫ ω, Z ω * M k ω ∂P = 0)
    (hR_adapt : ∀ k, Measurable[ℱ (k + 1)] (R k))
    (hR4 : ∀ k, Integrable (fun ω ↦ |R k ω| ^ 4) P ∧ ∫ ω, |R k ω| ^ 4 ∂P ≤ CR4)
    (hrec : ∀ k ω, ρ (k + 1) ω = (1 + alpha θ δ / (d : ℝ)) * ρ k ω -
      beta θ δ * ρ k ω ^ 3 / (d : ℝ) + M k ω / (d : ℝ) + R k ω / (d : ℝ) ^ 2)
    {l k : ℕ} (hlk : l ≤ k) :
    ∫ ω, (ρ k ω ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P ≤
      ∫ ω, (ρ l ω ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P +
        (64 * ((alpha θ δ + beta θ δ) ^ 4 + 1) * (1 + CM4 + CR4)) *
          ((k - l : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
  set α := alpha θ δ; set β := beta θ δ; set ρs := rhoStar θ δ
  set dR : ℝ := (d : ℝ); set K : ℝ := 64 * ((α + β) ^ 4 + 1)
  have hα : 0 < α := alpha_pos hδ hδ2; have hβ : 0 < β := beta_pos hθ hδ
  have hρs_sq : ρs ^ 2 = α / β := rhoStar_sq hθ hδ hδ2.le
  have hρs_le : ρs ^ 2 ≤ 1 := by nlinarith [rhoStar_lt_one hθ hδ, (rhoStar_pos hθ hδ hδ2).le]
  have hd_ge2 : (2 : ℝ) ≤ dR := by change (2 : ℝ) ≤ (d : ℝ); exact_mod_cast hd
  have hd_pos : 0 < dR := by linarith
  have hρ_meas : ∀ j, Measurable (ρ j) := fun j ↦ (hρ_adapt j).mono (ℱ.le j) le_rfl
  have hM_meas : ∀ j, Measurable (M j) := fun j ↦ (hM_adapt j).mono (ℱ.le (j + 1)) le_rfl
  have hR_meas : ∀ j, Measurable (R j) := fun j ↦ (hR_adapt j).mono (ℱ.le (j + 1)) le_rfl
  have hstep : ∀ j, ∫ ω, (ρ (j + 1) ω ^ 2 - ρs ^ 2) ^ 2 ∂P ≤
      ∫ ω, (ρ j ω ^ 2 - ρs ^ 2) ^ 2 ∂P + K * (1 + CM4 + CR4) / dR ^ 2 := fun j ↦ by
    set e : Ω → ℝ := fun ω ↦ ρ j ω ^ 2 - ρs ^ 2
    set g : Ω → ℝ := fun ω ↦ ρ j ω * (α - β * ρ j ω ^ 2)
    set W : Ω → ℝ := fun ω ↦ 2 * ρ j ω * R j ω + (g ω + M j ω + R j ω / dR) ^ 2
    set Z : Ω → ℝ := fun ω ↦ 2 * e ω * W ω + (2 * ρ j ω * (g ω + M j ω) + W ω / dR) ^ 2
    have hsq1 : ∀ {x : ℝ}, |x| ≤ 1 → x ^ 2 ≤ 1 := fun {x} hx ↦ by
      rw [← sq_abs x]; simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg x) hx 2
    have he_le : ∀ ω, |e ω| ≤ 1 := fun ω ↦
      abs_le.mpr ⟨by linarith [sq_nonneg (ρ j ω)], by linarith [hsq1 (hρ_le j ω), sq_nonneg ρs]⟩
    have he_r : ∀ ω, |e ω| * |ρ j ω| ≤ 1 := fun ω ↦
      (mul_le_mul (he_le ω) (hρ_le j ω) (abs_nonneg _) zero_le_one).trans (by norm_num)
    have he2_int : Integrable (fun ω ↦ e ω ^ 2) P :=
      Integrable.of_bound (by have := hρ_meas j; fun_prop : Measurable _).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq1 (he_le ω))
    have hdrift_int : Integrable (fun ω ↦ (4 * β / dR) * ρ j ω ^ 2 * e ω ^ 2) P :=
      Integrable.of_bound (by have := hρ_meas j; fun_prop : Measurable _).aestronglyMeasurable
        (4 * β / dR) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity), mul_assoc]
          have hprod : ρ j ω ^ 2 * e ω ^ 2 ≤ 1 :=
            (mul_le_mul (hsq1 (hρ_le j ω)) (hsq1 (he_le ω)) (sq_nonneg _) zero_le_one).trans
              (by norm_num)
          exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (mul_one _))
    have hmart_int : Integrable (fun ω ↦ (4 / dR) * (e ω * ρ j ω) * M j ω) P := by
      have hM1 : Integrable (fun ω ↦ |M j ω|) P := by
        simpa only [pow_one] using integrable_pow_of_le (hM_meas j) (by norm_num : 1 ≤ 4) (hM4 j).1
      refine (hM1.const_mul (4 / dR)).mono'
        (by have := hρ_meas j; have := hM_meas j; fun_prop : Measurable _).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / dR)]
      have := he_r ω
      exact (show (4 / dR) * (|e ω| * |ρ j ω|) * |M j ω| ≤ (4 / dR) * 1 * |M j ω| by gcongr)
        |>.trans_eq (by ring)
    set dom : Ω → ℝ := fun ω ↦ K * (1 + |M j ω| ^ 4 + |R j ω| ^ 4)
    have h1M_int : Integrable (fun ω ↦ (1 : ℝ) + |M j ω| ^ 4) P :=
      (integrable_const (1 : ℝ)).add (hM4 j).1
    have hdom_int : Integrable dom P := (h1M_int.add (hR4 j).1).const_mul K
    have hZ_le : ∀ ω, |Z ω| ≤ dom ω := fun ω ↦ energy_Z_abs_bound hα hβ hρs_le hd_ge2 (hρ_le j ω)
    have hZ_int : Integrable Z P := hdom_int.mono'
      (by have := hρ_meas j; have := hM_meas j; have := hR_meas j; fun_prop :
        Measurable Z).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_le ω)
    have hEq : (fun ω ↦ (ρ (j + 1) ω ^ 2 - ρs ^ 2) ^ 2) = fun ω ↦
        e ω ^ 2 - (4 * β / dR) * ρ j ω ^ 2 * e ω ^ 2 +
          (4 / dR) * (e ω * ρ j ω) * M j ω + Z ω / dR ^ 2 :=
      funext fun ω ↦ by rw [hrec j ω]; exact energy_one_step_algebra hd_pos.ne' hρs_sq hβ.ne'
    have hmart_zero : ∫ ω, (4 / dR) * (e ω * ρ j ω) * M j ω ∂P = 0 :=
      hM_zero j ((((hρ_adapt j).pow_const 2).sub measurable_const |>.mul (hρ_adapt j)).const_mul
        (4 / dR)) ⟨4 / dR, fun ω ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 / dR)]
          exact (mul_le_mul_of_nonneg_left (he_r ω) (by positivity)).trans_eq (mul_one _)⟩
    have hdrift_nn : 0 ≤ ∫ ω, (4 * β / dR) * ρ j ω ^ 2 * e ω ^ 2 ∂P :=
      integral_nonneg fun ω ↦ by positivity
    have hZ_bd : ∫ ω, Z ω / dR ^ 2 ∂P ≤ K * (1 + CM4 + CR4) / dR ^ 2 := by
      rw [integral_div]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg dR)
      calc ∫ ω, Z ω ∂P ≤ ∫ ω, dom ω ∂P :=
            integral_mono hZ_int hdom_int fun ω ↦ (le_abs_self (Z ω)).trans (hZ_le ω)
        _ = K * (1 + ∫ ω, |M j ω| ^ 4 ∂P + ∫ ω, |R j ω| ^ 4 ∂P) := by
            dsimp only [dom]
            rw [integral_const_mul, integral_add h1M_int (hR4 j).1,
              integral_add (integrable_const (1 : ℝ)) (hM4 j).1, integral_const, probReal_univ,
              one_smul]
        _ ≤ K * (1 + CM4 + CR4) :=
            mul_le_mul_of_nonneg_left (by linarith [(hM4 j).2, (hR4 j).2])
              (by dsimp only [K]; positivity)
    have hsub_int : Integrable (fun ω ↦ e ω ^ 2 - (4 * β / dR) * ρ j ω ^ 2 * e ω ^ 2) P :=
      he2_int.sub hdrift_int
    have hsubm_int : Integrable (fun ω ↦
        e ω ^ 2 - (4 * β / dR) * ρ j ω ^ 2 * e ω ^ 2 + (4 / dR) * (e ω * ρ j ω) * M j ω) P :=
      hsub_int.add hmart_int
    rw [hEq, integral_add hsubm_int (hZ_int.div_const (dR ^ 2)), integral_add hsub_int hmart_int,
      integral_sub he2_int hdrift_int, hmart_zero, add_zero]
    linarith
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ k hlk ih =>
    have h1 := (hstep k).trans (add_le_add_left ih _)
    rw [Nat.succ_sub hlk, Nat.cast_succ]
    linarith [show K * (1 + CM4 + CR4) * (((k - l : ℕ) : ℝ) + 1) / dR ^ 2 =
      K * (1 + CM4 + CR4) * ((k - l : ℕ) : ℝ) / dR ^ 2 + K * (1 + CM4 + CR4) / dR ^ 2 by ring]

/-- Supercritical Lyapunov energy drift bound (`sections/proofs.tex:500-515`) for ordinary Oja's
algorithm: for fixed $\theta > 0$ and $0 < \delta < 2\theta^2$, there exists $C > 0$ independent
of $d \ge 2$, the probability space, and $l \le k$ such that
$\mathbb{E}[(\rho_k^2 - \rho_*^2)^2] \le \mathbb{E}[(\rho_l^2 - \rho_*^2)^2] + C(k - l)/d^2$. -/
theorem oja_supercritical_energy_drift.{u} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 2 ≤ d → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ j, Measurable (X j)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
      ∀ {l k : ℕ}, l ≤ k →
        ∫ ω, (ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P ≤
          ∫ ω, (ojaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) l ^ 2 - rhoStar θ δ ^ 2) ^ 2 ∂P +
            C * ((k - l : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
  obtain ⟨CM4, hCM4_pos, hCM4⟩ := ojaMartingaleDiff_moment_bound.{u} θ δ 4
  obtain ⟨CR4, hCR4_pos, hCR4⟩ := ojaRemainder_moment_bound.{u} θ hδ.le 4
  set C : ℝ := 64 * ((alpha θ δ + beta θ δ) ^ 4 + 1) * (1 + CM4 + CR4)
  refine ⟨C, by have := alpha_pos hδ hδ2; have := beta_pos hθ hδ; dsimp only [C]; positivity,
    fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law
      {l k} hlk ↦ ?_⟩
  exact abstract_supercritical_energy_drift (streamingFiltration vHat₀ X hvHat₀_meas hX_meas)
    hθ hδ hδ2 hd (measurable_ojaOverlap_streaming δ v₀ hvHat₀_meas hX_meas)
    (fun j ω ↦ abs_ojaOverlap_le_one δ hv₀ _ _ j)
    (fun j ↦ measurable_ojaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas j)
    (fun j ↦ hCM4 hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep j (hX_law j))
    (fun j _ hZ_F hZ_bdd ↦ integral_mul_ojaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas hX_meas
      hX_indep hv₀_indep (hX_law j) hZ_F hZ_bdd)
    (fun j ↦ measurable_ojaRemainder hd θ δ v₀ hvHat₀_meas hX_meas j)
    (fun j ↦ hCR4 hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep j (hX_law j))
    (fun j ω ↦ ojaOverlap_main_recursion hd θ δ v₀ (vHat₀ ω) (fun m ↦ X m ω) j) hlk

/-- Supercritical Lyapunov energy drift bound for spherical Oja's algorithm:
for fixed $\theta > 0$ and $0 < \delta < 2\theta^2$, there exists $C > 0$ independent of
$d \ge 2$, the probability space, and $l \le k$ such that
$\mathbb{E}[((\rho_k^{\mathrm{sph}})^2 - \rho_*^2)^2] \le
\mathbb{E}[((\rho_l^{\mathrm{sph}})^2 - \rho_*^2)^2] + C(k - l)/d^2$. -/
theorem spherical_supercritical_energy_drift.{u} {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hδ2 : δ < 2 * θ ^ 2) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {d : ℕ}, 2 ≤ d → ∀ {v₀ : EuclideanSpace ℝ (Fin d)}, ‖v₀‖ = 1 →
      ∀ {vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
        {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      Measurable vHat₀ → (∀ j, Measurable (X j)) → iIndepFun X P →
      IndepFun vHat₀ (fun ω j ↦ X j ω) P →
      (∀ j, HasLaw (X j) (multivariateGaussian 0 (spikedCov θ v₀)) P) →
      ∀ {l k : ℕ}, l ≤ k →
        ∫ ω, (sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) k ^ 2 -
          rhoStar θ δ ^ 2) ^ 2 ∂P ≤
        ∫ ω, (sphericalOjaOverlap δ v₀ (vHat₀ ω) (fun j ↦ X j ω) l ^ 2 -
          rhoStar θ δ ^ 2) ^ 2 ∂P +
          C * ((k - l : ℕ) : ℝ) / (d : ℝ) ^ 2 := by
  obtain ⟨CM4, hCM4_pos, hCM4⟩ := sphericalOjaMartingaleDiff_moment_bound.{u} θ δ 4
  obtain ⟨CR4, hCR4_pos, hCR4⟩ := sphericalOjaRemainder_moment_bound.{u} θ δ 4
  set C : ℝ := 64 * ((alpha θ δ + beta θ δ) ^ 4 + 1) * (1 + CM4 + CR4)
  refine ⟨C, by have := alpha_pos hδ hδ2; have := beta_pos hθ hδ; dsimp only [C]; positivity,
    fun {Ω} _ {P} _ {d} hd {v₀} hv₀ {vHat₀} {X} hvHat₀_meas hX_meas hX_indep hv₀_indep hX_law
      {l k} hlk ↦ ?_⟩
  exact abstract_supercritical_energy_drift (streamingFiltration vHat₀ X hvHat₀_meas hX_meas)
    hθ hδ hδ2 hd (measurable_sphericalOjaOverlap_streaming δ v₀ hvHat₀_meas hX_meas)
    (fun j ω ↦ abs_sphericalOjaOverlap_le_one δ hv₀ _ _ j)
    (fun j ↦ measurable_sphericalOjaMartingaleDiff hd θ δ v₀ hvHat₀_meas hX_meas j)
    (fun j ↦ hCM4 hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law j))
    (fun j _ hZ_F hZ_bdd ↦ integral_mul_sphericalOjaMartingaleDiff_eq_zero hd θ δ hv₀ hvHat₀_meas
      hX_meas hX_indep hv₀_indep (hX_law j) hZ_F hZ_bdd)
    (fun j ↦ measurable_sphericalOjaRemainder hd θ δ v₀ hvHat₀_meas hX_meas j)
    (fun j ↦ hCR4 hd hv₀ hvHat₀_meas hX_meas hX_indep hv₀_indep (hX_law j))
    (fun j ω ↦ sphericalOjaOverlap_main_recursion hd θ δ v₀ (vHat₀ ω) (fun m ↦ X m ω) j) hlk

end Papers.arxiv_2607_23914
