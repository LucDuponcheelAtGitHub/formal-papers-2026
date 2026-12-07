module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_03549.DeltaMethod
public import Papers.arxiv_2606_03549.EnsembleVariance
public import Papers.arxiv_2606_03549.PlateauAlgorithm
public import Papers.arxiv_2606_03549.PowerLawLimit

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Variance Scaling and Signed Relative Plateau Variance Asymptotics

This module formalizes the first-order conditional variance–covariance scaling model, the
inter-forest correlation limit `1 / √sf`, and the conditional variance asymptotics for the signed
relative difference `(S_R - S_B) / S_B` from Section 3.3 of Porvatov, Dukhovny, and Lange,
*How Many Trees in a Random Forest? A Revisited Approach With Plateau Search and Optuna
Integration* (`arXiv:2606.03549v2`).

## Main declarations

- `Papers.«arxiv-2606.03549».isEquivalent_sqrt`,
  `Papers.«arxiv-2606.03549».tendsto_of_powerLawNat`,
  `Papers.«arxiv-2606.03549».memLp_relDiff_of_lb`,
  `Papers.«arxiv-2606.03549».isBigO_var_of_scalingNat`: asymptotic and `L²` helpers for
  variance–covariance scaling and relative score differences.
- `Papers.«arxiv-2606.03549».HasFirstOrderVarScaling`,
  `Papers.«arxiv-2606.03549».HasFirstOrderVarScalingNat`: first-order variance–covariance scaling
  `σ_B² ~ v / B`, `σ_R² ~ v / R`, `σ_{BR} ~ v / R` as `B → ∞`.
- `Papers.«arxiv-2606.03549».nestedRF_hasFirstOrderVarScalingNat`,
  `Papers.«arxiv-2606.03549».tendsto_correlation_inv_sqrt`,
  `Papers.«arxiv-2606.03549».tendsto_correlationNat_inv_sqrt`,
  `Papers.«arxiv-2606.03549».nestedRF_sf_one_eq`,
  `Papers.«arxiv-2606.03549».hasFirstOrderVarScaling_sf_one`: verification of first-order scaling
  on nested Random Forest ensembles, asymptotic inter-forest correlation `1 / √sf`, and exact
  reduction at `sf = 1`.
- `Papers.«arxiv-2606.03549».deltaVarRelDiff`,
  `Papers.«arxiv-2606.03549».variance_taylor1RelDiff_eq_deltaVarRelDiff`,
  `Papers.«arxiv-2606.03549».deltaVarRelDiff_sub_isLittleO`,
  `Papers.«arxiv-2606.03549».deltaVarRelDiff_isEquivalent`,
  `Papers.«arxiv-2606.03549».deltaVarRelDiffNat_sub_isLittleO`,
  `Papers.«arxiv-2606.03549».deltaVarRelDiffNat_isEquivalent`: first-order delta-method conditional
  variance expression and its `(v / S_∞²) * (1 - sf⁻¹) / B` asymptotic equivalence.
- `Papers.«arxiv-2606.03549».variance_relDiff_isEquivalent`: asymptotic conditional variance
  `Var[(S_R - S_B) / S_B | P_B] ~ (v / S_∞²) * (1 - sf⁻¹) / B` as `B → ∞`.
- `Papers.«arxiv-2606.03549».isBigO_relDiff_mean`,
  `Papers.«arxiv-2606.03549».hasPowerLawTailNat_comp`,
  `Papers.«arxiv-2606.03549».isBigO_integral_relDiff_of_powerLaw`,
  `Papers.«arxiv-2606.03549».tendsto_meanToStdRatio_relDiff_zero`: `O(B^(-min γ 1))` conditional
  mean decay and vanishing mean-to-standard-deviation ratio `ρ_B = O(B^(1/2 - min γ 1)) → 0` for
  `γ > 1/2`.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\eqref{eq:remark}`, `\label{prop:delta_asymptotic}`, `\eqref{eq:prop2_signed}`,
    lines 1079–1113) and Appendix (`\eqref{eq:mean_shift_vanishes}`, lines 1842–1900).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace Papers.arxiv_2606_03549

/-! ### Asymptotic and integrability helpers -/

/-- If `u ~[l] v` and `v` is eventually nonnegative along `l`, then `√(u x) ~[l] √(v x)`. -/
theorem isEquivalent_sqrt {α : Type*} {l : Filter α} {u v : α → ℝ}
    (huv : u ~[l] v) (hv : ∀ᶠ x in l, 0 ≤ v x) :
    (fun x ↦ √(u x)) ~[l] (fun x ↦ √(v x)) := by
  obtain ⟨φ, hφ, heq⟩ := isEquivalent_iff_exists_eq_mul.mp huv
  have hlim : Tendsto (fun x ↦ √(φ x)) l (nhds 1) := by
    simpa only [Real.sqrt_one] using hφ.sqrt
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨fun x ↦ √(φ x), hlim, ?_⟩
  filter_upwards [heq, hv, hφ.eventually (lt_mem_nhds zero_lt_one)] with x hx hvx hφx
  simp only [Pi.mul_apply] at hx ⊢
  rw [hx, Real.sqrt_mul hφx.le]

/-- If `μ(B) - (S_inf + d * B^(-γ)) = o(B^(-γ))` with `γ > 0`, then `μ(B) → S_inf`. -/
theorem tendsto_of_powerLawNat {μ : ℕ → ℝ} {S_inf d γ : ℝ} (hγ : 0 < γ)
    (hμ : (fun B : ℕ ↦ μ B - (S_inf + d * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ))) :
    Tendsto μ atTop (nhds S_inf) := by
  have hpow : Tendsto (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun B : ℕ ↦ μ B - (S_inf + d * (B : ℝ) ^ (-γ))) atTop (nhds 0) :=
    hμ.trans_tendsto hpow
  have h2 : Tendsto (fun B : ℕ ↦ S_inf + d * (B : ℝ) ^ (-γ)) atTop (nhds S_inf) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hpow.const_mul d)
  have hsum : (fun B : ℕ ↦ (μ B - (S_inf + d * (B : ℝ) ^ (-γ))) +
      (S_inf + d * (B : ℝ) ^ (-γ))) = μ := by
    ext B
    ring
  simpa only [zero_add, hsum] using h1.add h2

/-- If `δ ≤ |S_B|` a.e. (`δ > 0`) and `S_B, S_R ∈ L²(P)`, then `(S_R - S_B) / S_B ∈ L²(P)`. -/
theorem memLp_relDiff_of_lb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {S_B S_R : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ) (hLB : ∀ᵐ ω ∂P, δ ≤ |S_B ω|)
    (hB2 : MemLp S_B 2 P) (hR2 : MemLp S_R 2 P) :
    MemLp (fun ω ↦ relDiff (S_B ω) (S_R ω)) 2 P := by
  have h_eq : (fun ω ↦ relDiff (S_B ω) (S_R ω)) =ᵐ[P]
      fun ω ↦ (S_B ω)⁻¹ * (S_R ω - S_B ω) := by
    filter_upwards [hLB] with ω hω
    rw [relDiff_def]
    ring
  refine MemLp.ae_eq h_eq.symm ?_
  have hinv : MemLp (fun ω ↦ (S_B ω)⁻¹) ⊤ P :=
    memLp_top_of_bound (hB2.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable) δ⁻¹ <| by
      filter_upwards [hLB] with ω hω
      rw [Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hδ hω
  exact hinv.mul (hR2.sub hB2)

/-! ### First-order variance–covariance scaling and inter-forest correlation -/

/-- First-order variance–covariance scaling model for real-valued ensemble sizes `B` and `R(B)`:
`σ_B² ~ v / B`, `σ_R² ~ v / R(B)`, and `σ_{BR} ~ v / R(B)` as `B → ∞`. -/
def HasFirstOrderVarScaling (σSqB σSqR covBR R : ℝ → ℝ) (v : ℝ) : Prop :=
  σSqB ~[atTop] (fun B : ℝ ↦ v / B) ∧
    σSqR ~[atTop] (fun B : ℝ ↦ v / R B) ∧
    covBR ~[atTop] (fun B : ℝ ↦ v / R B)

/-- Unfolding equivalence for `HasFirstOrderVarScaling`. -/
@[simp, grind =]
theorem hasFirstOrderVarScaling_iff (σSqB σSqR covBR R : ℝ → ℝ) (v : ℝ) :
    HasFirstOrderVarScaling σSqB σSqR covBR R v ↔
      σSqB ~[atTop] (fun B : ℝ ↦ v / B) ∧
        σSqR ~[atTop] (fun B : ℝ ↦ v / R B) ∧
        covBR ~[atTop] (fun B : ℝ ↦ v / R B) :=
  Iff.rfl

/-- Discrete `ℕ`-indexed first-order variance–covariance scaling model for integer tree counts `B`
and `R(B)`: `σ_B² ~ v / B`, `σ_R² ~ v / R(B)`, and `σ_{BR} ~ v / R(B)` as `B → ∞`. -/
def HasFirstOrderVarScalingNat (σSqB σSqR covBR : ℕ → ℝ) (R : ℕ → ℕ) (v : ℝ) : Prop :=
  (fun B : ℕ ↦ σSqB B) ~[atTop] (fun B : ℕ ↦ v / (B : ℝ)) ∧
    (fun B : ℕ ↦ σSqR B) ~[atTop] (fun B : ℕ ↦ v / (R B : ℝ)) ∧
    (fun B : ℕ ↦ covBR B) ~[atTop] (fun B : ℕ ↦ v / (R B : ℝ))

/-- Unfolding equivalence for `HasFirstOrderVarScalingNat`. -/
@[simp, grind =]
theorem hasFirstOrderVarScalingNat_iff (σSqB σSqR covBR : ℕ → ℝ) (R : ℕ → ℕ) (v : ℝ) :
    HasFirstOrderVarScalingNat σSqB σSqR covBR R v ↔
      (fun B : ℕ ↦ σSqB B) ~[atTop] (fun B : ℕ ↦ v / (B : ℝ)) ∧
        (fun B : ℕ ↦ σSqR B) ~[atTop] (fun B : ℕ ↦ v / (R B : ℝ)) ∧
        (fun B : ℕ ↦ covBR B) ~[atTop] (fun B : ℕ ↦ v / (R B : ℝ)) :=
  Iff.rfl

/-- Under `HasFirstOrderVarScalingNat` and `R(B) / (sf * B) → 1` (`sf > 0`), both `σ_B²` and `σ_R²`
decay as `O(B⁻¹)`. -/
theorem isBigO_var_of_scalingNat {σSqB σSqR covBR : ℕ → ℝ} {R : ℕ → ℕ} {v sf : ℝ}
    (hsf : 0 < sf) (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat σSqB σSqR covBR R v) :
    σSqB =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) ∧ σSqR =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
  have hR_equiv : (fun B : ℕ ↦ (R B : ℝ)) ~[atTop] (fun B : ℕ ↦ sf * (B : ℝ)) := by
    refine isEquivalent_iff_exists_eq_mul.mpr
      ⟨fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ)), hR, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    simp only [Pi.mul_apply]
    exact (div_mul_cancel₀ (R B : ℝ) (mul_ne_zero hsf.ne' hB_pos.ne')).symm
  have h_invB_O : (fun B : ℕ ↦ v / (B : ℝ)) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have heq : (fun B : ℕ ↦ v / (B : ℝ)) = fun B : ℕ ↦ v * (B : ℝ)⁻¹ := by
      ext B
      rw [div_eq_mul_inv]
    rw [heq]
    exact isBigO_const_mul_self v (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop
  have h_invR_O : (fun B : ℕ ↦ v / (sf * (B : ℝ))) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have heq : (fun B : ℕ ↦ v / (sf * (B : ℝ))) = fun B : ℕ ↦ (v / sf) * (B : ℝ)⁻¹ := by
      ext B
      ring
    rw [heq]
    exact isBigO_const_mul_self (v / sf) (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop
  exact ⟨hScale.1.isBigO.trans h_invB_O,
    (hScale.2.1.trans ((IsEquivalent.refl (u := fun _ : ℕ ↦ v)).div hR_equiv)).isBigO.trans
      h_invR_O⟩

/-- Nested Random Forest ensembles with pairwise uncorrelated `L²` base trees of common variance `v`
satisfy `HasFirstOrderVarScalingNat` whenever eventually `B ≤ R(B)` (e.g., `R(B) = round(sf * B)`
with `sf > 1`). -/
theorem nestedRF_hasFirstOrderVarScalingNat {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (R : ℕ → ℕ) (hBR : ∀ᶠ B : ℕ in atTop, B ≤ R B)
    (h : ℕ → Ω → 𝒳 → ℝ) (x : 𝒳) (v : ℝ)
    (hL2 : ∀ t : ℕ, MemLp (fun ω ↦ h t ω x) 2 P)
    (hUncorr : Pairwise (fun s t : ℕ ↦ cov[fun ω ↦ h s ω x, fun ω ↦ h t ω x; P] = 0))
    (hVar : ∀ t : ℕ, Var[fun ω ↦ h t ω x; P] = v) :
    HasFirstOrderVarScalingNat
      (fun B : ℕ ↦ Var[fun ω ↦ rfPrediction B (fun t ↦ h t.1 ω) x; P])
      (fun B : ℕ ↦ Var[fun ω ↦ rfPrediction (R B) (fun t ↦ h t.1 ω) x; P])
      (fun B : ℕ ↦ cov[fun ω ↦ rfPrediction B (fun t ↦ h t.1 ω) x,
        fun ω ↦ rfPrediction (R B) (fun t ↦ h t.1 ω) x; P])
      R v := by
  have hUncorrFin : ∀ T : ℕ,
      Pairwise (fun s t : Fin T ↦ cov[fun ω ↦ h s.1 ω x, fun ω ↦ h t.1 ω x; P] = 0) :=
    fun T s t hst ↦ hUncorr (Fin.val_ne_of_ne hst)
  refine ⟨?_, ?_, ?_⟩
  · refine (IsEquivalent.refl (u := fun B : ℕ ↦ v / (B : ℝ))).congr_left ?_
    filter_upwards [eventually_ge_atTop 1] with B hB
    exact (variance_rfPrediction P hB (fun t : Fin B ↦ h t.1) x v
      (fun t ↦ hL2 t.1) (hUncorrFin B) (fun t ↦ hVar t.1)).symm
  · refine (IsEquivalent.refl (u := fun B : ℕ ↦ v / (R B : ℝ))).congr_left ?_
    filter_upwards [eventually_ge_atTop 1, hBR] with B hB hle
    exact (variance_rfPrediction P (lt_of_lt_of_le hB hle) (fun t : Fin (R B) ↦ h t.1) x v
      (fun t ↦ hL2 t.1) (hUncorrFin (R B)) (fun t ↦ hVar t.1)).symm
  · refine (IsEquivalent.refl (u := fun B : ℕ ↦ v / (R B : ℝ))).congr_left ?_
    filter_upwards [eventually_ge_atTop 1, hBR] with B hB hle
    exact (covariance_rfPrediction_nested P hB hle h x v hL2 hUncorr hVar).symm

/-- Filter-generalized inter-forest correlation limit `σ_{BR} / (σ_B * σ_R) → 1 / √sf`. -/
private theorem tendsto_correlation_inv_sqrt_filter {ι : Type*} (l : Filter ι)
    (B : ι → ℝ) (hB_top : Tendsto B l atTop)
    {σSqB σSqR covBR R : ι → ℝ} {v sf : ℝ}
    (hv : 0 < v) (hsf : 0 < sf)
    (hR : Tendsto (fun x : ι ↦ R x / (sf * B x)) l (nhds 1))
    (h1 : σSqB ~[l] (fun x : ι ↦ v / B x))
    (h2 : σSqR ~[l] (fun x : ι ↦ v / R x))
    (h3 : covBR ~[l] (fun x : ι ↦ v / R x)) :
    Tendsto (fun x : ι ↦ covBR x / (√(σSqB x) * √(σSqR x))) l (nhds (1 / √sf)) := by
  have hB_pos : ∀ᶠ x in l, 0 < B x := hB_top.eventually_gt_atTop 0
  have hR_equiv : R ~[l] (fun x : ι ↦ sf * B x) := by
    refine isEquivalent_iff_exists_eq_mul.mpr ⟨fun x : ι ↦ R x / (sf * B x), hR, ?_⟩
    filter_upwards [hB_pos] with x hx
    simp only [Pi.mul_apply]
    exact (div_mul_cancel₀ (R x) (mul_ne_zero hsf.ne' hx.ne')).symm
  have hσB : (fun x : ι ↦ √(σSqB x)) ~[l] (fun x : ι ↦ √(v / B x)) :=
    isEquivalent_sqrt h1 (by
      filter_upwards [hB_pos] with x hx
      exact div_nonneg hv.le hx.le)
  have hσR_asymp : (fun x : ι ↦ v / R x) ~[l] (fun x : ι ↦ v / (sf * B x)) :=
    (IsEquivalent.refl (u := fun _ : ι ↦ v)).div hR_equiv
  have hσR : (fun x : ι ↦ √(σSqR x)) ~[l] (fun x : ι ↦ √(v / (sf * B x))) :=
    isEquivalent_sqrt (h2.trans hσR_asymp) (by
      filter_upwards [hB_pos] with x hx
      positivity)
  have hcov : covBR ~[l] (fun x : ι ↦ v / (sf * B x)) :=
    h3.trans hσR_asymp
  have hratio : (fun x : ι ↦ covBR x / (√(σSqB x) * √(σSqR x))) ~[l]
      (fun x : ι ↦ (v / (sf * B x)) / (√(v / B x) * √(v / (sf * B x)))) :=
    hcov.div (hσB.mul hσR)
  have hconst_eq : (fun x : ι ↦ (v / (sf * B x)) / (√(v / B x) * √(v / (sf * B x)))) =ᶠ[l]
      fun _ : ι ↦ 1 / √sf := by
    filter_upwards [hB_pos] with x hx
    have hv_ne : (√v) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsf_ne : (√sf) ≠ 0 := (Real.sqrt_pos.mpr hsf).ne'
    have hx_ne : (√(B x)) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [Real.sqrt_div hv.le, Real.sqrt_div hv.le, Real.sqrt_mul hsf.le]
    have hsq_v : √v * √v = v := Real.mul_self_sqrt hv.le
    have hsq_sf : √sf * √sf = sf := Real.mul_self_sqrt hsf.le
    have hsq_x : √(B x) * √(B x) = B x := Real.mul_self_sqrt hx.le
    calc
      (v / (sf * B x)) / ((√v / √(B x)) * (√v / (√sf * √(B x))))
        = ((√v * √v) / ((√sf * √sf) * (√(B x) * √(B x)))) /
            ((√v / √(B x)) * (√v / (√sf * √(B x)))) := by
          rw [hsq_v, hsq_sf, hsq_x]
      _ = 1 / √sf := by
          field_simp [hv_ne, hsf_ne, hx_ne]
  exact (hratio.congr_right hconst_eq).tendsto_const

/-- Under the first-order scaling model (`v > 0`, `R(B) / (sf * B) → 1`, `sf > 0`), the
inter-forest correlation `σ_{BR} / (σ_B * σ_R)` converges to `1 / √sf` as `B → ∞`. -/
theorem tendsto_correlation_inv_sqrt {σSqB σSqR covBR R : ℝ → ℝ} {v sf : ℝ}
    (hv : 0 < v) (hsf : 0 < sf)
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1))
    (hScale : HasFirstOrderVarScaling σSqB σSqR covBR R v) :
    Tendsto (fun B : ℝ ↦ covBR B / (√(σSqB B) * √(σSqR B))) atTop (nhds (1 / √sf)) :=
  tendsto_correlation_inv_sqrt_filter atTop id tendsto_id hv hsf hR
    hScale.1 hScale.2.1 hScale.2.2

/-- Discrete `ℕ`-indexed inter-forest correlation limit: under `HasFirstOrderVarScalingNat`
(`v > 0`, `R(B) / (sf * B) → 1`, `sf > 0`), `σ_{BR}(B) / (σ_B(B) * σ_R(B)) → 1 / √sf`. -/
theorem tendsto_correlationNat_inv_sqrt {σSqB σSqR covBR : ℕ → ℝ} {R : ℕ → ℕ} {v sf : ℝ}
    (hv : 0 < v) (hsf : 0 < sf)
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat σSqB σSqR covBR R v) :
    Tendsto (fun B : ℕ ↦ covBR B / (√(σSqB B) * √(σSqR B))) atTop (nhds (1 / √sf)) :=
  tendsto_correlation_inv_sqrt_filter atTop Nat.cast tendsto_natCast_atTop_atTop hv hsf hR
    hScale.1 hScale.2.1 hScale.2.2

/-- Special case `sf = 1` (`R = B`): on nested Random Forests, `σ_B² = σ_R² = σ_{BR} = v / B`. -/
theorem nestedRF_sf_one_eq {Ω 𝒳 : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {B : ℕ} (hB : 0 < B) (h : ℕ → Ω → 𝒳 → ℝ) (x : 𝒳) (v : ℝ)
    (hL2 : ∀ t : ℕ, MemLp (fun ω ↦ h t ω x) 2 P)
    (hUncorr : Pairwise (fun s t : ℕ ↦ cov[fun ω ↦ h s ω x, fun ω ↦ h t ω x; P] = 0))
    (hVar : ∀ t : ℕ, Var[fun ω ↦ h t ω x; P] = v) :
    Var[fun ω ↦ rfPrediction B (fun t ↦ h t.1 ω) x; P] = v / (B : ℝ) ∧
      cov[fun ω ↦ rfPrediction B (fun t ↦ h t.1 ω) x,
          fun ω ↦ rfPrediction B (fun t ↦ h t.1 ω) x; P] = v / (B : ℝ) := by
  have hUncorrFin :
      Pairwise (fun s t : Fin B ↦ cov[fun ω ↦ h s.1 ω x, fun ω ↦ h t.1 ω x; P] = 0) :=
    fun s t hst ↦ hUncorr (Fin.val_ne_of_ne hst)
  exact ⟨variance_rfPrediction P hB (fun t : Fin B ↦ h t.1) x v
      (fun t ↦ hL2 t.1) hUncorrFin (fun t ↦ hVar t.1),
    covariance_rfPrediction_nested P hB le_rfl h x v hL2 hUncorr hVar⟩

/-- Special case `sf = 1`: under `HasFirstOrderVarScaling` with `R = id`, `σ_B² ~ σ_R²` and
`cov_{BR} ~ σ_R²` as `B → ∞`. -/
theorem hasFirstOrderVarScaling_sf_one {σSqB σSqR covBR : ℝ → ℝ} {v : ℝ}
    (hScale : HasFirstOrderVarScaling σSqB σSqR covBR id v) :
    σSqB ~[atTop] σSqR ∧ covBR ~[atTop] σSqR :=
  ⟨hScale.1.trans hScale.2.1.symm, hScale.2.2.trans hScale.2.1.symm⟩

/-! ### Signed relative difference variance asymptotics -/

/-- First-order delta-method conditional variance expression for `(S_R - S_B) / S_B`:
`(μ_R² / μ_B⁴) * σ_B² + (1 / μ_B²) * σ_R² - 2 * (μ_R / μ_B³) * σ_{BR}`. -/
def deltaVarRelDiff (μB μR σSqB σSqR covBR : ℝ) : ℝ :=
  (μR ^ 2 / μB ^ 4) * σSqB + (1 / μB ^ 2) * σSqR - 2 * (μR / μB ^ 3) * covBR

/-- Unfolding formula for `deltaVarRelDiff`. -/
theorem deltaVarRelDiff_def (μB μR σSqB σSqR covBR : ℝ) :
    deltaVarRelDiff μB μR σSqB σSqR covBR =
      (μR ^ 2 / μB ^ 4) * σSqB + (1 / μB ^ 2) * σSqR - 2 * (μR / μB ^ 3) * covBR :=
  rfl

/-- Connection between `deltaVarRelDiff` and `variance_taylor1RelDiff`: for any `L²` pair
`(S_B, S_R)`, the variance of the first-order Taylor expansion `T_1(S_B, S_R)` equals
`deltaVarRelDiff P[S_B] P[S_R] Var[S_B; P] Var[S_R; P] cov[S_B, S_R; P]`. -/
theorem variance_taylor1RelDiff_eq_deltaVarRelDiff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {S_B S_R : Ω → ℝ} (hB : MemLp S_B 2 P) (hR : MemLp S_R 2 P) :
    Var[fun ω ↦ taylor1RelDiff P[S_B] P[S_R] (S_B ω) (S_R ω); P] =
      deltaVarRelDiff P[S_B] P[S_R] Var[S_B; P] Var[S_R; P] cov[S_B, S_R; P] :=
  variance_taylor1RelDiff P hB hR

/-- Helper: if `c x → c₀`, `f ~[l] g`, and `g =O[l] b`, then `c x * f x - c₀ * g x =o[l] b`. -/
private theorem tendsto_mul_sub_isLittleO {ι : Type*} (l : Filter ι)
    {c f g b : ι → ℝ} {c₀ : ℝ}
    (hc : Tendsto c l (nhds c₀)) (hf : f ~[l] g) (hg : g =O[l] b) :
    (fun x : ι ↦ c x * f x - c₀ * g x) =o[l] b := by
  have hsplit : (fun x : ι ↦ c x * f x - c₀ * g x) =
      fun x : ι ↦ c x * (f x - g x) + (c x - c₀) * g x := by
    ext x
    ring
  have h1 : (fun x : ι ↦ c x * (f x - g x)) =o[l] b := by
    convert (hc.isBigO_one ℝ).mul_isLittleO (hf.isLittleO.trans_isBigO hg) using 1
    ext x
    simp only [one_mul]
  have h2 : (fun x : ι ↦ (c x - c₀) * g x) =o[l] b := by
    convert ((isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr hc)).mul_isBigO hg using 1
    ext x
    simp only [one_mul]
  rw [hsplit]
  exact h1.add h2

/-- Filter-generalized `o(B⁻¹)` remainder bound for `deltaVarRelDiff`. -/
private theorem deltaVarRelDiff_sub_isLittleO_filter {ι : Type*} (l : Filter ι)
    (B : ι → ℝ) (hB_top : Tendsto B l atTop)
    {μB μR σSqB σSqR covBR R : ι → ℝ} {S_inf v sf : ℝ}
    (hS : S_inf ≠ 0) (hsf : 0 < sf)
    (hμB : Tendsto μB l (nhds S_inf)) (hμR : Tendsto μR l (nhds S_inf))
    (hR : Tendsto (fun x : ι ↦ R x / (sf * B x)) l (nhds 1))
    (h1 : σSqB ~[l] (fun x : ι ↦ v / B x))
    (h2 : σSqR ~[l] (fun x : ι ↦ v / R x))
    (h3 : covBR ~[l] (fun x : ι ↦ v / R x)) :
    (fun x : ι ↦ deltaVarRelDiff (μB x) (μR x) (σSqB x) (σSqR x) (covBR x) -
        (v / S_inf ^ 2) * ((1 - sf⁻¹) / B x)) =o[l]
      (fun x : ι ↦ (B x)⁻¹) := by
  have hB_pos : ∀ᶠ x in l, 0 < B x := hB_top.eventually_gt_atTop 0
  have hR_equiv : R ~[l] (fun x : ι ↦ sf * B x) := by
    refine isEquivalent_iff_exists_eq_mul.mpr ⟨fun x : ι ↦ R x / (sf * B x), hR, ?_⟩
    filter_upwards [hB_pos] with x hx
    simp only [Pi.mul_apply]
    exact (div_mul_cancel₀ (R x) (mul_ne_zero hsf.ne' hx.ne')).symm
  have hσR_asymp : (fun x : ι ↦ v / R x) ~[l] (fun x : ι ↦ v / (sf * B x)) :=
    (IsEquivalent.refl (u := fun _ : ι ↦ v)).div hR_equiv
  have hσR_scale : σSqR ~[l] (fun x : ι ↦ v / (sf * B x)) := h2.trans hσR_asymp
  have hcov_scale : covBR ~[l] (fun x : ι ↦ v / (sf * B x)) := h3.trans hσR_asymp
  have h_invB_O : (fun x : ι ↦ v / B x) =O[l] (fun x : ι ↦ (B x)⁻¹) := by
    have heq : (fun x : ι ↦ v / B x) = fun x : ι ↦ v * (B x)⁻¹ := by
      ext x
      rw [div_eq_mul_inv]
    rw [heq]
    exact isBigO_const_mul_self v (fun x : ι ↦ (B x)⁻¹) l
  have h_invR_O : (fun x : ι ↦ v / (sf * B x)) =O[l] (fun x : ι ↦ (B x)⁻¹) := by
    have heq : (fun x : ι ↦ v / (sf * B x)) = fun x : ι ↦ (v / sf) * (B x)⁻¹ := by
      ext x
      ring
    rw [heq]
    exact isBigO_const_mul_self (v / sf) (fun x : ι ↦ (B x)⁻¹) l
  have hc1_lim : Tendsto (fun x : ι ↦ μR x ^ 2 / μB x ^ 4) l (nhds (S_inf ^ 2 / S_inf ^ 4)) :=
    (hμR.pow 2).div (hμB.pow 4) (pow_ne_zero 4 hS)
  have hc2_lim : Tendsto (fun x : ι ↦ 1 / μB x ^ 2) l (nhds (1 / S_inf ^ 2)) :=
    tendsto_const_nhds.div (hμB.pow 2) (pow_ne_zero 2 hS)
  have hc3_lim : Tendsto (fun x : ι ↦ μR x / μB x ^ 3) l (nhds (S_inf / S_inf ^ 3)) :=
    hμR.div (hμB.pow 3) (pow_ne_zero 3 hS)
  have ht1 := tendsto_mul_sub_isLittleO l hc1_lim h1 h_invB_O
  have ht2 := tendsto_mul_sub_isLittleO l hc2_lim hσR_scale h_invR_O
  have ht3 := tendsto_mul_sub_isLittleO l hc3_lim hcov_scale h_invR_O
  have hS2 : S_inf ^ 2 / S_inf ^ 4 = 1 / S_inf ^ 2 := by field_simp [hS]
  have hS3 : S_inf / S_inf ^ 3 = 1 / S_inf ^ 2 := by field_simp [hS]
  have hcomb : (fun x : ι ↦ deltaVarRelDiff (μB x) (μR x) (σSqB x) (σSqR x) (covBR x) -
      (v / S_inf ^ 2) * ((1 - sf⁻¹) / B x)) =
      fun x : ι ↦ ((μR x ^ 2 / μB x ^ 4) * σSqB x - (S_inf ^ 2 / S_inf ^ 4) * (v / B x)) +
        ((1 / μB x ^ 2) * σSqR x - (1 / S_inf ^ 2) * (v / (sf * B x))) -
        2 * ((μR x / μB x ^ 3) * covBR x - (S_inf / S_inf ^ 3) * (v / (sf * B x))) := by
    ext x
    have hsf_eq : (v / S_inf ^ 2) * ((1 - sf⁻¹) / B x) =
        (1 / S_inf ^ 2) * (v / B x) + (1 / S_inf ^ 2) * (v / (sf * B x)) -
          2 * ((1 / S_inf ^ 2) * (v / (sf * B x))) := by
      field_simp [hS, hsf.ne']
      ring
    rw [deltaVarRelDiff_def, hS2, hS3, hsf_eq]
    ring
  rw [hcomb]
  exact (ht1.add ht2).sub (ht3.const_mul_left 2)

/-- Remainder form for `deltaVarRelDiff` (`o(B⁻¹)` difference): for any `sf > 0` (including
`sf = 1`), under `μ_B, μ_R → S_∞ ≠ 0`, `R(B) / (sf * B) → 1`, and `HasFirstOrderVarScaling`,
`deltaVarRelDiff μ_B μ_R σ_B² σ_R² σ_{BR} - (v / S_∞²) * ((1 - sf⁻¹) / B) = o(B⁻¹)`. -/
theorem deltaVarRelDiff_sub_isLittleO {μB μR σSqB σSqR covBR R : ℝ → ℝ} {S_inf v sf : ℝ}
    (hS : S_inf ≠ 0) (hsf : 0 < sf)
    (hμB : Tendsto μB atTop (nhds S_inf)) (hμR : Tendsto μR atTop (nhds S_inf))
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1))
    (hScale : HasFirstOrderVarScaling σSqB σSqR covBR R v) :
    (fun B : ℝ ↦ deltaVarRelDiff (μB B) (μR B) (σSqB B) (σSqR B) (covBR B) -
        (v / S_inf ^ 2) * ((1 - sf⁻¹) / B)) =o[atTop]
      (fun B : ℝ ↦ B⁻¹) :=
  deltaVarRelDiff_sub_isLittleO_filter atTop id tendsto_id hS hsf hμB hμR hR
    hScale.1 hScale.2.1 hScale.2.2

/-- Deterministic asymptotic equivalence for `deltaVarRelDiff` (`sf > 1`, `v > 0`, `S_∞ ≠ 0`):
`deltaVarRelDiff μ_B μ_R σ_B² σ_R² σ_{BR} ~ (v / S_∞²) * ((1 - sf⁻¹) / B)` as `B → ∞`. -/
theorem deltaVarRelDiff_isEquivalent {μB μR σSqB σSqR covBR R : ℝ → ℝ} {S_inf v sf : ℝ}
    (hS : S_inf ≠ 0) (hv : 0 < v) (hsf : 1 < sf)
    (hμB : Tendsto μB atTop (nhds S_inf)) (hμR : Tendsto μR atTop (nhds S_inf))
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1))
    (hScale : HasFirstOrderVarScaling σSqB σSqR covBR R v) :
    (fun B : ℝ ↦ deltaVarRelDiff (μB B) (μR B) (σSqB B) (σSqR B) (covBR B)) ~[atTop]
      (fun B : ℝ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / B)) := by
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  have h_one_sub : 0 < 1 - sf⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsf)
  have hc_ne : (v / S_inf ^ 2) * (1 - sf⁻¹) ≠ 0 := by positivity
  have ho := deltaVarRelDiff_sub_isLittleO hS hsf_pos hμB hμR hR hScale
  have hO : (fun B : ℝ ↦ B⁻¹) =O[atTop] (fun B : ℝ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / B)) := by
    have heq : (fun B : ℝ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / B)) =
        fun B : ℝ ↦ ((v / S_inf ^ 2) * (1 - sf⁻¹)) * B⁻¹ := by
      ext B
      ring
    rw [heq]
    exact isBigO_self_const_mul hc_ne (fun B : ℝ ↦ B⁻¹) atTop
  exact ho.trans_isBigO hO

/-- Discrete `ℕ`-indexed remainder form for `deltaVarRelDiff`:
`deltaVarRelDiff μ_B μ_R σ_B² σ_R² σ_{BR} - (v / S_∞²) * ((1 - sf⁻¹) / B) = o(B⁻¹)`. -/
theorem deltaVarRelDiffNat_sub_isLittleO {μB μR σSqB σSqR covBR : ℕ → ℝ} {R : ℕ → ℕ}
    {S_inf v sf : ℝ} (hS : S_inf ≠ 0) (hsf : 0 < sf)
    (hμB : Tendsto μB atTop (nhds S_inf)) (hμR : Tendsto μR atTop (nhds S_inf))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat σSqB σSqR covBR R v) :
    (fun B : ℕ ↦ deltaVarRelDiff (μB B) (μR B) (σSqB B) (σSqR B) (covBR B) -
        (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹) :=
  deltaVarRelDiff_sub_isLittleO_filter atTop Nat.cast tendsto_natCast_atTop_atTop hS hsf hμB hμR hR
    hScale.1 hScale.2.1 hScale.2.2

/-- Discrete `ℕ`-indexed asymptotic equivalence for `deltaVarRelDiff`:
`deltaVarRelDiff μ_B μ_R σ_B² σ_R² σ_{BR} ~ (v / S_∞²) * ((1 - sf⁻¹) / B)` as `B → ∞`. -/
theorem deltaVarRelDiffNat_isEquivalent {μB μR σSqB σSqR covBR : ℕ → ℝ} {R : ℕ → ℕ}
    {S_inf v sf : ℝ} (hS : S_inf ≠ 0) (hv : 0 < v) (hsf : 1 < sf)
    (hμB : Tendsto μB atTop (nhds S_inf)) (hμR : Tendsto μR atTop (nhds S_inf))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat σSqB σSqR covBR R v) :
    (fun B : ℕ ↦ deltaVarRelDiff (μB B) (μR B) (σSqB B) (σSqR B) (covBR B)) ~[atTop]
      (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  have h_one_sub : 0 < 1 - sf⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsf)
  have hc_ne : (v / S_inf ^ 2) * (1 - sf⁻¹) ≠ 0 := by positivity
  have ho := deltaVarRelDiffNat_sub_isLittleO hS hsf_pos hμB hμR hR hScale
  have hO : (fun B : ℕ ↦ (B : ℝ)⁻¹) =O[atTop]
      (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
    have heq : (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) =
        fun B : ℕ ↦ ((v / S_inf ^ 2) * (1 - sf⁻¹)) * (B : ℝ)⁻¹ := by
      ext B
      ring
    rw [heq]
    exact isBigO_self_const_mul hc_ne (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop
  exact ho.trans_isBigO hO

/-- Asymptotic conditional variance of the signed relative difference `(S_R - S_B) / S_B`:
for any sequence of probability spaces and score pairs `(S_B, S_R)` satisfying `L⁴` moment bounds,
a uniform positive lower bound `δ ≤ |S_B|` a.e., `o(B⁻¹)` fourth central moments, mean convergence
`𝔼[S_B], 𝔼[S_R] → S_∞ ≠ 0`, and first-order variance–covariance scaling with `sf > 1`, `v > 0`,
`Var[(S_R - S_B) / S_B | P_B] ~ (v / S_∞²) * ((1 - sf⁻¹) / B)` as `B → ∞`. -/
theorem variance_relDiff_isEquivalent
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ) (R : ℕ → ℕ)
    {S_inf v sf δ : ℝ} (hS : S_inf ≠ 0) (hv : 0 < v) (hsf : 1 < sf) (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB : Tendsto (fun B ↦ (P B)[S_B B]) atTop (nhds S_inf))
    (hμR : Tendsto (fun B ↦ (P B)[S_R B]) atTop (nhds S_inf))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat
      (fun B ↦ Var[S_B B; P B]) (fun B ↦ Var[S_R B; P B])
      (fun B ↦ cov[S_B B, S_R B; P B]) R v)
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹)) :
    (fun B : ℕ ↦ Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B]) ~[atTop]
      (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  obtain ⟨hVarB, hVarR⟩ := isBigO_var_of_scalingNat hsf_pos hR hScale
  have ho_rem := isLittleO_variance_relDiff_sub_taylor1 P S_B S_R hS hδ hLB hB4 hR4
    hμB hμR hVarB hVarR hm4B hm4R
  have ho_delta := deltaVarRelDiffNat_sub_isLittleO hS hsf_pos hμB hμR hR hScale
  have hB2 : ∀ B, MemLp (S_B B) 2 (P B) := fun B ↦ (hB4 B).mono_exponent (by norm_num)
  have hR2 : ∀ B, MemLp (S_R B) 2 (P B) := fun B ↦ (hR4 B).mono_exponent (by norm_num)
  have ho_tot : (fun B : ℕ ↦ Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B] -
      (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) =o[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have hsplit : (fun B : ℕ ↦ Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B] -
        (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) =
        fun B : ℕ ↦
          (Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B] -
            Var[fun ω ↦ taylor1RelDiff (P B)[S_B B] (P B)[S_R B] (S_B B ω) (S_R B ω); P B]) +
          (deltaVarRelDiff (P B)[S_B B] (P B)[S_R B] Var[S_B B; P B] Var[S_R B; P B]
            cov[S_B B, S_R B; P B] - (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
      ext B
      rw [variance_taylor1RelDiff_eq_deltaVarRelDiff (P B) (hB2 B) (hR2 B)]
      ring
    rw [hsplit]
    exact ho_rem.add ho_delta
  have h_one_sub : 0 < 1 - sf⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsf)
  have hc_ne : (v / S_inf ^ 2) * (1 - sf⁻¹) ≠ 0 := by positivity
  have hO_target : (fun B : ℕ ↦ (B : ℝ)⁻¹) =O[atTop]
      (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) := by
    have heq : (fun B : ℕ ↦ (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ))) =
        fun B : ℕ ↦ ((v / S_inf ^ 2) * (1 - sf⁻¹)) * (B : ℝ)⁻¹ := by
      ext B
      ring
    rw [heq]
    exact isBigO_self_const_mul hc_ne (fun B : ℕ ↦ (B : ℝ)⁻¹) atTop
  exact ho_tot.trans_isBigO hO_target

/-! ### Mean-shift vanishing under power-law mean trajectories -/

/-- Under a power-law mean trajectory `μ_B = S_∞ + c * B^(-γ) + o(B^(-γ))` and
`μ_R = S_∞ + c * sf^(-γ) * B^(-γ) + o(B^(-γ))` with `S_∞ ≠ 0` and `γ > 0`, the zeroth-order
mean ratio satisfies `(μ_R - μ_B) / μ_B = O(B^(-γ))` as `B → ∞`. -/
theorem isBigO_relDiff_mean {μB μR : ℕ → ℝ} {S_inf c γ sf : ℝ} (hS : S_inf ≠ 0) (hγ : 0 < γ)
    (hμB : (fun B : ℕ ↦ μB B - (S_inf + c * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hμR : (fun B : ℕ ↦ μR B - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ))) :
    (fun B : ℕ ↦ (μR B - μB B) / μB B) =O[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) := by
  have hB_lim : Tendsto μB atTop (nhds S_inf) := tendsto_of_powerLawNat hγ hμB
  have hdiff_O : (fun B : ℕ ↦ μR B - μB B) =O[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) := by
    have hsplit : (fun B : ℕ ↦ μR B - μB B) =
        fun B : ℕ ↦ (μR B - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) -
          (μB B - (S_inf + c * (B : ℝ) ^ (-γ))) +
          (c * sf ^ (-γ) - c) * (B : ℝ) ^ (-γ) := by
      ext B
      ring
    rw [hsplit]
    exact (hμR.isBigO.sub hμB.isBigO).add
      (isBigO_const_mul_self (c * sf ^ (-γ) - c) (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) atTop)
  have hinv_O : (fun B : ℕ ↦ (μB B)⁻¹) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    (hB_lim.inv₀ hS).isBigO_one ℝ
  have hdiv : (fun B : ℕ ↦ (μR B - μB B) / μB B) =
      fun B : ℕ ↦ (μR B - μB B) * (μB B)⁻¹ := by
    ext B
    rw [div_eq_mul_inv]
  rw [hdiv]
  simpa only [mul_one] using hdiff_O.mul hinv_O

/-- Under `HasPowerLawTail μ S_inf c γ` and `(R B : ℝ) / (sf * B) → 1` (`sf > 0`), the sampled
trajectory `B ↦ μ (R B)` satisfies `μ (R B) = S_inf + c * sf^(-γ) * B^(-γ) + o(B^(-γ))`. -/
theorem hasPowerLawTailNat_comp {μ : ℝ → ℝ} {R : ℕ → ℕ} {S_inf c γ sf : ℝ}
    (hTail : HasPowerLawTail μ S_inf c γ) (hsf : 0 < sf)
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1)) :
    (fun B : ℕ ↦ μ (R B : ℝ) - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) := by
  have hR_top : Tendsto (fun B : ℕ ↦ (R B : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun B : ℕ ↦ ((R B : ℝ) / (sf * (B : ℝ))) * (sf * (B : ℝ)))
        atTop atTop :=
      Tendsto.pos_mul_atTop zero_lt_one hR
        (tendsto_natCast_atTop_atTop.const_mul_atTop hsf)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with B hB
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    exact div_mul_cancel₀ _ (mul_ne_zero hsf.ne' hB_pos.ne')
  have hcomp : (fun B : ℕ ↦ μ (R B : ℝ) - (S_inf + c * (R B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (R B : ℝ) ^ (-γ)) :=
    ((hasPowerLawTail_def μ S_inf c γ).mp hTail).comp_tendsto hR_top
  have hrpow_equiv : (fun B : ℕ ↦ (R B : ℝ) ^ (-γ)) ~[atTop]
      (fun B : ℕ ↦ sf ^ (-γ) * (B : ℝ) ^ (-γ)) := by
    have hRat : Tendsto (fun B : ℕ ↦ ((R B : ℝ) / (sf * (B : ℝ))) ^ (-γ)) atTop
        (nhds ((1 : ℝ) ^ (-γ))) :=
      (Real.continuousAt_rpow_const 1 (-γ) (Or.inl one_ne_zero)).tendsto.comp hR
    rw [Real.one_rpow] at hRat
    refine isEquivalent_iff_exists_eq_mul.mpr
      ⟨fun B : ℕ ↦ ((R B : ℝ) / (sf * (B : ℝ))) ^ (-γ), hRat, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hR_top.eventually_gt_atTop 0] with B hB hRB
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have h1 : (R B : ℝ) = ((R B : ℝ) / (sf * (B : ℝ))) * (sf * (B : ℝ)) :=
      (div_mul_cancel₀ _ (mul_ne_zero hsf.ne' hB_pos.ne')).symm
    simp only [Pi.mul_apply]
    conv_lhs =>
      rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hsf.le hB_pos.le]
  have h_inv_O : (fun B : ℕ ↦ sf ^ (-γ) * (B : ℝ) ^ (-γ)) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) :=
    isBigO_const_mul_self (sf ^ (-γ)) (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) atTop
  have hrpow_O : (fun B : ℕ ↦ (R B : ℝ) ^ (-γ)) =O[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) :=
    hrpow_equiv.isBigO.trans h_inv_O
  have hdiff_o : (fun B : ℕ ↦ (R B : ℝ) ^ (-γ) - sf ^ (-γ) * (B : ℝ) ^ (-γ)) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) :=
    hrpow_equiv.isLittleO.trans_isBigO h_inv_O
  have hsplit : (fun B : ℕ ↦ μ (R B : ℝ) - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =
      fun B : ℕ ↦ (μ (R B : ℝ) - (S_inf + c * (R B : ℝ) ^ (-γ))) +
        c * ((R B : ℝ) ^ (-γ) - sf ^ (-γ) * (B : ℝ) ^ (-γ)) := by
    ext B
    ring
  rw [hsplit]
  exact (hcomp.trans_isBigO hrpow_O).add (hdiff_o.const_mul_left c)

/-- Under a power-law mean trajectory with exponent `γ > 0`, `O(B⁻¹)` variances, `o(B⁻¹)` fourth
central moments, and delta-method regularity conditions, the conditional mean of the signed relative
difference satisfies `𝔼[(S_R - S_B) / S_B | P_B] = O(B^(-min γ 1))` as `B → ∞`. -/
theorem isBigO_integral_relDiff_of_powerLaw
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ)
    {S_inf c γ sf δ : ℝ} (hS : S_inf ≠ 0) (hγ : 0 < γ) (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB : (fun B : ℕ ↦ (P B)[S_B B] - (S_inf + c * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hμR : (fun B : ℕ ↦ (P B)[S_R B] - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hVarB : (fun B ↦ Var[S_B B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hVarR : (fun B ↦ Var[S_R B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹)) :
    (fun B : ℕ ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)]) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-min γ 1)) := by
  have hB2 : ∀ B, MemLp (S_B B) 2 (P B) := fun B ↦ (hB4 B).mono_exponent (by norm_num)
  have hR2 : ∀ B, MemLp (S_R B) 2 (P B) := fun B ↦ (hR4 B).mono_exponent (by norm_num)
  have hB_lim : Tendsto (fun B ↦ (P B)[S_B B]) atTop (nhds S_inf) := tendsto_of_powerLawNat hγ hμB
  have hR_lim : Tendsto (fun B ↦ (P B)[S_R B]) atTop (nhds S_inf) := tendsto_of_powerLawNat hγ hμR
  have ho_rem := isLittleO_integral_relDiff_sub_taylor2 P S_B S_R hS hδ hLB hB4 hR4
    hB_lim hR_lim hVarB hVarR hm4B
  have hmean0_O : (fun B : ℕ ↦ ((P B)[S_R B] - (P B)[S_B B]) / (P B)[S_B B]) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) :=
    isBigO_relDiff_mean hS hγ hμB hμR
  have hcov_O : (fun B ↦ cov[S_B B, S_R B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    obtain ⟨CB, hCB, hB_ev⟩ := hVarB.exists_pos
    obtain ⟨CR, hCR, hR_ev⟩ := hVarR.exists_pos
    rw [isBigOWith_iff] at hB_ev hR_ev
    refine isBigO_iff.mpr ⟨√CB * √CR, ?_⟩
    filter_upwards [hB_ev, hR_ev, eventually_ge_atTop 1] with B hBb hRb hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    rw [Real.norm_of_nonneg (variance_nonneg _ _),
      Real.norm_of_nonneg (by positivity)] at hBb hRb
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    calc
      |cov[S_B B, S_R B; P B]| ≤ √Var[S_B B; P B] * √Var[S_R B; P B] :=
        abs_covariance_le_sqrt_mul_sqrt (P B) (hB2 B) (hR2 B)
      _ ≤ √(CB * (B : ℝ)⁻¹) * √(CR * (B : ℝ)⁻¹) := by gcongr
      _ = (√CB * √CR) * (√(B : ℝ)⁻¹ * √(B : ℝ)⁻¹) := by
          rw [Real.sqrt_mul hCB.le, Real.sqrt_mul hCR.le]
          ring
      _ = (√CB * √CR) * (B : ℝ)⁻¹ := by
          rw [Real.mul_self_sqrt (by positivity)]
  have hsec_O : (fun B : ℕ ↦ ((P B)[S_R B] / (P B)[S_B B] ^ 3) * Var[S_B B; P B] -
      (1 / (P B)[S_B B] ^ 2) * cov[S_B B, S_R B; P B]) =O[atTop] (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
    have hc1 : (fun B ↦ (P B)[S_R B] / (P B)[S_B B] ^ 3) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      (hR_lim.div (hB_lim.pow 3) (pow_ne_zero 3 hS)).isBigO_one ℝ
    have hc2 : (fun B ↦ 1 / (P B)[S_B B] ^ 2) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      (tendsto_const_nhds.div (hB_lim.pow 2) (pow_ne_zero 2 hS)).isBigO_one ℝ
    have ht1 : (fun B : ℕ ↦ ((P B)[S_R B] / (P B)[S_B B] ^ 3) * Var[S_B B; P B]) =O[atTop]
        (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
      simpa only [one_mul] using hc1.mul hVarB
    have ht2 : (fun B : ℕ ↦ (1 / (P B)[S_B B] ^ 2) * cov[S_B B, S_R B; P B]) =O[atTop]
        (fun B : ℕ ↦ (B : ℝ)⁻¹) := by
      simpa only [one_mul] using hc2.mul hcov_O
    exact ht1.sub ht2
  have hγ_le : (fun B : ℕ ↦ (B : ℝ) ^ (-γ)) =O[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-min γ 1)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_ge : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le zero_lt_one hB_ge
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le]
    exact Real.rpow_le_rpow_of_exponent_le hB_ge (neg_le_neg (min_le_left γ 1))
  have h1_le : (fun B : ℕ ↦ (B : ℝ)⁻¹) =O[atTop] (fun B : ℕ ↦ (B : ℝ) ^ (-min γ 1)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with B hB1
    have hB_ge : (1 : ℝ) ≤ (B : ℝ) := Nat.one_le_cast.mpr hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le zero_lt_one hB_ge
    rw [one_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le, ← Real.rpow_neg_one (B : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hB_ge (neg_le_neg (min_le_right γ 1))
  have hsplit : (fun B : ℕ ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)]) =
      fun B : ℕ ↦
        ((P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)] -
          (P B)[fun ω ↦ taylor2RelDiff (P B)[S_B B] (P B)[S_R B] (S_B B ω) (S_R B ω)]) +
        (((P B)[S_R B] - (P B)[S_B B]) / (P B)[S_B B]) +
        (((P B)[S_R B] / (P B)[S_B B] ^ 3) * Var[S_B B; P B] -
          (1 / (P B)[S_B B] ^ 2) * cov[S_B B, S_R B; P B]) := by
    ext B
    rw [integral_taylor2RelDiff (P B) (hB2 B) (hR2 B)]
    ring
  rw [hsplit]
  exact ((ho_rem.isBigO.trans h1_le).add (hmean0_O.trans hγ_le)).add (hsec_O.trans h1_le)

/-- When `γ > 1/2` (`sf > 1`, `v > 0`, `S_∞ ≠ 0`), the conditional mean-to-standard-deviation ratio
`ρ_B = 𝔼[(S_R - S_B) / S_B | P_B] / √Var[(S_R - S_B) / S_B | P_B]` decays at rate
`O(B^(1/2 - min γ 1))` and therefore converges to `0` as `B → ∞`. -/
theorem tendsto_meanToStdRatio_relDiff_zero
    {Ω : ℕ → Type*} [∀ B, MeasurableSpace (Ω B)] (P : (B : ℕ) → Measure (Ω B))
    [∀ B, IsProbabilityMeasure (P B)] (S_B S_R : (B : ℕ) → Ω B → ℝ) (R : ℕ → ℕ)
    {S_inf c γ v sf δ : ℝ} (hS : S_inf ≠ 0) (hγ : 1 / 2 < γ) (hv : 0 < v) (hsf : 1 < sf)
    (hδ : 0 < δ)
    (hLB : ∀ B, ∀ᵐ ω ∂(P B), δ ≤ |S_B B ω|)
    (hB4 : ∀ B, MemLp (S_B B) 4 (P B)) (hR4 : ∀ B, MemLp (S_R B) 4 (P B))
    (hμB : (fun B : ℕ ↦ (P B)[S_B B] - (S_inf + c * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hμR : (fun B : ℕ ↦ (P B)[S_R B] - (S_inf + c * sf ^ (-γ) * (B : ℝ) ^ (-γ))) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (-γ)))
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hScale : HasFirstOrderVarScalingNat
      (fun B ↦ Var[S_B B; P B]) (fun B ↦ Var[S_R B; P B])
      (fun B ↦ cov[S_B B, S_R B; P B]) R v)
    (hm4B : (fun B ↦ (P B)[fun ω ↦ (S_B B ω - (P B)[S_B B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹))
    (hm4R : (fun B ↦ (P B)[fun ω ↦ (S_R B ω - (P B)[S_R B]) ^ 4]) =o[atTop]
      (fun B : ℕ ↦ (B : ℝ)⁻¹)) :
    (fun B : ℕ ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)] /
        √Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B]) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (1 / 2 - min γ 1)) ∧
    Tendsto (fun B : ℕ ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)] /
        √Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B]) atTop (nhds 0) := by
  have hγ_pos : 0 < γ := lt_trans (by norm_num) hγ
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  have hB_lim : Tendsto (fun B ↦ (P B)[S_B B]) atTop (nhds S_inf) :=
    tendsto_of_powerLawNat hγ_pos hμB
  have hR_lim : Tendsto (fun B ↦ (P B)[S_R B]) atTop (nhds S_inf) :=
    tendsto_of_powerLawNat hγ_pos hμR
  obtain ⟨hVarB, hVarR⟩ := isBigO_var_of_scalingNat hsf_pos hR hScale
  have hmean_O := isBigO_integral_relDiff_of_powerLaw P S_B S_R hS hγ_pos hδ hLB hB4 hR4
    hμB hμR hVarB hVarR hm4B
  have hvar_equiv := variance_relDiff_isEquivalent P S_B S_R R hS hv hsf hδ hLB hB4 hR4
    hB_lim hR_lim hR hScale hm4B hm4R
  set C := (v / S_inf ^ 2) * (1 - sf⁻¹)
  have h_one_sub : 0 < 1 - sf⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hsf)
  have hC_pos : 0 < C := by positivity
  have hstd_equiv : (fun B : ℕ ↦ √Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B]) ~[atTop]
      (fun B : ℕ ↦ √C * (B : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hs := isEquivalent_sqrt hvar_equiv (by
      filter_upwards [eventually_ge_atTop 1] with B hB
      exact mul_nonneg (div_nonneg hv.le (sq_nonneg S_inf))
        (div_nonneg h_one_sub.le (Nat.cast_nonneg B)))
    refine hs.congr_right ?_
    filter_upwards [eventually_ge_atTop 1] with B hB
    have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have heq : (v / S_inf ^ 2) * ((1 - sf⁻¹) / (B : ℝ)) = C / (B : ℝ) := by
      simp only [C]
      ring
    rw [heq, Real.sqrt_div hC_pos.le, div_eq_mul_inv, Real.sqrt_eq_rpow (B : ℝ),
      ← Real.rpow_neg hB_nonneg]
  have hinvStd_O : (fun B : ℕ ↦ (√Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B])⁻¹) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (1 / 2 : ℝ)) := by
    have hsymm : (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) =O[atTop]
        (fun B : ℕ ↦ √Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B]) :=
      (isBigO_self_const_mul (Real.sqrt_pos.mpr hC_pos).ne'
        (fun B : ℕ ↦ (B : ℝ) ^ (-(1 / 2 : ℝ))) atTop).trans hstd_equiv.isBigO_symm
    obtain ⟨M, hM, hM_ev⟩ := hsymm.exists_pos
    rw [isBigOWith_iff] at hM_ev
    refine isBigO_iff.mpr ⟨M, ?_⟩
    filter_upwards [hM_ev, eventually_ge_atTop 1] with B hB_bound hB1
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hrpow_pos : 0 < (B : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hB_pos _
    rw [Real.norm_of_nonneg hrpow_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hB_bound
    have hpos_std : 0 < √Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B] :=
      lt_of_lt_of_le (div_pos hrpow_pos hM) ((div_le_iff₀' hM).mpr hB_bound)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hB_pos _).le,
      inv_le_comm₀ hpos_std (by positivity)]
    have heq_inv : (M * (B : ℝ) ^ (1 / 2 : ℝ))⁻¹ = M⁻¹ * (B : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [mul_inv, ← Real.rpow_neg hB_pos.le]
    rw [heq_inv]
    exact (inv_mul_le_iff₀ hM).mpr hB_bound
  have hprod_O : (fun B : ℕ ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)] /
      √Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B]) =O[atTop]
      (fun B : ℕ ↦ (B : ℝ) ^ (1 / 2 - min γ 1)) := by
    have hdiv_eq : (fun B : ℕ ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)] /
        √Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B]) =
        fun B : ℕ ↦ (P B)[fun ω ↦ relDiff (S_B B ω) (S_R B ω)] *
          (√Var[fun ω ↦ relDiff (S_B B ω) (S_R B ω); P B])⁻¹ := by
      ext B
      rw [div_eq_mul_inv]
    have hexp_eq : (fun B : ℕ ↦ (B : ℝ) ^ (-min γ 1) * (B : ℝ) ^ (1 / 2 : ℝ)) =ᶠ[atTop]
        fun B : ℕ ↦ (B : ℝ) ^ (1 / 2 - min γ 1) := by
      filter_upwards [eventually_ge_atTop 1] with B hB1
      have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
      rw [← Real.rpow_add hB_pos, sub_eq_add_neg, add_comm]
    rw [hdiv_eq]
    exact (hmean_O.mul hinvStd_O).congr' EventuallyEq.rfl hexp_eq
  refine ⟨hprod_O, ?_⟩
  have hpos_exp : 0 < min γ 1 - 1 / 2 := sub_pos.mpr (lt_min hγ (by norm_num))
  have hlim_pow : Tendsto (fun B : ℕ ↦ (B : ℝ) ^ (1 / 2 - min γ 1)) atTop (nhds 0) := by
    have heq : (fun B : ℕ ↦ (B : ℝ) ^ (1 / 2 - min γ 1)) =
        fun B : ℕ ↦ (B : ℝ) ^ (-(min γ 1 - 1 / 2)) := by
      ext B
      ring_nf
    rw [heq]
    exact (tendsto_rpow_neg_atTop hpos_exp).comp tendsto_natCast_atTop_atTop
  exact hprod_O.trans_tendsto hlim_pow

end Papers.arxiv_2606_03549
