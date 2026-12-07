module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Piaseczny, Md Kamran Chowdhury
   Shisher, Shiqiang Wang, Christopher G. Brinton, "Distributed Learning with Selective State
   Space Models: Architecture-Aware Convergence Analysis", arXiv:2610.02659 (v2),
   https://arxiv.org/abs/2610.02659v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_02659.Defs
public import Papers.arxiv_2610_02659.CommonLayerScaling
public import Papers.arxiv_2610_02659.MultiLayerGradient
public import Papers.arxiv_2610_02659.MultiLayerEnvelopes

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2610_02659.MultiLayerSmoothness

/-!
# Multi-Layer Selective SSM Common-Layer Scaling and Depth Dependence

Common-layer envelope bounds, gradient scaling bounds, and common-layer
smoothness and depth-dependence bounds for depth-`Q`
selective SSMs from `arXiv:2610.02659v2` (`appendix.tex` lines 2621–2779), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.commonEnvLambdaX`, `commonEnvKappa`, `commonAuxD`, `commonAuxB`,
  `commonAuxC`, `commonAuxJ`, `commonForcingE`, `commonSecondB`, `commonHatG`, `commonHatL`,
  `geomSumSqSqrtBound`, `sum_geom_double_eq`, `sum_geom_double_one`: common-layer parameter
  envelopes, geometric double-sum identities, and depth-dependent bounds `Ĝ_Q`, `L̂_Q`.
- `Papers.arxiv_2610_02659.supp_common_gradient_of_bounds`,
  `Papers.arxiv_2610_02659.supp_common_gradient`: multi-layer sequence gradient bounds under
  common layer envelopes.
- `Papers.arxiv_2610_02659.supp_gradient_scaling_layerwise`,
  `Papers.arxiv_2610_02659.supp_gradient_scaling_common`, `MultiLayerGradInstance`,
  `supp_gradient_scaling_layerwise_isBigOWith`, `supp_gradient_scaling_layerwise_isBigO`,
  `supp_gradient_scaling_common_isBigOWith`, `supp_gradient_scaling_common_isBigO`,
  `supp_gradient_scaling_cases_isBigOWith`, `supp_gradient_scaling_cases_isBigO`: explicit and
  `Asymptotics.IsBigO` multi-layer gradient scaling bounds.
- `Papers.arxiv_2610_02659.multiLayer_consts_le_commonHat`,
  `Papers.arxiv_2610_02659.supp_common_smoothness`,
  `Papers.arxiv_2610_02659.commonHat_depth_bounds`,
  `Papers.arxiv_2610_02659.commonHat_depth_isBigO`: common-layer bounds
  `G_{SSM,R_Q}^{(Q)} ≤ Ĝ_Q`, `L_{SSM,R_Q}^{(Q)} ≤ L̂_Q` and three-regime depth asymptotics.

## Source correspondence

Formalizes `arXiv:2610.02659v2`, `appendix.tex` lines 2621–2779:
- `\label{eq:supp_common_envelopes}`, `\label{eq:supp_common_layer_constants_start}`–
  `\label{eq:supp_common_layer_constants_end}`, `\label{eq:supp_common_second_constants_start}`–
  `\label{eq:L_Q_hat}`, `\label{cor:supp_common_smoothness}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02659

open Asymptotics Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Common-Layer Envelopes and Geometric Sum Identities -/

section CommonLayerDefs

/-- Maximum of a real-valued function over `Fin Q` when `1 ≤ Q`. -/
def finMax {Q : ℕ} (hQ : 1 ≤ Q) (f : Fin Q → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ f

theorem le_finMax {Q : ℕ} (hQ : 1 ≤ Q) (f : Fin Q → ℝ) (q : Fin Q) : f q ≤ finMax hQ f :=
  Finset.le_sup' f (Finset.mem_univ q)

theorem finMax_lt_iff {Q : ℕ} (hQ : 1 ≤ Q) (f : Fin Q → ℝ) {b : ℝ} :
    finMax hQ f < b ↔ ∀ q : Fin Q, f q < b :=
  ⟨fun h q ↦ (le_finMax hQ f q).trans_lt h, fun h ↦ by
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ f
    rw [finMax, hq]; exact h q⟩

theorem finMax_nonneg {Q : ℕ} (hQ : 1 ≤ Q) {f : Fin Q → ℝ} (hf : ∀ q, 0 ≤ f q) :
    0 ≤ finMax hQ f :=
  (hf ⟨0, hQ⟩).trans (le_finMax hQ f ⟨0, hQ⟩)

/-- Common-layer token-sensitivity envelope `Λ` (`\label{eq:supp_common_layer_constants_start}`–
`\label{eq:supp_common_layer_constants_end}`, `appendix.tex:2642`). -/
def commonEnvLambdaX (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) : ℝ :=
  ρ * M_A * M_Delta * envHR N D M_Delta M_B L_x ρ +
    M_B * L_x * (2 * envMKDelta D M_Delta L_x + L_x * M_Delta)

/-- Common-layer input-output sensitivity envelope `κ` (`appendix.tex:2643`). -/
def commonEnvKappa (N D : ℕ) (M_Delta M_B M_C M_A L_x ρ : ℝ) : ℝ :=
  M_C * (envHR N D M_Delta M_B L_x ρ +
    L_x * commonEnvLambdaX N D M_Delta M_B M_A L_x ρ / (1 - ρ))

/-- Common auxiliary constant `d_* = L_x + M_Δ` (`appendix.tex:2702`). -/
def commonAuxD (L_x M_Delta : ℝ) : ℝ := L_x + M_Delta

/-- Common auxiliary constant `b_* = d_*² / 4 + 2` (`appendix.tex:2703`). -/
def commonAuxB (L_x M_Delta : ℝ) : ℝ := (1 / 4) * commonAuxD L_x M_Delta ^ 2 + 2

/-- Common auxiliary constant `c_* = M_{K_Δ} + M_A d_*` (`appendix.tex:2704`). -/
def commonAuxC (D : ℕ) (M_Delta M_A L_x : ℝ) : ℝ :=
  envMKDelta D M_Delta L_x + M_A * commonAuxD L_x M_Delta

/-- Common auxiliary constant `j_* = J + Λ / (1 - ρ)` (`appendix.tex:2705`). -/
def commonAuxJ (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) : ℝ :=
  envJR N D M_Delta M_B M_A L_x ρ + commonEnvLambdaX N D M_Delta M_B M_A L_x ρ / (1 - ρ)

/-- Common second-order forcing constant `𝓔_*` (`appendix.tex:2706–2707`). -/
def commonForcingE (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) : ℝ :=
  let H := envHR N D M_Delta M_B L_x ρ; let MKD := envMKDelta D M_Delta L_x
  let d := commonAuxD L_x M_Delta; let b := commonAuxB L_x M_Delta
  let c := commonAuxC D M_Delta M_A L_x; let j := commonAuxJ N D M_Delta M_B M_A L_x ρ
  ρ * H * (c ^ 2 + 2 * d + M_A * b) + 2 * ρ * c * j + 2 * MKD * L_x +
    2 * (L_x + M_B) * (L_x * d + MKD) + M_B * L_x * (L_x * b + 2 * d)

/-- Common second-order output-sensitivity constant `B_*` (`appendix.tex:2708`). -/
def commonSecondB (N D : ℕ) (M_Delta M_B M_C M_A L_x ρ : ℝ) : ℝ :=
  M_C * L_x * commonForcingE N D M_Delta M_B M_A L_x ρ / (1 - ρ) +
    2 * (L_x + M_C) * commonAuxJ N D M_Delta M_B M_A L_x ρ + 2 * envHR N D M_Delta M_B L_x ρ

/-- Common-layer depth-`Q` gradient moment envelope `Ĝ_Q`. -/
def commonHatG (N D : ℕ) (M_Delta M_B M_C M_A L_ell L_x ρ : ℝ) (Q : ℕ) : ℝ :=
  L_ell * L_x * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) *
    Real.sqrt (∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ ^ (2 * q))

/-- Common-layer depth-`Q` smoothness envelope `L̂_Q`. -/
def commonHatL (N D : ℕ) (M_Delta M_B M_C M_A L_ell H_ell L_x ρ : ℝ) (Q : ℕ) : ℝ :=
  let κ := commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ
  let Θsq := L_x ^ 2 * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) ^ 2
  H_ell * Θsq * (∑ q ∈ Finset.range Q, κ ^ (2 * q)) +
    L_ell * commonSecondB N D M_Delta M_B M_C M_A L_x ρ *
      ((∑ q ∈ Finset.range Q, κ ^ q) + Θsq * (∑ q ∈ Finset.range Q,
        κ ^ (Q - 1 - q) * ∑ j ∈ Finset.range (q + 1), κ ^ (2 * j)))

/-- Piecewise case bound on `√(∑_{q=0}^{Q-1} κ^{2q})` for `κ < 1`, `κ = 1`, `κ > 1`. -/
def geomSumSqSqrtBound (κ : ℝ) (Q : ℕ) : ℝ :=
  if κ < 1 then 1 / Real.sqrt (1 - κ ^ 2)
  else if κ = 1 then Real.sqrt Q
  else Real.sqrt ((κ ^ (2 * Q) - 1) / (κ ^ 2 - 1))

theorem commonEnvLambdaX_nonneg (N D : ℕ) {M_Delta M_B M_A L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMA : 0 ≤ M_A) (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : 0 ≤ commonEnvLambdaX N D M_Delta M_B M_A L_x ρ := by
  have := Real.log_pos one_lt_two; have := sub_pos.mpr hρ1
  rw [commonEnvLambdaX, envHR_def, envMKDelta_def, envMKB_def]; positivity

theorem commonEnvKappa_nonneg (N D : ℕ) {M_Delta M_B M_C M_A L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A) (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : 0 ≤ commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ := by
  have := commonEnvLambdaX_nonneg N D hMD hMB hMA hLx hρ0 hρ1
  have := envHR_nonneg N D hMD hMB hLx hρ1; have := sub_pos.mpr hρ1
  rw [commonEnvKappa]; positivity

theorem commonSecondB_nonneg (N D : ℕ) {M_Delta M_B M_C M_A L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A) (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : 0 ≤ commonSecondB N D M_Delta M_B M_C M_A L_x ρ := by
  have := Real.log_pos one_lt_two; have := sub_pos.mpr hρ1
  have := commonEnvLambdaX_nonneg N D hMD hMB hMA hLx hρ0 hρ1
  have := envHR_nonneg N D hMD hMB hLx hρ1; have := envJR_nonneg N D hMD hMB hMA hLx hρ0 hρ1
  rw [commonSecondB, commonForcingE, commonAuxJ, commonAuxC, commonAuxB, commonAuxD, envMKDelta_def]
  positivity

theorem commonHatG_nonneg (N D : ℕ) {M_Delta M_B M_C M_A L_ell L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A) (hLell : 0 ≤ L_ell)
    (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (Q : ℕ) :
    0 ≤ commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q := by
  have := envHR_nonneg N D hMD hMB hLx hρ1; have := envJR_nonneg N D hMD hMB hMA hLx hρ0 hρ1
  rw [commonHatG]; positivity

theorem commonHatL_nonneg (N D : ℕ) {M_Delta M_B M_C M_A L_ell H_ell L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Q : ℕ) : 0 ≤ commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q := by
  have := commonEnvKappa_nonneg N D hMD hMB hMC hMA hLx hρ0 hρ1
  have := commonSecondB_nonneg N D hMD hMB hMC hMA hLx hρ0 hρ1
  have := envHR_nonneg N D hMD hMB hLx hρ1; have := envJR_nonneg N D hMD hMB hMA hLx hρ0 hρ1
  have hS1 : 0 ≤ ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ ^ (2 * q) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg ‹_› _
  have hS2 : 0 ≤ ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ ^ q :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg ‹_› _
  have hS3 : 0 ≤ ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ ^ (Q - 1 - q) *
      ∑ j ∈ Finset.range (q + 1), commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ ^ (2 * j) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg ‹_› _)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg ‹_› _)
  rw [commonHatL]; positivity

theorem sqrt_sum_geom_sq_le_caseBound {κ : ℝ} (hκ : 0 ≤ κ) (Q : ℕ) :
    Real.sqrt (∑ q ∈ Finset.range Q, κ ^ (2 * q)) ≤ geomSumSqSqrtBound κ Q := by
  have hpow : ∑ q ∈ Finset.range Q, κ ^ (2 * q) = ∑ q ∈ Finset.range Q, (κ ^ 2) ^ q :=
    Finset.sum_congr rfl fun q _ ↦ by rw [pow_mul]
  rw [hpow]; by_cases hlt : κ < 1
  · have hsq1 : κ ^ 2 < 1 := by nlinarith
    have hsum : ∑ q ∈ Finset.range Q, (κ ^ 2) ^ q ≤ 1 / (1 - κ ^ 2) := by
      rw [geom_sum_eq hsq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg κ) Q]) (by linarith)
    simp only [geomSumSqSqrtBound, hlt, ↓reduceIte]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_div zero_le_one, Real.sqrt_one])
  · by_cases heq : κ = 1
    · subst heq; simp only [geomSumSqSqrtBound, hlt, ↓reduceIte]; simp
    · have hgt : 1 < κ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hsq1 : 1 < κ ^ 2 := by nlinarith
      have hsum : ∑ q ∈ Finset.range Q, (κ ^ 2) ^ q = (κ ^ (2 * Q) - 1) / (κ ^ 2 - 1) := by
        rw [geom_sum_eq hsq1.ne', ← pow_mul]
      simp only [geomSumSqSqrtBound, hlt, heq, ↓reduceIte, hsum]
      exact le_rfl

theorem sum_geom_double_eq {κ : ℝ} (hκ1 : κ ≠ 1) (hκn1 : κ ≠ -1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, κ ^ (Q - 1 - q) * ∑ j ∈ Finset.range (q + 1), κ ^ (2 * j) =
      (1 - κ ^ Q) * (1 - κ ^ (Q + 1)) / ((1 - κ) * (1 - κ ^ 2)) := by
  have h1κ : 1 - κ ≠ 0 := sub_ne_zero.mpr hκ1.symm
  have hsq1 : κ ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.mp h).elim hκ1 hκn1
  have hκ2 : 1 - κ ^ 2 ≠ 0 := sub_ne_zero.mpr hsq1.symm
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit : ∑ q ∈ Finset.range Q,
        κ ^ (Q - q) * ∑ j ∈ Finset.range (q + 1), κ ^ (2 * j) =
        κ * ∑ q ∈ Finset.range Q,
          κ ^ (Q - 1 - q) * ∑ j ∈ Finset.range (q + 1), κ ^ (2 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqQ : q < Q := Finset.mem_range.mp hq
      rw [show Q - q = (Q - 1 - q) + 1 by omega, pow_succ']; ring
    have hinner : ∑ j ∈ Finset.range (Q + 1), κ ^ (2 * j) =
        (1 - κ ^ (2 * (Q + 1))) / (1 - κ ^ 2) := by
      have hpow : ∑ j ∈ Finset.range (Q + 1), κ ^ (2 * j) =
          ∑ j ∈ Finset.range (Q + 1), (κ ^ 2) ^ j :=
        Finset.sum_congr rfl fun j _ ↦ pow_mul κ 2 j
      rw [hpow, geom_sum_eq hsq1, ← neg_div_neg_eq, neg_sub, neg_sub, ← pow_mul]
    rw [hsplit, ih, hinner]
    rw [show κ ^ (2 * (Q + 1)) = (κ ^ (Q + 1)) ^ 2 by rw [← pow_mul, mul_comm],
      pow_succ κ Q, show Q + 2 = (Q + 1) + 1 by omega, pow_succ κ (Q + 1), pow_succ κ Q]
    field_simp [h1κ, hκ2]; ring

theorem sum_geom_double_eq_of_nonneg {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≠ 1) (Q : ℕ) :
    ∑ q ∈ Finset.range Q, κ ^ (Q - 1 - q) * ∑ j ∈ Finset.range (q + 1), κ ^ (2 * j) =
      (1 - κ ^ Q) * (1 - κ ^ (Q + 1)) / ((1 - κ) * (1 - κ ^ 2)) :=
  sum_geom_double_eq hκ1 (by linarith) Q

theorem sum_geom_double_one (Q : ℕ) :
    ∑ q ∈ Finset.range Q, (1 : ℝ) ^ (Q - 1 - q) * ∑ j ∈ Finset.range (q + 1), (1 : ℝ) ^ (2 * j) =
      (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hcongr : ∑ q ∈ Finset.range Q,
        (1 : ℝ) ^ (Q - q) * ∑ j ∈ Finset.range (q + 1), (1 : ℝ) ^ (2 * j) =
        ∑ q ∈ Finset.range Q,
          (1 : ℝ) ^ (Q - 1 - q) * ∑ j ∈ Finset.range (q + 1), (1 : ℝ) ^ (2 * j) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_; simp
    rw [hcongr, ih]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; ring

end CommonLayerDefs

/-! ### Common-Envelope Monotonicity and Gradient Scaling Bounds -/

section EnvelopeMonotonicity

private theorem envMKDelta_mono_all {D : ℕ} {M_Delta₁ M_Delta₂ L_x₁ L_x₂ : ℝ}
    (hMD0 : 0 ≤ M_Delta₁) (hMD : M_Delta₁ ≤ M_Delta₂) (hLx0 : 0 ≤ L_x₁) (hLx : L_x₁ ≤ L_x₂) :
    envMKDelta D M_Delta₁ L_x₁ ≤ envMKDelta D M_Delta₂ L_x₂ := by
  have := hMD0.trans hMD; have := hLx0.trans hLx
  have := Real.log_pos one_lt_two; rw [envMKDelta_def, envMKDelta_def]; gcongr

private theorem envMKB_mono_all {M_B₁ M_B₂ L_x₁ L_x₂ : ℝ}
    (hMB0 : 0 ≤ M_B₁) (hMB : M_B₁ ≤ M_B₂) (hLx0 : 0 ≤ L_x₁) (hLx : L_x₁ ≤ L_x₂) :
    envMKB M_B₁ L_x₁ ≤ envMKB M_B₂ L_x₂ := by
  have := hMB0.trans hMB; have := hLx0.trans hLx
  rw [envMKB_def, envMKB_def]; gcongr

private theorem envHR_mono_all (N D : ℕ) {M_Delta₁ M_Delta₂ M_B₁ M_B₂ L_x₁ L_x₂ ρ₁ ρ₂ : ℝ}
    (hMD0 : 0 ≤ M_Delta₁) (hMD : M_Delta₁ ≤ M_Delta₂) (hMB0 : 0 ≤ M_B₁) (hMB : M_B₁ ≤ M_B₂)
    (hLx0 : 0 ≤ L_x₁) (hLx : L_x₁ ≤ L_x₂) (hρ : ρ₁ ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    envHR N D M_Delta₁ M_B₁ L_x₁ ρ₁ ≤ envHR N D M_Delta₂ M_B₂ L_x₂ ρ₂ := by
  have h1ρ₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
  have h1ρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr (lt_of_le_of_lt hρ hρ₂1)
  have hKD0 : 0 ≤ envMKDelta D M_Delta₁ L_x₁ := by
    have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
  have hKB0 : 0 ≤ envMKB M_B₁ L_x₁ := by rw [envMKB_def]; positivity
  have hKD := envMKDelta_mono_all (D := D) hMD0 hMD hLx0 hLx
  have hKB := envMKB_mono_all hMB0 hMB hLx0 hLx
  have := hKD0.trans hKD; have := hKB0.trans hKB
  rw [envHR_def, envHR_def]; gcongr

private theorem envMKW_mono_all (N D : ℕ)
    {M_Delta₁ M_Delta₂ M_B₁ M_B₂ M_A₁ M_A₂ L_x₁ L_x₂ ρ₁ ρ₂ : ℝ}
    (hMD0 : 0 ≤ M_Delta₁) (hMD : M_Delta₁ ≤ M_Delta₂) (hMB0 : 0 ≤ M_B₁) (hMB : M_B₁ ≤ M_B₂)
    (hMA0 : 0 ≤ M_A₁) (hMA : M_A₁ ≤ M_A₂) (hLx0 : 0 ≤ L_x₁) (hLx : L_x₁ ≤ L_x₂)
    (hρ0 : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    envMKW N D M_Delta₁ M_B₁ M_A₁ L_x₁ ρ₁ ≤ envMKW N D M_Delta₂ M_B₂ M_A₂ L_x₂ ρ₂ := by
  have h1ρ₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
  have h1ρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr (lt_of_le_of_lt hρ hρ₂1)
  have hKD0 : 0 ≤ envMKDelta D M_Delta₁ L_x₁ := by
    have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
  have hKB0 : 0 ≤ envMKB M_B₁ L_x₁ := by rw [envMKB_def]; positivity
  have hKD := envMKDelta_mono_all (D := D) hMD0 hMD hLx0 hLx
  have hKB := envMKB_mono_all hMB0 hMB hLx0 hLx
  have := hKD0.trans hKD; have := hKB0.trans hKB; have := hMA0.trans hMA
  have := hLx0.trans hLx; have := hρ0.trans hρ
  rw [envMKW_def, envMKW_def]; gcongr

private theorem envJR_mono_all (N D : ℕ)
    {M_Delta₁ M_Delta₂ M_B₁ M_B₂ M_A₁ M_A₂ L_x₁ L_x₂ ρ₁ ρ₂ : ℝ}
    (hMD0 : 0 ≤ M_Delta₁) (hMD : M_Delta₁ ≤ M_Delta₂) (hMB0 : 0 ≤ M_B₁) (hMB : M_B₁ ≤ M_B₂)
    (hMA0 : 0 ≤ M_A₁) (hMA : M_A₁ ≤ M_A₂) (hLx0 : 0 ≤ L_x₁) (hLx : L_x₁ ≤ L_x₂)
    (hρ0 : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    envJR N D M_Delta₁ M_B₁ M_A₁ L_x₁ ρ₁ ≤ envJR N D M_Delta₂ M_B₂ M_A₂ L_x₂ ρ₂ := by
  have h1ρ₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
  have h1ρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr (lt_of_le_of_lt hρ hρ₂1)
  have hKW0 : 0 ≤ envMKW N D M_Delta₁ M_B₁ M_A₁ L_x₁ ρ₁ := by
    have := Real.log_pos one_lt_two; rw [envMKW_def, envMKDelta_def, envMKB_def]; positivity
  have hKW := envMKW_mono_all N D hMD0 hMD hMB0 hMB hMA0 hMA hLx0 hLx hρ0 hρ hρ₂1
  have := hKW0.trans hKW
  rw [envJR_def, envJR_def]; gcongr

private theorem commonEnvLambdaX_mono_all (N D : ℕ)
    {M_Delta₁ M_Delta₂ M_B₁ M_B₂ M_A₁ M_A₂ L_x₁ L_x₂ ρ₁ ρ₂ : ℝ}
    (hMD0 : 0 ≤ M_Delta₁) (hMD : M_Delta₁ ≤ M_Delta₂) (hMB0 : 0 ≤ M_B₁) (hMB : M_B₁ ≤ M_B₂)
    (hMA0 : 0 ≤ M_A₁) (hMA : M_A₁ ≤ M_A₂) (hLx0 : 0 ≤ L_x₁) (hLx : L_x₁ ≤ L_x₂)
    (hρ0 : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    commonEnvLambdaX N D M_Delta₁ M_B₁ M_A₁ L_x₁ ρ₁ ≤
      commonEnvLambdaX N D M_Delta₂ M_B₂ M_A₂ L_x₂ ρ₂ := by
  have hHR0 := envHR_nonneg N D hMD0 hMB0 hLx0 (lt_of_le_of_lt hρ hρ₂1)
  have hHR := envHR_mono_all N D hMD0 hMD hMB0 hMB hLx0 hLx hρ hρ₂1
  have hKD0 : 0 ≤ envMKDelta D M_Delta₁ L_x₁ := by
    have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
  have hKD := envMKDelta_mono_all (D := D) hMD0 hMD hLx0 hLx
  have := hρ0.trans hρ; have := hMA0.trans hMA; have := hMD0.trans hMD
  have := hMB0.trans hMB; have := hLx0.trans hLx; have := hHR0.trans hHR; have := hKD0.trans hKD
  rw [commonEnvLambdaX, commonEnvLambdaX]; gcongr

private theorem commonEnvKappa_mono_all (N D : ℕ)
    {M_Delta₁ M_Delta₂ M_B₁ M_B₂ M_C₁ M_C₂ M_A₁ M_A₂ L_x₁ L_x₂ ρ₁ ρ₂ : ℝ}
    (hMD0 : 0 ≤ M_Delta₁) (hMD : M_Delta₁ ≤ M_Delta₂) (hMB0 : 0 ≤ M_B₁) (hMB : M_B₁ ≤ M_B₂)
    (hMC0 : 0 ≤ M_C₁) (hMC : M_C₁ ≤ M_C₂) (hMA0 : 0 ≤ M_A₁) (hMA : M_A₁ ≤ M_A₂)
    (hLx0 : 0 ≤ L_x₁) (hLx : L_x₁ ≤ L_x₂) (hρ0 : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hρ₂1 : ρ₂ < 1) :
    commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x₁ ρ₁ ≤
      commonEnvKappa N D M_Delta₂ M_B₂ M_C₂ M_A₂ L_x₂ ρ₂ := by
  have h1ρ₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂1
  have hρ₁1 : ρ₁ < 1 := lt_of_le_of_lt hρ hρ₂1
  have h1ρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁1
  have hHR0 := envHR_nonneg N D hMD0 hMB0 hLx0 hρ₁1
  have hHR := envHR_mono_all N D hMD0 hMD hMB0 hMB hLx0 hLx hρ hρ₂1
  have hLam0 := commonEnvLambdaX_nonneg N D hMD0 hMB0 hMA0 hLx0 hρ0 hρ₁1
  have hLam := commonEnvLambdaX_mono_all N D hMD0 hMD hMB0 hMB hMA0 hMA hLx0 hLx hρ0 hρ hρ₂1
  have := hMC0.trans hMC; have := hLx0.trans hLx; have := hHR0.trans hHR; have := hLam0.trans hLam
  rw [commonEnvKappa, commonEnvKappa]; gcongr

/-- Monotonicity of `commonHatL` in parameter envelopes `(M_Δ, M_B, M_C, M_A)`. -/
theorem commonHatL_mono_env {N D : ℕ}
    {M_Delta₁ M_Delta₂ M_B₁ M_B₂ M_C₁ M_C₂ M_A₁ M_A₂ L_ell H_ell L_x ρ : ℝ}
    (hMD0 : 0 ≤ M_Delta₁) (hMD : M_Delta₁ ≤ M_Delta₂) (hMB0 : 0 ≤ M_B₁) (hMB : M_B₁ ≤ M_B₂)
    (hMC0 : 0 ≤ M_C₁) (hMC : M_C₁ ≤ M_C₂) (hMA0 : 0 ≤ M_A₁) (hMA : M_A₁ ≤ M_A₂)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx0 : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (Q : ℕ) : commonHatL N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_ell H_ell L_x ρ Q ≤
      commonHatL N D M_Delta₂ M_B₂ M_C₂ M_A₂ L_ell H_ell L_x ρ Q := by
  have := Real.log_pos one_lt_two; have h1ρ := sub_pos.mpr hρ1
  have hMD2 := hMD0.trans hMD; have hMB2 := hMB0.trans hMB
  have hMC2 := hMC0.trans hMC; have hMA2 := hMA0.trans hMA
  have hHR0 := envHR_nonneg N D hMD0 hMB0 hLx0 hρ1
  have hJR0 := envJR_nonneg N D hMD0 hMB0 hMA0 hLx0 hρ0 hρ1
  have hLam0 := commonEnvLambdaX_nonneg N D hMD0 hMB0 hMA0 hLx0 hρ0 hρ1
  have hκ0 := commonEnvKappa_nonneg N D hMD0 hMB0 hMC0 hMA0 hLx0 hρ0 hρ1
  have hHR := envHR_mono_all N D hMD0 hMD hMB0 hMB hLx0 le_rfl le_rfl hρ1
  have hJR := envJR_mono_all N D hMD0 hMD hMB0 hMB hMA0 hMA hLx0 le_rfl hρ0 le_rfl hρ1
  have hLam := commonEnvLambdaX_mono_all N D hMD0 hMD hMB0 hMB hMA0 hMA hLx0 le_rfl hρ0 le_rfl hρ1
  have hκ := commonEnvKappa_mono_all N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx0 le_rfl hρ0 le_rfl
    hρ1
  have hKD0 : 0 ≤ envMKDelta D M_Delta₁ L_x := by rw [envMKDelta_def]; positivity
  have hKD := envMKDelta_mono_all (D := D) hMD0 hMD hLx0 le_rfl
  have := hKD0.trans hKD
  have hd0 : 0 ≤ commonAuxD L_x M_Delta₁ := by rw [commonAuxD]; positivity
  have hd : commonAuxD L_x M_Delta₁ ≤ commonAuxD L_x M_Delta₂ := by
    rw [commonAuxD, commonAuxD]; gcongr
  have hb0 : 0 ≤ commonAuxB L_x M_Delta₁ := by rw [commonAuxB]; positivity
  have hb : commonAuxB L_x M_Delta₁ ≤ commonAuxB L_x M_Delta₂ := by
    rw [commonAuxB, commonAuxB]; gcongr
  have hc0 : 0 ≤ commonAuxC D M_Delta₁ M_A₁ L_x := by rw [commonAuxC]; positivity
  have hc : commonAuxC D M_Delta₁ M_A₁ L_x ≤ commonAuxC D M_Delta₂ M_A₂ L_x := by
    rw [commonAuxC, commonAuxC]; gcongr
  have hj0 : 0 ≤ commonAuxJ N D M_Delta₁ M_B₁ M_A₁ L_x ρ := by rw [commonAuxJ]; positivity
  have hj : commonAuxJ N D M_Delta₁ M_B₁ M_A₁ L_x ρ ≤
      commonAuxJ N D M_Delta₂ M_B₂ M_A₂ L_x ρ := by rw [commonAuxJ, commonAuxJ]; gcongr
  have hE0 : 0 ≤ commonForcingE N D M_Delta₁ M_B₁ M_A₁ L_x ρ := by
    rw [commonForcingE]; positivity
  have hE : commonForcingE N D M_Delta₁ M_B₁ M_A₁ L_x ρ ≤
      commonForcingE N D M_Delta₂ M_B₂ M_A₂ L_x ρ := by
    have := hHR0.trans hHR; have := hc0.trans hc
    rw [commonForcingE, commonForcingE]; gcongr
  have hB0 := commonSecondB_nonneg N D hMD0 hMB0 hMC0 hMA0 hLx0 hρ0 hρ1
  have hB : commonSecondB N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ≤
      commonSecondB N D M_Delta₂ M_B₂ M_C₂ M_A₂ L_x ρ := by
    rw [commonSecondB, commonSecondB]; gcongr
  have hΘ0 : 0 ≤ L_x ^ 2 * (envHR N D M_Delta₁ M_B₁ L_x ρ +
      M_C₁ * envJR N D M_Delta₁ M_B₁ M_A₁ L_x ρ) ^ 2 := by positivity
  have hΘ : L_x ^ 2 * (envHR N D M_Delta₁ M_B₁ L_x ρ +
        M_C₁ * envJR N D M_Delta₁ M_B₁ M_A₁ L_x ρ) ^ 2 ≤
      L_x ^ 2 * (envHR N D M_Delta₂ M_B₂ L_x ρ +
        M_C₂ * envJR N D M_Delta₂ M_B₂ M_A₂ L_x ρ) ^ 2 := by gcongr
  have hS10 : 0 ≤ ∑ q ∈ Finset.range Q,
      commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ^ (2 * q) :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _
  have hS1 : ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ^ (2 * q) ≤
      ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta₂ M_B₂ M_C₂ M_A₂ L_x ρ ^ (2 * q) :=
    Finset.sum_le_sum fun _ _ ↦ by gcongr
  have hS2 : ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ^ q ≤
      ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta₂ M_B₂ M_C₂ M_A₂ L_x ρ ^ q :=
    Finset.sum_le_sum fun _ _ ↦ by gcongr
  have hS30 : 0 ≤ ∑ q ∈ Finset.range Q,
      commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ^ (Q - 1 - q) *
        ∑ j ∈ Finset.range (q + 1), commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ^ (2 * j) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hκ0 _)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _)
  have hS3 : ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ^ (Q - 1 - q) *
        ∑ j ∈ Finset.range (q + 1), commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ^ (2 * j) ≤
      ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta₂ M_B₂ M_C₂ M_A₂ L_x ρ ^ (Q - 1 - q) *
        ∑ j ∈ Finset.range (q + 1), commonEnvKappa N D M_Delta₂ M_B₂ M_C₂ M_A₂ L_x ρ ^ (2 * j) :=
    Finset.sum_le_sum fun q _ ↦ mul_le_mul (pow_le_pow_left₀ hκ0 hκ _)
      (Finset.sum_le_sum fun _ _ ↦ pow_le_pow_left₀ hκ0 hκ _)
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _) (pow_nonneg (hκ0.trans hκ) _)
  have hS20 : 0 ≤ ∑ q ∈ Finset.range Q, commonEnvKappa N D M_Delta₁ M_B₁ M_C₁ M_A₁ L_x ρ ^ q :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _
  have := hB0.trans hB
  rw [commonHatL, commonHatL]; gcongr

theorem mlEnvMKDelta_le_common {Q D : ℕ} {M_Delta_q L_x_q : Fin Q → ℝ} {M_Delta L_x : ℝ}
    (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hLx0 : ∀ q, 0 ≤ L_x_q q) (hLx : ∀ q, L_x_q q ≤ L_x) (q : Fin Q) :
    mlEnvMKDelta D M_Delta_q L_x_q q ≤ envMKDelta D M_Delta L_x :=
  envMKDelta_mono_all (hMD0 q) (hMD q) (hLx0 q) (hLx q)

theorem mlEnvHR_le_common {Q N D : ℕ} {M_Delta_q M_B_q L_x_q γ δ : Fin Q → ℝ}
    {M_Delta M_B L_x ρ : ℝ} (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : ∀ q, 0 ≤ M_B_q q) (hMB : ∀ q, M_B_q q ≤ M_B) (hLx0 : ∀ q, 0 ≤ L_x_q q)
    (hLx : ∀ q, L_x_q q ≤ L_x) (hρ : ∀ q, mlRho γ δ q ≤ ρ) (hρ1 : ρ < 1) (q : Fin Q) :
    mlEnvHR N D M_Delta_q M_B_q L_x_q γ δ q ≤ envHR N D M_Delta M_B L_x ρ :=
  envHR_mono_all N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hLx0 q) (hLx q) (hρ q) hρ1

theorem mlEnvJR_le_common {Q N D : ℕ} {M_Delta_q M_B_q M_A_q L_x_q γ δ : Fin Q → ℝ}
    {M_Delta M_B M_A L_x ρ : ℝ} (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : ∀ q, 0 ≤ M_B_q q) (hMB : ∀ q, M_B_q q ≤ M_B) (hMA0 : ∀ q, 0 ≤ M_A_q q)
    (hMA : ∀ q, M_A_q q ≤ M_A) (hLx0 : ∀ q, 0 ≤ L_x_q q) (hLx : ∀ q, L_x_q q ≤ L_x)
    (hρ : ∀ q, mlRho γ δ q ≤ ρ) (hρ1 : ρ < 1) (q : Fin Q) :
    mlEnvJR N D M_Delta_q M_B_q M_A_q L_x_q γ δ q ≤ envJR N D M_Delta M_B M_A L_x ρ :=
  envJR_mono_all N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMA0 q) (hMA q) (hLx0 q) (hLx q)
    (mlRho_nonneg γ δ q) (hρ q) hρ1

theorem mlEnvLambdaX_le_common {Q N D : ℕ} {M_Delta_q M_B_q M_A_q L_x_q γ δ : Fin Q → ℝ}
    {M_Delta M_B M_A L_x ρ : ℝ} (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : ∀ q, 0 ≤ M_B_q q) (hMB : ∀ q, M_B_q q ≤ M_B) (hMA0 : ∀ q, 0 ≤ M_A_q q)
    (hMA : ∀ q, M_A_q q ≤ M_A) (hLx0 : ∀ q, 0 ≤ L_x_q q) (hLx : ∀ q, L_x_q q ≤ L_x)
    (hρ : ∀ q, mlRho γ δ q ≤ ρ) (hρ1 : ρ < 1) (q : Fin Q) :
    mlEnvLambdaX N D M_Delta_q M_B_q M_A_q L_x_q γ δ q ≤
      commonEnvLambdaX N D M_Delta M_B M_A L_x ρ :=
  commonEnvLambdaX_mono_all N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMA0 q) (hMA q)
    (hLx0 q) (hLx q) (mlRho_nonneg γ δ q) (hρ q) hρ1

theorem mlEnvKappa_le_common {Q N D : ℕ} {M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ : Fin Q → ℝ}
    {M_Delta M_B M_C M_A L_x ρ : ℝ} (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : ∀ q, 0 ≤ M_B_q q) (hMB : ∀ q, M_B_q q ≤ M_B) (hMC0 : ∀ q, 0 ≤ M_C_q q)
    (hMC : ∀ q, M_C_q q ≤ M_C) (hMA0 : ∀ q, 0 ≤ M_A_q q) (hMA : ∀ q, M_A_q q ≤ M_A)
    (hLx0 : ∀ q, 0 ≤ L_x_q q) (hLx : ∀ q, L_x_q q ≤ L_x) (hρ : ∀ q, mlRho γ δ q ≤ ρ)
    (hρ1 : ρ < 1) (q : Fin Q) :
    mlEnvKappa N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q ≤
      commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ :=
  commonEnvKappa_mono_all N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMC0 q) (hMC q)
    (hMA0 q) (hMA q) (hLx0 q) (hLx q) (mlRho_nonneg γ δ q) (hρ q) hρ1

end EnvelopeMonotonicity

/-! ### Common-Layer Gradient and Gradient-Scaling Bounds
(`cor:supp_common_gradient`, `cor:supp_gradient_scaling`) -/

section GradientScaling

private theorem card_filter_fin_lt (Q : ℕ) (q : Fin Q) :
    (Finset.univ.filter (fun q' : Fin Q ↦ q < q')).card = Q - 1 - q.val := by
  symm; rw [← Finset.card_range (Q - 1 - q.val)]
  refine Finset.card_bij (fun k hk ↦ ⟨q.val + 1 + k, by
      have hk' := Finset.mem_range.mp hk; have := q.isLt; omega⟩) ?_ ?_ ?_
  · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.mk_lt_mk.mpr (by omega)
  · intro k₁ _ k₂ _ h; have := congrArg Fin.val h; dsimp at this; omega
  · intro q' hq'
    have hlt : q.val < q'.val := (Finset.mem_filter.mp hq').2
    refine ⟨q'.val - (q.val + 1), Finset.mem_range.mpr (by have := q'.isLt; omega),
      Fin.ext (by dsimp; omega)⟩

private theorem sum_rev_pow_eq (κ : ℝ) (Q : ℕ) :
    ∑ q : Fin Q, κ ^ (2 * (Q - 1 - q.val)) = ∑ k ∈ Finset.range Q, κ ^ (2 * k) := by
  rw [← Equiv.sum_comp Fin.revPerm (fun q : Fin Q ↦ κ ^ (2 * (Q - 1 - q.val)))]
  have h1 : (∑ q : Fin Q, κ ^ (2 * (Q - 1 - (Fin.revPerm q).val))) =
      ∑ q : Fin Q, κ ^ (2 * q.val) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change κ ^ (2 * (Q - 1 - q.rev.val)) = κ ^ (2 * q.val)
    rw [Fin.val_rev, show Q - 1 - (Q - (q.val + 1)) = q.val by have := q.isLt; omega]
  exact h1.trans (Fin.sum_univ_eq_sum_range (fun k ↦ κ ^ (2 * k)) Q)

/-- Multi-layer sequence-gradient bound under arbitrary common upper bounds `(M_Δ, M_B, M_C, M_A,
L_x, ρ)`. -/
theorem supp_common_gradient_of_bounds {Q N D : ℕ} {γ δ L_x_q : Fin Q → ℝ}
    {Z : Set (SeqPair D)} {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {W : MultiLayerSSMWeights Q N D} {L_ell H_ell M_Delta M_B M_C M_A L_x ρ : ℝ} {ξ : SeqPair D}
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    (hLoss : MultiLayerLossRegularity ell Z W L_ell H_ell) (hIn : LayerTokenNormLe Z W L_x_q)
    (hξ : ξ ∈ Z) (hMD0 : 0 ≤ M_Delta) (hMD : ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta)
    (hMB0 : 0 ≤ M_B) (hMB : ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B) (hMC0 : 0 ≤ M_C)
    (hMC : ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C) (hMA0 : 0 ≤ M_A)
    (hMA : ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A)
    (hLx0 : 0 ≤ L_x) (hLx : ∀ q, L_x_q q ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ : ∀ q, mlRho γ δ q ≤ ρ)
    (hρ1 : ρ < 1) :
    let H := envHR N D M_Delta M_B L_x ρ
    let J := envJR N D M_Delta M_B M_A L_x ρ
    let κ := commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤
      L_ell * L_x * (H + M_C * J) * Real.sqrt (∑ q ∈ Finset.range Q, κ ^ (2 * q)) ∧
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤
      L_ell * L_x * (H + M_C * J) * geomSumSqSqrtBound κ Q := by
  intro H J κ
  let nMD : Fin Q → ℝ := fun q ↦ (wDelta (W.ofLp q)).l2OpNorm
  let nMB : Fin Q → ℝ := fun q ↦ (wB (W.ofLp q)).l2OpNorm
  let nMC : Fin Q → ℝ := fun q ↦ (wC (W.ofLp q)).l2OpNorm
  let nMA : Fin Q → ℝ := fun q ↦ ‖vecA (W.ofLp q)‖
  have hMDn : ∀ q, 0 ≤ nMD q := fun q ↦ (wDelta (W.ofLp q)).l2OpNorm_nonneg
  have hMBn : ∀ q, 0 ≤ nMB q := fun q ↦ (wB (W.ofLp q)).l2OpNorm_nonneg
  have hMCn : ∀ q, 0 ≤ nMC q := fun q ↦ (wC (W.ofLp q)).l2OpNorm_nonneg
  have hMAn : ∀ q, 0 ≤ nMA q := fun q ↦ norm_nonneg _
  have hLx_q0 : ∀ q, 0 ≤ L_x_q q := fun q ↦ (hIn.1 q).le
  have hH0 : 0 ≤ H := envHR_nonneg N D hMD0 hMB0 hLx0 hρ1
  have hJ0 : 0 ≤ J := envJR_nonneg N D hMD0 hMB0 hMA0 hLx0 hρ0 hρ1
  have hκ0 : 0 ≤ κ := commonEnvKappa_nonneg N D hMD0 hMB0 hMC0 hMA0 hLx0 hρ0 hρ1
  have hB0 : 0 ≤ L_x * (H + M_C * J) := mul_nonneg hLx0 (add_nonneg hH0 (mul_nonneg hMC0 hJ0))
  have hgrad := ssm_multi_layer_grad_bound hγ hδ hStab hLoss hIn hξ
  rw [multiLayerGradBound_def] at hgrad
  have hsum : ∑ q : Fin Q, (L_x_q q) ^ 2 *
        (mlH W L_x_q γ δ q + nMC q * mlJ W L_x_q γ δ q) ^ 2 *
        (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2) ≤
      (L_x * (H + M_C * J)) ^ 2 * ∑ q ∈ Finset.range Q, κ ^ (2 * q) := by
    have hterm : ∀ q : Fin Q, (L_x_q q) ^ 2 *
          (mlH W L_x_q γ δ q + nMC q * mlJ W L_x_q γ δ q) ^ 2 *
          (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2) ≤
        (L_x * (H + M_C * J)) ^ 2 * κ ^ (2 * (Q - 1 - q.val)) := fun q ↦ by
      obtain ⟨_, _, hHq, hJq, _, _⟩ := mlLayer_env_le hγ hδ hIn
        (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) q
      have hH_le : mlH W L_x_q γ δ q ≤ H :=
        hHq.trans (mlEnvHR_le_common hMDn hMD hMBn hMB hLx_q0 hLx hρ hρ1 q)
      have hJ_le : mlJ W L_x_q γ δ q ≤ J :=
        hJq.trans (mlEnvJR_le_common hMDn hMD hMBn hMB hMAn hMA hLx_q0 hLx hρ hρ1 q)
      have hH_q0 := mlH_nonneg W (hLx_q0 q) (hγ q) (hδ q)
      have hJ_q0 := mlJ_nonneg W (hLx_q0 q) (hγ q) (hδ q)
      have hprod : ∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2 ≤
          κ ^ (2 * (Q - 1 - q.val)) := by
        have hle : ∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2 ≤
            ∏ _q' ∈ Finset.univ.filter (q < ·), κ ^ 2 := by
          gcongr with q'
          · exact mlKappa_nonneg W (hLx_q0 q') (hγ q') (hδ q')
          · have hKq := (mlLayer_env_le hγ hδ hIn (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
              (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) q').2.2.2.2.2
            exact hKq.trans (mlEnvKappa_le_common hMDn hMD hMBn hMB hMCn hMC hMAn hMA hLx_q0 hLx hρ
              hρ1 q')
        refine hle.trans_eq ?_
        rw [Finset.prod_const, card_filter_fin_lt, ← pow_mul, mul_comm 2]
      have hprod0 : 0 ≤ ∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2 :=
        Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      have hbase_le : (L_x_q q) ^ 2 * (mlH W L_x_q γ δ q + nMC q * mlJ W L_x_q γ δ q) ^ 2 ≤
          (L_x * (H + M_C * J)) ^ 2 := by
        rw [mul_pow]; have := hMCn q; have := hMC q; have := hLx_q0 q; have := hLx q; gcongr
      exact (mul_le_mul hbase_le hprod hprod0 (by positivity))
    refine (Finset.sum_le_sum fun q _ ↦ hterm q).trans_eq ?_
    rw [← Finset.mul_sum, sum_rev_pow_eq]
  have hmain : ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤
      L_ell * L_x * (H + M_C * J) * Real.sqrt (∑ q ∈ Finset.range Q, κ ^ (2 * q)) := by
    refine hgrad.trans ?_
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hLoss.1.le).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB0]; ring
  have hLell0 : 0 ≤ L_ell := hLoss.1.le
  exact ⟨hmain, hmain.trans (mul_le_mul_of_nonneg_left (sqrt_sum_geom_sq_le_caseBound hκ0 Q)
    (by positivity))⟩

/-- Multi-layer sequence-gradient bound under `eq:supp_common_envelopes` maxima over `1 ≤ Q`
layers. -/
theorem supp_common_gradient {Q N D : ℕ} (hQ : 1 ≤ Q) {γ δ L_x_q : Fin Q → ℝ}
    {Z : Set (SeqPair D)} {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {W : MultiLayerSSMWeights Q N D} {L_ell H_ell : ℝ} {ξ : SeqPair D}
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    (hLoss : MultiLayerLossRegularity ell Z W L_ell H_ell) (hIn : LayerTokenNormLe Z W L_x_q)
    (hξ : ξ ∈ Z) :
    let L_x := finMax hQ L_x_q
    let ρ := finMax hQ (mlRho γ δ)
    let M_Delta := finMax hQ fun q ↦ (wDelta (W.ofLp q)).l2OpNorm
    let M_B := finMax hQ fun q ↦ (wB (W.ofLp q)).l2OpNorm
    let M_C := finMax hQ fun q ↦ (wC (W.ofLp q)).l2OpNorm
    let M_A := finMax hQ fun q ↦ ‖vecA (W.ofLp q)‖
    let H := envHR N D M_Delta M_B L_x ρ
    let J := envJR N D M_Delta M_B M_A L_x ρ
    let κ := commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤
      L_ell * L_x * (H + M_C * J) * Real.sqrt (∑ q ∈ Finset.range Q, κ ^ (2 * q)) ∧
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤
      L_ell * L_x * (H + M_C * J) * geomSumSqSqrtBound κ Q := by
  intro L_x ρ M_Delta M_B M_C M_A H J κ
  exact supp_common_gradient_of_bounds hγ hδ hStab hLoss hIn hξ
    (finMax_nonneg hQ fun q ↦ (wDelta (W.ofLp q)).l2OpNorm_nonneg)
    (fun q ↦ le_finMax hQ (fun r ↦ (wDelta (W.ofLp r)).l2OpNorm) q)
    (finMax_nonneg hQ fun q ↦ (wB (W.ofLp q)).l2OpNorm_nonneg)
    (fun q ↦ le_finMax hQ (fun r ↦ (wB (W.ofLp r)).l2OpNorm) q)
    (finMax_nonneg hQ fun q ↦ (wC (W.ofLp q)).l2OpNorm_nonneg)
    (fun q ↦ le_finMax hQ (fun r ↦ (wC (W.ofLp r)).l2OpNorm) q)
    (finMax_nonneg hQ fun q ↦ norm_nonneg (vecA (W.ofLp q)))
    (fun q ↦ le_finMax hQ (fun r ↦ ‖vecA (W.ofLp r)‖) q)
    (finMax_nonneg hQ fun q ↦ (hIn.1 q).le)
    (fun q ↦ le_finMax hQ L_x_q q)
    (finMax_nonneg hQ fun q ↦ mlRho_nonneg γ δ q)
    (fun q ↦ le_finMax hQ (mlRho γ δ) q)
    ((finMax_lt_iff hQ _).mpr fun q ↦ mlRho_lt_one (hγ q) (hδ q))

/-- Explicit layerwise polynomial-envelope gradient scaling bound with architecture-only factor
`ssmGradScaleFactor N D L_ℓ L_x` (`\label{cor:supp_gradient_scaling}`, first estimate). -/
theorem supp_gradient_scaling_layerwise {Q N D : ℕ} {γ δ L_x_q : Fin Q → ℝ}
    {Z : Set (SeqPair D)} {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {W : MultiLayerSSMWeights Q N D} {L_ell H_ell L_x : ℝ} {ξ : SeqPair D}
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    (hLoss : MultiLayerLossRegularity ell Z W L_ell H_ell) (hIn : LayerTokenNormLe Z W L_x_q)
    (hξ : ξ ∈ Z) (hLx0 : 0 ≤ L_x) (hLx : ∀ q, L_x_q q ≤ L_x) :
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤ ssmGradScaleFactor N D L_ell L_x *
      Real.sqrt (∑ q : Fin Q,
        (ssmPolyEnvelope (wDelta (W.ofLp q)).l2OpNorm (wB (W.ofLp q)).l2OpNorm
          (wC (W.ofLp q)).l2OpNorm ‖vecA (W.ofLp q)‖ ^ 2 / (1 - mlRho γ δ q) ^ 4) *
        (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2)) := by
  set C := ssmGradScaleFactor N D L_ell L_x
  have hC0 : 0 ≤ C := ssmGradScaleFactor_nonneg N D hLoss.1.le hLx0
  have hgrad := ssm_multi_layer_grad_bound hγ hδ hStab hLoss hIn hξ
  rw [multiLayerGradBound_def] at hgrad
  have hsum : ∑ q : Fin Q, L_ell ^ 2 * ((L_x_q q) ^ 2 *
        (mlH W L_x_q γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x_q γ δ q) ^ 2 *
        (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2)) ≤
      C ^ 2 * ∑ q : Fin Q,
        (ssmPolyEnvelope (wDelta (W.ofLp q)).l2OpNorm (wB (W.ofLp q)).l2OpNorm
          (wC (W.ofLp q)).l2OpNorm ‖vecA (W.ofLp q)‖ ^ 2 / (1 - mlRho γ δ q) ^ 4) *
        (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
    let mD := (wDelta (W.ofLp q)).l2OpNorm; let mB := (wB (W.ofLp q)).l2OpNorm
    let mC := (wC (W.ofLp q)).l2OpNorm; let mA := ‖vecA (W.ofLp q)‖
    let nMD : Fin Q → ℝ := fun q' ↦ (wDelta (W.ofLp q')).l2OpNorm
    let nMB : Fin Q → ℝ := fun q' ↦ (wB (W.ofLp q')).l2OpNorm
    let nMC : Fin Q → ℝ := fun q' ↦ (wC (W.ofLp q')).l2OpNorm
    let nMA : Fin Q → ℝ := fun q' ↦ ‖vecA (W.ofLp q')‖
    have hMDn : 0 ≤ mD := Matrix.l2OpNorm_nonneg _
    have hMBn : 0 ≤ mB := Matrix.l2OpNorm_nonneg _
    have hMCn : 0 ≤ mC := Matrix.l2OpNorm_nonneg _
    have hMAn : 0 ≤ mA := norm_nonneg _
    have hρ0 := mlRho_nonneg γ δ q; have hρ1 := mlRho_lt_one (hγ q) (hδ q)
    obtain ⟨_, _, hHq, hJq, _, _⟩ := mlLayer_env_le hγ hδ hIn
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) q
    have hH_le : mlH W L_x_q γ δ q ≤ envHR N D mD mB L_x (mlRho γ δ q) :=
      hHq.trans (envHR_mono_all N D hMDn le_rfl hMBn le_rfl (hIn.1 q).le (hLx q) le_rfl hρ1)
    have hJ_le : mlJ W L_x_q γ δ q ≤ envJR N D mD mB mA L_x (mlRho γ δ q) :=
      hJq.trans (envJR_mono_all N D hMDn le_rfl hMBn le_rfl hMAn le_rfl (hIn.1 q).le (hLx q) hρ0
        le_rfl hρ1)
    have hH0 := mlH_nonneg W (hIn.1 q).le (hγ q) (hδ q)
    have hJ0 := mlJ_nonneg W (hIn.1 q).le (hγ q) (hδ q)
    have hG_le : L_ell * L_x_q q * (mlH W L_x_q γ δ q + mC * mlJ W L_x_q γ δ q) ≤
        C * (ssmPolyEnvelope mD mB mC mA / (1 - mlRho γ δ q) ^ 2) := by
      have h1 : L_ell * L_x_q q * (mlH W L_x_q γ δ q + mC * mlJ W L_x_q γ δ q) ≤
          ssmGradMomentConst N D mD mB mC mA L_ell L_x (mlRho γ δ q) := by
        rw [ssmGradMomentConst_def]; have := hLoss.1.le; have := (hIn.1 q).le; have := hLx q; gcongr
      exact h1.trans (ssmGradMomentConst_le_polyEnvelope N D hMDn hMBn hMCn hMAn hLoss.1.le hLx0
        hρ0 hρ1)
    have hsq := pow_le_pow_left₀ (by have := hLoss.1.le; have := (hIn.1 q).le; positivity) hG_le 2
    have hprod0 : 0 ≤ ∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    have hsq' : L_ell ^ 2 * ((L_x_q q) ^ 2 * (mlH W L_x_q γ δ q + mC * mlJ W L_x_q γ δ q) ^ 2) ≤
        C ^ 2 * (ssmPolyEnvelope mD mB mC mA ^ 2 / (1 - mlRho γ δ q) ^ 4) := by
      refine hsq.trans_eq' ?_ |>.trans (le_of_eq ?_)
      · ring
      · rw [mul_pow, div_pow, ← pow_mul]
    calc L_ell ^ 2 * ((L_x_q q) ^ 2 * (mlH W L_x_q γ δ q + mC * mlJ W L_x_q γ δ q) ^ 2 *
            (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2))
        = (L_ell ^ 2 * ((L_x_q q) ^ 2 * (mlH W L_x_q γ δ q + mC * mlJ W L_x_q γ δ q) ^ 2)) *
            (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2) := by ring
      _ ≤ (C ^ 2 * (ssmPolyEnvelope mD mB mC mA ^ 2 / (1 - mlRho γ δ q) ^ 4)) *
            (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x_q γ δ q' ^ 2) :=
          mul_le_mul_of_nonneg_right hsq' hprod0
      _ = _ := by ring
  refine hgrad.trans ?_
  rw [← Real.sqrt_sq hLoss.1.le, ← Real.sqrt_mul (sq_nonneg L_ell), Finset.mul_sum]
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0]

/-- Common-envelope polynomial gradient scaling bound with architecture-only factor
`ssmGradScaleFactor N D L_ℓ L_x` (`\label{cor:supp_gradient_scaling}`, second estimate). -/
theorem supp_gradient_scaling_common {Q N D : ℕ} {γ δ L_x_q : Fin Q → ℝ}
    {Z : Set (SeqPair D)} {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {W : MultiLayerSSMWeights Q N D} {L_ell H_ell M_Delta M_B M_C M_A L_x ρ : ℝ} {ξ : SeqPair D}
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    (hLoss : MultiLayerLossRegularity ell Z W L_ell H_ell) (hIn : LayerTokenNormLe Z W L_x_q)
    (hξ : ξ ∈ Z) (hMD0 : 0 ≤ M_Delta) (hMD : ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta)
    (hMB0 : 0 ≤ M_B) (hMB : ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B) (hMC0 : 0 ≤ M_C)
    (hMC : ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C) (hMA0 : 0 ≤ M_A)
    (hMA : ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A)
    (hLx0 : 0 ≤ L_x) (hLx : ∀ q, L_x_q q ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ : ∀ q, mlRho γ δ q ≤ ρ)
    (hρ1 : ρ < 1) :
    let M := ssmPolyEnvelope M_Delta M_B M_C M_A
    let κ := commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤ ssmGradScaleFactor N D L_ell L_x *
      ((M / (1 - ρ) ^ 2) * Real.sqrt (∑ q ∈ Finset.range Q, κ ^ (2 * q))) ∧
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤ ssmGradScaleFactor N D L_ell L_x *
      ((M / (1 - ρ) ^ 2) * geomSumSqSqrtBound κ Q) := by
  intro M κ
  obtain ⟨h1, _⟩ := supp_common_gradient_of_bounds hγ hδ hStab hLoss hIn hξ hMD0 hMD hMB0 hMB hMC0
    hMC hMA0 hMA hLx0 hLx hρ0 hρ hρ1
  have hpoly := ssmGradMomentConst_le_polyEnvelope N D hMD0 hMB0 hMC0 hMA0 hLoss.1.le hLx0 hρ0 hρ1
  rw [ssmGradMomentConst_def] at hpoly
  have hκ0 := commonEnvKappa_nonneg N D hMD0 hMB0 hMC0 hMA0 hLx0 hρ0 hρ1
  have hC0 := ssmGradScaleFactor_nonneg N D hLoss.1.le hLx0
  have hM0 := ssmPolyEnvelope_nonneg hMD0 hMB0 hMC0 hMA0
  have h1ρ := sub_pos.mpr hρ1
  have hb1 : ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤ ssmGradScaleFactor N D L_ell L_x *
      ((M / (1 - ρ) ^ 2) * Real.sqrt (∑ q ∈ Finset.range Q, κ ^ (2 * q))) :=
    h1.trans ((mul_le_mul_of_nonneg_right hpoly (Real.sqrt_nonneg _)).trans_eq (by ring))
  exact ⟨hb1, hb1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sqrt_sum_geom_sq_le_caseBound hκ0 Q) (by positivity)) hC0)⟩

/-- Bundled valid multi-layer SSM gradient instance over fixed `(N, D, L_ℓ, L_x)` where depth `Q`,
sequence length `ξ.len`, parameter norms, and stability margins may vary freely. -/
@[ext]
structure MultiLayerGradInstance (N D : ℕ) (L_ell L_x : ℝ) where
  /-- Model depth `Q`. -/ (Q : ℕ)
  /-- Layerwise decay margins `γ_q`. -/ (γ : Fin Q → ℝ)
  /-- Layerwise Softplus margins `δ_q`. -/ (δ : Fin Q → ℝ)
  /-- Layerwise input-norm bounds `L_{x,q}`. -/ (L_x_q : Fin Q → ℝ)
  /-- Admissible sequence support set. -/ (Z : Set (SeqPair D))
  /-- Per-token loss function `ℓ_t`. -/
  (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
  /-- Multi-layer SSM parameter tuple `W`. -/ (W : MultiLayerSSMWeights Q N D)
  /-- Token-loss second-derivative constant `H_ℓ`. -/ (H_ell : ℝ)
  /-- Sequence sample `ξ ∈ Z`. -/ (ξ : SeqPair D)
  /-- Common operator-norm envelope on `W_Δ`. -/ (M_Delta : ℝ)
  /-- Common operator-norm envelope on `W_B`. -/ (M_B : ℝ)
  /-- Common operator-norm envelope on `W_C`. -/ (M_C : ℝ)
  /-- Common norm envelope on `A`. -/ (M_A : ℝ)
  /-- Common stability contraction factor `ρ`. -/ (ρ : ℝ)
  /-- Positivity of layerwise `γ_q`. -/ (hγ : ∀ q, 0 < γ q)
  /-- Positivity of layerwise `δ_q`. -/ (hδ : ∀ q, 0 < δ q)
  /-- Multi-layer stability membership of `W`. -/ (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
  /-- Token-loss regularity at `W`. -/ (hLoss : MultiLayerLossRegularity ell Z W L_ell H_ell)
  /-- Layerwise bounded inputs at `W`. -/ (hIn : LayerTokenNormLe Z W L_x_q)
  /-- Sample admissibility `ξ ∈ Z`. -/ (hξ : ξ ∈ Z)
  /-- Nonnegativity of `M_Delta`. -/ (hMD0 : 0 ≤ M_Delta)
  /-- Layerwise dominance of `M_Delta`. -/ (hMD : ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta)
  /-- Nonnegativity of `M_B`. -/ (hMB0 : 0 ≤ M_B)
  /-- Layerwise dominance of `M_B`. -/ (hMB : ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B)
  /-- Nonnegativity of `M_C`. -/ (hMC0 : 0 ≤ M_C)
  /-- Layerwise dominance of `M_C`. -/ (hMC : ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C)
  /-- Nonnegativity of `M_A`. -/ (hMA0 : 0 ≤ M_A)
  /-- Layerwise dominance of `M_A`. -/ (hMA : ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A)
  /-- Nonnegativity of `L_x`. -/ (hLx0 : 0 ≤ L_x)
  /-- Layerwise dominance of `L_x`. -/ (hLx : ∀ q, L_x_q q ≤ L_x)
  /-- Nonnegativity of `ρ`. -/ (hρ0 : 0 ≤ ρ)
  /-- Layerwise dominance `ρ_q ≤ ρ`. -/ (hρ : ∀ q, mlRho γ δ q ≤ ρ)
  /-- Strict contraction `ρ < 1`. -/ (hρ1 : ρ < 1)

/-- Full-gradient norm `‖∇_W \mathcal{L}(W; ξ)‖` on a valid `MultiLayerGradInstance`. -/
def multiLayerGradNorm {N D : ℕ} {L_ell L_x : ℝ}
    (x : MultiLayerGradInstance N D L_ell L_x) : ℝ :=
  ‖∇ (fun V ↦ multiLayerSeqLoss x.ell V x.ξ) x.W‖

/-- Layerwise gradient-scaling RHS for `\label{cor:supp_gradient_scaling}`. -/
def multiLayerGradLayerwiseRHS {N D : ℕ} {L_ell L_x : ℝ}
    (x : MultiLayerGradInstance N D L_ell L_x) : ℝ :=
  Real.sqrt (∑ q : Fin x.Q,
    (ssmPolyEnvelope (wDelta (x.W.ofLp q)).l2OpNorm (wB (x.W.ofLp q)).l2OpNorm
      (wC (x.W.ofLp q)).l2OpNorm ‖vecA (x.W.ofLp q)‖ ^ 2 / (1 - mlRho x.γ x.δ q) ^ 4) *
    (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa x.W x.L_x_q x.γ x.δ q' ^ 2))

/-- Common-envelope gradient-scaling RHS for `\label{cor:supp_gradient_scaling}`. -/
def multiLayerGradCommonRHS {N D : ℕ} {L_ell L_x : ℝ}
    (x : MultiLayerGradInstance N D L_ell L_x) : ℝ :=
  (ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A / (1 - x.ρ) ^ 2) *
    Real.sqrt (∑ q ∈ Finset.range x.Q,
      commonEnvKappa N D x.M_Delta x.M_B x.M_C x.M_A L_x x.ρ ^ (2 * q))

/-- Three-regime (`κ < 1`, `κ = 1`, `κ > 1`) gradient-scaling RHS for
`\label{cor:supp_gradient_scaling}`. -/
def multiLayerGradCommonCasesRHS {N D : ℕ} {L_ell L_x : ℝ}
    (x : MultiLayerGradInstance N D L_ell L_x) : ℝ :=
  (ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A / (1 - x.ρ) ^ 2) *
    geomSumSqSqrtBound (commonEnvKappa N D x.M_Delta x.M_B x.M_C x.M_A L_x x.ρ) x.Q

/-- Exact `IsBigOWith` layerwise gradient scaling over `⊤`. -/
theorem supp_gradient_scaling_layerwise_isBigOWith (N D : ℕ) (L_ell L_x : ℝ) :
    IsBigOWith (ssmGradScaleFactor N D L_ell L_x) ⊤
      (multiLayerGradNorm (N := N) (D := D) (L_ell := L_ell) (L_x := L_x))
      multiLayerGradLayerwiseRHS := by
  refine IsBigOWith.of_bound <| Filter.Eventually.of_forall fun x ↦ ?_
  have hLHS : 0 ≤ multiLayerGradNorm x := norm_nonneg _
  have hRHS : 0 ≤ multiLayerGradLayerwiseRHS x := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hLHS, Real.norm_of_nonneg hRHS]
  exact supp_gradient_scaling_layerwise x.hγ x.hδ x.hStab x.hLoss x.hIn x.hξ x.hLx0 x.hLx

/-- Asymptotic `=O[⊤]` layerwise gradient scaling. -/
theorem supp_gradient_scaling_layerwise_isBigO (N D : ℕ) (L_ell L_x : ℝ) :
    (multiLayerGradNorm (N := N) (D := D) (L_ell := L_ell) (L_x := L_x))
      =O[⊤] multiLayerGradLayerwiseRHS :=
  (supp_gradient_scaling_layerwise_isBigOWith N D L_ell L_x).isBigO

/-- Exact `IsBigOWith` common-envelope gradient scaling over `⊤`. -/
theorem supp_gradient_scaling_common_isBigOWith (N D : ℕ) (L_ell L_x : ℝ) :
    IsBigOWith (ssmGradScaleFactor N D L_ell L_x) ⊤
      (multiLayerGradNorm (N := N) (D := D) (L_ell := L_ell) (L_x := L_x))
      multiLayerGradCommonRHS := by
  refine IsBigOWith.of_bound <| Filter.Eventually.of_forall fun x ↦ ?_
  have hLHS : 0 ≤ multiLayerGradNorm x := norm_nonneg _
  have hM0 := ssmPolyEnvelope_nonneg x.hMD0 x.hMB0 x.hMC0 x.hMA0
  have h1ρ : 0 < 1 - x.ρ := sub_pos.mpr x.hρ1
  have hRHS : 0 ≤ multiLayerGradCommonRHS x := by rw [multiLayerGradCommonRHS]; positivity
  rw [Real.norm_of_nonneg hLHS, Real.norm_of_nonneg hRHS]
  exact (supp_gradient_scaling_common x.hγ x.hδ x.hStab x.hLoss x.hIn x.hξ x.hMD0 x.hMD x.hMB0
    x.hMB x.hMC0 x.hMC x.hMA0 x.hMA x.hLx0 x.hLx x.hρ0 x.hρ x.hρ1).1

/-- Asymptotic `=O[⊤]` common-envelope gradient scaling. -/
theorem supp_gradient_scaling_common_isBigO (N D : ℕ) (L_ell L_x : ℝ) :
    (multiLayerGradNorm (N := N) (D := D) (L_ell := L_ell) (L_x := L_x))
      =O[⊤] multiLayerGradCommonRHS :=
  (supp_gradient_scaling_common_isBigOWith N D L_ell L_x).isBigO

/-- Exact `IsBigOWith` three-regime gradient scaling over `⊤`. -/
theorem supp_gradient_scaling_cases_isBigOWith (N D : ℕ) (L_ell L_x : ℝ) :
    IsBigOWith (ssmGradScaleFactor N D L_ell L_x) ⊤
      (multiLayerGradNorm (N := N) (D := D) (L_ell := L_ell) (L_x := L_x))
      multiLayerGradCommonCasesRHS := by
  refine IsBigOWith.of_bound <| Filter.Eventually.of_forall fun x ↦ ?_
  have hLHS : 0 ≤ multiLayerGradNorm x := norm_nonneg _
  have hM0 := ssmPolyEnvelope_nonneg x.hMD0 x.hMB0 x.hMC0 x.hMA0
  have h1ρ : 0 < 1 - x.ρ := sub_pos.mpr x.hρ1
  have hκ0 := commonEnvKappa_nonneg N D x.hMD0 x.hMB0 x.hMC0 x.hMA0 x.hLx0 x.hρ0 x.hρ1
  have hb0 : 0 ≤ geomSumSqSqrtBound (commonEnvKappa N D x.M_Delta x.M_B x.M_C x.M_A L_x x.ρ)
      x.Q := by
    rw [geomSumSqSqrtBound]; split_ifs
    · positivity
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_nonneg _
  have hRHS : 0 ≤ multiLayerGradCommonCasesRHS x := by rw [multiLayerGradCommonCasesRHS]; positivity
  rw [Real.norm_of_nonneg hLHS, Real.norm_of_nonneg hRHS]
  exact (supp_gradient_scaling_common x.hγ x.hδ x.hStab x.hLoss x.hIn x.hξ x.hMD0 x.hMD x.hMB0
    x.hMB x.hMC0 x.hMC x.hMA0 x.hMA x.hLx0 x.hLx x.hρ0 x.hρ x.hρ1).2

/-- Asymptotic `=O[⊤]` three-regime gradient scaling. -/
theorem supp_gradient_scaling_cases_isBigO (N D : ℕ) (L_ell L_x : ℝ) :
    (multiLayerGradNorm (N := N) (D := D) (L_ell := L_ell) (L_x := L_x))
      =O[⊤] multiLayerGradCommonCasesRHS :=
  (supp_gradient_scaling_cases_isBigOWith N D L_ell L_x).isBigO

end GradientScaling

/-! ### Common-Layer Smoothness and Three-Regime Depth Dependence (`cor:supp_common_smoothness`) -/

section CommonLayerSmoothness

private theorem lin_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {θ : ℝ} :
    (a + b * θ) ^ 2 ≤ (a + b) ^ 2 * (1 + θ ^ 2) := by
  have h0 : 0 ≤ (a * θ - b) ^ 2 + 2 * a * b * (1 + θ ^ 2) := by positivity
  linarith

private theorem lin_mul_lin_le {a b c d θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b * θ) * (c + d * θ) ≤ (a + b) * (c + d) * (1 + θ ^ 2) := by
  have h1 : 0 ≤ θ ^ 2 - θ + 1 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  have h2 : 0 ≤ a * d + b * c := by positivity
  nlinarith [mul_nonneg ha hc, mul_nonneg hb hd, mul_nonneg h2 h1]

private theorem theta_le_one_add_sq (θ : ℝ) : θ ≤ 1 + θ ^ 2 := by
  nlinarith [sq_nonneg (θ - 1 / 2)]

theorem mlTheta_sq_le_common {Q N D : ℕ} {M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ : Fin Q → ℝ}
    {M_Delta M_B M_C M_A L_x ρ : ℝ} (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : ∀ q, 0 ≤ M_B_q q) (hMB : ∀ q, M_B_q q ≤ M_B) (hMC0 : ∀ q, 0 ≤ M_C_q q)
    (hMC : ∀ q, M_C_q q ≤ M_C) (hMA0 : ∀ q, 0 ≤ M_A_q q) (hMA : ∀ q, M_A_q q ≤ M_A)
    (hLx0 : ∀ q, 0 ≤ L_x_q q) (hLx : ∀ q, L_x_q q ≤ L_x) (hγ : ∀ q, 0 < γ q)
    (hδ : ∀ q, 0 < δ q) (hρ : ∀ q, mlRho γ δ q ≤ ρ) (hMDc : 0 ≤ M_Delta) (hMBc : 0 ≤ M_B)
    (hMCc : 0 ≤ M_C) (hMAc : 0 ≤ M_A) (hLxc : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : m ≤ Q) :
    mlTheta N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ m ^ 2 ≤
      (L_x * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ)) ^ 2 *
        ∑ j ∈ Finset.range m, commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ ^ (2 * j) := by
  set κ := commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ
  set B := L_x * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ)
  have hH0 := envHR_nonneg N D hMDc hMBc hLxc hρ1
  have hJ0 := envJR_nonneg N D hMDc hMBc hMAc hLxc hρ0 hρ1
  have hκ0 := commonEnvKappa_nonneg N D hMDc hMBc hMCc hMAc hLxc hρ0 hρ1
  induction m with
  | zero => simp
  | succ m ih =>
    have hmQ : m < Q := Nat.lt_of_succ_le hm
    let q : Fin Q := ⟨m, hmQ⟩
    rw [mlTheta_succ_of_lt _ _ _ _ _ _ _ _ _ hmQ, Real.sq_sqrt (by positivity)]
    have hHq := mlEnvHR_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hLx0 hLx hρ hρ1 q
    have hJq := mlEnvJR_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMA0 hMA hLx0 hLx hρ hρ1 q
    have hKq := mlEnvKappa_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx0
      hLx hρ hρ1 q
    have hH_q0 := mlEnvHR_nonneg N D (hMD0 q) (hMB0 q) (hLx0 q) (hγ q) (hδ q)
    have hJ_q0 := mlEnvJR_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx0 q) (hγ q) (hδ q)
    have hK_q0 := mlEnvKappa_nonneg N D (hMD0 q) (hMB0 q) (hMC0 q) (hMA0 q) (hLx0 q) (hγ q) (hδ q)
    have ht1 : (L_x_q q) ^ 2 *
          (mlEnvHR N D M_Delta_q M_B_q L_x_q γ δ q +
            M_C_q q * mlEnvJR N D M_Delta_q M_B_q M_A_q L_x_q γ δ q) ^ 2 ≤ B ^ 2 := by
      rw [← mul_pow]; have := hLx0 q; have := hLx q; have := hMC0 q; have := hMC q
      dsimp only [B]; gcongr
    have ht2 : (mlEnvKappa N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q) ^ 2 *
          (mlTheta N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ m) ^ 2 ≤
        κ ^ 2 * (B ^ 2 * ∑ j ∈ Finset.range m, κ ^ (2 * j)) := by
      have ihm := ih hmQ.le
      have hth0 := mlTheta_nonneg N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ m
      gcongr
    refine (add_le_add ht1 ht2).trans_eq ?_
    rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, add_comm (B ^ 2)]
    congr 1; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * (j + 1) = 2 + 2 * j by omega, pow_add]; ring

private theorem mlForcingE_le_common {Q N D : ℕ}
    {M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ : Fin Q → ℝ} {M_Delta M_B M_A L_x ρ : ℝ}
    (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : ∀ q, 0 ≤ M_B_q q) (hMB : ∀ q, M_B_q q ≤ M_B) (hMA0 : ∀ q, 0 ≤ M_A_q q)
    (hMA : ∀ q, M_A_q q ≤ M_A) (hLx0 : ∀ q, 0 ≤ L_x_q q) (hLx : ∀ q, L_x_q q ≤ L_x)
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (hρ : ∀ q, mlRho γ δ q ≤ ρ)
    (hMDc : 0 ≤ M_Delta) (hMBc : 0 ≤ M_B) (hMAc : 0 ≤ M_A) (hLxc : 0 ≤ L_x) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (q : Fin Q) :
    let θ := mlTheta N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q.val
    mlForcingE N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q ≤
      commonForcingE N D M_Delta M_B M_A L_x ρ * (1 + θ ^ 2) := by
  intro θ
  have hθ0 : 0 ≤ θ := mlTheta_nonneg _ _ _ _ _ _ _ _ _ _
  have h1θ : 1 ≤ 1 + θ ^ 2 := by linarith [sq_nonneg θ]
  have hθ1 : θ ≤ 1 + θ ^ 2 := theta_le_one_add_sq θ
  have hθ2 : θ ^ 2 ≤ 1 + θ ^ 2 := by linarith
  have h1ρq := sub_pos.mpr (mlRho_lt_one (hγ q) (hδ q))
  have h1ρ := sub_pos.mpr hρ1
  have hρq0 := mlRho_nonneg γ δ q
  have hρq_le := hρ q
  have hHq0 := mlEnvHR_nonneg N D (hMD0 q) (hMB0 q) (hLx0 q) (hγ q) (hδ q)
  have hJq0 := mlEnvJR_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx0 q) (hγ q) (hδ q)
  have hKDq0 := mlEnvMKDelta_nonneg D (hMD0 q) (hLx0 q)
  have hLamq0 := mlEnvLambdaX_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx0 q) (hγ q) (hδ q)
  have hHq := mlEnvHR_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hLx0 hLx hρ hρ1 q
  have hJq := mlEnvJR_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMA0 hMA hLx0 hLx hρ hρ1 q
  have hKDq := mlEnvMKDelta_le_common (D := D) hMD0 hMD hLx0 hLx q
  have hLamq := mlEnvLambdaX_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMA0 hMA hLx0 hLx hρ
    hρ1 q
  have hH0 := envHR_nonneg N D hMDc hMBc hLxc hρ1
  have hJ0 := envJR_nonneg N D hMDc hMBc hMAc hLxc hρ0 hρ1
  have hKD0 : 0 ≤ envMKDelta D M_Delta L_x := by
    have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
  have hLam0 := commonEnvLambdaX_nonneg N D hMDc hMBc hMAc hLxc hρ0 hρ1
  have hstep : mlForcingE N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q ≤
      let H := envHR N D M_Delta M_B L_x ρ; let J := envJR N D M_Delta M_B M_A L_x ρ
      let MKD := envMKDelta D M_Delta L_x; let Lam := commonEnvLambdaX N D M_Delta M_B M_A L_x ρ
      let aD := L_x + M_Delta * θ
      ρ * H * ((MKD + M_A * aD) ^ 2 + 2 * aD + M_A * ((1 / 4) * aD ^ 2 + 2 * θ)) +
        2 * ρ * (MKD + M_A * aD) * (J + Lam * θ / (1 - ρ)) + 2 * θ * MKD * L_x +
        2 * (L_x + M_B * θ) * (L_x * aD + MKD * θ) +
        M_B * L_x * (L_x * ((1 / 4) * aD ^ 2 + 2 * θ) + 2 * aD * θ) := by
    have := hMD0 q; have := hMD q; have := hMB0 q; have := hMB q; have := hMA0 q; have := hMA q
    have := hLx0 q; have := hLx q
    rw [mlForcingE_def]; dsimp only; gcongr
  refine hstep.trans ?_
  set H := envHR N D M_Delta M_B L_x ρ; set J := envJR N D M_Delta M_B M_A L_x ρ
  set MKD := envMKDelta D M_Delta L_x; set Lam := commonEnvLambdaX N D M_Delta M_B M_A L_x ρ
  set d := commonAuxD L_x M_Delta; set b := commonAuxB L_x M_Delta
  set c := commonAuxC D M_Delta M_A L_x; set j := commonAuxJ N D M_Delta M_B M_A L_x ρ
  have haD_le : L_x + M_Delta * θ ≤ d * (1 + θ ^ 2) := by
    dsimp only [d]; rw [commonAuxD]; nlinarith
  have haD_sq : (L_x + M_Delta * θ) ^ 2 ≤ d ^ 2 * (1 + θ ^ 2) := by
    dsimp only [d]; rw [commonAuxD]; exact lin_sq_le hLxc hMDc
  have haD_mul : (L_x + M_Delta * θ) * θ ≤ d * (1 + θ ^ 2) := by
    dsimp only [d]; rw [commonAuxD]; nlinarith
  have hb_le : (1 / 4) * (L_x + M_Delta * θ) ^ 2 + 2 * θ ≤ b * (1 + θ ^ 2) := by
    dsimp only [b]; rw [commonAuxB]; linarith
  have hc_sq : (MKD + M_A * (L_x + M_Delta * θ)) ^ 2 ≤ c ^ 2 * (1 + θ ^ 2) := by
    have h1 : MKD + M_A * (L_x + M_Delta * θ) = (MKD + M_A * L_x) + (M_A * M_Delta) * θ := by ring
    have h2 : c = (MKD + M_A * L_x) + M_A * M_Delta := by
      dsimp only [c]; rw [commonAuxC, commonAuxD]; ring
    rw [h1, h2]; exact lin_sq_le (by positivity) (by positivity)
  have hcj_le : (MKD + M_A * (L_x + M_Delta * θ)) * (J + Lam * θ / (1 - ρ)) ≤
      c * j * (1 + θ ^ 2) := by
    have h1 : MKD + M_A * (L_x + M_Delta * θ) = (MKD + M_A * L_x) + (M_A * M_Delta) * θ := by ring
    have h2 : c = (MKD + M_A * L_x) + M_A * M_Delta := by
      dsimp only [c]; rw [commonAuxC, commonAuxD]; ring
    have h3 : J + Lam * θ / (1 - ρ) = J + (Lam / (1 - ρ)) * θ := by ring
    have h4 : j = J + Lam / (1 - ρ) := rfl
    rw [h1, h2, h3, h4]
    exact lin_mul_lin_le (by positivity) (by positivity) hJ0 (div_nonneg hLam0 h1ρ.le)
  have hB_le : (L_x + M_B * θ) * (L_x * (L_x + M_Delta * θ) + MKD * θ) ≤
      (L_x + M_B) * (L_x * d + MKD) * (1 + θ ^ 2) := by
    have h1 : L_x * (L_x + M_Delta * θ) + MKD * θ = L_x * L_x + (L_x * M_Delta + MKD) * θ := by
      ring
    have h2 : L_x * d + MKD = L_x * L_x + (L_x * M_Delta + MKD) := by
      dsimp only [d]; rw [commonAuxD]; ring
    rw [h1, h2]; exact lin_mul_lin_le hLxc hMBc (mul_nonneg hLxc hLxc) (by positivity)
  have h1_le : ρ * H * ((MKD + M_A * (L_x + M_Delta * θ)) ^ 2 + 2 * (L_x + M_Delta * θ) +
        M_A * ((1 / 4) * (L_x + M_Delta * θ) ^ 2 + 2 * θ)) ≤
      ρ * H * (c ^ 2 + 2 * d + M_A * b) * (1 + θ ^ 2) := by
    have hsum : (MKD + M_A * (L_x + M_Delta * θ)) ^ 2 + 2 * (L_x + M_Delta * θ) +
          M_A * ((1 / 4) * (L_x + M_Delta * θ) ^ 2 + 2 * θ) ≤
        (c ^ 2 + 2 * d + M_A * b) * (1 + θ ^ 2) := by
      have hm1 := mul_le_mul_of_nonneg_left hb_le hMAc
      linarith
    exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg hρ0 hH0)).trans_eq (by ring)
  have h2_le : 2 * ρ * (MKD + M_A * (L_x + M_Delta * θ)) * (J + Lam * θ / (1 - ρ)) ≤
      2 * ρ * c * j * (1 + θ ^ 2) := by
    rw [mul_assoc (2 * ρ)]
    exact (mul_le_mul_of_nonneg_left hcj_le (by positivity)).trans_eq (by ring)
  have h3_le : 2 * θ * MKD * L_x ≤ 2 * MKD * L_x * (1 + θ ^ 2) := by
    have h0 : 0 ≤ 2 * MKD * L_x := by positivity
    calc 2 * θ * MKD * L_x = (2 * MKD * L_x) * θ := by ring
      _ ≤ (2 * MKD * L_x) * (1 + θ ^ 2) := mul_le_mul_of_nonneg_left hθ1 h0
  have h4_le : 2 * (L_x + M_B * θ) * (L_x * (L_x + M_Delta * θ) + MKD * θ) ≤
      2 * (L_x + M_B) * (L_x * d + MKD) * (1 + θ ^ 2) := by
    rw [mul_assoc 2]; exact (mul_le_mul_of_nonneg_left hB_le zero_le_two).trans_eq (by ring)
  have h5_le : M_B * L_x * (L_x * ((1 / 4) * (L_x + M_Delta * θ) ^ 2 + 2 * θ) +
        2 * (L_x + M_Delta * θ) * θ) ≤
      M_B * L_x * (L_x * b + 2 * d) * (1 + θ ^ 2) := by
    have hsub : L_x * ((1 / 4) * (L_x + M_Delta * θ) ^ 2 + 2 * θ) + 2 * (L_x + M_Delta * θ) * θ ≤
        (L_x * b + 2 * d) * (1 + θ ^ 2) := by
      have hm1 := mul_le_mul_of_nonneg_left hb_le hLxc
      linarith
    exact (mul_le_mul_of_nonneg_left hsub (mul_nonneg hMBc hLxc)).trans_eq (by ring)
  rw [commonForcingE]; linarith

theorem mlOmega_le_common {Q N D : ℕ} {M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ : Fin Q → ℝ}
    {M_Delta M_B M_C M_A L_x ρ : ℝ} (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : ∀ q, 0 ≤ M_B_q q) (hMB : ∀ q, M_B_q q ≤ M_B) (hMC0 : ∀ q, 0 ≤ M_C_q q)
    (hMC : ∀ q, M_C_q q ≤ M_C) (hMA0 : ∀ q, 0 ≤ M_A_q q) (hMA : ∀ q, M_A_q q ≤ M_A)
    (hLx0 : ∀ q, 0 ≤ L_x_q q) (hLx : ∀ q, L_x_q q ≤ L_x) (hγ : ∀ q, 0 < γ q)
    (hδ : ∀ q, 0 < δ q) (hρ : ∀ q, mlRho γ δ q ≤ ρ) (hMDc : 0 ≤ M_Delta) (hMBc : 0 ≤ M_B)
    (hMCc : 0 ≤ M_C) (hMAc : 0 ≤ M_A) (hLxc : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {m : ℕ} (hm : m ≤ Q) :
    let κ := commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ
    let Θsq := L_x ^ 2 * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) ^ 2
    mlOmega N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ m ≤
      commonSecondB N D M_Delta M_B M_C M_A L_x ρ *
        ((∑ q ∈ Finset.range m, κ ^ q) + Θsq * (∑ q ∈ Finset.range m,
          κ ^ (m - 1 - q) * ∑ j ∈ Finset.range (q + 1), κ ^ (2 * j))) := by
  intro κ Θsq
  have h1ρ := sub_pos.mpr hρ1
  have hH0 := envHR_nonneg N D hMDc hMBc hLxc hρ1
  have hJ0 := envJR_nonneg N D hMDc hMBc hMAc hLxc hρ0 hρ1
  have hLam0 := commonEnvLambdaX_nonneg N D hMDc hMBc hMAc hLxc hρ0 hρ1
  have hκ0 := commonEnvKappa_nonneg N D hMDc hMBc hMCc hMAc hLxc hρ0 hρ1
  have hB0 := commonSecondB_nonneg N D hMDc hMBc hMCc hMAc hLxc hρ0 hρ1
  have hE0 : 0 ≤ commonForcingE N D M_Delta M_B M_A L_x ρ := by
    have := Real.log_pos one_lt_two
    rw [commonForcingE, commonAuxJ, commonAuxC, commonAuxB, commonAuxD, envMKDelta_def]
    positivity
  induction m with
  | zero => simp
  | succ m ih =>
    have hmQ : m < Q := Nat.lt_of_succ_le hm
    let q : Fin Q := ⟨m, hmQ⟩
    set θ := mlTheta N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ m
    have hθ0 : 0 ≤ θ := mlTheta_nonneg _ _ _ _ _ _ _ _ _ _
    have hθ1 : θ ≤ 1 + θ ^ 2 := theta_le_one_add_sq θ
    have h1ρq := sub_pos.mpr (mlRho_lt_one (hγ q) (hδ q))
    have hHq := mlEnvHR_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hLx0 hLx hρ hρ1 q
    have hJq := mlEnvJR_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMA0 hMA hLx0 hLx hρ hρ1 q
    have hLamq := mlEnvLambdaX_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMA0 hMA hLx0 hLx hρ
      hρ1 q
    have hKq := mlEnvKappa_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx0
      hLx hρ hρ1 q
    have hEq := mlForcingE_le_common (N := N) (D := D) (M_C_q := M_C_q) hMD0 hMD hMB0 hMB hMA0
      hMA hLx0 hLx hγ hδ hρ hMDc hMBc hMAc hLxc hρ0 hρ1 q
    have hEq0 := mlForcingE_nonneg N D (M_C := M_C_q) (hMD0 q) (hMB0 q) (hMA0 q) (hLx0 q) (hγ q)
      (hδ q)
    have hH_q0 := mlEnvHR_nonneg N D (hMD0 q) (hMB0 q) (hLx0 q) (hγ q) (hδ q)
    have hJ_q0 := mlEnvJR_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx0 q) (hγ q) (hδ q)
    have hLam_q0 := mlEnvLambdaX_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx0 q) (hγ q) (hδ q)
    have hK_q0 := mlEnvKappa_nonneg N D (hMD0 q) (hMB0 q) (hMC0 q) (hMA0 q) (hLx0 q) (hγ q) (hδ q)
    have hOm_q0 := mlOmega_nonneg N D hMD0 hMB0 hMC0 hMA0 hLx0 hγ hδ m
    rw [mlOmega_succ_of_lt _ _ _ _ _ _ _ _ _ hmQ]
    have hstep1 : M_C_q q * L_x_q q * mlForcingE N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q /
          (1 - mlRho γ δ q) ≤
        (M_C * L_x * commonForcingE N D M_Delta M_B M_A L_x ρ / (1 - ρ)) * (1 + θ ^ 2) := by
      have := hMC0 q; have := hMC q; have := hLx0 q; have := hLx q; have := hρ q
      have hsub : M_C_q q * L_x_q q * mlForcingE N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q /
            (1 - mlRho γ δ q) ≤
          M_C * L_x * (commonForcingE N D M_Delta M_B M_A L_x ρ * (1 + θ ^ 2)) / (1 - ρ) := by
        gcongr
      exact hsub.trans_eq (by ring)
    have hstep2 : 2 * (L_x_q q + M_C_q q * θ) * (mlEnvJR N D M_Delta_q M_B_q M_A_q L_x_q γ δ q +
          mlEnvLambdaX N D M_Delta_q M_B_q M_A_q L_x_q γ δ q * θ / (1 - mlRho γ δ q)) ≤
        2 * (L_x + M_C) * commonAuxJ N D M_Delta M_B M_A L_x ρ * (1 + θ ^ 2) := by
      have := hMC0 q; have := hMC q; have := hLx0 q; have := hLx q; have := hρ q
      have hsub : 2 * (L_x_q q + M_C_q q * θ) * (mlEnvJR N D M_Delta_q M_B_q M_A_q L_x_q γ δ q +
            mlEnvLambdaX N D M_Delta_q M_B_q M_A_q L_x_q γ δ q * θ / (1 - mlRho γ δ q)) ≤
          2 * (L_x + M_C * θ) *
            (envJR N D M_Delta M_B M_A L_x ρ +
              (commonEnvLambdaX N D M_Delta M_B M_A L_x ρ / (1 - ρ)) * θ) := by
        rw [show commonEnvLambdaX N D M_Delta M_B M_A L_x ρ / (1 - ρ) * θ =
          commonEnvLambdaX N D M_Delta M_B M_A L_x ρ * θ / (1 - ρ) by ring]
        gcongr
      refine hsub.trans ?_
      rw [mul_assoc 2, commonAuxJ]
      exact (mul_le_mul_of_nonneg_left (lin_mul_lin_le hLxc hMCc hJ0 (div_nonneg hLam0 h1ρ.le))
        zero_le_two).trans_eq (by ring)
    have hstep3 : 2 * mlEnvHR N D M_Delta_q M_B_q L_x_q γ δ q * θ ≤
        2 * envHR N D M_Delta M_B L_x ρ * (1 + θ ^ 2) := by
      have hsub : 2 * mlEnvHR N D M_Delta_q M_B_q L_x_q γ δ q * θ ≤
          2 * envHR N D M_Delta M_B L_x ρ * θ := by gcongr
      exact hsub.trans (mul_le_mul_of_nonneg_left hθ1 (by positivity))
    have hstep4 : mlEnvKappa N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q *
          mlOmega N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ m ≤
        κ * (commonSecondB N D M_Delta M_B M_C M_A L_x ρ * ((∑ i ∈ Finset.range m, κ ^ i) +
          Θsq * ∑ i ∈ Finset.range m, κ ^ (m - 1 - i) * ∑ j ∈ Finset.range (i + 1), κ ^ (2 * j))) :=
      mul_le_mul hKq (ih hmQ.le) hOm_q0 hκ0
    have hnonOm : M_C_q q * L_x_q q * mlForcingE N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ q /
          (1 - mlRho γ δ q) +
        2 * (L_x_q q + M_C_q q * θ) * (mlEnvJR N D M_Delta_q M_B_q M_A_q L_x_q γ δ q +
          mlEnvLambdaX N D M_Delta_q M_B_q M_A_q L_x_q γ δ q * θ / (1 - mlRho γ δ q)) +
        2 * mlEnvHR N D M_Delta_q M_B_q L_x_q γ δ q * θ ≤
        commonSecondB N D M_Delta M_B M_C M_A L_x ρ * (1 + θ ^ 2) := by
      rw [commonSecondB]; linarith
    have hθ_bnd : 1 + θ ^ 2 ≤ 1 + Θsq * ∑ j ∈ Finset.range (m + 1), κ ^ (2 * j) := by
      have hth := mlTheta_sq_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx0
        hLx hγ hδ hρ hMDc hMBc hMCc hMAc hLxc hρ0 hρ1 hmQ.le
      have hΘsq_eq : Θsq = (L_x * (envHR N D M_Delta M_B L_x ρ +
          M_C * envJR N D M_Delta M_B M_A L_x ρ)) ^ 2 := by rw [mul_pow]
      have hsum_le : ∑ j ∈ Finset.range m, κ ^ (2 * j) ≤
          ∑ j ∈ Finset.range (m + 1), κ ^ (2 * j) := by
        rw [Finset.sum_range_succ]; linarith [pow_nonneg hκ0 (2 * m)]
      have hΘ0 : 0 ≤ Θsq := by dsimp [Θsq]; positivity
      exact add_le_add_right (hth.trans (by rw [← hΘsq_eq]; gcongr)) 1
    have hcomb := add_le_add (hnonOm.trans (mul_le_mul_of_nonneg_left hθ_bnd hB0)) hstep4
    refine hcomb.trans_eq ?_
    set S : ℕ → ℝ := fun i ↦ ∑ j ∈ Finset.range (i + 1), κ ^ (2 * j)
    have hsplit1 : 1 + κ * ∑ i ∈ Finset.range m, κ ^ i = ∑ i ∈ Finset.range (m + 1), κ ^ i := by
      rw [Finset.sum_range_succ', pow_zero, add_comm 1, Finset.mul_sum]; simp_rw [pow_succ']
    have hsplit2 : S m + κ * ∑ i ∈ Finset.range m, κ ^ (m - 1 - i) * S i =
        ∑ i ∈ Finset.range (m + 1), κ ^ (m - i) * S i := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [show m - i = (m - 1 - i) + 1 by omega, pow_succ']; ring
    calc commonSecondB N D M_Delta M_B M_C M_A L_x ρ * (1 + Θsq * S m) +
          κ * (commonSecondB N D M_Delta M_B M_C M_A L_x ρ *
            ((∑ i ∈ Finset.range m, κ ^ i) + Θsq * ∑ i ∈ Finset.range m, κ ^ (m - 1 - i) * S i))
        = commonSecondB N D M_Delta M_B M_C M_A L_x ρ *
            ((1 + κ * ∑ i ∈ Finset.range m, κ ^ i) +
              Θsq * (S m + κ * ∑ i ∈ Finset.range m, κ ^ (m - 1 - i) * S i)) := by ring
      _ = commonSecondB N D M_Delta M_B M_C M_A L_x ρ *
            ((∑ i ∈ Finset.range (m + 1), κ ^ i) +
              Θsq * ∑ i ∈ Finset.range (m + 1), κ ^ (m + 1 - 1 - i) * S i) := by
          rw [hsplit1, hsplit2]; simp_rw [Nat.add_sub_cancel]

/-- General common-envelope upper bounds `G_{SSM,R_Q}^{(Q)} ≤ Ĝ_Q` and `L_{SSM,R_Q}^{(Q)} ≤
L̂_Q`. -/
theorem multiLayer_consts_le_commonHat {Q N D : ℕ}
    {M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ : Fin Q → ℝ}
    {L_ell H_ell M_Delta M_B M_C M_A L_x ρ : ℝ} (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell)
    (hMD0 : ∀ q, 0 ≤ M_Delta_q q) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : ∀ q, 0 ≤ M_B_q q) (hMB : ∀ q, M_B_q q ≤ M_B) (hMC0 : ∀ q, 0 ≤ M_C_q q)
    (hMC : ∀ q, M_C_q q ≤ M_C) (hMA0 : ∀ q, 0 ≤ M_A_q q) (hMA : ∀ q, M_A_q q ≤ M_A)
    (hLx0 : ∀ q, 0 ≤ L_x_q q) (hLx : ∀ q, L_x_q q ≤ L_x) (hγ : ∀ q, 0 < γ q)
    (hδ : ∀ q, 0 < δ q) (hρ : ∀ q, mlRho γ δ q ≤ ρ) (hMDc : 0 ≤ M_Delta) (hMBc : 0 ≤ M_B)
    (hMCc : 0 ≤ M_C) (hMAc : 0 ≤ M_A) (hLxc : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ ≤
      commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q ∧
    multiLayerSmoothConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell H_ell L_x_q γ δ ≤
      commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q := by
  have hH0 := envHR_nonneg N D hMDc hMBc hLxc hρ1
  have hJ0 := envJR_nonneg N D hMDc hMBc hMAc hLxc hρ0 hρ1
  have hTsq := mlTheta_sq_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx0 hLx
    hγ hδ hρ hMDc hMBc hMCc hMAc hLxc hρ0 hρ1 (m := Q) le_rfl
  have hOm := mlOmega_le_common (N := N) (D := D) hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx0 hLx hγ
    hδ hρ hMDc hMBc hMCc hMAc hLxc hρ0 hρ1 (m := Q) le_rfl
  have hG : multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ ≤
      commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q := by
    rw [multiLayerGradMomentConst_def, commonHatG]
    have hTh0 := mlTheta_nonneg N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ Q
    have hTh : mlTheta N D M_Delta_q M_B_q M_C_q M_A_q L_x_q γ δ Q ≤
        L_x * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) *
          Real.sqrt (∑ q ∈ Finset.range Q,
            commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ ^ (2 * q)) := by
      rw [← Real.sqrt_sq hTh0]
      refine (Real.sqrt_le_sqrt hTsq).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact (mul_le_mul_of_nonneg_left hTh hLell).trans_eq (by ring)
  have hL : multiLayerSmoothConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell H_ell L_x_q γ δ ≤
      commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q := by
    rw [multiLayerSmoothConst_def, commonHatL]
    have h1 := mul_le_mul_of_nonneg_left hTsq hHell
    have h2 := mul_le_mul_of_nonneg_left hOm hLell
    refine (add_le_add h1 h2).trans_eq ?_
    rw [mul_pow]; ring
  exact ⟨hG, hL⟩

/-- Neighborhood-assumption statement of Corollary~\ref{cor:supp_common_smoothness}
(`G_{SSM,R_Q}^{(Q)} ≤ Ĝ_Q` and `L_{SSM,R_Q}^{(Q)} ≤ L̂_Q` under `finMax` common envelopes for
`1 ≤ Q`, `appendix.tex:2724–2729`). -/
theorem supp_common_smoothness {Q N D : ℕ} (hQ : 1 ≤ Q)
    {M_Delta_q M_B_q M_C_q M_A_q R_vec L_x_q γ δ : Fin Q → ℝ}
    {Z : Set (SeqPair D)} {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {W_ref : MultiLayerSSMWeights Q N D} {L_ell H_ell : ℝ}
    (hR : ∀ q, 0 ≤ R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hLoss : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell)
    (hIn : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, LayerTokenNormLe Z W L_x_q)
    (hMD : ∀ W ∈ multiLayerNeighborhood W_ref R_vec,
      ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta_q q)
    (hMB : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B_q q)
    (hMC : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C_q q)
    (hMA : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A_q q) :
    let L_x := finMax hQ L_x_q; let ρ := finMax hQ (mlRho γ δ)
    let M_Delta := finMax hQ M_Delta_q; let M_B := finMax hQ M_B_q
    let M_C := finMax hQ M_C_q; let M_A := finMax hQ M_A_q
    multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ ≤
      commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q ∧
    multiLayerSmoothConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell H_ell L_x_q γ δ ≤
      commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q := by
  have hWr : W_ref ∈ multiLayerNeighborhood W_ref R_vec :=
    mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [hR q]
  have hLell0 : 0 ≤ L_ell := (hLoss W_ref hWr).1.le
  have hHell0 : 0 ≤ H_ell := (hLoss W_ref hWr).2.1.le
  have hMD0 : ∀ q, 0 ≤ M_Delta_q q := fun q ↦
    (wDelta (W_ref.ofLp q)).l2OpNorm_nonneg.trans (hMD W_ref hWr q)
  have hMB0 : ∀ q, 0 ≤ M_B_q q := fun q ↦
    (wB (W_ref.ofLp q)).l2OpNorm_nonneg.trans (hMB W_ref hWr q)
  have hMC0 : ∀ q, 0 ≤ M_C_q q := fun q ↦
    (wC (W_ref.ofLp q)).l2OpNorm_nonneg.trans (hMC W_ref hWr q)
  have hMA0 : ∀ q, 0 ≤ M_A_q q := fun q ↦ (norm_nonneg _).trans (hMA W_ref hWr q)
  have hLx0 : ∀ q, 0 ≤ L_x_q q := fun q ↦ ((hIn W_ref hWr).1 q).le
  exact multiLayer_consts_le_commonHat hLell0 hHell0 hMD0 (fun q ↦ le_finMax hQ _ q) hMB0
    (fun q ↦ le_finMax hQ _ q) hMC0 (fun q ↦ le_finMax hQ _ q) hMA0 (fun q ↦ le_finMax hQ _ q)
    hLx0 (fun q ↦ le_finMax hQ _ q) hγ hδ (fun q ↦ le_finMax hQ _ q)
    (finMax_nonneg hQ hMD0) (finMax_nonneg hQ hMB0) (finMax_nonneg hQ hMC0)
    (finMax_nonneg hQ hMA0) (finMax_nonneg hQ hLx0)
    (finMax_nonneg hQ fun q ↦ mlRho_nonneg γ δ q)
    ((finMax_lt_iff hQ _).mpr fun q ↦ mlRho_lt_one (hγ q) (hδ q))

/-- Explicit three-regime depth upper bounds on `commonHatG` and `commonHatL` for fixed common
envelopes (`\label{cor:supp_common_smoothness}`, `appendix.tex:2732–2739`). -/
theorem commonHat_depth_bounds (N D : ℕ) {M_Delta M_B M_C M_A L_ell H_ell L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let κ := commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ
    (κ < 1 → ∃ C_G C_L, 0 ≤ C_G ∧ 0 ≤ C_L ∧ ∀ Q : ℕ,
      commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q ≤ C_G * 1 ∧
      commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q ≤ C_L * 1) ∧
    (κ = 1 → ∃ C_G C_L, 0 ≤ C_G ∧ 0 ≤ C_L ∧ ∀ Q : ℕ,
      commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q ≤ C_G * Real.sqrt Q ∧
      commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q ≤ C_L * (Q : ℝ) ^ 2) ∧
    (1 < κ → ∃ C_G C_L, 0 ≤ C_G ∧ 0 ≤ C_L ∧ ∀ Q : ℕ,
      commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q ≤ C_G * κ ^ Q ∧
      commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q ≤ C_L * κ ^ (2 * Q)) := by
  intro κ
  set Θ := L_x * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ)
  set B := commonSecondB N D M_Delta M_B M_C M_A L_x ρ
  have hH0 := envHR_nonneg N D hMD hMB hLx hρ1
  have hJ0 := envJR_nonneg N D hMD hMB hMA hLx hρ0 hρ1
  have hκ0 := commonEnvKappa_nonneg N D hMD hMB hMC hMA hLx hρ0 hρ1
  have hB0 := commonSecondB_nonneg N D hMD hMB hMC hMA hLx hρ0 hρ1
  have hΘ0 : 0 ≤ Θ := by positivity
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have h1κ : 0 < 1 - κ := sub_pos.mpr hlt
    have h1κ2 : 0 < 1 - κ ^ 2 := sub_pos.mpr (by nlinarith)
    refine ⟨L_ell * Θ / Real.sqrt (1 - κ ^ 2),
      H_ell * Θ ^ 2 / (1 - κ ^ 2) + L_ell * B * (1 / (1 - κ) + Θ ^ 2 / ((1 - κ) * (1 - κ ^ 2))),
      by positivity, by positivity, fun Q ↦ ⟨?_, ?_⟩⟩
    · have hsq := sqrt_sum_geom_sq_le_caseBound hκ0 Q
      have hκ_lt : commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ < 1 := hlt
      simp only [geomSumSqSqrtBound, hκ_lt, ↓reduceIte] at hsq
      rw [commonHatG]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp [Θ]; ring)
    · have hS1 : ∑ q ∈ Finset.range Q, κ ^ (2 * q) ≤ 1 / (1 - κ ^ 2) := by
        have hpow : ∑ q ∈ Finset.range Q, κ ^ (2 * q) = ∑ q ∈ Finset.range Q, (κ ^ 2) ^ q :=
          Finset.sum_congr rfl fun q _ ↦ pow_mul κ 2 q
        rw [hpow, geom_sum_eq (ne_of_lt (by nlinarith : κ ^ 2 < 1)), ← neg_div_neg_eq, neg_sub,
          neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (sq_nonneg κ) Q]) h1κ2.le
      have hS2 : ∑ q ∈ Finset.range Q, κ ^ q ≤ 1 / (1 - κ) := by
        rw [geom_sum_eq hlt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hκ0 Q]) h1κ.le
      have hS3 : ∑ q ∈ Finset.range Q, κ ^ (Q - 1 - q) * ∑ j ∈ Finset.range (q + 1), κ ^ (2 * j) ≤
          1 / ((1 - κ) * (1 - κ ^ 2)) := by
        rw [sum_geom_double_eq_of_nonneg hκ0 hlt.ne Q]
        have hq1 : 1 - κ ^ Q ≤ 1 := by linarith [pow_nonneg hκ0 Q]
        have hq2 : 1 - κ ^ (Q + 1) ≤ 1 := by linarith [pow_nonneg hκ0 (Q + 1)]
        have hq1_0 : 0 ≤ 1 - κ ^ Q := sub_nonneg.mpr (pow_le_one₀ hκ0 hlt.le)
        have hq2_0 : 0 ≤ 1 - κ ^ (Q + 1) := sub_nonneg.mpr (pow_le_one₀ hκ0 hlt.le)
        exact div_le_div_of_nonneg_right (by nlinarith) (mul_nonneg h1κ.le h1κ2.le)
      rw [commonHatL]
      have hΘeq : L_x ^ 2 * (envHR N D M_Delta M_B L_x ρ +
          M_C * envJR N D M_Delta M_B M_A L_x ρ) ^ 2 = Θ ^ 2 := by dsimp [Θ]; ring
      rw [hΘeq]; refine (add_le_add (mul_le_mul_of_nonneg_left hS1 (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hS2 (mul_le_mul_of_nonneg_left hS3 (sq_nonneg Θ)))
          (by positivity))).trans_eq ?_; ring
  · refine ⟨L_ell * Θ, H_ell * Θ ^ 2 + L_ell * B * (1 + Θ ^ 2), by positivity, by positivity,
      fun Q ↦ ⟨?_, ?_⟩⟩
    · dsimp only [κ] at heq; rw [commonHatG, heq]; simp [Θ, mul_assoc]
    · have hQ_le : (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by
        cases Q with | zero => simp | succ n => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hD_le : (Q : ℝ) * ((Q : ℝ) + 1) / 2 ≤ (Q : ℝ) ^ 2 := by
        cases Q with | zero => simp | succ n => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [commonHatL]
      have hΘeq : L_x ^ 2 * (envHR N D M_Delta M_B L_x ρ +
          M_C * envJR N D M_Delta M_B M_A L_x ρ) ^ 2 = Θ ^ 2 := by dsimp [Θ]; ring
      have hκ_eq : commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ = 1 := heq
      rw [hΘeq, hκ_eq]
      have hsum1 : ∑ q ∈ Finset.range Q, (1 : ℝ) ^ (2 * q) = Q := by simp
      have hsum2 : ∑ q ∈ Finset.range Q, (1 : ℝ) ^ q = Q := by simp
      rw [hsum1, hsum2, sum_geom_double_one]
      refine (add_le_add (mul_le_mul_of_nonneg_left hQ_le (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hQ_le (mul_le_mul_of_nonneg_left hD_le
          (sq_nonneg Θ))) (by positivity))).trans_eq ?_; ring
  · have hκ1 : 0 < κ - 1 := sub_pos.mpr hgt
    have hκ2 : 0 < κ ^ 2 - 1 := sub_pos.mpr (by nlinarith)
    refine ⟨L_ell * Θ / Real.sqrt (κ ^ 2 - 1),
      H_ell * Θ ^ 2 / (κ ^ 2 - 1) + L_ell * B * (1 / (κ - 1) + Θ ^ 2 * κ / ((κ - 1) * (κ ^ 2 - 1))),
      by positivity, by positivity, fun Q ↦ ⟨?_, ?_⟩⟩
    · have h1Q : 1 ≤ κ ^ (2 * Q) := one_le_pow₀ hgt.le
      have hS1 : ∑ q ∈ Finset.range Q, κ ^ (2 * q) ≤ κ ^ (2 * Q) / (κ ^ 2 - 1) := by
        have hpow : ∑ q ∈ Finset.range Q, κ ^ (2 * q) = ∑ q ∈ Finset.range Q, (κ ^ 2) ^ q :=
          Finset.sum_congr rfl fun q _ ↦ pow_mul κ 2 q
        rw [hpow, geom_sum_eq (ne_of_gt (by nlinarith : 1 < κ ^ 2)), ← pow_mul]
        exact div_le_div_of_nonneg_right (by linarith) hκ2.le
      have hsq : Real.sqrt (∑ q ∈ Finset.range Q, κ ^ (2 * q)) ≤
          κ ^ Q / Real.sqrt (κ ^ 2 - 1) := by
        refine (Real.sqrt_le_sqrt hS1).trans_eq ?_
        rw [Real.sqrt_div (pow_nonneg hκ0 _), show κ ^ (2 * Q) = (κ ^ Q) ^ 2 by
            rw [← pow_mul, mul_comm], Real.sqrt_sq (pow_nonneg hκ0 Q)]
      rw [commonHatG]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by dsimp [Θ]; ring)
    · have h1Q : 1 ≤ κ ^ Q := one_le_pow₀ hgt.le
      have hQ_2Q : κ ^ Q ≤ κ ^ (2 * Q) := by
        rw [show 2 * Q = Q + Q by omega, pow_add]
        exact le_mul_of_one_le_right (pow_nonneg hκ0 Q) h1Q
      have hS1 : ∑ q ∈ Finset.range Q, κ ^ (2 * q) ≤ κ ^ (2 * Q) / (κ ^ 2 - 1) := by
        have hpow : ∑ q ∈ Finset.range Q, κ ^ (2 * q) = ∑ q ∈ Finset.range Q, (κ ^ 2) ^ q :=
          Finset.sum_congr rfl fun q _ ↦ pow_mul κ 2 q
        rw [hpow, geom_sum_eq (ne_of_gt (by nlinarith : 1 < κ ^ 2)), ← pow_mul]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hκ0 (2 * Q)]) hκ2.le
      have hS2 : ∑ q ∈ Finset.range Q, κ ^ q ≤ κ ^ (2 * Q) / (κ - 1) := by
        rw [geom_sum_eq hgt.ne']
        exact (div_le_div_of_nonneg_right (by linarith) hκ1.le).trans
          (div_le_div_of_nonneg_right hQ_2Q hκ1.le)
      have hS3 : ∑ q ∈ Finset.range Q, κ ^ (Q - 1 - q) * ∑ j ∈ Finset.range (q + 1), κ ^ (2 * j) ≤
          κ / ((κ - 1) * (κ ^ 2 - 1)) * κ ^ (2 * Q) := by
        have hrew : (1 - κ ^ Q) * (1 - κ ^ (Q + 1)) / ((1 - κ) * (1 - κ ^ 2)) =
            (κ ^ Q - 1) * (κ ^ (Q + 1) - 1) / ((κ - 1) * (κ ^ 2 - 1)) := by ring
        rw [sum_geom_double_eq_of_nonneg hκ0 hgt.ne' Q, hrew]
        have hnum : (κ ^ Q - 1) * (κ ^ (Q + 1) - 1) ≤ κ * κ ^ (2 * Q) := by
          have hq1 : 0 ≤ κ ^ Q - 1 := sub_nonneg.mpr h1Q
          have hq2 : 0 ≤ κ ^ (Q + 1) - 1 := sub_nonneg.mpr (one_le_pow₀ hgt.le)
          calc (κ ^ Q - 1) * (κ ^ (Q + 1) - 1) ≤ κ ^ Q * κ ^ (Q + 1) := by gcongr <;> linarith
            _ = κ * κ ^ (2 * Q) := by rw [pow_succ, show 2 * Q = Q + Q by omega, pow_add]; ring
        exact (div_le_div_of_nonneg_right hnum (mul_nonneg hκ1.le hκ2.le)).trans_eq (by ring)
      rw [commonHatL]
      have hΘeq : L_x ^ 2 * (envHR N D M_Delta M_B L_x ρ +
          M_C * envJR N D M_Delta M_B M_A L_x ρ) ^ 2 = Θ ^ 2 := by dsimp [Θ]; ring
      rw [hΘeq]; refine (add_le_add (mul_le_mul_of_nonneg_left hS1 (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add hS2 (mul_le_mul_of_nonneg_left hS3 (sq_nonneg Θ)))
          (by positivity))).trans_eq ?_; ring

/-- Three-regime `Asymptotics.IsBigO` depth dependence of `(Ĝ_Q, L̂_Q)` as `Q → ∞` for fixed common
envelopes (`\label{cor:supp_common_smoothness}`, `appendix.tex:2732–2739`). -/
theorem commonHat_depth_isBigO (N D : ℕ) {M_Delta M_B M_C M_A L_ell H_ell L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let κ := commonEnvKappa N D M_Delta M_B M_C M_A L_x ρ
    (κ < 1 →
      (fun Q ↦ commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      (fun Q ↦ commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q) =O[atTop]
        (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (κ = 1 →
      (fun Q ↦ commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q) =O[atTop]
        (fun Q : ℕ ↦ Real.sqrt Q) ∧
      (fun Q ↦ commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q) =O[atTop]
        (fun Q : ℕ ↦ (Q : ℝ) ^ 2)) ∧
    (1 < κ →
      (fun Q ↦ commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q) =O[atTop] (fun Q : ℕ ↦ κ ^ Q) ∧
      (fun Q ↦ commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q) =O[atTop]
        (fun Q : ℕ ↦ κ ^ (2 * Q))) := by
  intro κ
  have hκ0 := commonEnvKappa_nonneg N D hMD hMB hMC hMA hLx hρ0 hρ1
  obtain ⟨hLt, hEq, hGt⟩ := commonHat_depth_bounds N D hMD hMB hMC hMA hLell hHell hLx hρ0 hρ1
  have hG0 := fun Q ↦ commonHatG_nonneg N D hMD hMB hMC hMA hLell hLx hρ0 hρ1 Q
  have hL0 := fun Q ↦ commonHatL_nonneg N D hMD hMB hMC hMA hLell hHell hLx hρ0 hρ1 Q
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨C_G, C_L, _, _, hQ⟩ := hLt hlt
    exact ⟨IsBigO.of_bound C_G <| Eventually.of_forall fun Q ↦ by
        rw [Real.norm_of_nonneg (hG0 Q), norm_one]; exact (hQ Q).1,
      IsBigO.of_bound C_L <| Eventually.of_forall fun Q ↦ by
        rw [Real.norm_of_nonneg (hL0 Q), norm_one]; exact (hQ Q).2⟩
  · obtain ⟨C_G, C_L, _, _, hQ⟩ := hEq heq
    exact ⟨IsBigO.of_bound C_G <| Eventually.of_forall fun Q ↦ by
        rw [Real.norm_of_nonneg (hG0 Q), Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact (hQ Q).1,
      IsBigO.of_bound C_L <| Eventually.of_forall fun Q ↦ by
        rw [Real.norm_of_nonneg (hL0 Q), Real.norm_of_nonneg (sq_nonneg _)]; exact (hQ Q).2⟩
  · obtain ⟨C_G, C_L, _, _, hQ⟩ := hGt hgt
    exact ⟨IsBigO.of_bound C_G <| Eventually.of_forall fun Q ↦ by
        rw [Real.norm_of_nonneg (hG0 Q), Real.norm_of_nonneg (pow_nonneg hκ0 _)]; exact (hQ Q).1,
      IsBigO.of_bound C_L <| Eventually.of_forall fun Q ↦ by
        rw [Real.norm_of_nonneg (hL0 Q), Real.norm_of_nonneg (pow_nonneg hκ0 _)]; exact (hQ Q).2⟩

end CommonLayerSmoothness

end Papers.arxiv_2610_02659

