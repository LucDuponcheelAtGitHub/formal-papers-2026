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
public import Papers.arxiv_2610_02659.FederatedConvergence

import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2610_02659.SingleLayerGradient
import Papers.arxiv_2610_02659.SingleLayerSmoothness

/-!
# Single-Layer Selective SSM Polynomial Envelope Scaling and Rate Corollaries

Single-layer polynomial envelope `M_R`, explicit `(1 - ρ)⁻²` gradient-moment and `(1 - ρ)⁻⁴`
smoothness scaling bounds, and explicit-constant and `Asymptotics.IsBigO` single-layer FedAvg,
FedProx, and one-step distributed learning rate corollaries from
`arXiv:2610.02659v2`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.ssmPolyEnvelope`, `ssmGradScaleFactor`, `ssmSmoothScaleFactor`,
  `singleFedAvgRateConst`, `singleFedProxRateConst`: polynomial envelope `M_R` and
  architecture-only scaling constants independent of parameter envelopes, stability, and steps.
- `Papers.arxiv_2610_02659.ssmGradMomentConst_le_polyEnvelope`,
  `Papers.arxiv_2610_02659.ssmSmoothConst_le_polyEnvelope`: explicit `(1 - ρ)⁻²` and `(1 - ρ)⁻⁴`
  scaling bounds.
- `Papers.arxiv_2610_02659.supp_single_fedavg_convergence_rate`,
  `Papers.arxiv_2610_02659.SingleLayerFedAvgInstance`, `singleFedAvgAvgGradSq`,
  `singleFedAvgRateRHS`, `supp_single_fedavg_isBigOWith`, `supp_single_fedavg_isBigO`,
  `supp_single_fedprox_convergence_rate`, `distributed_learning_rate`: explicit-constant and
  `Asymptotics.IsBigO` single-layer rate corollaries.

## Source correspondence

Formalizes `arXiv:2610.02659v2`:
- `section_files/theoretical_analysis.tex` lines 147–159.
- `appendix.tex` lines 2573–2620 and 2874–2887.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02659

open Asymptotics Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Single-Layer Polynomial Envelope `M_R` and Scaling Constants -/

section SingleLayerScaling

/-- Single-layer polynomial parameter-norm envelope
`M_R = (1 + M_B)(1 + M_C)(1 + M_Δ)(1 + M_Δ + M_A)`. -/
def ssmPolyEnvelope (M_Delta M_B M_C M_A : ℝ) : ℝ :=
  (1 + M_B) * (1 + M_C) * (1 + M_Delta) * (1 + M_Delta + M_A)
theorem ssmPolyEnvelope_def (M_Delta M_B M_C M_A : ℝ) : ssmPolyEnvelope M_Delta M_B M_C M_A =
    (1 + M_B) * (1 + M_C) * (1 + M_Delta) * (1 + M_Delta + M_A) := rfl
theorem one_le_ssmPolyEnvelope {M_Delta M_B M_C M_A : ℝ} (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B)
    (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A) : 1 ≤ ssmPolyEnvelope M_Delta M_B M_C M_A := by
  rw [ssmPolyEnvelope_def]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)) (by linarith)
theorem ssmPolyEnvelope_nonneg {M_Delta M_B M_C M_A : ℝ} (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B)
    (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A) : 0 ≤ ssmPolyEnvelope M_Delta M_B M_C M_A :=
  zero_le_one.trans (one_le_ssmPolyEnvelope hMD hMB hMC hMA)

/-- For any probability vector `p : Fin K → ℝ` (`0 ≤ p k`, `∑ k, p k = 1`), `∑ k, p k ^ 2 ≤ 1`. -/
theorem sum_sq_prob_le_one {K : ℕ} {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k)
    (hp_sum : ∑ k : Fin K, p k = 1) : ∑ k : Fin K, p k ^ 2 ≤ 1 := by
  have hle : ∀ k : Fin K, p k ≤ 1 := fun k ↦
    (Finset.single_le_sum (fun j _ ↦ hp_nn j) (Finset.mem_univ k)).trans_eq hp_sum
  calc ∑ k : Fin K, p k ^ 2 = ∑ k : Fin K, p k * p k := by simp_rw [sq]
    _ ≤ ∑ k : Fin K, p k * 1 := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hle k) (hp_nn k)
    _ = 1 := by simp [hp_sum]

/-- Explicit architecture-only scaling factor for `ssmGradMomentConst`, independent of
`(M_Δ, M_B, M_C, M_A, ρ)` (`appendix.tex:2593`). -/
def ssmGradScaleFactor (N D : ℕ) (L_ell L_x : ℝ) : ℝ :=
  let cKD := L_x + Real.sqrt D * Real.log 2
  let cKW := (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) +
    L_x ^ 2 * Real.sqrt N * cKD + L_x ^ 3 * Real.sqrt D
  L_ell * L_x * (L_x ^ 2 * cKD * Real.sqrt (N * D) + cKW)
/-- Explicit architecture-only scaling factor for `ssmSmoothConst`, independent of
`(M_Δ, M_B, M_C, M_A, ρ)` (`appendix.tex:2593`). -/
def ssmSmoothScaleFactor (N D : ℕ) (L_ell H_ell L_x : ℝ) : ℝ :=
  let cKD := L_x + Real.sqrt D * Real.log 2
  let cKW := (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) +
    L_x ^ 2 * Real.sqrt N * cKD + L_x ^ 3 * Real.sqrt D
  let cG := L_x ^ 2 * cKD * Real.sqrt (N * D) + cKW
  let cH2 := ((cKD + L_x) ^ 2 + 2 * L_x + (1 / 4) * L_x ^ 2) * L_x ^ 2 * cKD *
    Real.sqrt (N * D) + 2 * (cKD + L_x) * cKW + (2 * L_x ^ 3 + (1 / 4) * L_x ^ 4)
  H_ell * L_x ^ 2 * cG ^ 2 + L_ell * L_x * (cH2 + 2 * cKW)
/-- Explicit positive architecture constant for single-layer FedAvg. -/
def singleFedAvgRateConst (N D : ℕ) (L_ell H_ell L_x : ℝ) : ℝ :=
  let gC := ssmGradScaleFactor N D L_ell L_x; let lC := ssmSmoothScaleFactor N D L_ell H_ell L_x
  max 4 (max (4 * lC * gC ^ 2) (max (6 * lC ^ 2 * gC ^ 2) (48 * lC ^ 2 * gC ^ 2)))
/-- Explicit positive architecture constant for single-layer FedProx, independent of `μ`. -/
def singleFedProxRateConst (N D : ℕ) (L_ell H_ell L_x : ℝ) : ℝ :=
  let gC := ssmGradScaleFactor N D L_ell L_x
  let pC := max (ssmSmoothScaleFactor N D L_ell H_ell L_x) 1
  max 3 (max (3 * ssmSmoothScaleFactor N D L_ell H_ell L_x * gC ^ 2) (24 * pC ^ 2 * gC ^ 2))

theorem ssmGradScaleFactor_def (N D : ℕ) (L_ell L_x : ℝ) : ssmGradScaleFactor N D L_ell L_x =
    let cKD := L_x + Real.sqrt D * Real.log 2
    let cKW := (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) +
      L_x ^ 2 * Real.sqrt N * cKD + L_x ^ 3 * Real.sqrt D
    L_ell * L_x * (L_x ^ 2 * cKD * Real.sqrt (N * D) + cKW) := rfl
theorem ssmSmoothScaleFactor_def (N D : ℕ) (L_ell H_ell L_x : ℝ) :
    ssmSmoothScaleFactor N D L_ell H_ell L_x =
      let cKD := L_x + Real.sqrt D * Real.log 2
      let cKW := (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) +
        L_x ^ 2 * Real.sqrt N * cKD + L_x ^ 3 * Real.sqrt D
      let cG := L_x ^ 2 * cKD * Real.sqrt (N * D) + cKW
      let cH2 := ((cKD + L_x) ^ 2 + 2 * L_x + (1 / 4) * L_x ^ 2) * L_x ^ 2 * cKD *
        Real.sqrt (N * D) + 2 * (cKD + L_x) * cKW + (2 * L_x ^ 3 + (1 / 4) * L_x ^ 4)
      H_ell * L_x ^ 2 * cG ^ 2 + L_ell * L_x * (cH2 + 2 * cKW) := rfl
theorem ssmGradScaleFactor_nonneg (N D : ℕ) {L_ell L_x : ℝ} (hLell : 0 ≤ L_ell) (hLx : 0 ≤ L_x) :
    0 ≤ ssmGradScaleFactor N D L_ell L_x := by
  have := Real.log_pos one_lt_two; rw [ssmGradScaleFactor_def]; positivity
theorem ssmSmoothScaleFactor_nonneg (N D : ℕ) {L_ell H_ell L_x : ℝ} (hLell : 0 ≤ L_ell)
    (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x) : 0 ≤ ssmSmoothScaleFactor N D L_ell H_ell L_x := by
  have := Real.log_pos one_lt_two; rw [ssmSmoothScaleFactor_def]; positivity
theorem singleFedAvgRateConst_pos (N D : ℕ) (L_ell H_ell L_x : ℝ) :
    0 < singleFedAvgRateConst N D L_ell H_ell L_x := by
  rw [singleFedAvgRateConst]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
theorem singleFedProxRateConst_pos (N D : ℕ) (L_ell H_ell L_x : ℝ) :
    0 < singleFedProxRateConst N D L_ell H_ell L_x := by
  rw [singleFedProxRateConst]; exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private theorem inv_sub_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {k m : ℕ} (hkm : k ≤ m) :
    1 / (1 - ρ) ^ k ≤ 1 / (1 - ρ) ^ m := by
  have h1ρ := sub_pos.mpr hρ1; have hinv : 1 ≤ (1 - ρ)⁻¹ := (one_le_inv₀ h1ρ).mpr (by linarith)
  simpa only [one_div, inv_pow] using pow_le_pow_right₀ hinv hkm
private theorem envMKDelta_nonneg_loc (D : ℕ) {M_Delta L_x : ℝ}
    (hMD : 0 ≤ M_Delta) (hLx : 0 ≤ L_x) : 0 ≤ envMKDelta D M_Delta L_x := by
  have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
private theorem envMKDelta_le_cKD (D : ℕ) {M_Delta L_x : ℝ} (hMD : 0 ≤ M_Delta) (hLx : 0 ≤ L_x) :
    envMKDelta D M_Delta L_x ≤ (L_x + Real.sqrt D * Real.log 2) * (1 + M_Delta) := by
  have := (Real.log_pos one_lt_two).le; rw [envMKDelta_def]
  nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg D) this) hMD]
private theorem envMKB_le_cKB (M_B L_x : ℝ) :
    0 ≤ M_B → 0 ≤ L_x → envMKB M_B L_x ≤ L_x ^ 2 * (1 + M_B) := by
  intro _ _; rw [envMKB_def]; nlinarith [sq_nonneg L_x]
private theorem envHR_le_poly (N D : ℕ) {M_Delta M_B L_x ρ : ℝ} (hMD : 0 ≤ M_Delta)
    (hMB : 0 ≤ M_B) (hLx : 0 ≤ L_x) (hρ1 : ρ < 1) : envHR N D M_Delta M_B L_x ρ ≤
      L_x ^ 2 * (L_x + Real.sqrt D * Real.log 2) * Real.sqrt (N * D) *
        ((1 + M_B) * (1 + M_Delta) / (1 - ρ)) := by
  have h1ρ := sub_pos.mpr hρ1; have hKD := envMKDelta_le_cKD D hMD hLx
  have hKB := envMKB_le_cKB M_B L_x hMB hLx; have hKD0 := envMKDelta_nonneg_loc D hMD hLx
  have hKB0 : 0 ≤ envMKB M_B L_x := by rw [envMKB_def]; positivity
  rw [envHR_def]; calc _ ≤ (L_x ^ 2 * (1 + M_B)) * ((L_x + Real.sqrt D * Real.log 2) *
      (1 + M_Delta)) * Real.sqrt (N * D) / (1 - ρ) := by gcongr
    _ = _ := by ring

private theorem envJR_le_poly (N D : ℕ) {M_Delta M_B M_A L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMA : 0 ≤ M_A) (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let cKD := L_x + Real.sqrt D * Real.log 2
    let cKW := (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) +
      L_x ^ 2 * Real.sqrt N * cKD + L_x ^ 3 * Real.sqrt D
    envJR N D M_Delta M_B M_A L_x ρ ≤
      cKW * ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ) ^ 2) := by
  intro cKD cKW
  have hcKD0 : 0 ≤ cKD := by have := Real.log_pos one_lt_two; positivity
  have h1ρ := sub_pos.mpr hρ1; have hKD := envMKDelta_le_cKD D hMD hLx
  have hKB := envMKB_le_cKB M_B L_x hMB hLx; have hKD0 := envMKDelta_nonneg_loc D hMD hLx
  have hKB0 : 0 ≤ envMKB M_B L_x := by rw [envMKB_def]; positivity
  have hA_term : envMKDelta D M_Delta L_x + Real.sqrt D * M_A * L_x ≤
      (cKD + Real.sqrt D * L_x) * (1 + M_Delta + M_A) := by
    have h1 := hKD.trans (mul_le_mul_of_nonneg_left (by linarith : 1 + M_Delta ≤ 1 + M_Delta + M_A)
      hcKD0)
    have h2 : Real.sqrt D * M_A * L_x ≤ Real.sqrt D * L_x * (1 + M_Delta + M_A) := by
      have hsq : 0 ≤ Real.sqrt D * L_x := by positivity
      calc Real.sqrt D * M_A * L_x = Real.sqrt D * L_x * M_A := by ring
        _ ≤ Real.sqrt D * L_x * (1 + M_Delta + M_A) :=
          mul_le_mul_of_nonneg_left (by linarith) hsq
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hρ_le : ρ / (1 - ρ) ≤ 1 / (1 - ρ) := div_le_div_of_nonneg_right hρ1.le h1ρ.le
  have h1_le : 1 ≤ 1 / (1 - ρ) := by
    simpa using inv_sub_pow_le hρ0 hρ1 (k := 0) (m := 1) (by decide)
  have h1M1 : 1 + M_Delta ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ) := by
    have h12 : 1 + M_Delta ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) := by
      calc 1 + M_Delta = 1 * (1 + M_Delta) * 1 := by ring
        _ ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) := by gcongr <;> linarith
    calc 1 + M_Delta ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) * 1 := by linarith
      _ ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) * (1 / (1 - ρ)) := by gcongr
      _ = _ := by ring
  have h1M2 : 1 + M_B ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ) := by
    have h12 : 1 + M_B ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) := by
      calc 1 + M_B = (1 + M_B) * 1 * 1 := by ring
        _ ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) := by gcongr <;> linarith
    calc 1 + M_B ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) * 1 := by linarith
      _ ≤ (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) * (1 / (1 - ρ)) := by gcongr
      _ = _ := by ring
  have hMKW : envMKW N D M_Delta M_B M_A L_x ρ ≤
      cKW * ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ)) := by
    have ht1 : (N : ℝ) * (D : ℝ) * envMKB M_B L_x * envMKDelta D M_Delta L_x *
          (envMKDelta D M_Delta L_x + Real.sqrt D * M_A * L_x) * (ρ / (1 - ρ)) ≤
        (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) *
          ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ)) := by
      have h0 : 0 ≤ envMKDelta D M_Delta L_x + Real.sqrt D * M_A * L_x := by positivity
      calc _ ≤ (N : ℝ) * (D : ℝ) * (L_x ^ 2 * (1 + M_B)) * (cKD * (1 + M_Delta)) *
            ((cKD + Real.sqrt D * L_x) * (1 + M_Delta + M_A)) * (1 / (1 - ρ)) := by gcongr
        _ = _ := by ring
    have ht2 : L_x ^ 2 * Real.sqrt N * envMKDelta D M_Delta L_x ≤
        L_x ^ 2 * Real.sqrt N * cKD *
          ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ)) := by
      calc L_x ^ 2 * Real.sqrt N * envMKDelta D M_Delta L_x
          ≤ L_x ^ 2 * Real.sqrt N * (cKD * (1 + M_Delta)) := by gcongr
        _ ≤ L_x ^ 2 * Real.sqrt N * cKD *
            ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ)) := by
          rw [mul_assoc (L_x ^ 2 * Real.sqrt N) cKD]; gcongr
    have ht3 : L_x * Real.sqrt D * envMKB M_B L_x ≤
        L_x ^ 3 * Real.sqrt D * ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ)) := by
      calc L_x * Real.sqrt D * envMKB M_B L_x
          ≤ L_x * Real.sqrt D * (L_x ^ 2 * (1 + M_B)) := by gcongr
        _ = L_x ^ 3 * Real.sqrt D * (1 + M_B) := by ring
        _ ≤ L_x ^ 3 * Real.sqrt D *
            ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ)) := by gcongr
    rw [envMKW_def]; exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp [cKW]; ring)
  rw [envJR_def]; refine (div_le_div_of_nonneg_right hMKW h1ρ.le).trans_eq ?_
  field_simp [h1ρ.ne']

/-- Polynomial-envelope and `(1 - ρ)⁻²` upper bound on `ssmGradMomentConst`
(`appendix.tex:2593`). -/
theorem ssmGradMomentConst_le_polyEnvelope (N D : ℕ) {M_Delta M_B M_C M_A L_ell L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A)
    (hLell : 0 ≤ L_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ ≤
      ssmGradScaleFactor N D L_ell L_x * (ssmPolyEnvelope M_Delta M_B M_C M_A / (1 - ρ) ^ 2) := by
  set cKD := L_x + Real.sqrt D * Real.log 2
  set cKW := (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) +
    L_x ^ 2 * Real.sqrt N * cKD + L_x ^ 3 * Real.sqrt D
  have hcKD0 : 0 ≤ cKD := by have := Real.log_pos one_lt_two; positivity
  have hcKW0 : 0 ≤ cKW := by positivity
  have h1ρ := sub_pos.mpr hρ1
  have h12 := inv_sub_pow_le hρ0 hρ1 (k := 1) (m := 2) (by decide)
  have hHR : envHR N D M_Delta M_B L_x ρ ≤ L_x ^ 2 * cKD * Real.sqrt (N * D) *
      (ssmPolyEnvelope M_Delta M_B M_C M_A / (1 - ρ) ^ 2) := by
    have hpoly : (1 + M_B) * (1 + M_Delta) / (1 - ρ) ≤
        ssmPolyEnvelope M_Delta M_B M_C M_A / (1 - ρ) ^ 2 := by
      have hnum : (1 + M_B) * (1 + M_Delta) ≤ ssmPolyEnvelope M_Delta M_B M_C M_A := by
        rw [ssmPolyEnvelope_def]
        calc (1 + M_B) * (1 + M_Delta) = (1 + M_B) * 1 * (1 + M_Delta) * 1 := by ring
          _ ≤ (1 + M_B) * (1 + M_C) * (1 + M_Delta) * (1 + M_Delta + M_A) := by
            gcongr <;> linarith
      calc (1 + M_B) * (1 + M_Delta) / (1 - ρ)
          = (1 + M_B) * (1 + M_Delta) * (1 / (1 - ρ) ^ 1) := by ring
        _ ≤ ssmPolyEnvelope M_Delta M_B M_C M_A * (1 / (1 - ρ) ^ 2) :=
          mul_le_mul hnum h12 (div_nonneg zero_le_one (pow_nonneg h1ρ.le 1))
            (ssmPolyEnvelope_nonneg hMD hMB hMC hMA)
        _ = _ := by ring
    exact (envHR_le_poly N D hMD hMB hLx hρ1).trans (by dsimp [cKD]; gcongr)
  have hJR : M_C * envJR N D M_Delta M_B M_A L_x ρ ≤
      cKW * (ssmPolyEnvelope M_Delta M_B M_C M_A / (1 - ρ) ^ 2) := by
    have h0 : 0 ≤ envJR N D M_Delta M_B M_A L_x ρ := by
      have := Real.log_pos one_lt_two
      rw [envJR_def, envMKW_def, envMKDelta_def, envMKB_def]; positivity
    have h1 := mul_le_mul (by linarith : M_C ≤ 1 + M_C)
      (envJR_le_poly N D hMD hMB hMA hLx hρ0 hρ1) h0 (by linarith)
    refine h1.trans_eq ?_; dsimp [cKD, cKW]; rw [ssmPolyEnvelope_def]; ring
  rw [ssmGradMomentConst_def, ssmGradScaleFactor_def]
  exact (mul_le_mul_of_nonneg_left (add_le_add hHR hJR) (by positivity)).trans_eq
    (by dsimp [cKD, cKW]; ring)

private theorem envMH2R_le_poly (N D : ℕ) {M_Delta M_B M_C M_A L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A) (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let cKD := L_x + Real.sqrt D * Real.log 2
    let cKW := (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) +
      L_x ^ 2 * Real.sqrt N * cKD + L_x ^ 3 * Real.sqrt D
    let cH2 := ((cKD + L_x) ^ 2 + 2 * L_x + (1 / 4) * L_x ^ 2) * L_x ^ 2 * cKD *
      Real.sqrt (N * D) + 2 * (cKD + L_x) * cKW + (2 * L_x ^ 3 + (1 / 4) * L_x ^ 4)
    envMH2R N D M_Delta M_B M_A L_x ρ ≤ cH2 * ((1 + M_B) ^ 2 * (1 + M_C) * (1 + M_Delta) ^ 2 *
      (1 + M_Delta + M_A) ^ 2 / (1 - ρ) ^ 4) := by
  intro cKD cKW cH2
  have hcKD0 : 0 ≤ cKD := by have := Real.log_pos one_lt_two; positivity
  have hcKW0 : 0 ≤ cKW := by positivity
  have h1ρ := sub_pos.mpr hρ1; have hKD := envMKDelta_le_cKD D hMD hLx
  have hSum : envMKDelta D M_Delta L_x + M_A * L_x ≤ (cKD + L_x) * (1 + M_Delta + M_A) := by
    have h1 := hKD.trans (mul_le_mul_of_nonneg_left (by linarith : 1 + M_Delta ≤ 1 + M_Delta + M_A)
      hcKD0)
    have h2 : M_A * L_x ≤ L_x * (1 + M_Delta + M_A) := by
      calc M_A * L_x = L_x * M_A := by ring
        _ ≤ L_x * (1 + M_Delta + M_A) := mul_le_mul_of_nonneg_left (by linarith) hLx
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hSum0 : 0 ≤ envMKDelta D M_Delta L_x + M_A * L_x := by
    have := envMKDelta_nonneg_loc D hMD hLx; positivity
  have hMA1 : envMA1R D M_Delta M_A L_x ρ ≤ (cKD + L_x) * (1 + M_Delta + M_A) := by
    rw [envMA1R_def]
    exact (mul_le_mul hρ1.le hSum hSum0 zero_le_one).trans_eq (one_mul _)
  have hMA2 : envMA2R D M_Delta M_A L_x ρ ≤
      ((cKD + L_x) ^ 2 + 2 * L_x + (1 / 4) * L_x ^ 2) * (1 + M_Delta + M_A) ^ 2 := by
    have h1M : 1 ≤ 1 + M_Delta + M_A := by linarith
    have h1Msq : 1 ≤ (1 + M_Delta + M_A) ^ 2 := one_le_pow₀ h1M
    have hMA_sq : M_A ≤ (1 + M_Delta + M_A) ^ 2 :=
      (by linarith : M_A ≤ 1 + M_Delta + M_A).trans (le_self_pow₀ h1M (by decide))
    have hsq := pow_le_pow_left₀ hSum0 hSum 2
    rw [mul_pow] at hsq
    have h2L : 2 * L_x ≤ 2 * L_x * (1 + M_Delta + M_A) ^ 2 := le_mul_of_one_le_right (by positivity)
      h1Msq
    have h4L : (1 / 4) * M_A * L_x ^ 2 ≤ (1 / 4) * L_x ^ 2 * (1 + M_Delta + M_A) ^ 2 := by
      calc (1 / 4) * M_A * L_x ^ 2 = (1 / 4) * L_x ^ 2 * M_A := by ring
        _ ≤ (1 / 4) * L_x ^ 2 * (1 + M_Delta + M_A) ^ 2 :=
          mul_le_mul_of_nonneg_left hMA_sq (by positivity)
    rw [envMA2R_def]
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hsq h2L) h4L) hρ0).trans ?_
    exact (mul_le_of_le_one_left (by positivity) hρ1.le).trans_eq (by ring)
  have hMB2 : envMB2R M_B L_x ≤ (2 * L_x ^ 3 + (1 / 4) * L_x ^ 4) * (1 + M_B) := by
    have h1B : 1 ≤ 1 + M_B := by linarith
    rw [envMB2R_def]
    calc 2 * L_x ^ 3 + (1 / 4) * M_B * L_x ^ 4
        ≤ 2 * L_x ^ 3 * (1 + M_B) + (1 / 4) * L_x ^ 4 * (1 + M_B) :=
          add_le_add (le_mul_of_one_le_right (by positivity) h1B) (by
            have : (0 : ℝ) ≤ (1 / 4) * L_x ^ 4 := by positivity
            calc (1 / 4) * M_B * L_x ^ 4 = (1 / 4) * L_x ^ 4 * M_B := by ring
              _ ≤ (1 / 4) * L_x ^ 4 * (1 + M_B) := mul_le_mul_of_nonneg_left (by linarith) this)
      _ = _ := by ring
  set poly := (1 + M_B) ^ 2 * (1 + M_C) * (1 + M_Delta) ^ 2 * (1 + M_Delta + M_A) ^ 2
  have hB1 : 1 + M_B ≤ (1 + M_B) ^ 2 := le_self_pow₀ (by linarith) (by decide)
  have hD1 : 1 + M_Delta ≤ (1 + M_Delta) ^ 2 := le_self_pow₀ (by linarith) (by decide)
  have hC1 : 1 ≤ 1 + M_C := by linarith
  have h12 := inv_sub_pow_le hρ0 hρ1 (k := 2) (m := 4) (by decide)
  have h13 := inv_sub_pow_le hρ0 hρ1 (k := 3) (m := 4) (by decide)
  have h11 := inv_sub_pow_le hρ0 hρ1 (k := 1) (m := 4) (by decide)
  have hHR0 : 0 ≤ envHR N D M_Delta M_B L_x ρ := by
    have := envMKDelta_nonneg_loc D hMD hLx; rw [envHR_def, envMKB_def]; positivity
  have hJR0 : 0 ≤ envJR N D M_Delta M_B M_A L_x ρ := by
    have := Real.log_pos one_lt_two; rw [envJR_def, envMKW_def, envMKDelta_def, envMKB_def]
    positivity
  have hMA10 : 0 ≤ envMA1R D M_Delta M_A L_x ρ := by rw [envMA1R_def]; positivity
  have hMA20 : 0 ≤ envMA2R D M_Delta M_A L_x ρ := by rw [envMA2R_def]; positivity
  have hpoly0 : 0 ≤ poly := by
    have : 0 ≤ 1 + M_B := by linarith
    have : 0 ≤ 1 + M_C := by linarith
    have : 0 ≤ 1 + M_Delta := by linarith
    have : 0 ≤ 1 + M_Delta + M_A := by linarith
    dsimp [poly]; positivity
  have hnum_mid : (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) ^ 2 ≤ poly := by
    have h1B0 : 0 ≤ 1 + M_B := by linarith
    have h1D0 : 0 ≤ 1 + M_Delta := by linarith
    have h1DA0 : 0 ≤ (1 + M_Delta + M_A) ^ 2 := sq_nonneg _
    have hBD : (1 + M_B) * (1 + M_Delta) ≤ (1 + M_B) ^ 2 * (1 + M_Delta) ^ 2 :=
      mul_le_mul hB1 hD1 h1D0 (sq_nonneg _)
    have hBDA : (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) ^ 2 ≤
        (1 + M_B) ^ 2 * (1 + M_Delta) ^ 2 * (1 + M_Delta + M_A) ^ 2 :=
      mul_le_mul_of_nonneg_right hBD h1DA0
    refine hBDA.trans ((le_mul_of_one_le_right (by positivity) hC1).trans_eq ?_)
    dsimp [poly]; ring
  have ht1 : envMA2R D M_Delta M_A L_x ρ * envHR N D M_Delta M_B L_x ρ / (1 - ρ) ≤
      (((cKD + L_x) ^ 2 + 2 * L_x + (1 / 4) * L_x ^ 2) * L_x ^ 2 * cKD * Real.sqrt (N * D)) *
        (poly / (1 - ρ) ^ 4) := by
    have hmul := mul_le_mul hMA2 (envHR_le_poly N D hMD hMB hLx hρ1) hHR0 (by positivity)
    have hdiv : envMA2R D M_Delta M_A L_x ρ * envHR N D M_Delta M_B L_x ρ / (1 - ρ) ≤
        (((cKD + L_x) ^ 2 + 2 * L_x + (1 / 4) * L_x ^ 2) * L_x ^ 2 * cKD * Real.sqrt (N * D)) *
          ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) ^ 2 / (1 - ρ) ^ 2) := by
      refine (div_le_div_of_nonneg_right hmul h1ρ.le).trans_eq ?_
      field_simp [h1ρ.ne']; dsimp [cKD]; ring
    have hden : (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) ^ 2 / (1 - ρ) ^ 2 ≤
        poly / (1 - ρ) ^ 4 := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div poly]
      exact mul_le_mul hnum_mid h12 (div_nonneg zero_le_one (pow_nonneg h1ρ.le 2)) hpoly0
    have hcoef0 : 0 ≤ ((cKD + L_x) ^ 2 + 2 * L_x + (1 / 4) * L_x ^ 2) *
        L_x ^ 2 * cKD * Real.sqrt (N * D) := by positivity
    exact hdiv.trans (mul_le_mul_of_nonneg_left hden hcoef0)
  have ht2 : 2 * envMA1R D M_Delta M_A L_x ρ * envJR N D M_Delta M_B M_A L_x ρ / (1 - ρ) ≤
      (2 * (cKD + L_x) * cKW) * (poly / (1 - ρ) ^ 4) := by
    have hmul := mul_le_mul hMA1 (envJR_le_poly N D hMD hMB hMA hLx hρ0 hρ1) hJR0 (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul zero_le_two
    rw [← mul_assoc 2] at hmul2
    have hdiv : 2 * envMA1R D M_Delta M_A L_x ρ * envJR N D M_Delta M_B M_A L_x ρ / (1 - ρ) ≤
        (2 * (cKD + L_x) * cKW) *
          ((1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) ^ 2 / (1 - ρ) ^ 3) := by
      refine (div_le_div_of_nonneg_right hmul2 h1ρ.le).trans_eq ?_
      field_simp [h1ρ.ne']; dsimp [cKD, cKW]; ring
    have hden : (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) ^ 2 / (1 - ρ) ^ 3 ≤
        poly / (1 - ρ) ^ 4 := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div poly]
      exact mul_le_mul hnum_mid h13 (div_nonneg zero_le_one (pow_nonneg h1ρ.le 3)) hpoly0
    exact hdiv.trans (mul_le_mul_of_nonneg_left hden (by positivity))
  have ht3 : envMB2R M_B L_x / (1 - ρ) ≤
      (2 * L_x ^ 3 + (1 / 4) * L_x ^ 4) * (poly / (1 - ρ) ^ 4) := by
    have hdiv := (div_le_div_of_nonneg_right hMB2 h1ρ.le).trans_eq (by ring :
      (2 * L_x ^ 3 + (1 / 4) * L_x ^ 4) * (1 + M_B) / (1 - ρ) =
        (2 * L_x ^ 3 + (1 / 4) * L_x ^ 4) * ((1 + M_B) / (1 - ρ)))
    have hnum : 1 + M_B ≤ poly := by
      have h1 : 1 + M_B ≤ (1 + M_B) ^ 2 := hB1
      have h2 : (1 : ℝ) ≤ (1 + M_C) * (1 + M_Delta) ^ 2 * (1 + M_Delta + M_A) ^ 2 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ (by linarith)))
          (one_le_pow₀ (by linarith))
      calc 1 + M_B ≤ (1 + M_B) ^ 2 := h1
        _ ≤ (1 + M_B) ^ 2 * ((1 + M_C) * (1 + M_Delta) ^ 2 * (1 + M_Delta + M_A) ^ 2) :=
          le_mul_of_one_le_right (sq_nonneg _) h2
        _ = poly := by dsimp [poly]; ring
    have hden : (1 + M_B) / (1 - ρ) ≤ poly / (1 - ρ) ^ 4 := by
      rw [div_eq_mul_one_div, show 1 / (1 - ρ) = 1 / (1 - ρ) ^ 1 by ring, div_eq_mul_one_div poly]
      exact mul_le_mul hnum h11 (div_nonneg zero_le_one (pow_nonneg h1ρ.le 1)) hpoly0
    have hcoef0 : 0 ≤ 2 * L_x ^ 3 + (1 / 4) * L_x ^ 4 := by positivity
    exact hdiv.trans (mul_le_mul_of_nonneg_left hden hcoef0)
  rw [envMH2R_def, add_div, add_div]
  exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp [cH2]; ring)

/-- Polynomial-envelope and `(1 - ρ)⁻⁴` upper bound on `ssmSmoothConst` (`appendix.tex:2593`). -/
theorem ssmSmoothConst_le_polyEnvelope (N D : ℕ) {M_Delta M_B M_C M_A L_ell H_ell L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ ≤
      ssmSmoothScaleFactor N D L_ell H_ell L_x *
        (ssmPolyEnvelope M_Delta M_B M_C M_A ^ 2 / (1 - ρ) ^ 4) := by
  set cKD := L_x + Real.sqrt D * Real.log 2
  set cKW := (N : ℝ) * (D : ℝ) * L_x ^ 2 * cKD * (cKD + Real.sqrt D * L_x) +
    L_x ^ 2 * Real.sqrt N * cKD + L_x ^ 3 * Real.sqrt D
  set cG := L_x ^ 2 * cKD * Real.sqrt (N * D) + cKW
  set cH2 := ((cKD + L_x) ^ 2 + 2 * L_x + (1 / 4) * L_x ^ 2) * L_x ^ 2 * cKD *
    Real.sqrt (N * D) + 2 * (cKD + L_x) * cKW + (2 * L_x ^ 3 + (1 / 4) * L_x ^ 4)
  have hcKD0 : 0 ≤ cKD := by have := Real.log_pos one_lt_two; positivity
  have hcKW0 : 0 ≤ cKW := by positivity
  have hcG0 : 0 ≤ cG := by positivity
  have h1ρ := sub_pos.mpr hρ1; have hM_R := one_le_ssmPolyEnvelope hMD hMB hMC hMA
  have h12 := inv_sub_pow_le hρ0 hρ1 (k := 1) (m := 2) (by decide)
  have h24 := inv_sub_pow_le hρ0 hρ1 (k := 2) (m := 4) (by decide)
  have hHR0 : 0 ≤ envHR N D M_Delta M_B L_x ρ := by
    have := envMKDelta_nonneg_loc D hMD hLx; rw [envHR_def, envMKB_def]; positivity
  have hJR0 : 0 ≤ envJR N D M_Delta M_B M_A L_x ρ := by
    have := Real.log_pos one_lt_two; rw [envJR_def, envMKW_def, envMKDelta_def, envMKB_def]
    positivity
  have hGpart : envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ ≤
      cG * (ssmPolyEnvelope M_Delta M_B M_C M_A / (1 - ρ) ^ 2) := by
    have hHR : envHR N D M_Delta M_B L_x ρ ≤ L_x ^ 2 * cKD * Real.sqrt (N * D) *
        (ssmPolyEnvelope M_Delta M_B M_C M_A / (1 - ρ) ^ 2) := by
      have hnum : (1 + M_B) * (1 + M_Delta) ≤ ssmPolyEnvelope M_Delta M_B M_C M_A := by
        rw [ssmPolyEnvelope_def]
        calc (1 + M_B) * (1 + M_Delta) = (1 + M_B) * 1 * (1 + M_Delta) * 1 := by ring
          _ ≤ (1 + M_B) * (1 + M_C) * (1 + M_Delta) * (1 + M_Delta + M_A) := by
            gcongr <;> linarith
      have hden : (1 + M_B) * (1 + M_Delta) / (1 - ρ) ≤
          ssmPolyEnvelope M_Delta M_B M_C M_A / (1 - ρ) ^ 2 := by
        rw [div_eq_mul_one_div, show 1 / (1 - ρ) = 1 / (1 - ρ) ^ 1 by ring,
          div_eq_mul_one_div (ssmPolyEnvelope _ _ _ _)]
        exact mul_le_mul hnum h12 (by positivity) (by positivity)
      exact (envHR_le_poly N D hMD hMB hLx hρ1).trans
        (mul_le_mul_of_nonneg_left hden (by positivity))
    have hJR : M_C * envJR N D M_Delta M_B M_A L_x ρ ≤
        cKW * (ssmPolyEnvelope M_Delta M_B M_C M_A / (1 - ρ) ^ 2) := by
      have h1 := mul_le_mul (by linarith : M_C ≤ 1 + M_C)
        (envJR_le_poly N D hMD hMB hMA hLx hρ0 hρ1) hJR0 (by linarith)
      refine h1.trans_eq ?_; dsimp [cKD, cKW]; rw [ssmPolyEnvelope_def]; ring
    exact (add_le_add hHR hJR).trans_eq (by dsimp [cG]; ring)
  have ht1 : H_ell * L_x ^ 2 *
        (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) ^ 2 ≤
      H_ell * L_x ^ 2 * cG ^ 2 * (ssmPolyEnvelope M_Delta M_B M_C M_A ^ 2 / (1 - ρ) ^ 4) := by
    have hsq := pow_le_pow_left₀ (by positivity) hGpart 2
    refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
    field_simp [h1ρ.ne']
  have hMH20 : 0 ≤ envMH2R N D M_Delta M_B M_A L_x ρ := by
    have := Real.log_pos one_lt_two; rw [envMH2R_def, envMA2R_def, envMA1R_def, envMB2R_def,
      envHR_def, envJR_def, envMKW_def, envMKDelta_def, envMKB_def]; positivity
  have hCMH2 : M_C * envMH2R N D M_Delta M_B M_A L_x ρ ≤
      cH2 * (ssmPolyEnvelope M_Delta M_B M_C M_A ^ 2 / (1 - ρ) ^ 4) := by
    have h1 := mul_le_mul (by linarith : M_C ≤ 1 + M_C)
      (envMH2R_le_poly N D hMD hMB hMC hMA hLx hρ0 hρ1) hMH20 (by linarith)
    refine h1.trans_eq ?_; dsimp only [cH2, cKW, cKD]
    rw [mul_left_comm, ssmPolyEnvelope_def]; congr 1; ring
  have h2JR : 2 * envJR N D M_Delta M_B M_A L_x ρ ≤
      (2 * cKW) * (ssmPolyEnvelope M_Delta M_B M_C M_A ^ 2 / (1 - ρ) ^ 4) := by
    have hJ := envJR_le_poly N D hMD hMB hMA hLx hρ0 hρ1
    have hpoly : (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) ≤
        ssmPolyEnvelope M_Delta M_B M_C M_A ^ 2 := by
      have h1 : (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) ≤
          ssmPolyEnvelope M_Delta M_B M_C M_A := by
        rw [ssmPolyEnvelope_def]
        calc (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A)
            = (1 + M_B) * 1 * (1 + M_Delta) * (1 + M_Delta + M_A) := by ring
          _ ≤ (1 + M_B) * (1 + M_C) * (1 + M_Delta) * (1 + M_Delta + M_A) := by
            gcongr; linarith
      exact h1.trans (le_self_pow₀ hM_R (by decide))
    have hden : (1 + M_B) * (1 + M_Delta) * (1 + M_Delta + M_A) / (1 - ρ) ^ 2 ≤
        ssmPolyEnvelope M_Delta M_B M_C M_A ^ 2 / (1 - ρ) ^ 4 := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div (ssmPolyEnvelope _ _ _ _ ^ 2)]
      exact mul_le_mul hpoly h24 (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left hden (by positivity)))
      zero_le_two).trans_eq ?_
    rw [← mul_assoc]
  have hSum2 : M_C * envMH2R N D M_Delta M_B M_A L_x ρ + 2 * envJR N D M_Delta M_B M_A L_x ρ ≤
      (cH2 + 2 * cKW) * (ssmPolyEnvelope M_Delta M_B M_C M_A ^ 2 / (1 - ρ) ^ 4) :=
    (add_le_add hCMH2 h2JR).trans_eq (add_mul _ _ _).symm
  have ht2 : L_ell * L_x *
        (M_C * envMH2R N D M_Delta M_B M_A L_x ρ + 2 * envJR N D M_Delta M_B M_A L_x ρ) ≤
      L_ell * L_x * (cH2 + 2 * cKW) *
        (ssmPolyEnvelope M_Delta M_B M_C M_A ^ 2 / (1 - ρ) ^ 4) :=
    (mul_le_mul_of_nonneg_left hSum2 (mul_nonneg hLell hLx)).trans_eq (mul_assoc _ _ _).symm
  rw [ssmSmoothConst_def, ssmSmoothScaleFactor_def]
  exact (add_le_add ht1 ht2).trans_eq (add_mul _ _ _).symm
/-! ### Single-Layer FedAvg, FedProx, and One-Step Rate Corollaries -/

private theorem rate_sum_comb {a b c d C c1 c2 c3 c4 x1 x2 x3 x4 : ℝ}
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (hc1 : c1 ≤ C) (hc2 : c2 ≤ C) (hc3 : c3 ≤ C) (hc4 : c4 ≤ C)
    (ha : a ≤ c1 * x1) (hb : b ≤ c2 * x2) (hc : c ≤ c3 * x3) (hd : d ≤ c4 * x4) :
    a + b + c + d ≤ C * (x1 + x2 + x3 + x4) := by
  have h1 := ha.trans (mul_le_mul_of_nonneg_right hc1 hx1)
  have h2 := hb.trans (mul_le_mul_of_nonneg_right hc2 hx2)
  have h3 := hc.trans (mul_le_mul_of_nonneg_right hc3 hx3)
  have h4 := hd.trans (mul_le_mul_of_nonneg_right hc4 hx4)
  linarith

private theorem env_nonneg_of_fedavg {N D T E K Ξ : ℕ} {p : Fin K → ℝ}
    {P : Fin K → Measure (SeqPair D)} {Z : Set (SeqPair D)}
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ}
    {W0 : SSMWeights N D} {η R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hT : 1 ≤ T) (hR : 0 < R) (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedAvgLocal p (ssmSeqLoss ell) η W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R)))
    [∀ k, IsProbabilityMeasure (P k)] :
    0 ≤ M_Delta ∧ 0 ≤ M_B ∧ 0 ≤ M_C ∧ 0 ≤ M_A ∧ 0 ≤ L_ell ∧ 0 ≤ H_ell ∧ 0 ≤ L_x := by
  have _ := isProbabilityMeasure_trajectoryMeasure T E Ξ P
  obtain ⟨ω₀, hω₀⟩ := hTraj.exists
  rcases hω₀ ⟨0, hT⟩ with ⟨_, _, hMD, hMB, hMC, hMA, hLoss, _⟩
  set W_r := fedAvgGlobal p (ssmSeqLoss ell) η W0 ω₀ 0
  rcases hLoss W_r (mem_localNeighborhood_iff.mpr (by simp [hR.le])) with ⟨hL, hH, _, _⟩
  exact ⟨by linarith [Matrix.l2OpNorm_nonneg (wDelta W_r)],
    by linarith [Matrix.l2OpNorm_nonneg (wB W_r)], by linarith [Matrix.l2OpNorm_nonneg (wC W_r)],
    by linarith [norm_nonneg (vecA W_r)], hL.le, hH.le, hIn.1.le⟩

/-- Single-layer FedAvg convergence rate in terms of `M_R` and `(1 - ρ)⁻¹`, with explicit
architecture constant `singleFedAvgRateConst N D L_ℓ H_ℓ L_x` independent of
`(M_Δ, M_B, M_C, M_A, ρ, η, E, T, Ξ, K)`. -/
theorem supp_single_fedavg_convergence_rate {N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ}
    {W0 : SSMWeights N D} {f_star η R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ)
    (hf_low : ∀ W : SSMWeights N D, f_star ≤ federatedGlobalObj p L_client W)
    (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedAvgLocal p (ssmSeqLoss ell) η W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R)))
    (hη_step1 : η * (E : ℝ) *
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ≤ 1 / 2)
    (hη_step2 : 12 * η ^ 2 *
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ^ 2 *
      (E : ℝ) * ((E : ℝ) - 1) ≤ 1) :
    let ρ := Real.exp (-γ * δ); let M_R := ssmPolyEnvelope M_Delta M_B M_C M_A
    let C := singleFedAvgRateConst N D L_ell H_ell L_x
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω,
      ‖∇ (federatedGlobalObj p L_client) (fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure T E Ξ P ≤
      C * ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
        η * M_R ^ 4 / ((Ξ : ℝ) * (1 - ρ) ^ 8) +
        η ^ 2 * M_R ^ 6 * ((E : ℝ) - 1) / (1 - ρ) ^ 12 *
          (1 / (Ξ : ℝ) + (E : ℝ) * heterogeneityTV p P)) := by
  intro ρ M_R C
  obtain ⟨hMD, hMB, hMC, hMA, hLell, hHell, hLx⟩ := env_nonneg_of_fedavg hT hR hIn hTraj
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hconv := (fedavg_ssm_convergence hp_nn hp_sum hZ hT hE hΞ hη hR hγ hδ hf_low hIn hTraj
    hη_step1 hη_step2).2
  set L_ssm := ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ
  set G_ssm := ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ
  set gC := ssmGradScaleFactor N D L_ell L_x; set lC := ssmSmoothScaleFactor N D L_ell H_ell L_x
  have hG0 := ssmGradMomentConst_nonneg N D hMD hMB hMC hMA hLell hLx hρ0 hρ1
  have hL0 := ssmSmoothConst_nonneg N D hMD hMB hMC hMA hLell hHell hLx hρ0 hρ1
  have hgC0 := ssmGradScaleFactor_nonneg N D hLell hLx
  have hlC0 := ssmSmoothScaleFactor_nonneg N D hLell hHell hLx
  have hM0 := ssmPolyEnvelope_nonneg hMD hMB hMC hMA
  have hG_le := ssmGradMomentConst_le_polyEnvelope N D hMD hMB hMC hMA hLell hLx hρ0 hρ1
  have hL_le := ssmSmoothConst_le_polyEnvelope N D hMD hMB hMC hMA hLell hHell hLx hρ0 hρ1
  have hP2 := sum_sq_prob_le_one hp_nn hp_sum
  have hE1 : 0 ≤ (E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ E from Nat.one_le_cast.mpr hE]
  have hHTV : 0 ≤ heterogeneityTV p P :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg _)
  have hF0 : 0 ≤ federatedGlobalObj p L_client W0 - f_star := sub_nonneg.mpr (hf_low W0)
  have ha : 4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) ≤
      4 * ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ))) := by ring_nf; rfl
  have hb : 4 * η * L_ssm * G_ssm ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) ≤
      (4 * lC * gC ^ 2) * (η * M_R ^ 4 / ((Ξ : ℝ) * (1 - ρ) ^ 8)) := by
    refine (by gcongr : _ ≤ 4 * η * (lC * (M_R ^ 2 / (1 - ρ) ^ 4)) *
      (gC * (M_R / (1 - ρ) ^ 2)) ^ 2 / (Ξ : ℝ) * 1).trans_eq ?_
    field_simp [h1ρ.ne']
  have hc : 6 * η ^ 2 * L_ssm ^ 2 * ((E : ℝ) - 1) * G_ssm ^ 2 / (Ξ : ℝ) ≤ (6 * lC ^ 2 * gC ^ 2) *
      (η ^ 2 * M_R ^ 6 * ((E : ℝ) - 1) / (1 - ρ) ^ 12 * (1 / (Ξ : ℝ))) := by
    refine (by gcongr : _ ≤ 6 * η ^ 2 * (lC * (M_R ^ 2 / (1 - ρ) ^ 4)) ^ 2 * ((E : ℝ) - 1) *
      (gC * (M_R / (1 - ρ) ^ 2)) ^ 2 / (Ξ : ℝ)).trans_eq ?_
    field_simp [h1ρ.ne']
  have hd : 48 * η ^ 2 * L_ssm ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_ssm ^ 2 * heterogeneityTV p P ≤
      (48 * lC ^ 2 * gC ^ 2) *
        (η ^ 2 * M_R ^ 6 * ((E : ℝ) - 1) / (1 - ρ) ^ 12 * ((E : ℝ) * heterogeneityTV p P)) := by
    refine (by gcongr : _ ≤ 48 * η ^ 2 * (lC * (M_R ^ 2 / (1 - ρ) ^ 4)) ^ 2 * (E : ℝ) *
      ((E : ℝ) - 1) * (gC * (M_R / (1 - ρ) ^ 2)) ^ 2 * heterogeneityTV p P).trans_eq ?_
    field_simp [h1ρ.ne']
  refine hconv.trans ((rate_sum_comb (by positivity) (by positivity) (by positivity) (by positivity)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ha hb hc hd).trans_eq ?_)
  dsimp only [C]; rw [singleFedAvgRateConst]; ring

/-- Bundled valid single-layer FedAvg instance over fixed `(N, D, L_ℓ, H_ℓ, L_x)` for formulating
`Asymptotics.IsBigOWith` / `Asymptotics.IsBigO` over `⊤`. -/
@[ext]
structure SingleLayerFedAvgInstance (N D : ℕ) (L_ell H_ell L_x : ℝ) where
  /-- Number of communication rounds `T`. -/ (T : ℕ)
  /-- Number of local SGD steps per round `E`. -/ (E : ℕ)
  /-- Number of participating clients `K`. -/ (K : ℕ)
  /-- Local mini-batch size `Ξ`. -/ (Ξ : ℕ)
  /-- Aggregation weights summing to `1`. -/ (p : Fin K → ℝ)
  /-- Nonnegativity of client weights. -/ (hp_nn : ∀ k, 0 ≤ p k)
  /-- Normalization of client weights. -/ (hp_sum : ∑ k : Fin K, p k = 1)
  /-- Client sequence distributions. -/ (P : Fin K → Measure (SeqPair D))
  /-- Probability-measure instance per client. -/ (instP : ∀ k, IsProbabilityMeasure (P k))
  /-- Admissible sequence support set. -/ (Z : Set (SeqPair D))
  /-- Each client distribution is supported on `Z`. -/ (hZ : ∀ k, P k Zᶜ = 0)
  /-- Per-token loss function `ℓ_t`. -/
  (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
  /-- Client local objective functions. -/ (L_client : Fin K → SSMWeights N D → ℝ)
  /-- Initial server weights. -/ (W0 : SSMWeights N D)
  /-- Uniform lower bound `f^*` on global objective. -/ (f_star : ℝ)
  /-- Local learning rate `η`. -/ (η : ℝ)
  /-- Neighborhood radius `R`. -/ (R : ℝ)
  /-- Spectral decay margin `γ`. -/ (γ : ℝ)
  /-- Softplus margin `δ`. -/ (δ : ℝ)
  /-- Operator-norm envelope on `W_Δ`. -/ (M_Delta : ℝ)
  /-- Operator-norm envelope on `W_B`. -/ (M_B : ℝ)
  /-- Operator-norm envelope on `W_C`. -/ (M_C : ℝ)
  /-- Norm envelope on `A`. -/ (M_A : ℝ)
  /-- At least one communication round. -/ (hT : 1 ≤ T)
  /-- At least one local step per round. -/ (hE : 1 ≤ E)
  /-- Positive mini-batch size. -/ (hΞ : 1 ≤ Ξ)
  /-- Positive learning rate. -/ (hη : 0 < η)
  /-- Positive neighborhood radius. -/ (hR : 0 < R)
  /-- Positive `γ`. -/ (hγ : 0 < γ)
  /-- Positive `δ`. -/ (hδ : 0 < δ)
  /-- Global objective bounded below by `f_star`. -/
  (hf_low : ∀ W : SSMWeights N D, f_star ≤ federatedGlobalObj p L_client W)
  /-- Uniform input bound on `Z`. -/ (hIn : SeqTokenNormLe Z L_x)
  /-- Trajectory stability, envelope, regularity, and unbiasedness event. -/
  (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
    let W_r := fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val
    (∀ e ≤ E, ∀ k : Fin K,
      fedAvgLocal p (ssmSeqLoss ell) η W0 ω r e k ∈ localNeighborhood W_r R) ∧
    localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
    (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
    (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
    (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
    (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R)))
  /-- First step-size condition `η E L_{SSM,R} ≤ 1 / 2`. -/
  (hη_step1 : η * (E : ℝ) *
    ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ≤ 1 / 2)
  /-- Second step-size condition `12 η² L_{SSM,R}² E (E - 1) ≤ 1`. -/
  (hη_step2 : 12 * η ^ 2 *
    ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ^ 2 *
    (E : ℝ) * ((E : ℝ) - 1) ≤ 1)
/-- Mean expected squared gradient norm along a valid single-layer FedAvg trajectory. -/
def singleFedAvgAvgGradSq {N D : ℕ} {L_ell H_ell L_x : ℝ}
    (x : SingleLayerFedAvgInstance N D L_ell H_ell L_x) : ℝ :=
  (1 / (x.T : ℝ)) * ∑ r : Fin x.T, ∫ ω, ‖∇ (federatedGlobalObj x.p x.L_client)
    (fedAvgGlobal x.p (ssmSeqLoss x.ell) x.η x.W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure x.T x.E x.Ξ x.P
/-- Right-hand rate expression of `\label{cor:supp_single_fedavg}` for a valid FedAvg instance. -/
def singleFedAvgRateRHS {N D : ℕ} {L_ell H_ell L_x : ℝ}
    (x : SingleLayerFedAvgInstance N D L_ell H_ell L_x) : ℝ :=
  let ρ := Real.exp (-x.γ * x.δ); let M_R := ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A
  (federatedGlobalObj x.p x.L_client x.W0 - x.f_star) / (x.η * (x.E : ℝ) * (x.T : ℝ)) +
    x.η * M_R ^ 4 / ((x.Ξ : ℝ) * (1 - ρ) ^ 8) + x.η ^ 2 * M_R ^ 6 * ((x.E : ℝ) - 1) /
      (1 - ρ) ^ 12 * (1 / (x.Ξ : ℝ) + (x.E : ℝ) * heterogeneityTV x.p x.P)
/-- Exact `Asymptotics.IsBigOWith` version of `\label{cor:supp_single_fedavg}` over `⊤` with
constant `singleFedAvgRateConst N D L_ℓ H_ℓ L_x`. -/
theorem supp_single_fedavg_isBigOWith (N D : ℕ) (L_ell H_ell L_x : ℝ) :
    IsBigOWith (singleFedAvgRateConst N D L_ell H_ell L_x) ⊤
      (singleFedAvgAvgGradSq (N := N) (D := D) (L_ell := L_ell) (H_ell := H_ell) (L_x := L_x))
      singleFedAvgRateRHS := by
  refine IsBigOWith.of_bound <| Filter.Eventually.of_forall fun x ↦ ?_
  have := x.instP
  have hLHS : 0 ≤ singleFedAvgAvgGradSq x := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  have hbound := supp_single_fedavg_convergence_rate x.hp_nn x.hp_sum x.hZ x.hT x.hE x.hΞ x.hη
    x.hR x.hγ x.hδ x.hf_low x.hIn x.hTraj x.hη_step1 x.hη_step2
  have hRHS0 : 0 ≤ singleFedAvgRateRHS x := by
    obtain ⟨hMD, hMB, hMC, hMA, _, _, _⟩ := env_nonneg_of_fedavg x.hT x.hR x.hIn x.hTraj
    have hρ1 : Real.exp (-x.γ * x.δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [x.hγ, x.hδ])
    have h1ρ : 0 < 1 - Real.exp (-x.γ * x.δ) := sub_pos.mpr hρ1
    have hM := ssmPolyEnvelope_nonneg hMD hMB hMC hMA
    have hF0 := sub_nonneg.mpr (x.hf_low x.W0)
    have hE1 : 0 ≤ (x.E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ x.E from Nat.one_le_cast.mpr x.hE]
    have hHTV : 0 ≤ heterogeneityTV x.p x.P :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (x.hp_nn k) (sq_nonneg _)
    have hη := x.hη; rw [singleFedAvgRateRHS]; positivity
  rw [Real.norm_of_nonneg hLHS, Real.norm_of_nonneg hRHS0]; exact hbound
/-- Asymptotic `=O[⊤]` companion of `\label{cor:supp_single_fedavg}`. -/
theorem supp_single_fedavg_isBigO (N D : ℕ) (L_ell H_ell L_x : ℝ) :
    (singleFedAvgAvgGradSq (N := N) (D := D) (L_ell := L_ell) (H_ell := H_ell) (L_x := L_x))
      =O[⊤] singleFedAvgRateRHS :=
  (supp_single_fedavg_isBigOWith N D L_ell H_ell L_x).isBigO

/-- Single-layer FedProx convergence rate in terms of the reduced polynomial envelope `M_{R_μ}` and
`(1 - ρ)⁻¹`, with explicit constant `singleFedProxRateConst N D L_ℓ H_ℓ L_x` independent of `μ`
(`\label{cor:supp_single_fedprox}`, `appendix.tex:2599–2617`). -/
theorem supp_single_fedprox_convergence_rate {N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ}
    {W0 : SSMWeights N D} {f_star η μ R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ)
    (hf_low : ∀ W : SSMWeights N D, f_star ≤ federatedGlobalObj p L_client W)
    (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (ssmSeqLoss ell) η μ W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R)))
    (hη_step1 : η * (E : ℝ) * ssmSmoothConst N D
      (fedProxReducedEnv M_Delta R (fedProxEffectiveRadius R
        (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))) μ η E))
      (fedProxReducedEnv M_B R (fedProxEffectiveRadius R
        (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))) μ η E))
      (fedProxReducedEnv M_C R (fedProxEffectiveRadius R
        (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))) μ η E))
      (fedProxReducedEnv M_A R (fedProxEffectiveRadius R
        (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))) μ η E))
      L_ell H_ell L_x (Real.exp (-γ * δ)) ≤ 1 / 2)
    (hη_step2 : 12 * η ^ 2 * ssmProxSmoothConst N D
      (fedProxReducedEnv M_Delta R (fedProxEffectiveRadius R
        (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))) μ η E))
      (fedProxReducedEnv M_B R (fedProxEffectiveRadius R
        (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))) μ η E))
      (fedProxReducedEnv M_C R (fedProxEffectiveRadius R
        (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))) μ η E))
      (fedProxReducedEnv M_A R (fedProxEffectiveRadius R
        (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))) μ η E))
      L_ell H_ell L_x (Real.exp (-γ * δ)) μ ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1) :
    let ρ := Real.exp (-γ * δ)
    let G_R := ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ
    let R_mu := fedProxEffectiveRadius R G_R μ η E
    let M_R_mu := ssmPolyEnvelope (fedProxReducedEnv M_Delta R R_mu)
      (fedProxReducedEnv M_B R R_mu) (fedProxReducedEnv M_C R R_mu)
      (fedProxReducedEnv M_A R R_mu)
    let C := singleFedProxRateConst N D L_ell H_ell L_x
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω,
      ‖∇ (federatedGlobalObj p L_client) (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure T E Ξ P ≤
      C * ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
        η * M_R_mu ^ 4 / ((Ξ : ℝ) * (1 - ρ) ^ 8) +
        η ^ 2 * (M_R_mu ^ 2 / (1 - ρ) ^ 4) * (M_R_mu ^ 2 / (1 - ρ) ^ 4 + μ) ^ 2 *
          ((E : ℝ) - 1) * (1 / (Ξ : ℝ) + (E : ℝ) * heterogeneityTV p P)) := by
  intro ρ G_R R_mu M_R_mu C
  have _ := isProbabilityMeasure_trajectoryMeasure T E Ξ P
  obtain ⟨ω₀, hω₀⟩ := hTraj.exists
  rcases hω₀ ⟨0, hT⟩ with ⟨_, _, hMD_r, hMB_r, hMC_r, hMA_r, hLoss_r, _⟩
  set W_r0 := fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω₀ 0
  rcases hLoss_r W_r0 (mem_localNeighborhood_iff.mpr (by simp [hR.le])) with
    ⟨hLell_p, hHell_p, _, _⟩
  have hR_MD : R ≤ M_Delta := by linarith [Matrix.l2OpNorm_nonneg (wDelta W_r0)]
  have hR_MB : R ≤ M_B := by linarith [Matrix.l2OpNorm_nonneg (wB W_r0)]
  have hR_MC : R ≤ M_C := by linarith [Matrix.l2OpNorm_nonneg (wC W_r0)]
  have hR_MA : R ≤ M_A := by linarith [norm_nonneg (vecA W_r0)]
  have hMD0 : 0 ≤ M_Delta := hR.le.trans hR_MD
  have hMB0 : 0 ≤ M_B := hR.le.trans hR_MB
  have hMC0 : 0 ≤ M_C := hR.le.trans hR_MC
  have hMA0 : 0 ≤ M_A := hR.le.trans hR_MA
  have hLx := hIn.1.le; have hLell := hLell_p.le; have hHell := hHell_p.le
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ρ := sub_pos.mpr hρ1
  have hGR0 := ssmGradMomentConst_nonneg N D hMD0 hMB0 hMC0 hMA0 hLell hLx hρ0 hρ1
  have hRmu0 := fedProxEffectiveRadius_nonneg hR.le hGR0 hμ hη.le hημ E
  have hMD_mu0 := fedProxReducedEnv_nonneg hR_MD hRmu0
  have hMB_mu0 := fedProxReducedEnv_nonneg hR_MB hRmu0
  have hMC_mu0 := fedProxReducedEnv_nonneg hR_MC hRmu0
  have hMA_mu0 := fedProxReducedEnv_nonneg hR_MA hRmu0
  have hconv := (fedprox_ssm_convergence hp_nn hp_sum hZ hT hE hΞ hη hμ hημ hR hγ hδ hf_low hIn
    hTraj hη_step1 hη_step2).2.1
  set M_D_mu := fedProxReducedEnv M_Delta R R_mu; set M_B_mu := fedProxReducedEnv M_B R R_mu
  set M_C_mu := fedProxReducedEnv M_C R R_mu; set M_A_mu := fedProxReducedEnv M_A R R_mu
  set L_ssm_mu := ssmSmoothConst N D M_D_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x ρ
  set L_prox_mu := ssmProxSmoothConst N D M_D_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x ρ μ
  set G_ssm_mu := ssmGradMomentConst N D M_D_mu M_B_mu M_C_mu M_A_mu L_ell L_x ρ
  set gC := ssmGradScaleFactor N D L_ell L_x; set lC := ssmSmoothScaleFactor N D L_ell H_ell L_x
  set pC := max lC 1
  have hgC0 := ssmGradScaleFactor_nonneg N D hLell hLx
  have hlC0 := ssmSmoothScaleFactor_nonneg N D hLell hHell hLx
  have hpC0 : 0 ≤ pC := le_trans zero_le_one (le_max_right _ _)
  have hG_le := ssmGradMomentConst_le_polyEnvelope N D hMD_mu0 hMB_mu0 hMC_mu0 hMA_mu0 hLell hLx
    hρ0 hρ1
  have hL_le := ssmSmoothConst_le_polyEnvelope N D hMD_mu0 hMB_mu0 hMC_mu0 hMA_mu0 hLell hHell hLx
    hρ0 hρ1
  have hLp_le : L_prox_mu ≤ pC * (M_R_mu ^ 2 / (1 - ρ) ^ 4 + μ) := by
    dsimp only [L_prox_mu]; rw [ssmProxSmoothConst_def]
    have h1 := hL_le.trans (mul_le_mul_of_nonneg_right (le_max_left lC 1) (by positivity))
    have h2 : μ ≤ pC * μ := le_mul_of_one_le_left hμ.le (le_max_right lC 1)
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hG0 := ssmGradMomentConst_nonneg N D hMD_mu0 hMB_mu0 hMC_mu0 hMA_mu0 hLell hLx hρ0 hρ1
  have hL0 := ssmSmoothConst_nonneg N D hMD_mu0 hMB_mu0 hMC_mu0 hMA_mu0 hLell hHell hLx hρ0 hρ1
  have hLp0 : 0 ≤ L_prox_mu := ssmProxSmoothConst_nonneg N D hMD_mu0 hMB_mu0 hMC_mu0 hMA_mu0
    hLell hHell hLx hρ0 hρ1 hμ.le
  have hM0 := ssmPolyEnvelope_nonneg hMD_mu0 hMB_mu0 hMC_mu0 hMA_mu0
  have hGsq : G_ssm_mu ^ 2 ≤ (gC * (M_R_mu / (1 - ρ) ^ 2)) ^ 2 := pow_le_pow_left₀ hG0 hG_le 2
  have hLpsq : L_prox_mu ^ 2 ≤ (pC * (M_R_mu ^ 2 / (1 - ρ) ^ 4 + μ)) ^ 2 :=
    pow_le_pow_left₀ hLp0 hLp_le 2
  have hP2 := sum_sq_prob_le_one hp_nn hp_sum
  have hE1 : 0 ≤ (E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ E from Nat.one_le_cast.mpr hE]
  have hHTV : 0 ≤ heterogeneityTV p P :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg _)
  have hF0 : 0 ≤ federatedGlobalObj p L_client W0 - f_star := sub_nonneg.mpr (hf_low W0)
  have ha : 3 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) ≤
      3 * ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ))) := by ring_nf; rfl
  have hb : 3 * η * L_ssm_mu * G_ssm_mu ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) ≤
      (3 * lC * gC ^ 2) * (η * M_R_mu ^ 4 / ((Ξ : ℝ) * (1 - ρ) ^ 8)) := by
    refine (by gcongr : _ ≤ 3 * η * (lC * (M_R_mu ^ 2 / (1 - ρ) ^ 4)) *
      (gC * (M_R_mu / (1 - ρ) ^ 2)) ^ 2 / (Ξ : ℝ) * 1).trans_eq ?_
    field_simp [h1ρ.ne']
  have hc : 3 * η ^ 2 * L_prox_mu ^ 2 * ((E : ℝ) - 1) * G_ssm_mu ^ 2 / (Ξ : ℝ) ≤
      (3 * pC ^ 2 * gC ^ 2) * (η ^ 2 * (M_R_mu ^ 2 / (1 - ρ) ^ 4) *
        (M_R_mu ^ 2 / (1 - ρ) ^ 4 + μ) ^ 2 * ((E : ℝ) - 1) * (1 / (Ξ : ℝ))) := by
    refine (by gcongr : _ ≤ 3 * η ^ 2 * (pC * (M_R_mu ^ 2 / (1 - ρ) ^ 4 + μ)) ^ 2 * ((E : ℝ) - 1) *
      (gC * (M_R_mu / (1 - ρ) ^ 2)) ^ 2 / (Ξ : ℝ)).trans_eq ?_
    field_simp [h1ρ.ne']
  have hd : 24 * η ^ 2 * L_prox_mu ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_ssm_mu ^ 2 *
      heterogeneityTV p P ≤ (24 * pC ^ 2 * gC ^ 2) * (η ^ 2 * (M_R_mu ^ 2 / (1 - ρ) ^ 4) *
        (M_R_mu ^ 2 / (1 - ρ) ^ 4 + μ) ^ 2 * ((E : ℝ) - 1) * ((E : ℝ) * heterogeneityTV p P)) := by
    refine (by gcongr : _ ≤ 24 * η ^ 2 * (pC * (M_R_mu ^ 2 / (1 - ρ) ^ 4 + μ)) ^ 2 * (E : ℝ) *
      ((E : ℝ) - 1) * (gC * (M_R_mu / (1 - ρ) ^ 2)) ^ 2 * heterogeneityTV p P).trans_eq ?_
    field_simp [h1ρ.ne']
  have hc3 : 3 * pC ^ 2 * gC ^ 2 ≤ C := by
    have hpg0 : 0 ≤ pC ^ 2 * gC ^ 2 := mul_nonneg (sq_nonneg pC) (sq_nonneg gC)
    refine (show 3 * pC ^ 2 * gC ^ 2 ≤ 24 * pC ^ 2 * gC ^ 2 by linarith).trans ?_
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine hconv.trans ((rate_sum_comb (by positivity) (by positivity) (by positivity) (by positivity)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) hc3
    ((le_max_right _ _).trans (le_max_right _ _)) ha hb hc hd).trans_eq ?_)
  dsimp only [C]; rw [singleFedProxRateConst]; ring

/-- Distributed learning (`E = 1`) single-layer convergence rate corollary: the heterogeneity and
drift terms drop out and the second step-size condition holds automatically
(`\label{cor:distributed_learning_rate}`, `appendix.tex:2874–2887`). -/
theorem distributed_learning_rate {N D T K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ}
    {W0 : SSMWeights N D} {f_star η R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hT : 1 ≤ T) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ)
    (hf_low : ∀ W : SSMWeights N D, f_star ≤ federatedGlobalObj p L_client W)
    (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T 1 Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val
      (∀ e ≤ 1, ∀ k : Fin K,
        fedAvgLocal p (ssmSeqLoss ell) η W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R)))
    (hη_step : η *
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ≤ 1 / 2) :
    let ρ := Real.exp (-γ * δ); let M_R := ssmPolyEnvelope M_Delta M_B M_C M_A
    let C := singleFedAvgRateConst N D L_ell H_ell L_x
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω,
      ‖∇ (federatedGlobalObj p L_client) (fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure T 1 Ξ P ≤
      C * ((federatedGlobalObj p L_client W0 - f_star) / (η * (T : ℝ)) +
        η * M_R ^ 4 / ((Ξ : ℝ) * (1 - ρ) ^ 8)) := by
  simpa using supp_single_fedavg_convergence_rate hp_nn hp_sum hZ hT le_rfl hΞ hη hR hγ hδ hf_low
    hIn hTraj (by simpa using hη_step) (by simp)

end SingleLayerScaling

end Papers.arxiv_2610_02659
