module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_04709.Asymptotics

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local Sensitivity and Curvature Mismatch (§§4.3–4.4)

Formalization of Sections 4.3–4.4 (`prop:slope_ratio`, `rem:slope_three_way`,
`prop:curvature_mismatch`) of Ismail Belgacem, *A Bias-Corrected Weighted Logistic Model for Gene
Regulatory Networks: Functional Equivalence with the Product-of-Logistics and Comparison with
Weighted-Sum Formulations* (`arXiv:2606.04709`).

## Main declarations

- **Slope-ratio & three-way comparison (§4.3)**: `slopeRatio`, `slopeRatioReal`,
  `slopeRatio_one`, `slopeRatio_examples`, `hasDerivAt_slopeRatioReal`, `strictMono_slopeRatio`,
  `tendsto_slopeRatio_atTop`, `RegulatoryNetwork.hasFDerivAt_prodReg`,
  `RegulatoryNetwork.fderiv_prodReg_apply_single_at_criticalPoint`,
  `RegulatoryNetwork.fderiv_bcwReg_apply_single_at_criticalPoint`,
  `RegulatoryNetwork.abs_fderiv_bcwReg_div_prodReg_at_criticalPoint`,
  `fderiv_samuilikReg_apply_single_at_threshold`, `samuilikToBcwSlopeRatio`,
  `samuilikToBcwSlopeRatio_values`, `samuilik_vs_prod_bcw_three_way`,
  `tendsto_samuilikToBcwSlopeRatio_atTop`.
- **Curvature mismatch (§4.4)**: `secondPartialAt`, `iteratedDeriv_two_sigmoid_affine`,
  `RegulatoryNetwork.secondPartialAt_prodReg_at_criticalPoint`,
  `RegulatoryNetwork.secondPartialAt_bcwReg_at_criticalPoint`,
  `RegulatoryNetwork.secondPartialAt_bcwReg_eq_zero_iff`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Proposition 4, Eq. (33)–(35) (`journal_paper.tex:1625–1685`):
  `slopeRatio`, `slopeRatioReal`,
  `RegulatoryNetwork.fderiv_prodReg_apply_single_at_criticalPoint`,
  `RegulatoryNetwork.fderiv_bcwReg_apply_single_at_criticalPoint`,
  `RegulatoryNetwork.abs_fderiv_bcwReg_div_prodReg_at_criticalPoint`.
- Remark 5, Eq. (36)–(37) (`journal_paper.tex:1698–1727`):
  `samuilikToBcwSlopeRatio`, `samuilikToBcwSlopeRatio_values`,
  `tendsto_samuilikToBcwSlopeRatio_atTop`, `fderiv_samuilikReg_apply_single_at_threshold`,
  `samuilik_vs_prod_bcw_three_way`.
- Proposition 5, Eq. (38)–(39) (`journal_paper.tex:1735–1776`):
  `secondPartialAt`, `RegulatoryNetwork.secondPartialAt_prodReg_at_criticalPoint`,
  `RegulatoryNetwork.secondPartialAt_bcwReg_at_criticalPoint`,
  `RegulatoryNetwork.secondPartialAt_bcwReg_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped BigOperators Topology

namespace Papers.arxiv_2606_04709

/-! ### 1. Critical-Point Slope Ratio and Three-Way Comparison (§4.3) -/

section SlopeRatio

private lemma two_pow_sub_one_pos''' {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
  linarith [pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hm]

/-- Critical-point slope amplification factor `2 - 2 ^ (1 - m)` for `m : ℕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def slopeRatio (m : ℕ) : ℝ := 2 - (2 : ℝ) ^ (1 - (m : ℤ))

lemma slopeRatio_def (m : ℕ) : slopeRatio m = 2 - (2 : ℝ) ^ (1 - (m : ℤ)) := rfl

/-- Real-variable extension `m ↦ 2 - 2 ^ (1 - m)` of the slope ratio. -/
@[expose, nolint defsWithUnderscore]
noncomputable def slopeRatioReal (m : ℝ) : ℝ := 2 - (2 : ℝ) ^ (1 - m)

lemma slopeRatioReal_def (m : ℝ) : slopeRatioReal m = 2 - (2 : ℝ) ^ (1 - m) := rfl

lemma slopeRatio_eq_slopeRatioReal (m : ℕ) : slopeRatio m = slopeRatioReal (m : ℝ) := by
  rw [slopeRatio_def, slopeRatioReal_def]
  congr 1
  rw [← Real.rpow_intCast]
  push_cast
  rfl

/-- Rational identity `2 - 2 ^ (1 - m) = 2 * (2 ^ m - 1) / 2 ^ m` for `m ≥ 1`. -/
theorem slopeRatio_eq_div {m : ℕ} (hm : 1 ≤ m) :
    slopeRatio m = 2 * ((2 : ℝ) ^ m - 1) / (2 : ℝ) ^ m := by
  rw [slopeRatio_def]
  have hz : (1 - (m : ℤ)) = -((m - 1 : ℕ) : ℤ) := by
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hcast]; ring
  rw [hz, zpow_neg, zpow_natCast]
  have hm1 : m = (m - 1) + 1 := by omega
  have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    conv_lhs => rw [hm1, pow_succ']
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  rw [hpow]
  field_simp [h2pos.ne']

@[simp, grind =]
theorem slopeRatio_one : slopeRatio 1 = 1 := by
  rw [slopeRatio_def]; norm_num

/-- Concrete biological values `3/2`, `7/4`, `15/8` of `slopeRatio` for `m = 2, 3, 4`. -/
theorem slopeRatio_examples :
    slopeRatio 2 = 3 / 2 ∧ slopeRatio 3 = 7 / 4 ∧ slopeRatio 4 = 15 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [slopeRatio_eq_div (by omega)] <;> norm_num

/-- Positivity and `[1, 2)` bounds for `slopeRatio m` whenever `1 ≤ m`. -/
theorem slopeRatio_mem_Ico {m : ℕ} (hm : 1 ≤ m) : 1 ≤ slopeRatio m ∧ slopeRatio m < 2 := by
  rw [slopeRatio_eq_div hm]
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  refine ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_lt_iff₀ hpos).mpr (by linarith)⟩

/-- Derivative `(d / dm)(2 - 2 ^ (1 - m)) = 2 ^ (1 - m) log 2 > 0`. -/
theorem hasDerivAt_slopeRatioReal (m : ℝ) :
    HasDerivAt slopeRatioReal ((2 : ℝ) ^ (1 - m) * Real.log 2) m := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) m := by
    simpa using (hasDerivAt_id m).const_sub 1
  have hrpow := HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 2) hlin
  have hsub := (hasDerivAt_const m (2 : ℝ)).sub hrpow
  refine hsub.congr_deriv ?_
  ring

/-- `slopeRatioReal` has strictly positive derivative everywhere on `ℝ`. -/
theorem deriv_slopeRatioReal_pos (m : ℝ) : 0 < deriv slopeRatioReal m := by
  rw [(hasDerivAt_slopeRatioReal m).deriv]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.log_pos (by norm_num))

/-- `slopeRatioReal` is strictly monotone increasing on `ℝ`. -/
theorem strictMono_slopeRatioReal : StrictMono slopeRatioReal :=
  strictMono_of_deriv_pos deriv_slopeRatioReal_pos

/-- `slopeRatio : ℕ → ℝ` is strictly monotone increasing. -/
theorem strictMono_slopeRatio : StrictMono slopeRatio := by
  intro a b hab
  rw [slopeRatio_eq_slopeRatioReal, slopeRatio_eq_slopeRatioReal]
  exact strictMono_slopeRatioReal (by exact_mod_cast hab)

/-- As `m → ∞`, `slopeRatio m → 2`. -/
theorem tendsto_slopeRatio_atTop : Tendsto slopeRatio atTop (𝓝 2) := by
  have hpow : Tendsto (fun m : ℕ ↦ ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hev : ∀ᶠ m in atTop, slopeRatio m = 2 - 2 * ((2 : ℝ) ^ m)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [slopeRatio_eq_div hm]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    field_simp [h2pos.ne']
  have ht : Tendsto (fun m : ℕ ↦ 2 - 2 * ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 (2 - 2 * (0 : ℝ))) :=
    tendsto_const_nhds.sub (hpow.const_mul 2)
  rw [mul_zero, sub_zero] at ht
  exact ht.congr' (hev.mono fun _ h ↦ h.symm)

/-- Directional partial derivative along coordinate `l` via `Function.update`. -/
lemma fderiv_apply_single_eq_deriv_update {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (l : Fin n) :
    (fderiv ℝ f x) (Pi.single l 1) = deriv (fun t ↦ f (Function.update x l t)) (x l) := by
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x l (x l)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt (x l) (hasDerivAt_update x l (x l))
  exact hcomp.deriv.symm

private lemma prodReg_update_eq {n : ℕ} (G : RegulatoryNetwork n) (i l : Fin n) (x : Fin n → ℝ)
    (t : ℝ) :
    G.prodReg i (Function.update x l t) =
      if l ∈ G.activators i then
        logisticAct t (G.θ i l) G.lam *
          ((∏ j ∈ (G.activators i).erase l, logisticAct (x j) (G.θ i j) G.lam) *
            (∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam))
      else if l ∈ G.repressors i then
        logisticRep t (G.θ i l) G.lam *
          ((∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam) *
            (∏ k ∈ (G.repressors i).erase l, logisticRep (x k) (G.θ i k) G.lam))
      else G.prodReg i x := by
  have hrep_ne : l ∈ G.activators i → l ∉ G.repressors i := fun ha hr ↦
    Finset.disjoint_left.mp (G.disjoint_activators_repressors i) ha hr
  by_cases ha : l ∈ G.activators i
  · have hr : l ∉ G.repressors i := hrep_ne ha
    simp only [ha, ↓reduceIte, RegulatoryNetwork.prodReg_def]
    have ha_prod :
        (∏ j ∈ G.activators i, logisticAct ((Function.update x l t) j) (G.θ i j) G.lam) =
          logisticAct t (G.θ i l) G.lam *
            ∏ j ∈ (G.activators i).erase l, logisticAct (x j) (G.θ i j) G.lam := by
      rw [← Finset.mul_prod_erase (G.activators i) _ ha, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hr_prod :
        (∏ k ∈ G.repressors i, logisticRep ((Function.update x l t) k) (G.θ i k) G.lam) =
          ∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne fun hkl : k = l ↦ hr (hkl ▸ hk)]
    rw [ha_prod, hr_prod]; ring
  · simp only [ha, ↓reduceIte]
    by_cases hr : l ∈ G.repressors i
    · simp only [hr, ↓reduceIte, RegulatoryNetwork.prodReg_def]
      have ha_prod :
          (∏ j ∈ G.activators i, logisticAct ((Function.update x l t) j) (G.θ i j) G.lam) =
            ∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne fun hjl : j = l ↦ ha (hjl ▸ hj)]
      have hr_prod :
          (∏ k ∈ G.repressors i, logisticRep ((Function.update x l t) k) (G.θ i k) G.lam) =
            logisticRep t (G.θ i l) G.lam *
              ∏ k ∈ (G.repressors i).erase l, logisticRep (x k) (G.θ i k) G.lam := by
        rw [← Finset.mul_prod_erase (G.repressors i) _ hr, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [ha_prod, hr_prod]; ring
    · simp only [hr, ↓reduceIte, RegulatoryNetwork.prodReg_def]
      congr 1
      · refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne fun hjl : j = l ↦ ha (hjl ▸ hj)]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne fun hkl : k = l ↦ hr (hkl ▸ hk)]

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Partial derivative of `prodReg i` with respect to `x_l` at any state `x`:
when `l ∈ regulators i`, it equals
`(sgn w_{il}) λ σ'(u_l) ∏_{j ∈ regulators i, j ≠ l} σ(u_j)`
(with `u_j = sgn(w_{ij}) λ (x_j - θ_{ij})`), and `0` when `l ∉ regulators i`. -/
theorem fderiv_prodReg_apply_single (i l : Fin n) (x : Fin n → ℝ) :
    (fderiv ℝ (G.prodReg i) x) (Pi.single l 1) =
      if l ∈ G.regulators i then
        (if 0 < G.w i l then 1 else -1) * G.lam *
          (Real.sigmoid (G.lam * (if 0 < G.w i l then 1 else -1) * (x l - G.θ i l)) *
            (1 - Real.sigmoid (G.lam * (if 0 < G.w i l then 1 else -1) * (x l - G.θ i l)))) *
          ∏ j ∈ (G.regulators i).erase l,
            Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j))
      else 0 := by
  have hdiff : DifferentiableAt ℝ (G.prodReg i) x :=
    (G.contDiff_prodReg i (k := (1 : ℕ∞))).differentiable (by simp) x
  rw [fderiv_apply_single_eq_deriv_update hdiff l]
  by_cases ha : l ∈ G.activators i
  · have hlreg : l ∈ G.regulators i := by
      rw [← G.activators_union_repressors_eq_regulators i]; exact Finset.mem_union_left _ ha
    have hwpos : 0 < G.w i l := G.mem_activators_iff.mp ha
    have hfn : (fun t ↦ G.prodReg i (Function.update x l t)) = fun t ↦
        logisticAct t (G.θ i l) G.lam *
          ((∏ j ∈ (G.activators i).erase l, logisticAct (x j) (G.θ i j) G.lam) *
            (∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam)) := by
      ext t; simp only [prodReg_update_eq, ha, ↓reduceIte]
    rw [hfn, deriv_mul_const (hasDerivAt_logisticAct (x l) (G.θ i l) G.lam).differentiableAt,
      (hasDerivAt_logisticAct (x l) (G.θ i l) G.lam).deriv]
    simp only [hlreg, hwpos, ↓reduceIte]
    have hdisj : Disjoint ((G.activators i).erase l) (G.repressors i) :=
      (G.disjoint_activators_repressors i).mono_left (Finset.erase_subset l _)
    have hunion : (G.regulators i).erase l = (G.activators i).erase l ∪ G.repressors i := by
      rw [← G.activators_union_repressors_eq_regulators i, Finset.erase_union_distrib,
        Finset.erase_eq_of_notMem (fun hr ↦ Finset.disjoint_left.mp
          (G.disjoint_activators_repressors i) ha hr)]
    rw [hunion, Finset.prod_union hdisj]
    have hp1 : (∏ j ∈ (G.activators i).erase l, logisticAct (x j) (G.θ i j) G.lam) =
        ∏ j ∈ (G.activators i).erase l,
          Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hw : 0 < G.w i j := G.mem_activators_iff.mp (Finset.mem_of_mem_erase hj)
      simp [logisticAct_def, hw]
    have hp2 : (∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam) =
        ∏ k ∈ G.repressors i,
          Real.sigmoid (G.lam * (if 0 < G.w i k then 1 else -1) * (x k - G.θ i k)) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hw : ¬ 0 < G.w i k := not_lt.mpr (G.mem_repressors_iff.mp hk).le
      simp only [logisticRep_def, hw, ↓reduceIte]; congr 1; ring
    rw [hp1, hp2, logisticAct_def]
    simp only [mul_assoc, one_mul]
  · by_cases hr : l ∈ G.repressors i
    · have hlreg : l ∈ G.regulators i := by
        rw [← G.activators_union_repressors_eq_regulators i]; exact Finset.mem_union_right _ hr
      have hwneg : ¬ 0 < G.w i l := not_lt.mpr (G.mem_repressors_iff.mp hr).le
      have hfn : (fun t ↦ G.prodReg i (Function.update x l t)) = fun t ↦
          logisticRep t (G.θ i l) G.lam *
            ((∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam) *
              (∏ k ∈ (G.repressors i).erase l, logisticRep (x k) (G.θ i k) G.lam)) := by
        ext t; simp only [prodReg_update_eq, ha, hr, ↓reduceIte]
      rw [hfn, deriv_mul_const (hasDerivAt_logisticRep (x l) (G.θ i l) G.lam).differentiableAt,
        (hasDerivAt_logisticRep (x l) (G.θ i l) G.lam).deriv]
      simp only [hlreg, hwneg, ↓reduceIte]
      have hdisj : Disjoint (G.activators i) ((G.repressors i).erase l) :=
        (G.disjoint_activators_repressors i).mono_right (Finset.erase_subset l _)
      have hunion : (G.regulators i).erase l = G.activators i ∪ (G.repressors i).erase l := by
        rw [← G.activators_union_repressors_eq_regulators i, Finset.erase_union_distrib,
          Finset.erase_eq_of_notMem ha]
      rw [hunion, Finset.prod_union hdisj]
      have hp1 : (∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam) =
          ∏ j ∈ G.activators i,
            Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j)) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hw : 0 < G.w i j := G.mem_activators_iff.mp hj
        simp [logisticAct_def, hw]
      have hp2 : (∏ k ∈ (G.repressors i).erase l, logisticRep (x k) (G.θ i k) G.lam) =
          ∏ k ∈ (G.repressors i).erase l,
            Real.sigmoid (G.lam * (if 0 < G.w i k then 1 else -1) * (x k - G.θ i k)) := by
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hw : ¬ 0 < G.w i k :=
          not_lt.mpr (G.mem_repressors_iff.mp (Finset.mem_of_mem_erase hk)).le
        simp only [logisticRep_def, hw, ↓reduceIte]; congr 1; ring
      rw [hp1, hp2, logisticRep_def]
      have harg : G.lam * (G.θ i l - x l) = G.lam * (-1 : ℝ) * (x l - G.θ i l) := by ring
      rw [harg]
      ring
    · have hlreg : l ∉ G.regulators i := by
        rw [← G.activators_union_repressors_eq_regulators i, Finset.mem_union]
        exact not_or.mpr ⟨ha, hr⟩
      have hfn : (fun t ↦ G.prodReg i (Function.update x l t)) = fun _ ↦ G.prodReg i x := by
        ext t; simp only [prodReg_update_eq, ha, hr, ↓reduceIte]
      rw [hfn, deriv_const']
      simp only [hlreg, ↓reduceIte]

/-- Explicit Fréchet derivative of `prodReg i` at `x`:
`D(prodReg i)(x) = ∑ l, ((fderiv ℝ (G.prodReg i) x) (Pi.single l 1)) • proj l`. -/
theorem hasFDerivAt_prodReg (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (G.prodReg i)
      (∑ l : Fin n,
        ((fderiv ℝ (G.prodReg i) x) (Pi.single l 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) l) x := by
  have hdiff : DifferentiableAt ℝ (G.prodReg i) x :=
    (G.contDiff_prodReg i (k := (1 : ℕ∞))).differentiable (by simp) x
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  ext v
  have hv : v = ∑ l : Fin n, v l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Product slope formula (`prop:slope_ratio`, `eq:slope_prod`): at any critical point `x` of gene
`i` and any regulator `l ∈ G.regulators i`,
`∂_{x_l} f_i^{prod}|_{cp} = sgn(w_{il}) λ / 2 ^ (m_i + 1)`. -/
theorem fderiv_prodReg_apply_single_at_criticalPoint {i l : Fin n} (hl : l ∈ G.regulators i)
    {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    (fderiv ℝ (G.prodReg i) x) (Pi.single l 1) =
      (if 0 < G.w i l then 1 else -1) * G.lam / (2 : ℝ) ^ (G.inDegree i + 1) := by
  rw [G.fderiv_prodReg_apply_single i l x]
  simp only [hl, ↓reduceIte, hx l hl, sub_self, mul_zero, Real.sigmoid_zero]
  have hprod : (∏ j ∈ (G.regulators i).erase l,
      Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j))) =
      1 / (2 : ℝ) ^ (G.inDegree i - 1) := by
    have hp : (∏ j ∈ (G.regulators i).erase l,
        Real.sigmoid (G.lam * (if 0 < G.w i j then 1 else -1) * (x j - G.θ i j))) =
        ∏ _j ∈ (G.regulators i).erase l, (1 / 2 : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [hx j (Finset.mem_of_mem_erase hj), sub_self, mul_zero, Real.sigmoid_zero]; norm_num
    rw [hp, Finset.prod_const, Finset.card_erase_of_mem hl, inDegree_def, one_div_pow]
  have hm : 1 ≤ G.inDegree i := by
    rw [inDegree_def]; exact Finset.card_pos.mpr ⟨l, hl⟩
  have h2pow : (2 : ℝ) ^ (G.inDegree i + 1) = 4 * (2 : ℝ) ^ (G.inDegree i - 1) := by
    have hsplit : G.inDegree i + 1 = 2 + (G.inDegree i - 1) := by omega
    rw [hsplit, pow_add]; norm_num
  rw [hprod, h2pow]
  have h2ne : (2 : ℝ) ^ (G.inDegree i - 1) ≠ 0 := by positivity
  field_simp [h2ne]
  ring

/-- Bias-corrected weighted partial derivative at arbitrary `x`:
`∂_{x_l} f_i^{wgt,bc}(x) = bcwReg i x * (1 - bcwReg i x) * λ * w_{il}`. -/
theorem fderiv_bcwReg_apply_single (i l : Fin n) (x : Fin n → ℝ) :
    (fderiv ℝ (G.bcwReg i) x) (Pi.single l 1) =
      G.bcwReg i x * (1 - G.bcwReg i x) * G.lam * G.w i l := by
  rw [(G.hasFDerivAt_bcwReg i x).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single l]
  · simp [Pi.single_eq_same]
  · intro j _ hjl; simp [Pi.single_eq_of_ne hjl]
  · intro h; exact absurd (Finset.mem_univ l) h

/-- Bias-corrected weighted slope formula (`prop:slope_ratio`, `eq:slope_wgt`): at any critical
point `x` of gene `i` with `m_i ≥ 1` and `λ ≠ 0`,
`∂_{x_l} f_i^{wgt,bc}|_{cp} = w_{il} λ (2^{m_i} - 1) / 4^{m_i}`. -/
theorem fderiv_bcwReg_apply_single_at_criticalPoint {i l : Fin n} (hm : 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    (fderiv ℝ (G.bcwReg i) x) (Pi.single l 1) =
      G.w i l * G.lam * ((2 : ℝ) ^ G.inDegree i - 1) / (4 : ℝ) ^ G.inDegree i := by
  rw [G.fderiv_bcwReg_apply_single i l x, G.bcwReg_at_criticalPoint hm hlam hx]
  have h4 : (4 : ℝ) ^ G.inDegree i = ((2 : ℝ) ^ G.inDegree i) ^ 2 := by
    rw [← pow_mul, mul_comm (G.inDegree i) 2, pow_mul]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ G.inDegree i := by positivity
  rw [h4, one_div, inv_pow]
  field_simp [h2pos.ne']

/-- Slope-ratio formula (`prop:slope_ratio`, `eq:slope_ratio`): under `IsUnitMagnitude`, `λ ≠ 0`,
and `l ∈ regulators i` at any critical point `x` of gene `i`,
`|∂_{x_l} f_i^{wgt,bc}|_{cp}| / |∂_{x_l} f_i^{prod}|_{cp}| = 2 - 2 ^ (1 - m_i)`. -/
theorem abs_fderiv_bcwReg_div_prodReg_at_criticalPoint (hunit : G.IsUnitMagnitude) {i l : Fin n}
    (hl : l ∈ G.regulators i) (hlam : G.lam ≠ 0) {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    |(fderiv ℝ (G.bcwReg i) x) (Pi.single l 1)| /
        |(fderiv ℝ (G.prodReg i) x) (Pi.single l 1)| =
      slopeRatio (G.inDegree i) := by
  have hm : 1 ≤ G.inDegree i := by rw [inDegree_def]; exact Finset.card_pos.mpr ⟨l, hl⟩
  rw [G.fderiv_bcwReg_apply_single_at_criticalPoint hm hlam hx,
    G.fderiv_prodReg_apply_single_at_criticalPoint hl hx]
  have hwabs : |G.w i l| = 1 := hunit i l (G.mem_regulators_iff.mp hl)
  have hsgn : |(if 0 < G.w i l then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  have h2m1 : 0 ≤ (2 : ℝ) ^ G.inDegree i - 1 := (two_pow_sub_one_pos''' hm).le
  have h4pos : (0 : ℝ) < (4 : ℝ) ^ G.inDegree i := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (G.inDegree i + 1) := by positivity
  rw [abs_div, abs_div, abs_mul, abs_mul, hwabs, one_mul, abs_of_nonneg h2m1,
    abs_of_pos h4pos, abs_mul, hsgn, one_mul, abs_of_pos h2pos, slopeRatio_eq_div hm]
  have h4eq : (4 : ℝ) ^ G.inDegree i = ((2 : ℝ) ^ G.inDegree i) ^ 2 := by
    rw [← pow_mul, mul_comm (G.inDegree i) 2, pow_mul]; norm_num
  have h2eq : (2 : ℝ) ^ (G.inDegree i + 1) = 2 * (2 : ℝ) ^ G.inDegree i := by rw [pow_succ']
  rw [h4eq, h2eq]
  have hlamabs : |G.lam| ≠ 0 := abs_ne_zero.mpr hlam
  have h2m_ne : (2 : ℝ) ^ G.inDegree i ≠ 0 := by positivity
  field_simp [hlamabs, h2m_ne]

end RegulatoryNetwork

/-- Critical-point partial derivative magnitude of `samuilikReg`: at a threshold configuration
`∑_j w^S_{ij} x_j = θ^S_i`, `|∂_{x_l} f_i^S| = |μ_i * w^S_{il}| / 4`. -/
theorem fderiv_samuilikReg_apply_single_at_threshold {n : ℕ} (μ : Fin n → ℝ)
    (wS : Matrix (Fin n) (Fin n) ℝ) (θS : Fin n → ℝ) (i l : Fin n) {x : Fin n → ℝ}
    (hx : (∑ j, wS i j * x j) = θS i) :
    |(fderiv ℝ (fun y ↦ samuilikReg μ wS θS i y) x) (Pi.single l 1)| =
      |μ i * wS i l| / 4 := by
  have hfun : (fun t ↦ samuilikReg μ wS θS i (Function.update x l t)) =
      Real.sigmoid ∘ fun t ↦
        μ i * ((∑ j, wS i j * x j) - wS i l * x l + wS i l * t - θS i) := by
    ext t
    rw [Function.comp_apply, samuilikReg_def]
    congr 2
    have hsum : (∑ j, wS i j * Function.update x l t j) =
        (∑ j, wS i j * x j) - wS i l * x l + wS i l * t := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ wS i j * Function.update x l t j)
        (Finset.mem_univ l), Function.update_self]
      have hrest : (∑ j ∈ Finset.univ.erase l, wS i j * Function.update x l t j) =
          ∑ j ∈ Finset.univ.erase l, wS i j * x j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, ← Finset.add_sum_erase Finset.univ (fun j ↦ wS i j * x j) (Finset.mem_univ l)]
      ring
    rw [hsum]
  have hdiff : DifferentiableAt ℝ (fun y ↦ samuilikReg μ wS θS i y) x := by
    have hs : ContDiff ℝ 1 (fun y ↦ samuilikReg μ wS θS i y) :=
      (contDiff_sigmoid.of_le le_top).comp
        (contDiff_const.mul ((ContDiff.sum fun j _ ↦
          contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j)).sub contDiff_const))
    exact hs.differentiable (by simp) x
  rw [fderiv_apply_single_eq_deriv_update hdiff l, hfun]
  have hlin : HasDerivAt
      (fun t ↦ μ i * ((∑ j, wS i j * x j) - wS i l * x l + wS i l * t - θS i))
      (μ i * wS i l) (x l) := by
    have hbase : HasDerivAt (fun t : ℝ ↦ (∑ j, wS i j * x j) - wS i l * x l + wS i l * t - θS i)
        (wS i l) (x l) := by
      simpa using (((hasDerivAt_id (x l)).const_mul (wS i l)).const_add
        ((∑ j, wS i j * x j) - wS i l * x l)).sub_const (θS i)
    simpa using hbase.const_mul (μ i)
  have hsig := (Real.hasDerivAt_sigmoid
    (μ i * ((∑ j, wS i j * x j) - wS i l * x l + wS i l * x l - θS i))).comp (x l) hlin
  rw [hsig.deriv, show (∑ j, wS i j * x j) - wS i l * x l + wS i l * x l - θS i = 0 by linarith,
    mul_zero, Real.sigmoid_zero, abs_mul, abs_mul]
  norm_num; ring

/-- Three-way Samuilik-to-bcw slope ratio `2^(m - 1) / (2 - 2^(1 - m))` (`rem:slope_three_way`). -/
@[nolint defsWithUnderscore]
noncomputable def samuilikToBcwSlopeRatio (m : ℕ) : ℝ :=
  (2 : ℝ) ^ ((m : ℤ) - 1) / slopeRatio m

/-- Rational identity `2^(m-1) / (2 - 2^(1-m)) = 2^(m-2) / (1 - 2^(-m))` (`rem:slope_three_way`). -/
theorem samuilikToBcwSlopeRatio_eq_div {m : ℕ} (hm : 1 ≤ m) :
    samuilikToBcwSlopeRatio m = (2 : ℝ) ^ ((m : ℤ) - 2) / (1 - (2 : ℝ) ^ (-(m : ℤ))) := by
  rw [samuilikToBcwSlopeRatio, slopeRatio_eq_div hm]
  have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
  have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
  have hm2 : ((m : ℤ) - 2) = ((m - 1 : ℕ) : ℤ) - 1 := by omega
  rw [hm1, hm2, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, zpow_neg, zpow_natCast]
  have h2m1_ne : (2 : ℝ) ^ m - 1 ≠ 0 := (two_pow_sub_one_pos''' hm).ne'
  field_simp [h2m, h2m1_ne]

/-- Concrete Samuilik-to-bcw slope ratios `4/3`, `16/7`, `64/15` for `m = 2, 3, 4`. -/
theorem samuilikToBcwSlopeRatio_values :
    samuilikToBcwSlopeRatio 2 = 4 / 3 ∧
      samuilikToBcwSlopeRatio 3 = 16 / 7 ∧
      samuilikToBcwSlopeRatio 4 = 64 / 15 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [samuilikToBcwSlopeRatio, slopeRatio_eq_div (by omega)]
      norm_num

/-- Three-way slope comparison (`rem:slope_three_way`, `eq:samuilik_bcw_ratio`):
under matched steepness `μ i = λ > 0` and unit weights `|w_{il}| = |w^S_{il}| = 1`,
Samuilik-to-product is `2 ^ (m_i - 1)` and Samuilik-to-bcw is `samuilikToBcwSlopeRatio m_i`. -/
theorem samuilik_vs_prod_bcw_three_way {n : ℕ} (G : RegulatoryNetwork n)
    (hunit : G.IsUnitMagnitude) (hlam : 0 < G.lam) {i l : Fin n} (hl : l ∈ G.regulators i)
    (μ : Fin n → ℝ) (hμ : μ i = G.lam) (wS : Matrix (Fin n) (Fin n) ℝ) (hwS : |wS i l| = 1)
    (θS : Fin n → ℝ) {x xS : Fin n → ℝ} (hx : G.IsCriticalPointAt i x)
    (hxS : (∑ j, wS i j * xS j) = θS i) :
    let dS := |(fderiv ℝ (fun y ↦ samuilikReg μ wS θS i y) xS) (Pi.single l 1)|
    let dP := |(fderiv ℝ (G.prodReg i) x) (Pi.single l 1)|
    let dB := |(fderiv ℝ (G.bcwReg i) x) (Pi.single l 1)|
    dS / dP = (2 : ℝ) ^ (G.inDegree i - 1) ∧
      dS / dB = samuilikToBcwSlopeRatio (G.inDegree i) := by
  intro dS dP dB
  have hm : 1 ≤ G.inDegree i := by
    rw [RegulatoryNetwork.inDegree_def]; exact Finset.card_pos.mpr ⟨l, hl⟩
  have hdS : dS = G.lam / 4 := by
    simp only [dS]
    rw [fderiv_samuilikReg_apply_single_at_threshold μ wS θS i l hxS, abs_mul, hμ,
      abs_of_pos hlam, hwS, mul_one]
  have hdP : dP = G.lam / (2 : ℝ) ^ (G.inDegree i + 1) := by
    simp only [dP]
    rw [G.fderiv_prodReg_apply_single_at_criticalPoint hl hx, abs_div, abs_mul,
      show |(if 0 < G.w i l then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num,
      one_mul, abs_of_pos hlam, abs_of_pos (by positivity)]
  have hBdivP : dB / dP = slopeRatio (G.inDegree i) :=
    G.abs_fderiv_bcwReg_div_prodReg_at_criticalPoint hunit hl hlam.ne' hx
  have hdP_pos : 0 < dP := by rw [hdP]; positivity
  have hSP : dS / dP = (2 : ℝ) ^ (G.inDegree i - 1) := by
    rw [hdS, hdP]
    have hsplit : G.inDegree i + 1 = (G.inDegree i - 1) + 2 := by omega
    rw [hsplit, pow_add]
    field_simp [hlam.ne']
    norm_num
  have hSB : dS / dB = samuilikToBcwSlopeRatio (G.inDegree i) := by
    rw [samuilikToBcwSlopeRatio, ← hBdivP]
    have hz : ((G.inDegree i : ℤ) - 1) = ((G.inDegree i - 1 : ℕ) : ℤ) := by omega
    rw [hz, zpow_natCast, ← hSP]
    field_simp [hdP_pos.ne']
  exact ⟨hSP, hSB⟩

/-- Asymptotic growth `samuilikToBcwSlopeRatio m ~ 2 ^ (m - 2)` as `m → ∞`. -/
theorem tendsto_samuilikToBcwSlopeRatio_atTop :
    Tendsto (fun m : ℕ ↦ samuilikToBcwSlopeRatio m / (2 : ℝ) ^ ((m : ℤ) - 2)) atTop (𝓝 1) := by
  have hev : ∀ᶠ m in atTop,
      samuilikToBcwSlopeRatio m / (2 : ℝ) ^ ((m : ℤ) - 2) =
        1 / (1 - ((2 : ℝ) ^ m)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [samuilikToBcwSlopeRatio_eq_div hm, zpow_neg, zpow_natCast]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((m : ℤ) - 2) := by positivity
    field_simp [h2pos.ne']
  have hden : Tendsto (fun m : ℕ ↦ 1 - ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  exact (((tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero).congr'
    (hev.mono fun _ h ↦ h.symm)).trans (by norm_num)

end SlopeRatio

/-! ### 2. Curvature Mismatch at the Critical Point (§4.4) -/

section CurvatureMismatch

/-- Second partial derivative `∂²_{x_l} f(x)` along coordinate `l`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def secondPartialAt {n : ℕ} (f : (Fin n → ℝ) → ℝ) (l : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  iteratedDeriv 2 (fun t ↦ f (Function.update x l t)) (x l)

lemma secondPartialAt_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (l : Fin n) (x : Fin n → ℝ) :
    secondPartialAt f l x = iteratedDeriv 2 (fun t ↦ f (Function.update x l t)) (x l) := rfl

/-- Closed-form second derivative of an affine sigmoid `t ↦ σ(a t + b)`. -/
theorem iteratedDeriv_two_sigmoid_affine (a b z : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ Real.sigmoid (a * t + b)) z =
      a ^ 2 * Real.sigmoid (a * z + b) * (1 - Real.sigmoid (a * z + b)) *
        (1 - 2 * Real.sigmoid (a * z + b)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : ∀ t : ℝ, HasDerivAt (fun y : ℝ ↦ Real.sigmoid (a * y + b))
      (a * (Real.sigmoid (a * t + b) * (1 - Real.sigmoid (a * t + b)))) t := by
    intro t
    have hlin : HasDerivAt (fun y : ℝ ↦ a * y + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    refine ((Real.hasDerivAt_sigmoid (a * t + b)).comp t hlin).congr_deriv ?_
    ring
  have hderiv1 : deriv (fun y : ℝ ↦ Real.sigmoid (a * y + b)) =
      fun t ↦ a * (Real.sigmoid (a * t + b) * (1 - Real.sigmoid (a * t + b))) :=
    funext fun t ↦ (h1 t).deriv
  rw [hderiv1]
  have h1z : HasDerivAt (fun y : ℝ ↦ 1 - Real.sigmoid (a * y + b))
      (-(a * (Real.sigmoid (a * z + b) * (1 - Real.sigmoid (a * z + b))))) z :=
    (h1 z).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ a * (Real.sigmoid (a * t + b) * (1 - Real.sigmoid (a * t + b))))
      (a * (a * (Real.sigmoid (a * z + b) * (1 - Real.sigmoid (a * z + b))) *
          (1 - Real.sigmoid (a * z + b)) +
        Real.sigmoid (a * z + b) *
          (-(a * (Real.sigmoid (a * z + b) * (1 - Real.sigmoid (a * z + b))))))) z :=
    ((h1 z).mul h1z).const_mul a
  refine h2.deriv.trans ?_
  ring

namespace RegulatoryNetwork

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Vanishing curvature of `prodReg` (`prop:curvature_mismatch`, `eq:fprod_zero_curv`):
at any critical point `x` of gene `i`, `∂²_{x_l} f_i^{prod}|_{cp} = 0` for every `l`. -/
theorem secondPartialAt_prodReg_at_criticalPoint (i l : Fin n) {x : Fin n → ℝ}
    (hx : G.IsCriticalPointAt i x) :
    secondPartialAt (G.prodReg i) l x = 0 := by
  rw [secondPartialAt_def]
  by_cases ha : l ∈ G.activators i
  · have hlreg : l ∈ G.regulators i := by
      rw [← G.activators_union_repressors_eq_regulators i]; exact Finset.mem_union_left _ ha
    have hfn : (fun t ↦ G.prodReg i (Function.update x l t)) = fun t ↦
        ((∏ j ∈ (G.activators i).erase l, logisticAct (x j) (G.θ i j) G.lam) *
          (∏ k ∈ G.repressors i, logisticRep (x k) (G.θ i k) G.lam)) *
          Real.sigmoid (G.lam * t + (-G.lam * G.θ i l)) := by
      ext t
      simp only [prodReg_update_eq, ha, ↓reduceIte, logisticAct_def]
      ring_nf
    rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_two_sigmoid_affine,
      show G.lam * x l + -G.lam * G.θ i l = 0 by rw [hx l hlreg]; ring,
      Real.sigmoid_zero]
    norm_num
  · by_cases hr : l ∈ G.repressors i
    · have hlreg : l ∈ G.regulators i := by
        rw [← G.activators_union_repressors_eq_regulators i]; exact Finset.mem_union_right _ hr
      have hfn : (fun t ↦ G.prodReg i (Function.update x l t)) = fun t ↦
          ((∏ j ∈ G.activators i, logisticAct (x j) (G.θ i j) G.lam) *
            (∏ k ∈ (G.repressors i).erase l, logisticRep (x k) (G.θ i k) G.lam)) *
            Real.sigmoid ((-G.lam) * t + (G.lam * G.θ i l)) := by
        ext t
        simp only [prodReg_update_eq, ha, hr, ↓reduceIte, logisticRep_def]
        ring_nf
      rw [hfn, iteratedDeriv_const_mul_field, iteratedDeriv_two_sigmoid_affine,
        show (-G.lam) * x l + G.lam * G.θ i l = 0 by rw [hx l hlreg]; ring,
        Real.sigmoid_zero]
      norm_num
    · have hfn : (fun t ↦ G.prodReg i (Function.update x l t)) = fun _ ↦ G.prodReg i x := by
        ext t; simp only [prodReg_update_eq, ha, hr, ↓reduceIte]
      rw [hfn, iteratedDeriv_succ, iteratedDeriv_one, deriv_const', deriv_const']

/-- Exact curvature of `bcwReg` (`prop:curvature_mismatch`, `eq:fwgt_curv`):
at any critical point `x` of gene `i` with `m_i ≥ 1` and `λ ≠ 0`,
`∂²_{x_l} f_i^{wgt,bc}|_{cp} = w_{il}^2 λ^2 (2^{m_i} - 1)(2^{m_i} - 2) / 8^{m_i}`. -/
theorem secondPartialAt_bcwReg_at_criticalPoint {i l : Fin n} (hm : 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    secondPartialAt (G.bcwReg i) l x =
      G.w i l ^ 2 * G.lam ^ 2 * ((2 : ℝ) ^ G.inDegree i - 1) *
          ((2 : ℝ) ^ G.inDegree i - 2) / (8 : ℝ) ^ G.inDegree i := by
  rw [secondPartialAt_def]
  have hS : ∀ t, G.weightedSum i (Function.update x l t) = G.w i l * (t - G.θ i l) := fun t ↦ by
    rw [G.weightedSum_eq_sum_regulators]
    by_cases hl : l ∈ G.regulators i
    · rw [← Finset.add_sum_erase (G.regulators i) _ hl, Function.update_self]
      have h0 : (∑ j ∈ (G.regulators i).erase l,
          G.w i j * ((Function.update x l t) j - G.θ i j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
            hx j (Finset.mem_of_mem_erase hj), sub_self, mul_zero]
      rw [h0, add_zero]
    · have hw0 : G.w i l = 0 := by rw [mem_regulators_iff, not_not] at hl; exact hl
      have h0 : (∑ j ∈ G.regulators i, G.w i j * ((Function.update x l t) j - G.θ i j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Function.update_of_ne (fun hjl : j = l ↦ hl (hjl ▸ hj)), hx j hj, sub_self, mul_zero]
      rw [h0, hw0, zero_mul]
  have hfn : (fun t ↦ G.bcwReg i (Function.update x l t)) = fun t ↦
      Real.sigmoid ((G.w i l * G.lam) * t +
        (-G.w i l * G.lam * G.θ i l - Real.log ((2 : ℝ) ^ G.inDegree i - 1))) := by
    ext t
    rw [G.bcwReg_eq_sigmoid_sub_log hlam, hS t]
    congr 1; ring
  rw [hfn, iteratedDeriv_two_sigmoid_affine]
  have harg : (G.w i l * G.lam) * x l +
      (-G.w i l * G.lam * G.θ i l - Real.log ((2 : ℝ) ^ G.inDegree i - 1)) =
      -Real.log ((2 : ℝ) ^ G.inDegree i - 1) := by
    by_cases hl : l ∈ G.regulators i
    · rw [hx l hl]; ring
    · have hw0 : G.w i l = 0 := by rw [mem_regulators_iff, not_not] at hl; exact hl
      rw [hw0]; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ G.inDegree i - 1 := two_pow_sub_one_pos''' hm
  have hsig : Real.sigmoid (-Real.log ((2 : ℝ) ^ G.inDegree i - 1)) =
      1 / (2 : ℝ) ^ G.inDegree i := by
    rw [Real.sigmoid_def, neg_neg, Real.exp_log hpos, one_div]; ring_nf
  rw [harg, hsig]
  have h2ne : (2 : ℝ) ^ G.inDegree i ≠ 0 := by positivity
  have h8 : (8 : ℝ) ^ G.inDegree i = ((2 : ℝ) ^ G.inDegree i) ^ 3 := by
    rw [← pow_mul, mul_comm (G.inDegree i) 3, pow_mul]; norm_num
  rw [h8]
  field_simp [h2ne]

/-- Vanishing criterion (`prop:curvature_mismatch`): for `w_{il} ≠ 0`, `λ ≠ 0`, and `m_i ≥ 1`,
`∂²_{x_l} f_i^{wgt,bc}|_{cp} = 0` if and only if `m_i = 1`. -/
theorem secondPartialAt_bcwReg_eq_zero_iff {i l : Fin n} (hl : l ∈ G.regulators i)
    (hlam : G.lam ≠ 0) {x : Fin n → ℝ} (hx : G.IsCriticalPointAt i x) :
    secondPartialAt (G.bcwReg i) l x = 0 ↔ G.inDegree i = 1 := by
  have hm : 1 ≤ G.inDegree i := by rw [inDegree_def]; exact Finset.card_pos.mpr ⟨l, hl⟩
  have hwl : G.w i l ≠ 0 := G.mem_regulators_iff.mp hl
  have h2m1 : (2 : ℝ) ^ G.inDegree i - 1 ≠ 0 := (two_pow_sub_one_pos''' hm).ne'
  rw [G.secondPartialAt_bcwReg_at_criticalPoint hm hlam hx]
  simp only [div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, and_true, hwl, hlam, h2m1, or_self, false_or,
    (by positivity : (8 : ℝ) ^ G.inDegree i ≠ 0), or_false, sub_eq_zero]
  constructor
  · intro h
    have hpow : (2 : ℝ) ^ G.inDegree i = (2 : ℝ) ^ 1 := by linarith
    exact (pow_right_injective₀ (by norm_num) (by norm_num)) hpow
  · intro h; rw [h]; norm_num

end RegulatoryNetwork

end CurvatureMismatch

end Papers.arxiv_2606_04709
