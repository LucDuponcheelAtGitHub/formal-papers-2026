module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miao Lu, Yuxuan Han, Han Zhong, Zhengyuan
   Zhou, Jose Blanchet, "Robust Assortment Optimization from Observational Data",
   arXiv:2602.10696 (v3), https://arxiv.org/abs/2602.10696. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10696.ComputationEval
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Polynomial-Time Outer Bisection and Optimal Robust Assortment Solvers

This module formalizes the outer bisection solver, correctness guarantees, and evaluation
complexity bounds from Lu, Han, Zhong, Zhou, and Blanchet, *Robust Assortment Optimization from
Observational Data* (`arXiv:2602.10696v3`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_10696.outerNumSteps`, `Papers.arxiv_2602_10696.solveOptAssortmentBisect`,
  `Papers.arxiv_2602_10696.solveOptAssortmentVarying`: outer bisection (`alg: computation new 1`)
  for Example 2 and its generic helper.
* `Papers.arxiv_2602_10696.thm_computation_new_correctness`,
  `Papers.arxiv_2602_10696.thm_computation_new_complexity`,
  `Papers.arxiv_2602_10696.varyingRobustRevenue_solveOptAssortmentVarying`: repaired correctness
  and `O(N^2 * polylog)` complexity theorems (`thm: computation new`, using `B([N], v)`).
* `Papers.arxiv_2602_10696.solveOptAssortmentConst`, `Papers.arxiv_2602_10696.nonRobustBisect`,
  `Papers.arxiv_2602_10696.prop_optimal_set_general_varying`,
  `Papers.arxiv_2602_10696.prop_optimal_set_general_const`: unified polynomial-time
  approximation across all `ρ, ρ₀ ≥ 0` (`prop:_optimal_set_general`).

## Source correspondence

* `tex/preliminaries.tex`: Section 3 (`prop:_optimal_set_general`).
* `tex/algorithm.tex`: Section 4.3 (`rmk: computation`, `eq: object new`).
* `tex/appendix/computation.tex`: Appendix A.3 (`alg: computation new 1`, `rmk: computation`,
  `thm: computation new`).

## Formalization Notes

* `varyingDualBound_le_univ` establishes `B(S, v) ≤ B([N], v)`, repairing the reversed bound
  `B(∅, v)` used in `thm: computation new` (`tex/appendix/computation.tex:271, 324`); the
  algorithms and complexity bounds here use `B([N], v)` in `epsG`.
-/

public section

namespace Papers.arxiv_2602_10696

open scoped BigOperators

section OuterBisection

variable {N : ℕ}

/-- Outer bisection iteration count `M_ε = ⌈log(4 rMax / ε) / log 2⌉` (`alg: computation new 1`). -/
noncomputable def outerNumSteps (rMax eps : ℝ) : ℕ :=
  Nat.ceil (Real.log (4 * rMax / eps) / Real.log 2)

lemma outerNumSteps_def (rMax eps : ℝ) :
    outerNumSteps rMax eps = Nat.ceil (Real.log (4 * rMax / eps) / Real.log 2) := by rfl

lemma outerNumSteps_le {rMax eps : ℝ} (hrm : 0 < rMax) (heps : 0 < eps) :
    (outerNumSteps rMax eps : ℝ) ≤ Real.log (max 1 (4 * rMax / eps)) / Real.log 2 + 1 := by
  rw [outerNumSteps_def]; have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hle : 4 * rMax ≤ eps
  · have harg : Real.log (4 * rMax / eps) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos (by linarith) heps).le
        ((div_le_one heps).mpr hle)) hlog2.le
    rw [Nat.ceil_eq_zero.mpr harg]
    have hrhs : 0 ≤ Real.log (max 1 (4 * rMax / eps)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le
    push_cast; linarith
  · push Not at hle; have hgt1 : 1 < 4 * rMax / eps := (one_lt_div heps).mpr hle
    rw [max_eq_right hgt1.le]
    exact (Nat.ceil_lt_add_one (div_nonneg (Real.log_pos hgt1).le hlog2.le)).le

lemma outerNumSteps_le_of_lt {rMax eps : ℝ} (hrm : 0 < rMax) (heps : 0 < eps)
    (hlt : eps < 4 * rMax) :
    (outerNumSteps rMax eps : ℝ) ≤ Real.log (4 * rMax / eps) / Real.log 2 + 1 := by
  have h := outerNumSteps_le hrm heps; rwa [max_eq_right ((one_le_div heps).mpr hlt.le)] at h

private lemma outerNumSteps_pow_le {rMax eps : ℝ} (heps : 0 < eps) :
    rMax ≤ (2 : ℝ) ^ outerNumSteps rMax eps * (eps / 4) := by
  by_cases hle : 4 * rMax ≤ eps
  · have : (1 : ℝ) ≤ (2 : ℝ) ^ outerNumSteps rMax eps := one_le_pow₀ (by norm_num); nlinarith
  · push Not at hle
    have h := div_pow_two_ceil_le heps (d := 4 * rMax); rw [← outerNumSteps_def] at h
    have hmul := (div_le_iff₀ (by positivity)).mp h; linarith

private noncomputable def outerBisectLoop (rMax : ℝ) (v r : Fin N → ℝ)
    (c target BMax : ℝ) (B : Finset (Fin N) → ℝ) (K : ℕ) (epsG : ℝ) :
    ℕ → ℝ → ℝ → ℝ
  | 0, tLeft, tRight => (tLeft + tRight) / 2
  | m + 1, tLeft, tRight =>
    let tMid := (tLeft + tRight) / 2; let epsG' := epsG / gDerivBound (vTot v) rMax tMid
    let res := evalApproxG v r c tMid BMax B K epsG'
    if target + epsG < res.1 then outerBisectLoop rMax v r c target BMax B K epsG m tLeft tMid
    else if res.1 < target then outerBisectLoop rMax v r c target BMax B K epsG m tMid tRight
    else tMid

private noncomputable def outerBisectLoopEvals (rMax : ℝ) (v r : Fin N → ℝ)
    (c target BMax : ℝ) (B : Finset (Fin N) → ℝ) (K : ℕ) (epsG : ℝ) :
    ℕ → ℝ → ℝ → ℕ
  | 0, _, _ => 0
  | m + 1, tLeft, tRight =>
    let tMid := (tLeft + tRight) / 2; let epsG' := epsG / gDerivBound (vTot v) rMax tMid
    let evals := evalApproxGSumEvals v r c tMid BMax B K epsG'
    let res := evalApproxG v r c tMid BMax B K epsG'
    if target + epsG < res.1 then
      evals + outerBisectLoopEvals rMax v r c target BMax B K epsG m tLeft tMid
    else if res.1 < target then
      evals + outerBisectLoopEvals rMax v r c target BMax B K epsG m tMid tRight
    else evals

/-- Unified Algorithm 3 (`alg: computation new 1`): outer bisection on `t ∈ [0, rMax]` with inner
tolerance `epsG = eps / (4 * BMax)`. Returns `(t', S)` with `|S| ≤ K`. -/
noncomputable def solveOptAssortmentBisect (rMax : ℝ) (v r : Fin N → ℝ) (c target BMax : ℝ)
    (B : Finset (Fin N) → ℝ) (K : ℕ) (eps : ℝ) : ℝ × Finset (Fin N) :=
  if 0 < rMax then
    let epsG := eps / (4 * BMax); let M := outerNumSteps rMax eps
    let tMid := outerBisectLoop rMax v r c target BMax B K epsG M 0 rMax
    if 3 * eps / 4 < tMid then
      let t' := tMid - eps / 2; let epsG' := epsG / gDerivBound (vTot v) rMax t'
      (t', (evalApproxG v r c t' BMax B K epsG').2.1)
    else (0, ∅)
  else (0, ∅)

/-- Total number of `gAssortmentShift` and `gDerivNumer` evaluations performed by
`solveOptAssortmentBisect`. -/
noncomputable def solveOptAssortmentBisectEvals (rMax : ℝ) (v r : Fin N → ℝ) (c target BMax : ℝ)
    (B : Finset (Fin N) → ℝ) (K : ℕ) (eps : ℝ) : ℕ :=
  if 0 < rMax then
    let epsG := eps / (4 * BMax); let M := outerNumSteps rMax eps
    let tMid := outerBisectLoop rMax v r c target BMax B K epsG M 0 rMax
    let loopEvals := outerBisectLoopEvals rMax v r c target BMax B K epsG M 0 rMax
    if 3 * eps / 4 < tMid then
      let t' := tMid - eps / 2; let epsG' := epsG / gDerivBound (vTot v) rMax t'
      loopEvals + evalApproxGSumEvals v r c t' BMax B K epsG'
    else loopEvals
  else 0

private lemma continuousAt_gAssortmentShift_t (v r : Fin N → ℝ) (c lam : ℝ)
    (S : Finset (Fin N)) (t₀ : ℝ) :
    ContinuousAt (fun t ↦ gAssortmentShift v r c t lam S) t₀ := by
  classical
  have hsum : ∀ A : Finset (Fin N), ContinuousAt
      (fun t ↦ ∑ i ∈ A, v i * (Real.exp ((t - r i) / lam) - c)) t₀ := by
    intro A; induction A using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).div_const
        lam).rexp.sub continuousAt_const)).add ih
  simp_rw [gAssortmentShift_def, gCurveShift_def]
  exact ((continuousAt_id.div_const lam).rexp.sub continuousAt_const).add (hsum S)

private lemma gMinAboveRev_eq_target_at_opt {v r : Fin N → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, 0 ≤ r i) {c target R_star : ℝ} (hc0 : 0 < c) {B : Finset (Fin N) → ℝ}
    (hB_pos : ∀ S, 0 < B S) (K : ℕ) (hR_pos : 0 < R_star)
    (hiff_fun : ∀ t, 0 < t → (gMinFun v r c B K t ≤ target ↔ t ≤ R_star))
    (hiff_above : ∀ t, 0 < t → (gMinAboveRev v r c B K t ≤ target ↔ t ≤ R_star)) :
    gMinAboveRev v r c B K R_star = target := by
  have hle : gMinAboveRev v r c B K R_star ≤ target := (hiff_above R_star hR_pos).mpr le_rfl
  have hge_fun : target ≤ gMinFun v r c B K R_star := by
    by_contra hlt; push Not at hlt; rw [gMinFun_def] at hlt
    obtain ⟨S, _, hS_card, lam, hlam, heq⟩ :=
      exists_gAssortmentShift_eq_gMinOver (P := fun _ _ ↦ True) hv hr c hB_pos K hR_pos trivial
    have hlt_val : gAssortmentShift v r c R_star lam S < target := heq ▸ hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (continuousAt_gAssortmentShift_t v r c lam S R_star)
      (target - gAssortmentShift v r c R_star lam S) (by linarith)
    let t_plus := R_star + δ / 2
    have ht_dist : dist t_plus R_star < δ := by
      rw [Real.dist_eq, show t_plus - R_star = δ / 2 by dsimp only [t_plus]; ring,
        abs_of_pos (by linarith)]; linarith
    have hδ_lt := hδ ht_dist; rw [Real.dist_eq] at hδ_lt
    have ht_lt : gAssortmentShift v r c t_plus lam S < target := by linarith [(abs_lt.mp hδ_lt).2]
    have hgm : gMinFun v r c B K t_plus ≤ gAssortmentShift v r c t_plus lam S := by
      rw [gMinFun_def]
      exact gMinOver_le_of_mem (P := fun _ _ ↦ True) (r := r) hv hc0.le trivial hS_card hlam
    have ht_le : t_plus ≤ R_star :=
      (hiff_fun t_plus (by dsimp only [t_plus]; linarith)).mp (le_trans hgm ht_lt.le)
    dsimp only [t_plus] at ht_le; linarith
  exact le_antisymm hle (le_trans hge_fun (gMinFun_le_gMinAboveRev hv hc0.le (hB_pos ∅) K R_star))

private lemma outerBisectLoop_inv {rMax : ℝ} (v r : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, 0 ≤ r i) (hrMax : 0 < rMax) (hrm : ∀ i, r i ≤ rMax)
    {c target BMax eps R_star : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hBMax_pos : 0 < BMax) {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S)
    (hB_max : ∀ S, B S ≤ BMax)
    (hB_target : ∀ S' t l, 0 < t → 0 < l → l ≤ BMax →
      gAssortmentShift v r c t l S' ≤ target → l ≤ B S')
    (K : ℕ) (heps : 0 < eps)
    (hiff_above : ∀ t, 0 < t → (gMinAboveRev v r c B K t ≤ target ↔ t ≤ R_star))
    (hG_opt : 0 < R_star → gMinAboveRev v r c B K R_star = target) (hR0 : 0 ≤ R_star) :
    ∀ (m : ℕ) (tLeft tRight : ℝ), 0 ≤ tLeft → tLeft < tRight → tRight ≤ rMax →
      tLeft ≤ R_star → R_star ≤ tRight → tRight - tLeft ≤ (2 : ℝ) ^ m * (eps / 4) →
      let epsG := eps / (4 * BMax)
      let tMid := outerBisectLoop rMax v r c target BMax B K epsG m tLeft tRight
      R_star - eps / 4 ≤ tMid ∧ tMid ≤ R_star + eps / 4 := by
  have hsub_fn : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      (t₂ - t₁) / BMax ≤ gMinAboveRev v r c B K t₂ - gMinAboveRev v r c B K t₁ := by
    intro t₁ t₂ ht₁ ht
    have h := gMinOver_sub_ge_div (P := fun t S ↦ S ⊆ aboveRevSet r t) (r := r) (K := K) hv
      hc0.le (hB_pos ∅) (fun S _ ↦ hB_max S) hBMax_pos ht₁ ht (Finset.empty_subset _)
      (fun S hS i hi ↦ mem_aboveRevSet.mpr (le_trans ht (mem_aboveRevSet.mp (hS hi))))
    rwa [← gMinAboveRev_def, ← gMinAboveRev_def] at h
  intro m; induction m with
  | zero =>
    intro tLeft tRight _ _ _ hlo hhi hwidth
    simp only [outerBisectLoop, pow_zero, one_mul] at hwidth ⊢; constructor <;> linarith
  | succ m ih =>
    intro tLeft tRight hl hlu hu hlo hhi hwidth; simp only [outerBisectLoop]
    let epsG := eps / (4 * BMax); let tMid := (tLeft + tRight) / 2
    have htMid_pos : 0 < tMid := by dsimp only [tMid]; linarith
    have hepsG_pos : 0 < epsG := div_pos heps (by linarith)
    have hgb_pos : 0 < gDerivBound (vTot v) rMax tMid :=
      gDerivBound_pos (vTot_nonneg hv) hrMax.le htMid_pos
    let epsG' := epsG / gDerivBound (vTot v) rMax tMid
    have hfeas := evalApproxG_feasible (r := r) (t := tMid) (epsG' := epsG') hv hc0 hc1
      hBMax_pos hB_pos K
    have hG_le_res : gMinAboveRev v r c B K tMid ≤ (evalApproxG v r c tMid BMax B K epsG').1 := by
      rw [gMinAboveRev_def, hfeas.2.2.2]
      exact gMinOver_le_of_mem hv hc0.le hfeas.1 hfeas.2.1 hfeas.2.2.1
    have hwidth_half : tMid - tLeft ≤ (2 : ℝ) ^ m * (eps / 4) ∧
        tRight - tMid ≤ (2 : ℝ) ^ m * (eps / 4) := by
      rw [pow_succ] at hwidth; constructor <;> dsimp only [tMid] <;> linarith
    have hepsG'_pos : 0 < epsG' := div_pos hepsG_pos hgb_pos
    have hcancel : epsG * BMax = eps / 4 := by dsimp only [epsG]; field_simp [hBMax_pos.ne']
    split_ifs with hgt hlt
    · have hR_lt_mid : R_star < tMid := by
        by_contra hle; push Not at hle
        have hspec := evalApproxG_spec hv hr hrMax.le hrm hc0 hc1 htMid_pos hBMax_pos hB_pos hB_max
          (fun S' l hl1 hl2 hg ↦ hB_target S' tMid l htMid_pos hl1 hl2 hg) hepsG'_pos
          ((hiff_above tMid htMid_pos).mpr hle)
        rw [mul_div_cancel₀ epsG hgb_pos.ne'] at hspec
        linarith [(hiff_above tMid htMid_pos).mpr hle]
      exact ih tLeft tMid hl (by dsimp only [tMid]; linarith) (by dsimp only [tMid]; linarith)
        hlo hR_lt_mid.le hwidth_half.1
    · exact ih tMid tRight (by dsimp only [tMid]; linarith) (by dsimp only [tMid]; linarith) hu
        ((hiff_above tMid htMid_pos).mp (le_trans hG_le_res hlt.le)) hhi hwidth_half.2
    · push Not at hgt hlt
      have hG_mid_le : gMinAboveRev v r c B K tMid ≤ target + epsG := le_trans hG_le_res hgt
      rcases eq_or_lt_of_le hR0 with h0 | hR_pos
      · rw [← h0]; refine ⟨by linarith, ?_⟩; by_contra hfar; push Not at hfar
        let δ := (tMid - eps / 4) / 2
        have hδ_pos : 0 < δ := by dsimp only [δ, tMid] at hfar ⊢; linarith [h0]
        have hδ_lt : δ < tMid := by dsimp only [δ, tMid] at hfar ⊢; linarith
        have hGδ_gt : target < gMinAboveRev v r c B K δ := by
          by_contra hle; push Not at hle; rw [hiff_above δ hδ_pos, ← h0] at hle; linarith
        have hsub := hsub_fn hδ_pos.le hδ_lt.le
        have h1 := (div_le_iff₀ hBMax_pos).mp (show (tMid - δ) / BMax ≤ epsG by linarith)
        dsimp only [δ, tMid] at h1 hfar ⊢; linarith
      · have hG_R := hG_opt hR_pos
        rcases le_or_gt R_star tMid with hRm | hRm
        · have hsub := hsub_fn hR0 hRm
          have h1 := (div_le_iff₀ hBMax_pos).mp (show (tMid - R_star) / BMax ≤ epsG by linarith)
          change R_star - eps / 4 ≤ tMid ∧ tMid ≤ R_star + eps / 4; constructor <;> linarith
        · have hspec := evalApproxG_spec hv hr hrMax.le hrm hc0 hc1 htMid_pos hBMax_pos hB_pos
            hB_max (fun S' l hl1 hl2 hg ↦ hB_target S' tMid l htMid_pos hl1 hl2 hg)
            hepsG'_pos ((hiff_above tMid htMid_pos).mpr hRm.le)
          rw [mul_div_cancel₀ epsG hgb_pos.ne'] at hspec
          have hsub := hsub_fn htMid_pos.le hRm.le
          have h1 := (div_le_iff₀ hBMax_pos).mp (show (R_star - tMid) / BMax ≤ epsG by linarith)
          change R_star - eps / 4 ≤ tMid ∧ tMid ≤ R_star + eps / 4; constructor <;> linarith

private lemma evalApproxGSumEvals_le_of_epsG {rMax : ℝ} (v r : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hrMax : 0 ≤ rMax) {c BMax epsG t₀ t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hBMax_pos : 0 < BMax) {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S)
    (hB_max : ∀ S, B S ≤ BMax) (K : ℕ) (hepsG : 0 < epsG) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) :
    (evalApproxGSumEvals v r c t BMax B K (epsG / gDerivBound (vTot v) rMax t) : ℝ) ≤
      (if c = 1 then ((N * (N - 1) / 2 + 1 : ℕ) : ℝ)
        else ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ)) *
        (Real.log (max 1 (BMax * gDerivBound (vTot v) rMax t₀ / epsG)) / Real.log 2 + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgb_pos := gDerivBound_pos (vTot_nonneg hv) hrMax (lt_of_lt_of_le ht₀ ht)
  have hgb_le := gDerivBound_anti (vTot_nonneg hv) hrMax ht₀ ht
  have h1 := evalApproxGSumEvals_le (r := r) hv hc0 hc1 hB_pos hB_max K
    (div_pos hepsG hgb_pos) (t := t)
  have hnum : (evalApproxGNumIntervals v r c t BMax : ℝ) ≤
      if c = 1 then ((N * (N - 1) / 2 + 1 : ℕ) : ℝ)
      else ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ) := by
    split_ifs with hc1_eq
    · subst hc1_eq; exact_mod_cast evalApproxGNumIntervals_le_one hv t BMax
    · exact_mod_cast evalApproxGNumIntervals_le hv hc0 hc1 t BMax
  have hnum_nn : (0 : ℝ) ≤ if c = 1 then ((N * (N - 1) / 2 + 1 : ℕ) : ℝ)
      else ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ) := by split_ifs <;> exact Nat.cast_nonneg _
  have hdiv_le : BMax / (epsG / gDerivBound (vTot v) rMax t) ≤
      BMax * gDerivBound (vTot v) rMax t₀ / epsG := by
    rw [show BMax / (epsG / gDerivBound (vTot v) rMax t) =
      BMax * gDerivBound (vTot v) rMax t / epsG by field_simp [hepsG.ne', hgb_pos.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgb_le hBMax_pos.le) hepsG.le
  have hinner_nn : 0 ≤ Real.log (max 1 (BMax / (epsG / gDerivBound (vTot v) rMax t))) /
      Real.log 2 + 2 :=
    add_nonneg (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le) (by norm_num)
  have hlog_le : Real.log (max (1 : ℝ) (BMax / (epsG / gDerivBound (vTot v) rMax t))) ≤
      Real.log (max (1 : ℝ) (BMax * gDerivBound (vTot v) rMax t₀ / epsG)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl hdiv_le)
  have hinner : Real.log (max 1 (BMax / (epsG / gDerivBound (vTot v) rMax t))) / Real.log 2 + 2 ≤
      Real.log (max 1 (BMax * gDerivBound (vTot v) rMax t₀ / epsG)) / Real.log 2 + 2 :=
    add_le_add (div_le_div_of_nonneg_right hlog_le hlog2.le) le_rfl
  exact le_trans h1 (mul_le_mul hnum hinner hinner_nn hnum_nn)

private lemma outerBisectLoopEvals_le {rMax : ℝ} (v r : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hrMax : 0 < rMax) {c target BMax eps : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hBMax_pos : 0 < BMax) {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S)
    (hB_max : ∀ S, B S ≤ BMax) (K : ℕ) (heps : 0 < eps) :
    ∀ (m : ℕ) (tLeft tRight : ℝ), 0 ≤ tLeft →
      rMax / (2 : ℝ) ^ (outerNumSteps rMax eps - m) ≤ tRight - tLeft →
      m ≤ outerNumSteps rMax eps →
      (outerBisectLoopEvals rMax v r c target BMax B K (eps / (4 * BMax)) m tLeft tRight : ℝ) ≤
        (m : ℝ) * ((if c = 1 then ((N * (N - 1) / 2 + 1 : ℕ) : ℝ)
          else ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ)) *
          (Real.log (max 1 (4 * BMax ^ 2 * gDerivBound (vTot v) rMax (eps / 8) / eps)) /
            Real.log 2 + 2)) := by
  intro m; let epsG := eps / (4 * BMax)
  let numInt : ℝ := if c = 1 then ((N * (N - 1) / 2 + 1 : ℕ) : ℝ)
    else ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ)
  let innerB : ℝ := Real.log (max 1 (4 * BMax ^ 2 * gDerivBound (vTot v) rMax (eps / 8) / eps)) /
    Real.log 2 + 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinnerB_nn : 0 ≤ innerB := add_nonneg
    (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le) (by norm_num)
  have hnumInt_nn : 0 ≤ numInt := by dsimp only [numInt]; split_ifs <;> exact Nat.cast_nonneg _
  have hepsG_pos : 0 < epsG := div_pos heps (by linarith)
  have harg_eq : BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG =
      4 * BMax ^ 2 * gDerivBound (vTot v) rMax (eps / 8) / eps := by
    dsimp only [epsG]; field_simp [heps.ne', hBMax_pos.ne']
  induction m with
  | zero => intro _ _ _ _ _; simp [outerBisectLoopEvals]
  | succ m ih =>
    intro tLeft tRight hl hwidth hm; simp only [outerBisectLoopEvals]
    let M := outerNumSteps rMax eps; have hM_pos : 0 < M := lt_of_lt_of_le (Nat.succ_pos m) hm
    have hlt_4r : eps < 4 * rMax := by
      by_contra hle; push Not at hle
      have harg : Real.log (4 * rMax / eps) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (div_pos (by linarith) heps).le
          ((div_le_one heps).mpr hle)) hlog2.le
      have hM0 : M = 0 := by dsimp only [M]; rw [outerNumSteps_def]; exact Nat.ceil_eq_zero.mpr harg
      omega
    have h2M : (2 : ℝ) ^ M < 8 * rMax / eps := by
      have hM_lt : (M : ℝ) < Real.log (4 * rMax / eps) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Real.log_pos ((one_lt_div heps).mpr hlt_4r)).le hlog2.le)
      have hlog_lt : Real.log ((2 : ℝ) ^ (M - 1)) < Real.log (4 * rMax / eps) := by
        rw [Real.log_pow, Nat.cast_sub (Nat.succ_le_of_lt hM_pos), Nat.cast_one]
        exact (lt_div_iff₀ hlog2).mp (by linarith)
      have hpow_lt := (Real.log_lt_log_iff (pow_pos (by norm_num : (0 : ℝ) < 2) _)
        (div_pos (by linarith) heps)).mp hlog_lt
      rw [show M = (M - 1) + 1 by omega, pow_succ]
      linarith [hpow_lt, show 4 * rMax / eps * 2 = 8 * rMax / eps by ring]
    have hr2M : eps / 8 < rMax / (2 : ℝ) ^ M := by
      rw [lt_div_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) M)]
      have := mul_lt_mul_of_pos_left h2M (by linarith : (0 : ℝ) < eps / 8)
      linarith [show eps / 8 * (8 * rMax / eps) = rMax by field_simp [heps.ne']]
    let tMid := (tLeft + tRight) / 2
    have hpow_le : (2 : ℝ) ^ (M - (m + 1) + 1) ≤ (2 : ℝ) ^ M :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have htMid_ge : eps / 8 ≤ tMid := by
      have hhalf : rMax / (2 : ℝ) ^ (M - (m + 1) + 1) ≤ (tRight - tLeft) / 2 := by
        rw [pow_succ, ← div_div]; exact div_le_div_of_nonneg_right hwidth (by norm_num)
      have hpow_ge :=
        div_le_div_of_nonneg_left hrMax.le (pow_pos (by norm_num : (0 : ℝ) < 2) _) hpow_le
      have hmid_ge : (tRight - tLeft) / 2 ≤ tMid := by dsimp only [tMid]; linarith
      linarith [hr2M]
    have heval_step :
        (evalApproxGSumEvals v r c tMid BMax B K
          (epsG / gDerivBound (vTot v) rMax tMid) : ℝ) ≤ numInt * innerB := by
      have h := evalApproxGSumEvals_le_of_epsG v r hv hrMax.le hc0 hc1 hBMax_pos hB_pos hB_max
        K hepsG_pos (by linarith : (0 : ℝ) < eps / 8) htMid_ge
      rwa [harg_eq] at h
    have hwidth_rec : rMax / (2 : ℝ) ^ (M - m) ≤ (tRight - tLeft) / 2 := by
      rw [show M - m = (M - (m + 1)) + 1 by omega, pow_succ, ← div_div]
      exact div_le_div_of_nonneg_right hwidth (by norm_num)
    have hm_le : m ≤ M := Nat.le_of_succ_le hm
    have htMid_nn : 0 ≤ tMid := by
      have : 0 ≤ rMax / (2 : ℝ) ^ (M - m) := by positivity
      dsimp only [tMid]; linarith
    have hstep : ∀ a b : ℕ, (a : ℝ) ≤ numInt * innerB →
        (b : ℝ) ≤ (m : ℝ) * (numInt * innerB) →
        ((a + b : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (numInt * innerB) := fun a b ha hb ↦ by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
    by_cases hgt :
        target + epsG <
          (evalApproxG v r c tMid BMax B K (epsG / gDerivBound (vTot v) rMax tMid)).1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
      exact hstep _ _ heval_step (ih tLeft tMid hl (by dsimp only [tMid]; linarith) hm_le)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
      by_cases hlt :
          (evalApproxG v r c tMid BMax B K (epsG / gDerivBound (vTot v) rMax tMid)).1 < target
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact hstep _ _ heval_step
          (ih tMid tRight htMid_nn (by dsimp only [tMid]; linarith) hm_le)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) * (numInt * innerB) :=
          mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hnumInt_nn hinnerB_nn)
        rw [Nat.cast_add, Nat.cast_one]; linarith

private lemma solveOptAssortmentBisectEvals_le {rMax : ℝ} (v r : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hrMax : 0 < rMax) {c target BMax eps : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hBMax_pos : 0 < BMax) {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S)
    (hB_max : ∀ S, B S ≤ BMax) (K : ℕ) (heps : 0 < eps) :
    let epsG := eps / (4 * BMax)
    let numInt : ℝ := if c = 1 then ((N * (N - 1) / 2 + 1 : ℕ) : ℝ)
      else ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ)
    (solveOptAssortmentBisectEvals rMax v r c target BMax B K eps : ℝ) ≤
      ((outerNumSteps rMax eps : ℝ) + 1) * numInt *
        (Real.log (max 1 (BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG)) /
          Real.log 2 + 2) := by
  dsimp only
  set M := outerNumSteps rMax eps; set epsG := eps / (4 * BMax)
  set tMid := outerBisectLoop rMax v r c target BMax B K epsG M 0 rMax
  have hloop := outerBisectLoopEvals_le v r hv hrMax (c := c) (target := target) hc0 hc1
    hBMax_pos hB_pos hB_max K heps M 0 rMax le_rfl (by simp [M]) le_rfl
  have harg_eq : 4 * BMax ^ 2 * gDerivBound (vTot v) rMax (eps / 8) / eps =
      BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG := by
    dsimp only [epsG]; field_simp [heps.ne', hBMax_pos.ne']
  rw [harg_eq] at hloop
  rw [solveOptAssortmentBisectEvals, ite_eq_left_iff.mpr fun h ↦ absurd hrMax h]; dsimp only
  by_cases hgt : 3 * eps / 4 < tMid
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    have hlast := evalApproxGSumEvals_le_of_epsG v r hv hrMax.le hc0 hc1 hBMax_pos hB_pos hB_max
      K (epsG := epsG) (div_pos heps (by linarith)) (by linarith : (0 : ℝ) < eps / 8)
      (by linarith : eps / 8 ≤ tMid - eps / 2)
    rw [Nat.cast_add, mul_assoc, add_mul, one_mul]
    dsimp only [M, epsG, tMid] at hloop hlast ⊢
    linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbound_nn : 0 ≤ (if c = 1 then ((N * (N - 1) / 2 + 1 : ℕ) : ℝ)
        else ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ)) *
        (Real.log (max 1 (BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG)) /
          Real.log 2 + 2) :=
      mul_nonneg (by split_ifs <;> exact Nat.cast_nonneg _)
        (add_nonneg (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le) (by norm_num))
    rw [mul_assoc, add_mul, one_mul]
    dsimp only [M, epsG, tMid] at hloop hbound_nn ⊢
    linarith

private lemma solveOptAssortmentBisect_correct {rMax : ℝ} (v r : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hr : ∀ i, 0 ≤ r i) (hrMax : 0 < rMax) (hrm : ∀ i, r i ≤ rMax)
    {c target BMax eps R_star : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hBMax_pos : 0 < BMax) {B : Finset (Fin N) → ℝ} (hB_pos : ∀ S, 0 < B S)
    (hB_max : ∀ S, B S ≤ BMax)
    (hB_target : ∀ S' t l, 0 < t → 0 < l → l ≤ BMax →
      gAssortmentShift v r c t l S' ≤ target → l ≤ B S')
    (K : ℕ) (heps : 0 < eps)
    (hR_range : 0 ≤ R_star ∧ R_star ≤ rMax)
    (hiff_fun : ∀ t, 0 < t → (gMinFun v r c B K t ≤ target ↔ t ≤ R_star))
    (hiff_above : ∀ t, 0 < t → (gMinAboveRev v r c B K t ≤ target ↔ t ≤ R_star)) :
    let res := solveOptAssortmentBisect rMax v r c target BMax B K eps
    res.2.card ≤ K ∧ R_star - eps ≤ res.1 ∧ res.1 ≤ R_star ∧
      (eps < R_star / 2 →
        0 < res.1 ∧ R_star - 3 * eps / 4 ≤ res.1 ∧ res.1 ≤ R_star - eps / 4 ∧
        ∃ lam ∈ Set.Ioc 0 (B res.2), gAssortmentShift v r c res.1 lam res.2 ≤ target) ∧
      (0 < res.1 →
        ∃ lam ∈ Set.Ioc 0 (B res.2), gAssortmentShift v r c res.1 lam res.2 ≤ target) := by
  let M := outerNumSteps rMax eps; let epsG := eps / (4 * BMax)
  let tMid := outerBisectLoop rMax v r c target BMax B K epsG M 0 rMax
  have hmid_range := outerBisectLoop_inv v r hv hr hrMax hrm hc0 hc1 hBMax_pos hB_pos hB_max
    hB_target K heps hiff_above
    (fun hRpos ↦ gMinAboveRev_eq_target_at_opt hv hr hc0 hB_pos K hRpos hiff_fun hiff_above)
    hR_range.1 M 0 rMax le_rfl hrMax le_rfl hR_range.1 hR_range.2
    (by simpa using outerNumSteps_pow_le (rMax := rMax) heps)
  change R_star - eps / 4 ≤ tMid ∧ tMid ≤ R_star + eps / 4 at hmid_range
  rw [solveOptAssortmentBisect, ite_eq_left_iff.mpr fun h ↦ absurd hrMax h]; dsimp only
  by_cases hgt : 3 * eps / 4 < tMid
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]; dsimp only
    let t' := tMid - eps / 2; have ht'_pos : 0 < t' := by dsimp only [t']; linarith
    have ht'_le : t' ≤ R_star := by dsimp only [t']; linarith
    have hepsG_pos : 0 < epsG := div_pos heps (by linarith)
    have hgb_pos := gDerivBound_pos (vTot_nonneg hv) hrMax.le ht'_pos
    let epsG' := epsG / gDerivBound (vTot v) rMax t'
    have hfeas := evalApproxG_feasible (r := r) (t := t') (epsG' := epsG') hv hc0 hc1
      hBMax_pos hB_pos K
    have hG_R := gMinAboveRev_eq_target_at_opt hv hr hc0 hB_pos K (by linarith : 0 < R_star)
      hiff_fun hiff_above
    have hsub := gMinOver_sub_ge_div (P := fun t S ↦ S ⊆ aboveRevSet r t) (r := r) (K := K) hv
      hc0.le (hB_pos ∅) (fun S _ ↦ hB_max S) hBMax_pos ht'_pos.le ht'_le
      (Finset.empty_subset _) (fun S hS i hi ↦ mem_aboveRevSet.mpr
        (le_trans ht'_le (mem_aboveRevSet.mp (hS hi))))
    rw [← gMinAboveRev_def, ← gMinAboveRev_def, hG_R] at hsub
    have hG_t'_le : gMinAboveRev v r c B K t' + epsG ≤ target := by
      have : epsG ≤ (R_star - t') / BMax := by
        rw [show epsG = (eps / 4) / BMax by dsimp only [epsG]; ring]
        exact div_le_div_of_nonneg_right (by dsimp only [t']; linarith) hBMax_pos.le
      linarith
    have hspec := evalApproxG_spec hv hr hrMax.le hrm hc0 hc1 ht'_pos hBMax_pos hB_pos hB_max
      (fun S' l hl1 hl2 hg ↦ hB_target S' t' l ht'_pos hl1 hl2 hg) (div_pos hepsG_pos hgb_pos)
      (by linarith [hepsG_pos])
    rw [mul_div_cancel₀ epsG hgb_pos.ne'] at hspec
    have hex : ∃ lam ∈ Set.Ioc 0 (B (evalApproxG v r c t' BMax B K epsG').2.1),
        gAssortmentShift v r c t' lam (evalApproxG v r c t' BMax B K epsG').2.1 ≤ target :=
      ⟨(evalApproxG v r c t' BMax B K epsG').2.2, hfeas.2.2.1, by rw [← hfeas.2.2.2]; linarith⟩
    refine ⟨hfeas.2.1, by linarith, ht'_le,
      fun _ ↦ ⟨ht'_pos, by linarith, by linarith, hex⟩,
      fun _ ↦ hex⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]; dsimp only
    refine ⟨Nat.zero_le K, by linarith, hR_range.1,
      fun hlt ↦ absurd (by linarith : 3 * eps / 4 < tMid) hgt, fun h0 ↦ absurd h0 (lt_irrefl _)⟩

/-- Algorithm 3 specialized to Example 2 (`pr2bvObj`), setting `c = 1`, `target = -aDagger`,
`B = varyingDualBound rMax v vTotVal ρ₀`, and `BMax = B([N], v)`. -/
noncomputable def solveOptAssortmentVarying (rMax : ℝ) (r v : Fin N → ℝ) (vTotVal ρ₀ : ℝ)
    (K : ℕ) (eps : ℝ) : ℝ × Finset (Fin N) :=
  solveOptAssortmentBisect rMax v r 1 (-aDagger vTotVal ρ₀)
    (varyingDualBound rMax v vTotVal ρ₀ Finset.univ) (varyingDualBound rMax v vTotVal ρ₀) K eps

/-- Evaluation count of `solveOptAssortmentVarying`. -/
noncomputable def solveOptAssortmentVaryingEvals (rMax : ℝ) (r v : Fin N → ℝ) (vTotVal ρ₀ : ℝ)
    (K : ℕ) (eps : ℝ) : ℕ :=
  solveOptAssortmentBisectEvals rMax v r 1 (-aDagger vTotVal ρ₀)
    (varyingDualBound rMax v vTotVal ρ₀ Finset.univ) (varyingDualBound rMax v vTotVal ρ₀) K eps

private lemma solveOptAssortmentVarying_core {rMax : ℝ} (hrMax : 0 < rMax) {r v : Fin N → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    (K : ℕ) {eps : ℝ} (heps : 0 < eps) :
    let R_star := optAssortmentValue (pr2bvObj r v vTotVal ρ₀) K
    let res := solveOptAssortmentVarying rMax r v vTotVal ρ₀ K eps
    res.2.card ≤ K ∧ R_star - eps ≤ res.1 ∧ res.1 ≤ R_star ∧ R_star ≤ rMax ∧
      (eps < R_star / 2 →
        0 < res.1 ∧ R_star - 3 * eps / 4 ≤ res.1 ∧ res.1 ≤ R_star - eps / 4 ∧
        ∃ lam ∈ Set.Ioc 0 (varyingDualBound rMax v vTotVal ρ₀ res.2),
          gAssortment v r res.1 lam res.2 ≤ -aDagger vTotVal ρ₀) ∧
      (0 < res.1 →
        ∃ lam ∈ Set.Ioc 0 (varyingDualBound rMax v vTotVal ρ₀ res.2),
          gAssortment v r res.1 lam res.2 ≤ -aDagger vTotVal ρ₀) := by
  let B := varyingDualBound rMax v vTotVal ρ₀
  have hB_pos : ∀ S, 0 < B S := fun S ↦ varyingDualBound_pos hrMax hv hvTot hρ₀ ha S
  have hB_max : ∀ S, B S ≤ B Finset.univ :=
    fun S ↦ varyingDualBound_le_univ hrMax.le hv hvTot hρ₀ ha S
  have hB_target : ∀ S' t l, 0 < t → 0 < l → l ≤ B Finset.univ →
      gAssortmentShift v r 1 t l S' ≤ -aDagger vTotVal ρ₀ → l ≤ B S' := by
    intro S' t l ht hl _ hg; rw [← gAssortment_eq_gAssortmentShift] at hg
    have hdual := lt_of_lt_of_le ht ((le_varyingDualObj_iff_gAssortment_le hv ha S' hl).mpr hg)
    by_contra hgt; push Not at hgt
    exact absurd hdual (not_lt.mpr (varyingDualObj_neg_of_gt_varyingDualBound hrMax.le hrm hv
      hvTot hρ₀ ha hgt).le)
  have hR_range : 0 ≤ optAssortmentValue (pr2bvObj r v vTotVal ρ₀) K ∧
      optAssortmentValue (pr2bvObj r v vTotVal ρ₀) K ≤ rMax := by
    obtain ⟨S_opt, hS_opt⟩ := exists_isOptAssortment (pr2bvObj r v vTotVal ρ₀) K
    rw [← hS_opt.obj_eq_optAssortmentValue, pr2bvObj_def]
    exact ⟨le_csSup (bddAbove_varyingDualObj hrMax.le hrm hv hvTot hρ₀.le ha S_opt)
        ⟨0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩,
      csSup_le (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩)
        fun _ ⟨l, hl, hle⟩ ↦ hle ▸ varyingDualObj_le_rMax hrMax.le hrm hv hvTot hρ₀.le ha hl⟩
  obtain ⟨hcard, hlo, hhi, hpos, h0⟩ := solveOptAssortmentBisect_correct v r hv hr hrMax hrm
    zero_lt_one le_rfl (hB_pos Finset.univ) hB_pos hB_max hB_target K heps hR_range
    (fun t ht ↦ by
      dsimp only [B]; rw [← gMinVarying_def]
      exact gMinVarying_le_iff_le_opt hr hrMax hrm hv hvTot hρ₀ ha K ht)
    (fun t ht ↦ gMinAboveRev_varying_le_iff_le_opt hr hrMax hrm hv hvTot hρ₀ ha K ht)
  refine ⟨hcard, hlo, hhi, hR_range.2, ?_, ?_⟩
  · intro heps_lt; obtain ⟨h1, h2, h3, lam, hlam, hg⟩ := hpos heps_lt
    exact ⟨h1, h2, h3, lam, hlam, by rwa [gAssortment_eq_gAssortmentShift]⟩
  · intro h1; obtain ⟨lam, hlam, hg⟩ := h0 h1
    exact ⟨lam, hlam, by rwa [gAssortment_eq_gAssortmentShift]⟩

private lemma le_pr2bvObj_of_gAssortment_le {rMax : ℝ} (hrMax : 0 ≤ rMax) {r v : Fin N → ℝ}
    (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal)
    (hρ₀ : 0 ≤ ρ₀) (ha : aDagger vTotVal ρ₀ < 1) {S : Finset (Fin N)} {t lam : ℝ}
    (hlam : 0 < lam) (hg : gAssortment v r t lam S ≤ -aDagger vTotVal ρ₀) :
    t ≤ pr2bvObj r v vTotVal ρ₀ S := by
  have hdual := (le_varyingDualObj_iff_gAssortment_le hv ha S hlam).mpr hg
  rw [pr2bvObj_def]
  exact le_trans hdual (le_csSup (bddAbove_varyingDualObj hrMax hrm hv hvTot hρ₀ ha S)
    ⟨lam, Set.mem_Ici.mpr hlam.le, rfl⟩)

/-- Theorem `thm: computation new` (part 1, repaired with `B([N], v)`): correctness of
Algorithm 3 for Example 2 and Remark `rmk: computation`. -/
theorem thm_computation_new_correctness {rMax : ℝ} (hrMax : 0 < rMax) {r v : Fin N → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    (K : ℕ) {eps : ℝ} (heps : 0 < eps)
    (heps_lt : eps < optAssortmentValue (pr2bvObj r v vTotVal ρ₀) K / 2) :
    let R_star := optAssortmentValue (pr2bvObj r v vTotVal ρ₀) K
    let res := solveOptAssortmentVarying rMax r v vTotVal ρ₀ K eps
    res.2.card ≤ K ∧ R_star - eps ≤ res.1 ∧ res.1 ≤ R_star ∧
      R_star - eps ≤ pr2bvObj r v vTotVal ρ₀ res.2 ∧
      ∃ lam ∈ Set.Ioc 0 (varyingDualBound rMax v vTotVal ρ₀ res.2),
        gAssortment v r res.1 lam res.2 ≤ -aDagger vTotVal ρ₀ := by
  obtain ⟨hcard, hlo, hhi, _, hpos, _⟩ :=
    solveOptAssortmentVarying_core hrMax hr hrm hv hvTot hρ₀ ha K heps
  obtain ⟨_, _, _, lam, hlam_ioc, hlam_g⟩ := hpos heps_lt
  exact ⟨hcard, hlo, hhi, le_trans hlo (le_pr2bvObj_of_gAssortment_le hrMax.le hrm hv hvTot
    hρ₀.le ha hlam_ioc.1 hlam_g), lam, hlam_ioc, hlam_g⟩

private lemma solveOptAssortmentVaryingEvals_le {rMax : ℝ} (hrMax : 0 < rMax) {r v : Fin N → ℝ}
    (hv : ∀ i, 0 ≤ v i) {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀)
    (ha : aDagger vTotVal ρ₀ < 1) (K : ℕ) {eps : ℝ} (heps : 0 < eps) :
    let BMax := varyingDualBound rMax v vTotVal ρ₀ Finset.univ
    let epsG := eps / (4 * BMax)
    (solveOptAssortmentVaryingEvals rMax r v vTotVal ρ₀ K eps : ℝ) ≤
      ((outerNumSteps rMax eps : ℝ) + 1) * ((N * (N - 1) / 2 + 1 : ℕ) : ℝ) *
        (Real.log (max 1 (BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG)) /
          Real.log 2 + 2) := by
  let B := varyingDualBound rMax v vTotVal ρ₀
  have hB_pos : ∀ S, 0 < B S := fun S ↦ varyingDualBound_pos hrMax hv hvTot hρ₀ ha S
  have hB_max : ∀ S, B S ≤ B Finset.univ :=
    fun S ↦ varyingDualBound_le_univ hrMax.le hv hvTot hρ₀ ha S
  simpa only [ite_true, solveOptAssortmentVaryingEvals] using
    solveOptAssortmentBisectEvals_le v r hv hrMax zero_lt_one le_rfl (hB_pos Finset.univ)
      hB_pos hB_max K heps (target := -aDagger vTotVal ρ₀)

/-- Theorem `thm: computation new` (part 2): outer iteration count, `O(N^2)` subinterval count,
inner bisection complexity, and total evaluation bound for `solveOptAssortmentVarying`. -/
theorem thm_computation_new_complexity {rMax : ℝ} (hrMax : 0 < rMax) {r v : Fin N → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {vTotVal ρ₀ : ℝ} (hvTot : 0 ≤ vTotVal) (hρ₀ : 0 < ρ₀) (ha : aDagger vTotVal ρ₀ < 1)
    (K : ℕ) {eps : ℝ} (heps : 0 < eps)
    (heps_lt : eps < optAssortmentValue (pr2bvObj r v vTotVal ρ₀) K / 2) :
    let B := varyingDualBound rMax v vTotVal ρ₀
    let BMax := B Finset.univ; let epsG := eps / (4 * BMax)
    (outerNumSteps rMax eps : ℝ) ≤ Real.log (4 * rMax / eps) / Real.log 2 + 1 ∧
      (∀ t : ℝ, evalApproxGNumIntervals v r 1 t BMax ≤ N * (N - 1) / 2 + 1) ∧
      (∀ t epsG' : ℝ, 0 < epsG' →
        (evalApproxGSumEvals v r 1 t BMax B K epsG' : ℝ) ≤
          ((N * (N - 1) / 2 + 1 : ℕ) : ℝ) *
            (Real.log (max 1 (BMax / epsG')) / Real.log 2 + 2)) ∧
      (solveOptAssortmentVaryingEvals rMax r v vTotVal ρ₀ K eps : ℝ) ≤
        ((outerNumSteps rMax eps : ℝ) + 1) * ((N * (N - 1) / 2 + 1 : ℕ) : ℝ) *
          (Real.log (max 1 (BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG)) /
            Real.log 2 + 2) := by
  let B := varyingDualBound rMax v vTotVal ρ₀; let BMax := B Finset.univ
  have hB_pos : ∀ S, 0 < B S := fun S ↦ varyingDualBound_pos hrMax hv hvTot hρ₀ ha S
  have hB_max : ∀ S, B S ≤ BMax := fun S ↦ varyingDualBound_le_univ hrMax.le hv hvTot hρ₀ ha S
  have hR_le_rMax := (solveOptAssortmentVarying_core hrMax hr hrm hv hvTot hρ₀ ha K heps).2.2.2.1
  have hper : ∀ t epsG' : ℝ, 0 < epsG' →
      (evalApproxGSumEvals v r 1 t BMax B K epsG' : ℝ) ≤
        ((N * (N - 1) / 2 + 1 : ℕ) : ℝ) * (Real.log (max 1 (BMax / epsG')) / Real.log 2 + 2) := by
    intro t epsG' heps'
    have h1 := evalApproxGSumEvals_le (r := r) hv zero_lt_one le_rfl hB_pos hB_max K heps' (t := t)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrhs_nn : 0 ≤ Real.log (max 1 (BMax / epsG')) / Real.log 2 + 2 :=
      add_nonneg (div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le) (by norm_num)
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (evalApproxGNumIntervals_le_one hv t BMax)) hrhs_nn)
  exact ⟨outerNumSteps_le_of_lt hrMax heps (by linarith),
    fun t ↦ evalApproxGNumIntervals_le_one hv t BMax, hper,
    solveOptAssortmentVaryingEvals_le hrMax hv hvTot hρ₀ ha K heps⟩

/-- Specialization of `solveOptAssortmentVarying` to `varyingRobustRevenue` (`vTotVal = vTot v`). -/
theorem varyingRobustRevenue_solveOptAssortmentVarying {rMax : ℝ} (hrMax : 0 < rMax)
    {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (K : ℕ) {eps : ℝ}
    (heps : 0 < eps) :
    let res := solveOptAssortmentVarying rMax r v (vTot v) ρ₀ K eps
    res.2.card ≤ K ∧
      optAssortmentValue (varyingRobustRevenue r v hv ρ₀) K - eps ≤
        varyingRobustRevenue r v hv ρ₀ res.2 := by
  have heq_obj : varyingRobustRevenue r v hv ρ₀ = pr2bvObj r v (vTot v) ρ₀ :=
    funext fun S ↦ varyingRobustRevenue_eq_pr2bvObj hr hv hρ₀.le ha S
  rw [heq_obj]
  obtain ⟨hcard, hlo, _, _, _, hex⟩ :=
    solveOptAssortmentVarying_core hrMax hr hrm hv (vTot_nonneg hv) hρ₀ ha K heps
  refine ⟨hcard, ?_⟩
  by_cases hpos : 0 < (solveOptAssortmentVarying rMax r v (vTot v) ρ₀ K eps).1
  · obtain ⟨lam, hlam_ioc, hlam_g⟩ := hex hpos
    exact le_trans hlo (le_pr2bvObj_of_gAssortment_le hrMax.le hrm hv (vTot_nonneg hv)
      hρ₀.le ha hlam_ioc.1 hlam_g)
  · push Not at hpos
    have h0 : 0 ≤ pr2bvObj r v (vTot v) ρ₀
        (solveOptAssortmentVarying rMax r v (vTot v) ρ₀ K eps).2 := by
      rw [pr2bvObj_def]
      exact le_csSup (bddAbove_varyingDualObj hrMax.le hrm hv (vTot_nonneg hv) hρ₀.le ha _)
        ⟨0, Set.mem_Ici.mpr le_rfl, varyingDualObj_zero _ _ _ _ _⟩
    linarith

end OuterBisection

section GeneralOptimalSet

variable {N : ℕ}

/-- Algorithm 3 specialized to Example 1 (`constRobustRevenue`, `0 < ρ`), using `c = exp(-ρ)`,
`target = 0`, and `B _ = rMax / ρ`. -/
noncomputable def solveOptAssortmentConst (rMax : ℝ) (r v : Fin N → ℝ) (ρ : ℝ)
    (K : ℕ) (eps : ℝ) : ℝ × Finset (Fin N) :=
  solveOptAssortmentBisect rMax v r (Real.exp (-ρ)) 0 (rMax / ρ) (fun _ ↦ rMax / ρ) K eps

/-- Evaluation count of `solveOptAssortmentConst`. -/
noncomputable def solveOptAssortmentConstEvals (rMax : ℝ) (r v : Fin N → ℝ) (ρ : ℝ)
    (K : ℕ) (eps : ℝ) : ℕ :=
  solveOptAssortmentBisectEvals rMax v r (Real.exp (-ρ)) 0 (rMax / ρ) (fun _ ↦ rMax / ρ) K eps

/-- Correctness and evaluation complexity of `solveOptAssortmentConst` for Example 1 with
`0 < ρ` and `0 < rMax`. -/
theorem const_solveOptAssortment_correct {rMax : ℝ} (hrMax : 0 < rMax) {r v : Fin N → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ : ℝ} (hρ : 0 < ρ) (K : ℕ) {eps : ℝ} (heps : 0 < eps) :
    let BMax := rMax / ρ; let epsG := eps / (4 * BMax)
    let res := solveOptAssortmentConst rMax r v ρ K eps
    res.2.card ≤ K ∧
      optAssortmentValue (constRobustRevenue r v hv ρ) K - eps ≤
        constRobustRevenue r v hv ρ res.2 ∧
      (solveOptAssortmentConstEvals rMax r v ρ K eps : ℝ) ≤
        ((outerNumSteps rMax eps : ℝ) + 1) * ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ) *
          (Real.log (max 1 (BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG)) /
            Real.log 2 + 2) := by
  let BMax := rMax / ρ; let B : Finset (Fin N) → ℝ := fun _ ↦ BMax
  have hBMax : 0 < BMax := div_pos hrMax hρ
  have hB_pos : ∀ S, 0 < B S := fun _ ↦ hBMax
  have hB_max : ∀ S, B S ≤ BMax := fun _ ↦ le_rfl
  have hc0 : 0 < Real.exp (-ρ) := Real.exp_pos _
  have hc1 : Real.exp (-ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hR_range : 0 ≤ optAssortmentValue (constRobustRevenue r v hv ρ) K ∧
      optAssortmentValue (constRobustRevenue r v hv ρ) K ≤ rMax := by
    obtain ⟨S_opt, hS_opt⟩ := exists_isOptAssortment (constRobustRevenue r v hv ρ) K
    rw [← hS_opt.obj_eq_optAssortmentValue, constRobustRevenue_def]
    exact ⟨robustRevenue_nonneg hr _ _, robustRevenue_le hr hrMax.le hrm _ _⟩
  obtain ⟨hcard, hlo, _, _, hex⟩ := solveOptAssortmentBisect_correct v r hv hr hrMax hrm
    hc0 hc1 hBMax hB_pos hB_max (fun _ _ l _ _ hl _ ↦ hl) K heps hR_range
    (fun t ht ↦ by
      dsimp only [B, BMax]; rw [← gMinConst_def]
      exact gMinConst_le_iff_le_opt hr hrMax hrm hv hρ K ht)
    (fun t ht ↦ gMinAboveRev_const_le_iff_le_opt hr hrMax hrm hv hρ K ht)
  have hrev : optAssortmentValue (constRobustRevenue r v hv ρ) K - eps ≤
      constRobustRevenue r v hv ρ (solveOptAssortmentConst rMax r v ρ K eps).2 := by
    by_cases hpos : 0 < (solveOptAssortmentConst rMax r v ρ K eps).1
    · obtain ⟨lam, hlam_ioc, hlam_g⟩ := hex hpos
      have hdual := (le_constDualObj_iff_gAssortmentShift_le hv ρ _ hlam_ioc.1).mpr hlam_g
      exact le_trans hlo (le_trans hdual (constDualObj_le_constRobustRevenue hr hv hρ.le
        hlam_ioc.1.le _))
    · push Not at hpos; dsimp only [solveOptAssortmentConst] at hpos ⊢
      have h0 : 0 ≤ constRobustRevenue r v hv ρ (solveOptAssortmentBisect rMax v r
          (Real.exp (-ρ)) 0 (rMax / ρ) (fun _ ↦ rMax / ρ) K eps).2 := by
        rw [constRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
      linarith
  have hevals := solveOptAssortmentBisectEvals_le v r hv hrMax (c := Real.exp (-ρ)) (target := 0)
    hc0 hc1 hBMax hB_pos hB_max K heps
  have hne1 : Real.exp (-ρ) ≠ 1 := (Real.exp_lt_one_iff.mpr (by linarith)).ne
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1] at hevals
  exact ⟨hcard, hrev, hevals⟩

private noncomputable def nonRobustBest (v r : Fin N → ℝ) (K : ℕ) (t : ℝ) : Finset (Fin N) :=
  selectTopK (fun i ↦ v i * (t - r i)) (aboveRevSet r t) K

private noncomputable def nonRobustVal (v r : Fin N → ℝ) (K : ℕ) (t : ℝ) : ℝ :=
  t + ∑ i ∈ nonRobustBest v r K t, v i * (t - r i)

private noncomputable def nonRobustLoop (v r : Fin N → ℝ) (K : ℕ) :
    ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, l, u => (l, u)
  | m + 1, l, u =>
    let mid := (l + u) / 2
    if nonRobustVal v r K mid ≤ 0 then nonRobustLoop v r K m mid u
    else nonRobustLoop v r K m l mid

/-- Exact `M_ε`-step Dinkelbach bisection solver for the non-robust MNL special case (`ρ = 0`,
or equivalently `ρ₀ = 0`). Returns `(t', S)` with `|S| ≤ K`. -/
noncomputable def nonRobustBisect (rMax : ℝ) (v r : Fin N → ℝ) (K : ℕ) (eps : ℝ) :
    ℝ × Finset (Fin N) :=
  if 0 < rMax then
    let M := outerNumSteps rMax eps; let p := nonRobustLoop v r K M 0 rMax
    (p.1, if 0 < p.1 then nonRobustBest v r K p.1 else ∅)
  else (0, ∅)

private lemma constRobustRevenue_zero_eq {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) :
    constRobustRevenue r v hv 0 S = (∑ i ∈ S, v i * r i) / totalAttr v S := by
  rw [constRobustRevenue_def, robustRevenue_zero hr, expectedRevenue_def,
    ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
      rw [toReal_mnlPMF_apply, mnlWeight_succ_of_notMem v hi, zero_mul], Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [toReal_mnlPMF_apply, mnlWeight_succ_of_mem v hi, div_mul_eq_mul_div]

private lemma nonRobust_iff_S {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i) (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) (t : ℝ) :
    t ≤ constRobustRevenue r v hv 0 S ↔ t + ∑ i ∈ S, v i * (t - r i) ≤ 0 := by
  rw [constRobustRevenue_zero_eq hr hv S, le_div_iff₀ (totalAttr_pos hv S), totalAttr_def,
    show ∑ i ∈ S, v i * (t - r i) = (∑ i ∈ S, v i) * t - ∑ i ∈ S, v i * r i by
      rw [Finset.sum_congr rfl (fun i _ ↦ mul_sub (v i) t (r i)),
        Finset.sum_sub_distrib, Finset.sum_mul]]
  constructor <;> intro h <;> linarith

private lemma nonRobustVal_le_iff_le_opt {r v : Fin N → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hv : ∀ i, 0 ≤ v i) (K : ℕ) (t : ℝ) :
    nonRobustVal v r K t ≤ 0 ↔
      t ≤ optAssortmentValue (constRobustRevenue r v hv 0) K := by
  constructor
  · intro hle
    exact le_trans ((nonRobust_iff_S hr hv _ t).mpr hle)
      (le_optAssortmentValue _ (selectTopK_card_le _ _ _))
  · intro hopt
    obtain ⟨S_star, hS_opt⟩ := exists_isOptAssortment (constRobustRevenue r v hv 0) K
    have hS_val := (nonRobust_iff_S hr hv S_star t).mp
      (hS_opt.obj_eq_optAssortmentValue.symm ▸ hopt)
    have hdrop : t + ∑ i ∈ S_star ∩ aboveRevSet r t, v i * (t - r i) ≤
        t + ∑ i ∈ S_star, v i * (t - r i) := by
      rw [add_le_add_iff_left]
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun i hi hi_not ↦ ?_
      have hlt : r i < t := by
        by_contra hle; exact hi_not (Finset.mem_inter.mpr ⟨hi, mem_aboveRevSet.mpr (not_lt.mp hle)⟩)
      exact mul_nonneg (hv i) (by linarith)
    have htop := sum_le_of_topK (g := fun i ↦ v i * (t - r i))
      (selectTopK_subset _ _ _) (selectTopK_card_eq _ _ _) Finset.inter_subset_right
      (le_trans (Finset.card_le_card Finset.inter_subset_left) (isOptAssortment_iff.mp hS_opt).1)
      (fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hv i) (sub_nonpos.mpr (mem_aboveRevSet.mp hi)))
      (selectTopK_sorted _ _ _)
    rw [nonRobustVal, nonRobustBest]; linarith

lemma nonRobustBisect_correct {rMax : ℝ} (hrMax : 0 ≤ rMax) {r v : Fin N → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    (K : ℕ) {eps : ℝ} (heps : 0 < eps) :
    let res := nonRobustBisect rMax v r K eps
    res.2.card ≤ K ∧
      optAssortmentValue (constRobustRevenue r v hv 0) K - eps ≤
        constRobustRevenue r v hv 0 res.2 := by
  let R_star := optAssortmentValue (constRobustRevenue r v hv 0) K
  have hR_range : 0 ≤ R_star ∧ R_star ≤ rMax := by
    obtain ⟨S_opt, hS_opt⟩ := exists_isOptAssortment (constRobustRevenue r v hv 0) K
    dsimp only [R_star]; rw [← hS_opt.obj_eq_optAssortmentValue, constRobustRevenue_def]
    exact ⟨robustRevenue_nonneg hr _ _, robustRevenue_le hr hrMax hrm _ _⟩
  rw [nonRobustBisect]; split_ifs with hrpos
  · let M := outerNumSteps rMax eps
    have hloop_inv : ∀ (m : ℕ) (l u : ℝ), 0 ≤ l → l ≤ R_star → R_star ≤ u →
        u - l ≤ (2 : ℝ) ^ m * eps →
        let p := nonRobustLoop v r K m l u
        0 ≤ p.1 ∧ p.1 ≤ R_star ∧ R_star ≤ p.2 ∧ p.2 - p.1 ≤ eps := by
      intro m; induction m with
      | zero => intro l u hl hlo hhi hw; simpa [nonRobustLoop] using ⟨hl, hlo, hhi, by linarith⟩
      | succ m ih =>
        intro l u hl hlo hhi hw; simp only [nonRobustLoop]
        have hw_half : (l + u) / 2 - l ≤ (2 : ℝ) ^ m * eps ∧
            u - (l + u) / 2 ≤ (2 : ℝ) ^ m * eps := by
          rw [pow_succ] at hw; constructor <;> linarith
        split_ifs with hle
        · exact ih ((l + u) / 2) u (by linarith)
            ((nonRobustVal_le_iff_le_opt hr hv K _).mp hle) hhi hw_half.2
        · have hR_lt : R_star < (l + u) / 2 := by
            by_contra hle2; exact hle ((nonRobustVal_le_iff_le_opt hr hv K _).mpr (not_lt.mp hle2))
          exact ih l ((l + u) / 2) hl hlo hR_lt.le hw_half.1
    have hwidth : rMax - 0 ≤ (2 : ℝ) ^ M * eps := by
      have h := outerNumSteps_pow_le (rMax := rMax) heps; nlinarith
    obtain ⟨_, hp_le, hR_le, hpw⟩ := hloop_inv M 0 rMax le_rfl hR_range.1 hR_range.2 hwidth
    dsimp only; split_ifs with hp_pos
    · have hval : nonRobustVal v r K (nonRobustLoop v r K M 0 rMax).1 ≤ 0 :=
        (nonRobustVal_le_iff_le_opt hr hv K _).mpr hp_le
      rw [nonRobustVal] at hval
      have hrev := (nonRobust_iff_S hr hv _ _).mpr hval
      exact ⟨selectTopK_card_le _ _ _, by linarith⟩
    · have h0 : 0 ≤ constRobustRevenue r v hv 0 ∅ := by
        rw [constRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
      exact ⟨Nat.zero_le K, by linarith⟩
  · have hR0 : R_star = 0 := le_antisymm (by linarith [hR_range.2]) hR_range.1
    have h0 : 0 ≤ constRobustRevenue r v hv 0 ∅ := by
      rw [constRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
    exact ⟨Nat.zero_le K, by linarith⟩

/-- Proposition 4 (`prop:_optimal_set_general`) for Example 2 (`varyingRobustRevenue`): for every
`0 ≤ rMax`, `0 ≤ ρ₀` with `aDagger (vTot v) ρ₀ < 1`, and `0 < eps`, there exists an explicit
`eps`-optimal assortment `S` (`|S| ≤ K`) found using `O(N^2 * polylog(rMax, B([N], v), 1/eps))`
evaluations. -/
theorem prop_optimal_set_general_varying {rMax : ℝ} (hrMax : 0 ≤ rMax) {r v : Fin N → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (ha : aDagger (vTot v) ρ₀ < 1) (K : ℕ) {eps : ℝ}
    (heps : 0 < eps) :
    ∃ (S : Finset (Fin N)) (evals : ℕ),
      S.card ≤ K ∧
      optAssortmentValue (varyingRobustRevenue r v hv ρ₀) K - eps ≤
        varyingRobustRevenue r v hv ρ₀ S ∧
      (0 < rMax → 0 < ρ₀ →
        let BMax := varyingDualBound rMax v (vTot v) ρ₀ Finset.univ
        let epsG := eps / (4 * BMax)
        (evals : ℝ) ≤ ((outerNumSteps rMax eps : ℝ) + 1) * ((N * (N - 1) / 2 + 1 : ℕ) : ℝ) *
          (Real.log (max 1 (BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG)) /
            Real.log 2 + 2)) ∧
      (rMax = 0 ∨ ρ₀ = 0 →
        (evals : ℝ) ≤ Real.log (max 1 (4 * rMax / eps)) / Real.log 2 + 1) := by
  rcases eq_or_lt_of_le hrMax with rfl | hrMax_pos
  · refine ⟨∅, 0, Nat.zero_le K, ?_, fun h ↦ absurd h (lt_irrefl _), fun _ ↦ ?_⟩
    · obtain ⟨S_opt, hS_opt⟩ := exists_isOptAssortment (varyingRobustRevenue r v hv ρ₀) K
      rw [← hS_opt.obj_eq_optAssortmentValue, varyingRobustRevenue_def]
      have hle := robustRevenue_le hr le_rfl hrm (mnlPMF v hv S_opt) (varyingRadius v ρ₀ S_opt)
      have h0 : 0 ≤ varyingRobustRevenue r v hv ρ₀ ∅ := by
        rw [varyingRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
      linarith
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 ≤ Real.log (max 1 (4 * (0 : ℝ) / eps)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le
      linarith
  · rcases eq_or_lt_of_le hρ₀ with rfl | hρ₀_pos
    · have heq : ∀ S, varyingRobustRevenue r v hv 0 S = constRobustRevenue r v hv 0 S := fun S ↦ by
        rw [varyingRobustRevenue_def, constRobustRevenue_def, varyingRadius_eq_neg_log hv ha S]
        simp [aDagger_def]
      let res := nonRobustBisect rMax v r K eps
      have hcor := nonRobustBisect_correct hrMax hr hrm hv K heps
      refine ⟨res.2, outerNumSteps rMax eps, hcor.1, ?_, fun _ h0 ↦ absurd h0 (lt_irrefl _),
        fun _ ↦ outerNumSteps_le hrMax_pos heps⟩
      simpa only [show optAssortmentValue (varyingRobustRevenue r v hv 0) K =
        optAssortmentValue (constRobustRevenue r v hv 0) K by congr 1; exact funext heq, heq]
        using hcor.2
    · let res := solveOptAssortmentVarying rMax r v (vTot v) ρ₀ K eps
      have hcor :=
        varyingRobustRevenue_solveOptAssortmentVarying hrMax_pos hr hrm hv hρ₀_pos ha K heps
      refine ⟨res.2, solveOptAssortmentVaryingEvals rMax r v (vTot v) ρ₀ K eps, hcor.1, hcor.2,
        fun _ _ ↦ solveOptAssortmentVaryingEvals_le hrMax_pos hv (vTot_nonneg hv) hρ₀_pos ha K heps,
        fun h ↦ by rcases h with h | h <;> linarith⟩

/-- Proposition 4 (`prop:_optimal_set_general`) for Example 1 (`constRobustRevenue`): for every
`0 ≤ rMax`, `0 ≤ ρ`, and `0 < eps`, there exists an explicit `eps`-optimal assortment `S`
(`|S| ≤ K`) found using `O(N^2 * polylog(rMax, rMax/ρ, 1/eps))` evaluations. -/
theorem prop_optimal_set_general_const {rMax : ℝ} (hrMax : 0 ≤ rMax) {r v : Fin N → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hrm : ∀ i, r i ≤ rMax) (hv : ∀ i, 0 ≤ v i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ (S : Finset (Fin N)) (evals : ℕ),
      S.card ≤ K ∧
      optAssortmentValue (constRobustRevenue r v hv ρ) K - eps ≤
        constRobustRevenue r v hv ρ S ∧
      (0 < rMax → 0 < ρ →
        let BMax := rMax / ρ; let epsG := eps / (4 * BMax)
        (evals : ℝ) ≤ ((outerNumSteps rMax eps : ℝ) + 1) * ((N * (N - 1) / 2 + N + 1 : ℕ) : ℝ) *
          (Real.log (max 1 (BMax * gDerivBound (vTot v) rMax (eps / 8) / epsG)) /
            Real.log 2 + 2)) ∧
      (rMax = 0 ∨ ρ = 0 →
        (evals : ℝ) ≤ Real.log (max 1 (4 * rMax / eps)) / Real.log 2 + 1) := by
  rcases eq_or_lt_of_le hrMax with rfl | hrMax_pos
  · refine ⟨∅, 0, Nat.zero_le K, ?_, fun h ↦ absurd h (lt_irrefl _), fun _ ↦ ?_⟩
    · obtain ⟨S_opt, hS_opt⟩ := exists_isOptAssortment (constRobustRevenue r v hv ρ) K
      rw [← hS_opt.obj_eq_optAssortmentValue, constRobustRevenue_def]
      have hle := robustRevenue_le hr le_rfl hrm (mnlPMF v hv S_opt) ρ
      have h0 : 0 ≤ constRobustRevenue r v hv ρ ∅ := by
        rw [constRobustRevenue_def]; exact robustRevenue_nonneg hr _ _
      linarith
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 ≤ Real.log (max 1 (4 * (0 : ℝ) / eps)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog2.le
      linarith
  · rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · let res := nonRobustBisect rMax v r K eps
      have hcor := nonRobustBisect_correct hrMax hr hrm hv K heps
      exact ⟨res.2, outerNumSteps rMax eps, hcor.1, hcor.2, fun _ h0 ↦ absurd h0 (lt_irrefl _),
        fun _ ↦ outerNumSteps_le hrMax_pos heps⟩
    · let res := solveOptAssortmentConst rMax r v ρ K eps
      have hcor := const_solveOptAssortment_correct hrMax_pos hr hrm hv hρ_pos K heps
      exact ⟨res.2, solveOptAssortmentConstEvals rMax r v ρ K eps, hcor.1, hcor.2.1,
        fun _ _ ↦ hcor.2.2, fun h ↦ by rcases h with h | h <;> linarith⟩

end GeneralOptimalSet

end Papers.arxiv_2602_10696
