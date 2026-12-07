module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29029.ClassicalRarefactionWeakSol

import Mathlib.Topology.Order.Basic

/-!
# Classical Rarefaction Wave Interactions and Vanishing-Perturbation Stability

Proves `L^1_loc` and `M_loc` stability of the global classical rarefaction interaction solution
`(classicalRareSolV, classicalRareSolWMeasure)` to the unperturbed Riemann solution
`(riemannSolV, riemannSolWMeasure)` as `ε → 0⁺` under standard Lean axioms, and re-exports the
global solution construction (`Papers.arxiv_2607_29029.ClassicalRarefactionSolution`) and weak
solution verification (`Papers.arxiv_2607_29029.ClassicalRarefactionWeakSol`).

## Main declarations

* `Papers.arxiv_2607_29029.tendsto_classicalRareSolV_L1_and_radon`,
  `Papers.arxiv_2607_29029.tendsto_classicalRareSolW_L1_and_radon`: `L^1([-R, R] × [0, T])` and
  `M_loc` convergence to the unperturbed Riemann solution as `ε → 0⁺`.
* Re-exports `Papers.arxiv_2607_29029.classicalRareSolV`,
  `Papers.arxiv_2607_29029.classicalRareSolW`,
  `Papers.arxiv_2607_29029.classicalRareSolVMeasure`,
  `Papers.arxiv_2607_29029.classicalRareSolWMeasure`,
  `Papers.arxiv_2607_29029.isCauchyWeakSolution_classicalRareSol`, and
  `Papers.arxiv_2607_29029.isDistributionalWeakSolution_classicalRareSol`.

## Source correspondence

* Eq. (24), Eq. (26) — post-interaction formulas
  (re-exported from `ClassicalRarefactionSolution`).
* Theorem 3.1, Eq. (30b) — global weak
  solution verification (re-exported from `ClassicalRarefactionWeakSol`) and `ε → 0⁺` stability in
  Cases 3 and 4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set
open scoped Topology

/-! ### 3. Vanishing-Perturbation (`ε → 0⁺`) Stability in `L^1_loc` and `M_loc` -/

private lemma tendsto_ite_lt_nhdsGT {γ f g : ℝ → ℝ} {x γ₀ a b : ℝ}
    (hγ : Tendsto γ (𝓝[>] 0) (𝓝 γ₀)) (hne : x ≠ γ₀)
    (hf : x < γ₀ → Tendsto f (𝓝[>] 0) (𝓝 a))
    (hg : γ₀ < x → Tendsto g (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun ε ↦ if x < γ ε then f ε else g ε) (𝓝[>] 0) (𝓝 (if x < γ₀ then a else b)) := by
  rcases hne.lt_or_gt with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    exact (hf hlt).congr' ((hγ.eventually (Ioi_mem_nhds hlt)).mono fun _ h ↦ by simp [h])
  · simp only [not_lt.mpr hgt.le, ↓reduceIte]
    exact (hg hgt).congr'
      ((hγ.eventually (Iio_mem_nhds hgt)).mono fun _ h ↦ by simp [not_lt.mpr h.le])

private lemma tendsto_classicalRareSolV_eps_zero_off_curves {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus x t : ℝ}
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (ht : 0 < t) (hx0 : x ≠ 0)
    (hxm : x ≠ charCurve1 0 vMinus (rescaledTime σ t))
    (hxd : x ≠ charCurve1 0 vMid (rescaledTime σ t))
    (hxp : x ≠ charCurve1 0 vPlus (rescaledTime σ t))
    (hxs : x ≠ shockCurve1 0 vMinus vPlus (rescaledTime σ t)) :
    Tendsto (fun ε ↦ classicalRareSolV σ vMinus vMid vPlus ε x t) (𝓝[>] 0)
      (𝓝 (riemannSolV σ vMinus vPlus x t)) := by
  set τ := rescaledTime σ t with hτ_eq
  have hτ : 0 < τ := (rescaledTime_pos_iff hσ).mpr ht
  rcases hreg with ⟨hvMinus, hvPlus, hvpm⟩ | ⟨rfl, rfl, rfl⟩
  · simp_rw [classicalRareSolV_def, ← hτ_eq, classicalRareAuxV_def]
    by_cases hlt : vMinus < vMid
    · simp only [hlt, ↓reduceIte]
      have hsc_ne : x ≠ (if vPlus < vMinus then charCurve1 0 vMinus τ
          else shockCurve1 0 vMinus vPlus τ) := by split_ifs <;> assumption
      have hlim : Tendsto (fun ε ↦
          if x < case3ShockCurve vMinus vMid vPlus ε τ then vMinus
          else if x < charCurve1 (1 * ε) vMid τ then vMid
          else if x < charCurve1 (1 * ε) vPlus τ then rarefactionStateV (1 * ε) x τ
          else vPlus) (𝓝[>] 0)
          (𝓝 (if x < (if vPlus < vMinus then charCurve1 0 vMinus τ
              else shockCurve1 0 vMinus vPlus τ) then vMinus
            else if x < charCurve1 0 vMid τ then vMid
            else if x < charCurve1 0 vPlus τ then rarefactionStateV 0 x τ
            else vPlus)) :=
        tendsto_ite_lt_nhdsGT (tendsto_case3ShockCurve_eps_zero hlt hvpm hτ) hsc_ne
          (fun _ ↦ tendsto_const_nhds) fun _ ↦
          tendsto_ite_lt_nhdsGT (tendsto_charCurve1_eps_zero 1 vMid τ) hxd
            (fun _ ↦ tendsto_const_nhds) fun _ ↦
            tendsto_ite_lt_nhdsGT (tendsto_charCurve1_eps_zero 1 vPlus τ) hxp
              (fun _ ↦ tendsto_rarefactionStateV_eps_zero 1 hx0 τ) (fun _ ↦ tendsto_const_nhds)
      simp only [one_mul] at hlim
      refine (tendsto_const_nhds.mul hlim).trans ?_
      rw [riemannSolV_def, ← hτ_eq]
      by_cases hvp_lt : vPlus < vMinus
      · have hc_dm : charCurve1 0 vMid τ < charCurve1 0 vMinus τ :=
          charCurve1_lt_charCurve1 (by linarith) hlt hτ
        simp only [hvp_lt, ↓reduceIte]
        by_cases hx_m : x < charCurve1 0 vMinus τ
        · simp [hx_m]
        · simp [hx_m, not_lt.mpr (hc_dm.le.trans (not_lt.mp hx_m))]
      · have hmp : vMinus ≤ vPlus := not_lt.mp hvp_lt
        have hc_ps : charCurve1 0 vPlus τ ≤ shockCurve1 0 vMinus vPlus τ := by
          rw [charCurve1_def, shockCurve1_def, zero_add, zero_add, sq]
          exact div_le_div_of_nonneg_left hτ.le (mul_pos (by linarith) (by linarith))
            (by nlinarith)
        have hc_dp : charCurve1 0 vMid τ ≤ charCurve1 0 vPlus τ := by
          rw [charCurve1_def, charCurve1_def, zero_add, zero_add]
          exact div_le_div_of_nonneg_left hτ.le (sq_pos_of_pos (by linarith)) (by nlinarith)
        simp only [hvp_lt, ↓reduceIte]
        by_cases hx_s : x < shockCurve1 0 vMinus vPlus τ
        · simp [hx_s]
        · have hx_ge := not_lt.mp hx_s
          simp [hx_s, not_lt.mpr ((hc_dp.trans hc_ps).trans hx_ge),
            not_lt.mpr (hc_ps.trans hx_ge)]
    · have hdm : vMid ≤ vMinus := not_lt.mp hlt
      simp only [hlt, ↓reduceIte]
      have hlim : Tendsto (fun ε ↦
          if x < charCurve1 ((-1) * ε) vMinus τ then vMinus
          else if x < charCurve1 ((-1) * ε) vMid τ then rarefactionStateV ((-1) * ε) x τ
          else if x < charCurve1 (1 * ε) vMid τ then vMid
          else if x < charCurve1 (1 * ε) vPlus τ then rarefactionStateV (1 * ε) x τ
          else vPlus) (𝓝[>] 0)
          (𝓝 (if x < charCurve1 0 vMinus τ then vMinus
            else if x < charCurve1 0 vMid τ then rarefactionStateV 0 x τ
            else if x < charCurve1 0 vMid τ then vMid
            else if x < charCurve1 0 vPlus τ then rarefactionStateV 0 x τ
            else vPlus)) :=
        tendsto_ite_lt_nhdsGT (tendsto_charCurve1_eps_zero (-1) vMinus τ) hxm
          (fun _ ↦ tendsto_const_nhds) fun _ ↦
          tendsto_ite_lt_nhdsGT (tendsto_charCurve1_eps_zero (-1) vMid τ) hxd
            (fun _ ↦ tendsto_rarefactionStateV_eps_zero (-1) hx0 τ) fun _ ↦
            tendsto_ite_lt_nhdsGT (tendsto_charCurve1_eps_zero 1 vMid τ) hxd
              (fun _ ↦ tendsto_const_nhds) fun _ ↦
              tendsto_ite_lt_nhdsGT (tendsto_charCurve1_eps_zero 1 vPlus τ) hxp
                (fun _ ↦ tendsto_rarefactionStateV_eps_zero 1 hx0 τ) (fun _ ↦ tendsto_const_nhds)
      simp only [neg_one_mul, one_mul] at hlim
      refine (tendsto_const_nhds.mul hlim).trans ?_
      rw [riemannSolV_def, ← hτ_eq]
      by_cases hvp_lt : vPlus < vMinus
      · have hc_dp : charCurve1 0 vMid τ ≤ charCurve1 0 vPlus τ := by
          rw [charCurve1_def, charCurve1_def, zero_add, zero_add]
          exact div_le_div_of_nonneg_left hτ.le (sq_pos_of_pos (by linarith)) (by nlinarith)
        simp only [hvp_lt, ↓reduceIte]
        by_cases hx_m : x < charCurve1 0 vMinus τ
        · simp [hx_m]
        · simp only [hx_m, ↓reduceIte]
          by_cases hx_d : x < charCurve1 0 vMid τ
          · simp [hx_d, hx_d.trans_le hc_dp]
          · simp [hx_d]
      · have heq_mp : vMinus = vPlus := le_antisymm (not_lt.mp hvp_lt) (hvpm.trans hdm)
        have heq_dp : vMid = vPlus := le_antisymm (heq_mp ▸ hdm) hvpm
        subst heq_mp heq_dp
        simp only [lt_irrefl, ↓reduceIte]
        split_ifs <;> rfl
  · have hv0 : ∀ ε, classicalRareSolV σ 0 0 0 ε x t = 0 := fun ε ↦ by
      have hb := classicalRareAuxV_mem_Icc ε x τ (Or.inr ⟨rfl, rfl, rfl⟩)
      simp only [min_self, max_self] at hb
      rw [classicalRareSolV_def, ← hτ_eq, le_antisymm hb.2 hb.1, mul_zero]
    simp_rw [hv0, riemannSolV_of_eq, mul_zero]
    exact tendsto_const_nhds

private lemma tendsto_classicalRareSolW_eps_zero_off_curves {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus x t : ℝ} (wMinus wMid wPlus : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (ht : 0 < t) (hx0 : x ≠ 0)
    (hxm : x ≠ charCurve1 0 vMinus (rescaledTime σ t))
    (hxd : x ≠ charCurve1 0 vMid (rescaledTime σ t))
    (hxp : x ≠ charCurve1 0 vPlus (rescaledTime σ t))
    (hxs : x ≠ shockCurve1 0 vMinus vPlus (rescaledTime σ t))
    (hxc : x ≠ contactCurve2 0 vPlus (rescaledTime σ t)) :
    Tendsto (fun ε ↦ classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) (𝓝[>] 0)
      (𝓝 (riemannSolWReg σ vMinus wMinus vPlus wPlus x t)) := by
  set τ := rescaledTime σ t with hτ_eq
  have hτ : 0 < τ := (rescaledTime_pos_iff hσ).mpr ht
  have hvPlus := vPlus_nonneg_of_classicalRare hreg
  have hvMinus_nn := vMinus_nonneg_of_classicalRare hreg
  have hvpm : vPlus ≤ vMid := by rcases hreg with ⟨_, _, h⟩ | ⟨_, rfl, rfl⟩ <;> linarith
  have hlc_lim := tendsto_leftContactCurve_eps_zero hvPlus hvpm hτ
  have hc2_lim :
      Tendsto (fun ε ↦ contactCurve2 ε vPlus τ) (𝓝[>] 0) (𝓝 (contactCurve2 0 vPlus τ)) := by
    simpa only [one_mul] using tendsto_contactCurve2_eps_zero 1 vPlus τ
  rcases hxc.lt_or_gt with hx_lt | hx_gt
  · have hev_lt : ∀ᶠ ε in 𝓝[>] 0, x < leftContactCurve vMid vPlus ε τ :=
      hlc_lim.eventually (Ioi_mem_nhds hx_lt)
    rcases hreg with ⟨hvMinus, _, _⟩ | ⟨rfl, rfl, rfl⟩
    · have hev :
          (fun ε ↦ classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) =ᶠ[𝓝[>] 0]
            fun ε ↦ (wMinus / vMinus) * classicalRareSolV σ vMinus vMid vPlus ε x t :=
        hev_lt.mono fun ε hε_lt ↦ by
          dsimp only; rw [classicalRareSolW_def, classicalRareAuxW_def, classicalRareSolV_def,
            ← hτ_eq]
          simp [hε_lt, hvMinus.ne']; ring
      have htarget : riemannSolWReg σ vMinus wMinus vPlus wPlus x t =
          (wMinus / vMinus) * riemannSolV σ vMinus vPlus x t := by
        rw [riemannSolWReg_def, riemannSolV_def, ← hτ_eq]
        by_cases hvp_lt : vPlus < vMinus
        · simp only [hvp_lt, hx_lt, ↓reduceIte]
          split_ifs
          · field_simp [hvMinus.ne']
          · ring
          · ring
        · simp only [hvp_lt, hvMinus.ne', hx_lt, ↓reduceIte]
          by_cases heq : vMinus = vPlus
          · subst heq; simp only [↓reduceIte]; split_ifs <;> field_simp [hvMinus.ne']
          · simp only [heq, ↓reduceIte]
            split_ifs
            · field_simp [hvMinus.ne']
            · ring
      rw [htarget]
      exact (tendsto_const_nhds.mul
        (tendsto_classicalRareSolV_eps_zero_off_curves hσ (Or.inl ⟨hvMinus, hvPlus, hvpm⟩) ht hx0
          hxm hxd hxp hxs)).congr' hev.symm
    · have hev : (fun ε ↦ classicalRareSolW σ 0 wMinus 0 wMid 0 wPlus ε x t) =ᶠ[𝓝[>] 0]
          fun _ ↦ dampingFactor σ t * wMinus :=
        hev_lt.mono fun ε hε_lt ↦ by
          dsimp only; rw [classicalRareSolW_def, classicalRareAuxW_def, ← hτ_eq]; simp [hε_lt]
      rw [riemannSolWReg_of_eq_left σ 0 wMinus wPlus hx_lt]
      exact tendsto_const_nhds.congr' hev.symm
  · have hev_gt1 : ∀ᶠ ε in 𝓝[>] 0, ¬ x < leftContactCurve vMid vPlus ε τ :=
      (hlc_lim.eventually (Iio_mem_nhds hx_gt)).mono fun _ h ↦ not_lt.mpr h.le
    have hev_gt2 : ∀ᶠ ε in 𝓝[>] 0, ¬ x < contactCurve2 ε vPlus τ :=
      (hc2_lim.eventually (Iio_mem_nhds hx_gt)).mono fun _ h ↦ not_lt.mpr h.le
    have hev : (fun ε ↦ classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) =ᶠ[𝓝[>] 0]
        fun _ ↦ dampingFactor σ t * wPlus :=
      (hev_gt1.and hev_gt2).mono fun ε ⟨h1, h2⟩ ↦ by
        dsimp only; rw [classicalRareSolW_def, classicalRareAuxW_def, ← hτ_eq]; simp [h1, h2]
    have hc1p_le : charCurve1 0 vPlus τ ≤ contactCurve2 0 vPlus τ := by
      rw [charCurve1_def, contactCurve2_def, zero_add, zero_add]
      exact div_le_div_of_nonneg_left hτ.le (by linarith) (by nlinarith)
    have hs1_le : shockCurve1 0 vMinus vPlus τ ≤ contactCurve2 0 vPlus τ := by
      rw [shockCurve1_def, contactCurve2_def, zero_add, zero_add]
      exact div_le_div_of_nonneg_left hτ.le (by linarith) (by nlinarith)
    have htarget :
        riemannSolWReg σ vMinus wMinus vPlus wPlus x t = dampingFactor σ t * wPlus := by
      rw [riemannSolWReg_def, ← hτ_eq]
      by_cases hvp_lt : vPlus < vMinus
      · have hc1m_le : charCurve1 0 vMinus τ ≤ charCurve1 0 vPlus τ :=
          (charCurve1_lt_charCurve1 (by linarith) hvp_lt hτ).le
        simp [hvp_lt, not_lt.mpr (((hc1m_le.trans hc1p_le).trans hx_gt.le)),
          not_lt.mpr (hc1p_le.trans hx_gt.le), not_lt.mpr hx_gt.le]
      · simp only [hvp_lt, not_lt.mpr hx_gt.le, not_lt.mpr (hs1_le.trans hx_gt.le), ↓reduceIte]
        split_ifs <;> rfl
    rw [htarget]; exact tendsto_const_nhds.congr' hev.symm

private lemma measurable_limitCurves {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vMid vPlus : ℝ) :
    ∀ k : Fin 6, Measurable
      (![fun _ : ℝ ↦ (0 : ℝ),
        fun s ↦ charCurve1 0 vMinus (rescaledTime σ s),
        fun s ↦ charCurve1 0 vMid (rescaledTime σ s),
        fun s ↦ charCurve1 0 vPlus (rescaledTime σ s),
        fun s ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ s),
        fun s ↦ contactCurve2 0 vPlus (rescaledTime σ s)] k) := by
  have mτ := (continuous_rescaledTime hσ).measurable
  have mc1 : ∀ v, Measurable (fun s ↦ charCurve1 0 v (rescaledTime σ s)) := fun v ↦ by
    rw [show (fun s ↦ charCurve1 0 v (rescaledTime σ s)) =
      fun s ↦ 0 + rescaledTime σ s / (1 + v) ^ 2 from funext fun _ ↦ charCurve1_def _ _ _]
    exact measurable_const.add (mτ.div_const _)
  have ms1 : Measurable (fun s ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ s)) := by
    rw [show (fun s ↦ shockCurve1 0 vMinus vPlus (rescaledTime σ s)) =
      fun s ↦ 0 + rescaledTime σ s / ((1 + vMinus) * (1 + vPlus)) from
      funext fun _ ↦ shockCurve1_def _ _ _ _]
    exact measurable_const.add (mτ.div_const _)
  have mc2 : Measurable (fun s ↦ contactCurve2 0 vPlus (rescaledTime σ s)) := by
    rw [show (fun s ↦ contactCurve2 0 vPlus (rescaledTime σ s)) =
      fun s ↦ 0 + rescaledTime σ s / (1 + vPlus) from funext fun _ ↦ contactCurve2_def _ _ _]
    exact measurable_const.add (mτ.div_const _)
  intro k; fin_cases k <;> simp [measurable_const, mc1, ms1, mc2]

/-- **First-Component `L^1_loc` and `M_loc` Stability Theorem (`ε → 0⁺`)**: across all classical
rarefaction regimes, `classicalRareSolV` converges to `riemannSolV` in `L^1([-R, R] × [0, T])` for
every `R, T ≥ 0`, and `classicalRareSolVMeasure` converges to `riemannSolVMeasure` in `M_loc`. -/
theorem tendsto_classicalRareSolV_L1_and_radon {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus : ℝ}
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |classicalRareSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ classicalRareSolVMeasure hσ ε hreg) (𝓝[>] 0)
      (𝓝 (riemannSolVMeasure hσ (vMinus_nonneg_of_classicalRare hreg)
        (vPlus_nonneg_of_classicalRare hreg))) := by
  have hae := ae_tendsto_of_pointwise_off_curves _ (measurable_limitCurves hσ vMinus vMid vPlus)
    fun x t ht hne ↦ tendsto_classicalRareSolV_eps_zero_off_curves hσ hreg ht (hne 0) (hne 1)
      (hne 2) (hne 3) (hne 4)
  have hunif : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc 0 (1 : ℝ), ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T,
        |classicalRareSolV σ vMinus vMid vPlus ε x t| ≤ M := fun _ T _ _ ↦ by
    obtain ⟨M, hM0, hM⟩ := classicalRare_exists_dampingFactor_mul_bound hσ (max vMinus vMid) T
    exact ⟨M, hM0, fun ε _ x _ t ht ↦ (abs_classicalRareSolV_le σ ε hreg x t).trans (hM t ht)⟩
  simpa only [classicalRareSolVMeasure_def, riemannSolVMeasure_def] using
    tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
      (fun ε ↦ isLocallyBoundedOnHalfPlane_classicalRareSolV hσ ε hreg)
      (isLocallyBoundedOnHalfPlane_riemannSolV hσ (vMinus_nonneg_of_classicalRare hreg)
        (vPlus_nonneg_of_classicalRare hreg)) hunif hae

/-- **Second-Component `L^1_loc` and `M_loc` Stability Theorem (`ε → 0⁺`)**: across all classical
rarefaction regimes, `classicalRareSolW` converges to `riemannSolWReg` in `L^1([-R, R] × [0, T])`
for every `R, T ≥ 0`, and `classicalRareSolWMeasure` converges to `riemannSolWMeasure` in
`M_loc`. -/
theorem tendsto_classicalRareSolW_L1_and_radon {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus : ℝ} (wMinus wMid wPlus : ℝ)
    (hreg : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t -
          riemannSolWReg σ vMinus wMinus vPlus wPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ classicalRareSolWMeasure hσ wMinus wMid wPlus ε hreg) (𝓝[>] 0)
      (𝓝 (riemannSolWMeasure hσ vMinus wMinus wPlus (vPlus_nonneg_of_classicalRare hreg))) := by
  have hae := ae_tendsto_of_pointwise_off_curves _ (measurable_limitCurves hσ vMinus vMid vPlus)
    fun x t ht hne ↦ tendsto_classicalRareSolW_eps_zero_off_curves hσ wMinus wMid wPlus hreg ht
      (hne 0) (hne 1) (hne 2) (hne 3) (hne 4) (hne 5)
  have hunif : ∀ R T : ℝ, 0 ≤ R → 0 ≤ T → ∃ M : ℝ, 0 ≤ M ∧
      ∀ ε ∈ Ioc 0 (1 : ℝ), ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T,
        |classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t| ≤ M := fun _ T _ _ ↦ by
    obtain ⟨M, hM0, hM⟩ := classicalRare_exists_dampingFactor_mul_bound hσ
      (max (max |wMinus| |wMid|)
        (max |wPlus| (max |wMinus / vMinus| |wMid / vMid| * max vMinus vMid))) T
    exact ⟨M, hM0, fun ε _ x _ t ht ↦
      (abs_classicalRareSolW_le σ wMinus wMid wPlus ε hreg x t).trans (hM t ht)⟩
  have hclass : vMinus ≠ 0 ∨ vPlus ≤ 0 := by
    rcases hreg with ⟨hm, _⟩ | ⟨_, _, rfl⟩
    · exact Or.inl hm.ne'
    · exact Or.inr le_rfl
  rw [riemannSolWMeasure_eq_fun_of_classical hσ wMinus wPlus (vPlus_nonneg_of_classicalRare hreg)
    hclass]
  simpa only [classicalRareSolWMeasure_def] using
    tendsto_L1_compact_of_uniformBound_and_ae zero_lt_one
      (fun ε ↦ isLocallyBoundedOnHalfPlane_classicalRareSolW hσ wMinus wMid wPlus ε hreg)
      (isLocallyBoundedOnHalfPlane_riemannSolWReg hσ vMinus wMinus wPlus
        (vPlus_nonneg_of_classicalRare hreg)) hunif hae

end Papers.arxiv_2607_29029
