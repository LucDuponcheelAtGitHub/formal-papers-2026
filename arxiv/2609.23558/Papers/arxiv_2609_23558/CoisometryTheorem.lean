module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Witold Bednorz, Rafał Martynek, Rafał
   Meller, "Operator-norm Sudakov minoration for Gaussian chaos of order two",
   arXiv:2609.23558 (v2), https://arxiv.org/abs/2609.23558. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23558.CoisometryRound

/-!
# Weighted Conditional-Entropy Inequality for Separated Coisometries

This module proves Theorem 2.1 (`thm:entropy`) of `arXiv:2609.23558v2` unconditionally in Lean
under standard Lean axioms by iterating the single-round adaptive experiment Markov operator
`roundOp` constructed from the direction net and query-block bounds in `CoisometryBlock`:

1. **One-round adaptive operator (`roundOp`)**: checks whether the posterior is concentrated at a
   single atom, otherwise separates indices within $\delta/2$ of the posterior mean $M(\nu)$ as
   terminal symbols and routes the remaining indices to a witness direction $x_k$ followed by `Q`
   sequential Gaussian queries.
2. **Multi-round iteration**: proves boundedness, measurability, monotonicity, and single-round
   drift bounds for both `H_W(ν) - (16/κ²) φ(ν)` and the posterior Frobenius variance `V(ν)`.
3. **Theorem 2.1 (`thm:entropy`)**: proves `coisometry_condEntropyReal_le`,
`coisometry_stationary_condEntropy_le`, and `coisometry_stationary_matrix_entropy_le`.

## Main declarations

- `Papers.arxiv_2609_23558.coisometry_condEntropyReal_le`
- `Papers.arxiv_2609_23558.coisometry_stationary_condEntropy_le`
- `Papers.arxiv_2609_23558.coisometry_stationary_matrix_entropy_le`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`,
  `\label{sec:information}`:
  - `\label{thm:entropy}`,
    `\label{eq:stationary-entropy}`: `coisometry_condEntropyReal_le`,
    `coisometry_stationary_condEntropy_le`, `coisometry_stationary_matrix_entropy_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_23558

section MultiRoundTheorem

private lemma posteriorMeanMat_eq {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ν : Fin m → ℝ) :
    posteriorMeanMat U ν = ∑ i : Fin m, ν i • U i := rfl

private lemma posteriorCondEnt_eq {m : ℕ} (W : Fin m → Fin m → ℝ) (ν : Fin m → ℝ) :
    posteriorCondEnt W ν =
      ∑ j : Fin m, ∑ i : Fin m,
        (ν i * W i j) * Real.log ((∑ i' : Fin m, ν i' * W i' j) / (ν i * W i j)) := rfl

private lemma weightedEntropyPotential_eq {m : ℕ} (lam ν : Fin m → ℝ) :
    weightedEntropyPotential lam ν = ∑ i : Fin m, ν i * lam i * Real.log (1 / ν i) := rfl

private lemma posteriorShannon_eq {m : ℕ} (ν : Fin m → ℝ) :
    posteriorShannon ν = weightedEntropyPotential (fun _ ↦ 1) ν := rfl

private lemma posteriorMatVar_single {r n m : ℕ} {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
    (hco : ∀ i, U i * (U i)ᵀ = 1) (i₀ : Fin m) :
    posteriorMatVar U (fun j : Fin m ↦ if j = i₀ then (1 : ℝ) else 0) = 0 := by
  have hmean : posteriorMeanMat U (fun j : Fin m ↦ if j = i₀ then (1 : ℝ) else 0) = U i₀ := by
    rw [posteriorMeanMat_eq, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
  change (r : ℝ) -
      Matrix.matrixFrobNorm (posteriorMeanMat U (fun j ↦ if j = i₀ then 1 else 0)) ^ 2 = 0
  rw [hmean]
  have hval : (r : ℝ) - Matrix.matrixFrobNorm (U i₀) ^ 2 = 0 := by
    rw [matrixFrobNorm_sq_of_coisometry (hco i₀), sub_self]
  exact hval

private lemma roundOp_var_progress {r n m K : ℕ} (hm1 : 1 ≤ m)
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hco : ∀ i, U i * (U i)ᵀ = 1)
    {δ b κ : ℝ} (_hδ0 : 0 < δ) (hb0 : 0 < b) (hκ0 : 0 < κ) (hbδ : b = δ / 4) (hbκ : b ^ 2 = 2 * κ)
    {x : Fin K → EuclideanSpace ℝ (Fin r)} {hK1 : 1 ≤ K}
    (hx_unit : ∀ k : Fin K, ‖x k‖ = 1)
    (hx_net : ∀ (n' : ℕ) (A : Matrix (Fin r) (Fin n') ℝ),
      ‖A‖ ≤ 2 → δ / 2 ≤ ‖A‖ → ∃ k, δ / 4 ≤ ‖(Matrix.toEuclideanLin Aᵀ) (x k)‖)
    {Q : ℕ} (hQ_pos : 1 ≤ Q) (iDefault : Fin m)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    κ * roundOp U δ κ x hK1 Q notPointMassInd ν -
        ((r : ℝ) + κ) * ((16 / κ ^ 2) * Real.log m / (Q : ℝ)) ≤
      posteriorMatVar U ν - roundOp U δ κ x hK1 Q (posteriorMatVar U) ν := by
  classical
  let errQ : ℝ := ((r : ℝ) + κ) * ((16 / κ ^ 2) * Real.log m / (Q : ℝ))
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  have herrQ_nonneg : 0 ≤ errQ := by dsimp [errQ]; positivity
  rw [roundOp_eq, roundOp_eq]
  split_ifs with hpm
  · rw [notPointMassInd_eq]
    simp only [hpm, ite_true, mul_zero, zero_sub, sub_self, neg_le_iff_add_nonneg, zero_add]
    exact herrQ_nonneg
  · let T := roundTermSet U δ ν
    have hterm_npm : ∑ i ∈ T, ν i * notPointMassInd (fun j ↦ if j = i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hex : ∃ i₀ : Fin m, (if i₀ = i then (1 : ℝ) else 0) = 1 := ⟨i, by simp⟩
        simp only [notPointMassInd_eq, hex, ite_true, mul_zero]
    have hterm_var : ∑ i ∈ T, ν i * posteriorMatVar U (fun j ↦ if j = i then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [posteriorMatVar_single hco i, mul_zero]
    rw [hterm_npm, hterm_var, zero_add, zero_add]
    let wk_fn : Fin K → ℝ := roundDirWeight U δ x hK1 ν
    let νk : Fin K → Fin m → ℝ := fun k ↦
      if wk_fn k = 0 then (fun i ↦ if i = iDefault then 1 else 0)
      else roundDirPost U δ x hK1 ν k
    have hνk_prob : ∀ k, IsProbVec (νk k) := fun k ↦ by
      dsimp [νk]; split_ifs with hwk
      · exact isProbVec_single iDefault
      · exact roundDirPost_probVec U δ x hK1 hν hwk
    have hV_conc : (∑ k : Fin K, wk_fn k * posteriorMatVar U (νk k)) +
        (∑ k : Fin K, wk_fn k *
          Matrix.matrixFrobNorm (posteriorMeanMat U (νk k) - posteriorMeanMat U ν) ^ 2) ≤
        posteriorMatVar U ν := by
      let equivι : Fin m ⊕ Fin K ≃ Fin (Fintype.card (Fin m ⊕ Fin K)) :=
        Fintype.equivFin (Fin m ⊕ Fin K)
      let pι : Fin (Fintype.card (Fin m ⊕ Fin K)) → ℝ := fun a ↦
        match equivι.symm a with
        | Sum.inl i => if i ∈ T then ν i else 0
        | Sum.inr k => wk_fn k
      let νι : Fin (Fintype.card (Fin m ⊕ Fin K)) → Fin m → ℝ := fun a ↦
        match equivι.symm a with
        | Sum.inl i => fun j ↦ if j = i then 1 else 0
        | Sum.inr k => νk k
      have hpι1 : ∑ a, pι a = 1 := by
        rw [← Equiv.sum_comp equivι pι]
        simp only [pι, Equiv.symm_apply_apply, Fintype.sum_sum_type, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (· ∈ T) = T := by ext i; simp
        rw [hfilt, roundDirWeight_sum_eq_compl, Finset.sum_add_sum_compl, hν.2]
      have hν_eq_ι : ∀ i, ν i = ∑ a, pι a * νι a i := fun i ↦ by
        rw [← Equiv.sum_comp equivι (fun a ↦ pι a * νι a i)]
        simp only [pι, νι, Equiv.symm_apply_apply, Fintype.sum_sum_type]
        have hinl : (∑ j : Fin m, (if j ∈ T then ν j else 0) *
            (if i = j then (1 : ℝ) else 0)) = if i ∈ T then ν i else 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            have hij : i ≠ j := Ne.symm hji
            simp [hij]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        have hinr : (∑ k : Fin K, wk_fn k * νk k i) = if i ∈ Tᶜ then ν i else 0 := by
          by_cases hiTc : i ∈ Tᶜ
          · simp only [hiTc, ite_true]
            have hterm : ∀ k : Fin K, wk_fn k * νk k i =
                if roundDirChoice U δ x hK1 ν i = k then ν i else 0 := fun k ↦ by
              dsimp [νk]
              by_cases hwk : wk_fn k = 0
              · simp only [hwk, ite_true, zero_mul]
                by_cases hc : roundDirChoice U δ x hK1 ν i = k
                · have hνi0 : ν i = 0 :=
                    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hν.1 j).mp hwk i
                      (Finset.mem_filter.mpr ⟨hiTc, hc⟩)
                  simp [hc, hνi0]
                · simp [hc]
              · simp only [hwk, ite_false]; rw [roundDirPost_eq]
                dsimp [T, wk_fn] at hiTc hwk ⊢
                by_cases hc : roundDirChoice U δ x hK1 ν i = k
                · simp only [hiTc, hc, and_self, ite_true]
                  exact mul_div_cancel₀ _ hwk
                · simp [hc]
            simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          · simp only [hiTc, ite_false]
            dsimp [T] at hiTc
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            dsimp [νk]
            by_cases hwk : wk_fn k = 0
            · simp [hwk]
            · simp only [hwk, ite_false]; rw [roundDirPost_eq]; simp [hiTc]
        rw [hinl, hinr]
        by_cases hiT : i ∈ T <;> simp [hiT]
      have hdecomp := posteriorMatVar_decomp_convex_comb U hpι1 hν_eq_ι
      rw [← Equiv.sum_comp equivι (fun a ↦ pι a * posteriorMatVar U (νι a)),
        ← Equiv.sum_comp equivι (fun a ↦ pι a *
          Matrix.matrixFrobNorm (posteriorMeanMat U (νι a) - posteriorMeanMat U ν) ^ 2)]
        at hdecomp
      simp only [pι, νι, Equiv.symm_apply_apply, Fintype.sum_sum_type, posteriorMatVar_single hco,
        mul_zero, Finset.sum_const_zero, zero_add] at hdecomp
      have hinl_nonneg : 0 ≤ ∑ i : Fin m, (if i ∈ T then ν i else 0) *
          Matrix.matrixFrobNorm
            (posteriorMeanMat U (fun j ↦ if j = i then 1 else 0) - posteriorMeanMat U ν) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by split_ifs <;> [exact hν.1 i; exact le_rfl]) (sq_nonneg _)
      linarith
    have hM_norm : ‖posteriorMeanMat U ν‖ ≤ 1 := by
      have hsum : ∑ i : Fin m, ‖ν i • U i‖ ≤ 1 := by
        calc ∑ i : Fin m, ‖ν i • U i‖
            ≤ ∑ i : Fin m, ν i * 1 := Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hν.1 i)]
              exact mul_le_mul_of_nonneg_left (norm_le_one_of_coisometry (hco i)) (hν.1 i)
          _ = 1 := by simp [hν.2]
      exact (norm_sum_le Finset.univ (fun i : Fin m ↦ ν i • U i)).trans hsum
    have hdir_wit : ∀ (k : Fin K) (i : Fin m),
        i ∈ Tᶜ ∧ roundDirChoice U δ x hK1 ν i = k →
        b ≤ ‖(U i - posteriorMeanMat U ν)ᵀ.toEuclideanLin (x k)‖ := by
      intro k i ⟨hiTc, hdk⟩
      have hi_ge : δ / 2 ≤ ‖U i - posteriorMeanMat U ν‖ := by
        have hnot : ¬‖U i - posteriorMeanMat U ν‖ < δ / 2 := fun hlt ↦
          Finset.mem_compl.mp hiTc (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
        exact not_lt.mp hnot
      have hi_le2 : ‖U i - posteriorMeanMat U ν‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by linarith [norm_le_one_of_coisometry (hco i)])
      obtain ⟨k', hk'⟩ := hx_net n (U i - posteriorMeanMat U ν) hi_le2 hi_ge
      have hex : ∃ k'', δ / 4 ≤ ‖(U i - posteriorMeanMat U ν)ᵀ.toEuclideanLin (x k'')‖ :=
        ⟨k', hk'⟩
      have hch : roundDirChoice U δ x hK1 ν i = Classical.choose hex :=
        dite_eq_left_of_eq_true (eq_true hex)
      rw [← hdk, hch, hbδ]
      exact Classical.choose_spec hex
    have hper_k : ∀ k : Fin K,
        κ * (if roundDirWeight U δ x hK1 ν k = 0 then 0
          else roundDirWeight U δ x hK1 ν k * queryBlockOp U κ (x k) Q
            (fun ν' ↦ if ∃ i₀ : Fin m, ν' i₀ = 1 then (0 : ℝ) else 1)
            (roundDirPost U δ x hK1 ν k)) -
          wk_fn k * errQ ≤
        wk_fn k * posteriorMatVar U (νk k) -
          (if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k *
              queryBlockOp U κ (x k) Q (posteriorMatVar U)
                (roundDirPost U δ x hK1 ν k)) +
          wk_fn k *
            Matrix.matrixFrobNorm (posteriorMeanMat U (νk k) - posteriorMeanMat U ν) ^ 2 :=
      fun k ↦ by
      split_ifs with hwk
      · simp [wk_fn, hwk]
      · have hwk_pos : 0 < wk_fn k :=
          lt_of_le_of_ne (roundDirWeight_nonneg U δ x hK1 hν k) (Ne.symm hwk)
        have hνk_eq : νk k = roundDirPost U δ x hK1 ν k := by
          dsimp [νk]; rw [ite_eq_right hwk]
        rw [hνk_eq]
        let S_k : Finset (Fin m) := Tᶜ.filter (fun i ↦ roundDirChoice U δ x hK1 ν i = k)
        have hvprog := queryBlockOp_var_progress hco hκ0 hb0.le hbκ
          (hx_unit k) (posteriorMeanMat U ν) S_k
          (fun i hi ↦ hdir_wit k i (Finset.mem_filter.mp hi)) Q
          (roundDirPost_probVec U δ x hK1 hν hwk)
          (fun i hi ↦ by
            rw [roundDirPost_eq]; split_ifs with hc
            · exact False.elim (hi (Finset.mem_filter.mpr hc))
            · rfl)
        have hact := mul_queryBlockOp_activeInd_le hm1 hco hκ0 (hx_unit k) Q
          (roundDirPost_probVec U δ x hK1 hν hwk)
        have hQ_pos' : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
        have hact_div : queryBlockOp U κ (x k) Q (queryActiveInd U κ (x k))
            (roundDirPost U δ x hK1 ν k) ≤
            (16 / κ ^ 2) * Real.log m / (Q : ℝ) := by
          rwa [le_div_iff₀' hQ_pos']
        have hnpm_le_act : queryBlockOp U κ (x k) Q
            (fun ν' ↦ if ∃ i₀ : Fin m, ν' i₀ = 1 then (0 : ℝ) else 1)
            (roundDirPost U δ x hK1 ν k) ≤ 1 := by
          have h1 := queryBlockOp_mono U κ (x k) Q zero_le_one
            measurable_notPointMassInd measurable_const
            (fun ν'' _ ↦ by
              rw [abs_of_nonneg (notPointMassInd_bounds ν'').1]
              exact (notPointMassInd_bounds ν'').2)
            (fun _ _ ↦ by simp)
            (fun ν'' _ ↦ (notPointMassInd_bounds ν'').2)
            (roundDirPost U δ x hK1 ν k) (roundDirPost_probVec U δ x hK1 hν hwk)
          rwa [queryBlockOp_const U κ (x k) 1 Q _ (roundDirPost_probVec U δ x hK1 hν hwk)] at h1
        have h1 : κ - errQ ≤ posteriorMatVar U (roundDirPost U δ x hK1 ν k) -
            queryBlockOp U κ (x k) Q (posteriorMatVar U) (roundDirPost U δ x hK1 ν k) +
            Matrix.matrixFrobNorm
              (posteriorMeanMat U (roundDirPost U δ x hK1 ν k) - posteriorMeanMat U ν) ^ 2 := by
          have hmul_r := mul_le_mul_of_nonneg_left hact_div (by positivity : 0 ≤ (r : ℝ) + κ)
          change ((r : ℝ) + κ) * queryBlockOp U κ (x k) Q (queryActiveInd U κ (x k))
            (roundDirPost U δ x hK1 ν k) ≤ errQ at hmul_r
          linarith
        have h2 : κ * queryBlockOp U κ (x k) Q
            (fun ν' ↦ if ∃ i₀ : Fin m, ν' i₀ = 1 then (0 : ℝ) else 1)
            (roundDirPost U δ x hK1 ν k) - errQ ≤
            posteriorMatVar U (roundDirPost U δ x hK1 ν k) -
              queryBlockOp U κ (x k) Q (posteriorMatVar U) (roundDirPost U δ x hK1 ν k) +
              Matrix.matrixFrobNorm
                (posteriorMeanMat U (roundDirPost U δ x hK1 ν k) - posteriorMeanMat U ν) ^ 2 := by
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left h2 hwk_pos.le
        linarith
    have hwk_sum_le1 : ∑ k : Fin K, wk_fn k ≤ 1 := by
      rw [roundDirWeight_sum_eq_compl]
      exact hν.2 ▸ Finset.sum_le_univ_sum_of_nonneg hν.1
    have hsum_k := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hper_k k
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul] at hsum_k
    have hnpm_eq : (notPointMassInd (m := m)) =
        fun ν' ↦ if ∃ i₀ : Fin m, ν' i₀ = 1 then (0 : ℝ) else 1 := rfl
    rw [hnpm_eq]
    nlinarith

private lemma roundOp_ent_progress {r n m K : ℕ} (hm1 : 1 ≤ m)
    {U : Fin m → Matrix (Fin r) (Fin n) ℝ} (hco : ∀ i, U i * (U i)ᵀ = 1)
    {δ κ Lnet : ℝ} (hsep : ∀ i j, i ≠ j → δ ≤ ‖U i - U j‖) (hκ0 : 0 < κ)
    {x : Fin K → EuclideanSpace ℝ (Fin r)} {hK1 : 1 ≤ K}
    (hx_unit : ∀ k : Fin K, ‖x k‖ = 1)
    (hlog2K : Real.log (2 * (K : ℝ)) ≤ (r : ℝ) * Lnet)
    {W : Fin m → Fin m → ℝ} (hW0 : ∀ i j, 0 ≤ W i j) (hW1 : ∀ i, ∑ j, W i j = 1)
    {lam : Fin m → ℝ} (hlam0 : ∀ i, 0 ≤ lam i) (hlam2 : ∀ i, lam i ≤ 2)
    (hW_lam : ∀ i,
      ‖(1 / 2 : ℝ) • ∑ j : Fin m, W i j • ((U i - U j) * (U i - U j)ᵀ)‖ ≤ lam i)
    (Q : ℕ) (iDefault : Fin m) {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    posteriorCondEnt W ν - (16 / κ ^ 2) * weightedEntropyPotential lam ν ≤
      roundOp U δ κ x hK1 Q
        (fun ν' ↦ posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν') ν +
        ((r : ℝ) * Lnet) * notPointMassInd ν := by
  classical
  rw [roundOp_eq, notPointMassInd_eq]
  split_ifs with hpm
  · simp
  · let T := roundTermSet U δ ν
    have hterm0 : ∑ i ∈ T, ν i *
        (posteriorCondEnt W (fun j ↦ if j = i then 1 else 0) -
          (16 / κ ^ 2) * weightedEntropyPotential lam (fun j ↦ if j = i then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [posteriorCondEnt_single, weightedEntropyPotential_single]; ring
    rw [hterm0, zero_add, mul_one]
    let wTerm : ℝ := ∑ i ∈ T, ν i
    let wRem : ℝ := ∑ i ∈ Tᶜ, ν i
    have hwTerm0 : 0 ≤ wTerm := Finset.sum_nonneg fun i _ ↦ hν.1 i
    have hwRem0 : 0 ≤ wRem := Finset.sum_nonneg fun i _ ↦ hν.1 i
    have hwSum : wTerm + wRem = 1 := by dsimp [wTerm, wRem]; rw [Finset.sum_add_sum_compl, hν.2]
    let νTerm : Fin m → ℝ := if wTerm = 0 then (fun i ↦ if i = iDefault then 1 else 0)
      else fun i ↦ if i ∈ T then ν i / wTerm else 0
    let νRem : Fin m → ℝ := if wRem = 0 then (fun i ↦ if i = iDefault then 1 else 0)
      else fun i ↦ if i ∈ Tᶜ then ν i / wRem else 0
    have hνTerm_prob : IsProbVec νTerm := by
      dsimp [νTerm]; split_ifs with hw0
      · exact isProbVec_single iDefault
      · have hwpos : 0 < wTerm := lt_of_le_of_ne hwTerm0 (Ne.symm hw0)
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only; split_ifs
          · exact div_nonneg (hν.1 i) hwpos.le
          · exact le_rfl
        · rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (· ∈ T) = T := by ext i; simp
          rw [hfilt, ← Finset.sum_div]; exact div_self hw0
    have hνRem_prob : IsProbVec νRem := by
      dsimp [νRem]; split_ifs with hw0
      · exact isProbVec_single iDefault
      · have hwpos : 0 < wRem := lt_of_le_of_ne hwRem0 (Ne.symm hw0)
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only; split_ifs
          · exact div_nonneg (hν.1 i) hwpos.le
          · exact le_rfl
        · rw [← Finset.sum_filter]
          have hfilt : Finset.univ.filter (· ∈ Tᶜ) = Tᶜ := by ext i; simp
          rw [hfilt, ← Finset.sum_div]; exact div_self hw0
    have hT_subsing : ∀ i ∈ T, ∀ j ∈ T, i = j := by
      intro i hi j hj; by_contra hij
      have hi_lt : ‖U i - posteriorMeanMat U ν‖ < δ / 2 := (Finset.mem_filter.mp hi).2
      have hj_lt : ‖U j - posteriorMeanMat U ν‖ < δ / 2 := (Finset.mem_filter.mp hj).2
      have hsep_ij := hsep i j hij
      have htri : ‖U i - U j‖ ≤
          ‖U i - posteriorMeanMat U ν‖ + ‖U j - posteriorMeanMat U ν‖ := by
        simpa [sub_sub_sub_cancel_right] using
          norm_sub_le (U i - posteriorMeanMat U ν) (U j - posteriorMeanMat U ν)
      linarith
    have hνTerm_zero : posteriorCondEnt W νTerm = 0 ∧ weightedEntropyPotential lam νTerm = 0 := by
      dsimp [νTerm]; split_ifs with hw0
      · exact ⟨posteriorCondEnt_single W iDefault, weightedEntropyPotential_single lam iDefault⟩
      · have hTne : T.Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          exact hw0 (by simp [wTerm, hemp])
        obtain ⟨i₀, hi₀⟩ := hTne
        have hTeq : T = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi₀, fun j hj ↦ hT_subsing j hj i₀ hi₀⟩
        have hwTerm_eq : wTerm = ν i₀ := by simp [wTerm, hTeq]
        have hfn : (fun i : Fin m ↦ if i ∈ T then ν i / wTerm else 0) =
            fun i : Fin m ↦ if i = i₀ then 1 else 0 := by
          ext i; simp only [hTeq, Finset.mem_singleton, hwTerm_eq]
          split_ifs with h1
          · subst h1; exact div_self (by rwa [hwTerm_eq] at hw0)
          · rfl
        rw [hfn]
        exact ⟨posteriorCondEnt_single W i₀, weightedEntropyPotential_single lam i₀⟩
    let p2 : Fin 2 → ℝ := ![wTerm, wRem]
    let ν2 : Fin 2 → Fin m → ℝ := ![νTerm, νRem]
    have hp2_0 : ∀ a, 0 ≤ p2 a := fun a ↦ by fin_cases a <;> simp [p2, hwTerm0, hwRem0]
    have hp2_1 : ∑ a : Fin 2, p2 a = 1 := by simp [p2, Fin.sum_univ_two, hwSum]
    have hν2_eq : ∀ i, ν i = ∑ a : Fin 2, p2 a * ν2 a i := fun i ↦ by
      simp only [p2, ν2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp [νTerm, νRem]
      by_cases h1 : wTerm = 0 <;> by_cases hw2 : wRem = 0 <;> by_cases hiT : i ∈ T
      · have hνi0 : ν i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hν.1 j).mp h1 i hiT
        simp [h1, hw2, hνi0]
      · have hνi0 : ν i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hν.1 j).mp hw2 i (Finset.mem_compl.mpr hiT)
        simp [h1, hw2, hνi0]
      · have hνi0 : ν i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hν.1 j).mp h1 i hiT
        simp [h1, hw2, hiT, hνi0]
      · have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
        simp [h1, hw2, hiTc, mul_div_cancel₀ _ hw2]
      · simp [h1, hw2, hiT, mul_div_cancel₀ _ h1]
      · have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
        have hνi0 : ν i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hν.1 j).mp hw2 i hiTc
        simp [h1, hw2, hiT, hνi0]
      · have hiTc : i ∉ Tᶜ := by simp [hiT]
        simp [h1, hw2, hiT, hiTc, mul_div_cancel₀ _ h1]
      · have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
        simp [h1, hw2, hiT, hiTc, mul_div_cancel₀ _ hw2]
    have hH_bin := posteriorCondEnt_sub_convex_comb hp2_0 hp2_1
      (fun a _ ↦ by fin_cases a <;> simp [ν2, hνTerm_prob, hνRem_prob]) hν2_eq hW0 hW1
    have hP_bin := weightedEntropyPotential_sub_convex_comb hp2_0 hp2_1
      (fun a i ↦ by fin_cases a <;> simp [ν2, (hνTerm_prob.1 i), (hνRem_prob.1 i)]) hν2_eq hlam0
    have hS2 : posteriorShannon p2 ≤ Real.log 2 :=
      by simpa using posteriorShannon_le_log (by omega : 1 ≤ 2) ⟨hp2_0, hp2_1⟩
    simp only [p2, ν2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hνTerm_zero.1, hνTerm_zero.2, mul_zero, zero_add] at hH_bin hP_bin
    have hbin_comb : posteriorCondEnt W ν - (16 / κ ^ 2) * weightedEntropyPotential lam ν ≤
        wRem * (posteriorCondEnt W νRem - (16 / κ ^ 2) * weightedEntropyPotential lam νRem) +
          Real.log 2 := by
      have h1 : (16 / κ ^ 2) * (wRem * weightedEntropyPotential lam νRem) ≤
          (16 / κ ^ 2) * weightedEntropyPotential lam ν :=
        mul_le_mul_of_nonneg_left hP_bin (by positivity)
      linarith
    rcases hwRem0.eq_or_lt with hwRem_eq | hwRem_pos
    · have hdir0 : (∑ k : Fin K,
          if roundDirWeight U δ x hK1 ν k = 0 then 0
          else roundDirWeight U δ x hK1 ν k * queryBlockOp U κ (x k) Q
            (fun ν' ↦ posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν')
            (roundDirPost U δ x hK1 ν k)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hwk
        · rfl
        · have hle : roundDirWeight U δ x hK1 ν k ≤ wRem :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ hν.1 i
          have h0 : roundDirWeight U δ x hK1 ν k = 0 :=
            le_antisymm (hle.trans_eq hwRem_eq.symm) (roundDirWeight_nonneg U δ x hK1 hν k)
          exact False.elim (hwk h0)
      rw [hdir0]
      rw [← hwRem_eq, zero_mul] at hbin_comb
      have hlog2_le : Real.log 2 ≤ (r : ℝ) * Lnet := by
        have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        exact (Real.log_le_log zero_lt_two (by nlinarith)).trans hlog2K
      linarith
    · let wk_fn : Fin K → ℝ := roundDirWeight U δ x hK1 ν
      let qk : Fin K → ℝ := fun k ↦ wk_fn k / wRem
      let νk : Fin K → Fin m → ℝ := fun k ↦
        if wk_fn k = 0 then (fun i ↦ if i = iDefault then 1 else 0)
        else roundDirPost U δ x hK1 ν k
      have hwk_sum_eq : ∑ k : Fin K, wk_fn k = wRem := roundDirWeight_sum_eq_compl U δ x hK1 ν
      have hqk0 : ∀ k, 0 ≤ qk k := fun k ↦
        div_nonneg (roundDirWeight_nonneg U δ x hK1 hν k) hwRem_pos.le
      have hqk1 : ∑ k : Fin K, qk k = 1 := by
        dsimp [qk]; rw [← Finset.sum_div, hwk_sum_eq, div_self hwRem_pos.ne']
      have hνk_prob : ∀ k, IsProbVec (νk k) := fun k ↦ by
        dsimp [νk]; split_ifs with hwk
        · exact isProbVec_single iDefault
        · exact roundDirPost_probVec U δ x hK1 hν hwk
      have hνRem_eq : ∀ i, νRem i = ∑ k : Fin K, qk k * νk k i := fun i ↦ by
        dsimp [νRem]
        rw [ite_eq_right hwRem_pos.ne']
        by_cases hiTc : i ∈ Tᶜ
        · simp only [hiTc, ite_true]
          have huniv_term : ∀ k : Fin K,
              qk k * νk k i = if roundDirChoice U δ x hK1 ν i = k then ν i / wRem else 0 :=
            fun k ↦ by
              dsimp [qk, νk]
              by_cases hwk : wk_fn k = 0
              · simp only [hwk, zero_div, ite_true, zero_mul]
                by_cases hc : roundDirChoice U δ x hK1 ν i = k
                · have hνi0 : ν i = 0 :=
                    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hν.1 j).mp hwk i
                      (Finset.mem_filter.mpr ⟨hiTc, hc⟩)
                  simp [hc, hνi0]
                · simp [hc]
              · simp only [hwk, ite_false]; rw [roundDirPost_eq]
                dsimp [T, wk_fn] at hiTc ⊢
                by_cases hc : roundDirChoice U δ x hK1 ν i = k
                · simp only [hiTc, hc, and_self, ite_true]
                  rw [mul_comm (roundDirWeight U δ x hK1 ν k / wRem)]
                  exact div_mul_div_cancel₀ hwk
                · simp [hc]
          simp_rw [huniv_term, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        · simp only [hiTc, ite_false]
          dsimp [T] at hiTc
          symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
          dsimp [qk, νk]
          by_cases hwk : wk_fn k = 0
          · simp [hwk]
          · simp only [hwk, ite_false]; rw [roundDirPost_eq]; simp [hiTc]
      have hH_dir := posteriorCondEnt_sub_convex_comb hqk0 hqk1
        (fun k _ ↦ hνk_prob k) hνRem_eq hW0 hW1
      have hP_dir := weightedEntropyPotential_sub_convex_comb hqk0 hqk1
        (fun k i ↦ (hνk_prob k).1 i) hνRem_eq hlam0
      have hSK : posteriorShannon qk ≤ Real.log K := posteriorShannon_le_log hK1 ⟨hqk0, hqk1⟩
      have hdir_comb : wRem * (posteriorCondEnt W νRem -
          (16 / κ ^ 2) * weightedEntropyPotential lam νRem) ≤
          (∑ k : Fin K, wk_fn k *
            (posteriorCondEnt W (νk k) - (16 / κ ^ 2) * weightedEntropyPotential lam (νk k))) +
            Real.log K := by
        have h1 : (16 / κ ^ 2) * (∑ k : Fin K, qk k * weightedEntropyPotential lam (νk k)) ≤
            (16 / κ ^ 2) * weightedEntropyPotential lam νRem :=
          mul_le_mul_of_nonneg_left hP_dir (by positivity)
        have h1_sum : ∑ k : Fin K, qk k * ((16 / κ ^ 2) * weightedEntropyPotential lam (νk k)) =
            (16 / κ ^ 2) * ∑ k : Fin K, qk k * weightedEntropyPotential lam (νk k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        have h2 : posteriorCondEnt W νRem - (16 / κ ^ 2) * weightedEntropyPotential lam νRem ≤
            (∑ k : Fin K, qk k *
              (posteriorCondEnt W (νk k) - (16 / κ ^ 2) * weightedEntropyPotential lam (νk k))) +
              Real.log K := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          linarith
        have hmul := mul_le_mul_of_nonneg_left h2 hwRem_pos.le
        have hwRem_le1 : wRem ≤ 1 := hν.2 ▸ Finset.sum_le_univ_sum_of_nonneg hν.1
        have hsum_rew : wRem * (∑ k : Fin K, qk k *
            (posteriorCondEnt W (νk k) - (16 / κ ^ 2) * weightedEntropyPotential lam (νk k))) =
            ∑ k : Fin K, wk_fn k *
              (posteriorCondEnt W (νk k) - (16 / κ ^ 2) * weightedEntropyPotential lam (νk k)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [qk]; field_simp [hwRem_pos.ne']
        rw [mul_add, hsum_rew] at hmul
        nlinarith [Real.log_nonneg (by exact_mod_cast hK1 : (1 : ℝ) ≤ K)]
      have hqb_sum : (∑ k : Fin K, wk_fn k *
          (posteriorCondEnt W (νk k) - (16 / κ ^ 2) * weightedEntropyPotential lam (νk k))) ≤
          ∑ k : Fin K,
            if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k * queryBlockOp U κ (x k) Q
              (fun ν' ↦ posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν')
              (roundDirPost U δ x hK1 ν k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        split_ifs with hwk
        · simp [wk_fn, hwk]
        · have hwk_pos : 0 < wk_fn k :=
            lt_of_le_of_ne (roundDirWeight_nonneg U δ x hK1 hν k) (Ne.symm hwk)
          have hνk_eq : νk k = roundDirPost U δ x hK1 ν k := by
            dsimp [νk]; rw [ite_eq_right hwk]
          rw [hνk_eq]
          exact mul_le_mul_of_nonneg_left
            (queryBlockOp_ent_potential_submartingale hm1 hco hκ0 (hx_unit k) hW0 hW1
              hlam0 hlam2 hW_lam Q (roundDirPost_probVec U δ x hK1 hν hwk)) hwk_pos.le
      have hK_pos' : (0 : ℝ) < K := by exact_mod_cast hK1
      have hlog_sum : Real.log 2 + Real.log K ≤ (r : ℝ) * Lnet := by
        rw [← Real.log_mul two_ne_zero hK_pos'.ne']; exact hlog2K
      linarith

/-- **Weighted conditional-entropy inequality for separated coisometries (`thm:entropy`)**: for
every `0 < δ ≤ 2`, there is a constant `C_δ > 0`
depending only on `δ` such that every `δ`-separated coisometry family `U_1, ..., U_m ∈ ℝ^{r × n}`
(`r ≥ 1`) and every joint probability distribution `ρ` on `Fin m × Fin m` satisfy
`condEntropyReal ρ ≤ C_δ * r^2 + C_δ * ∑ i, ρ.fst.real {i} * λ_i * log(1 / ρ.fst.real {i})`. -/
theorem coisometry_condEntropyReal_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ {r n m : ℕ} (_hr : 1 ≤ r) {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
        (_hU : IsSeparatedCoisometryFamily δ U)
        (ρ : Measure (Fin m × Fin m)) [IsProbabilityMeasure ρ],
        InformationTheory.condEntropyReal ρ ≤
          C_δ * (r : ℝ) ^ 2 +
            C_δ * ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i *
              Real.log (1 / ρ.fst.real {i}) := by
  classical
  let b : ℝ := δ / 4
  let κ : ℝ := b ^ 2 / 2
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  have hκ_le_one : κ ≤ 1 := by
    have hb_le : b ≤ 1 / 2 := by dsimp [b]; linarith
    have hb_sq : b ^ 2 ≤ 1 / 4 := by nlinarith
    dsimp [κ]; linarith
  let Lnet : ℝ := Real.log (2 + 64 / δ)
  have hLnet_pos : 0 < Lnet := Real.log_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 64) hδ0])
  let C_δ : ℝ := max (16 / κ ^ 2) ((1 + 2 / κ) * Lnet + 2 / κ + 1)
  refine ⟨C_δ, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro r n m hr U hU ρ _
  by_cases hm0 : m = 0
  · subst hm0
    simp only [InformationTheory.condEntropyReal_def, Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  let μ : Fin m → ℝ := fun i ↦ ρ.fst.real {i}
  have hμ0 : ∀ i, 0 ≤ μ i := fun _ ↦ measureReal_nonneg
  have hμ1 : ∑ i : Fin m, μ i = 1 := by
    simp only [μ, Measure.real, ← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ.fst _,
      sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  have hμ_prob : IsProbVec μ := ⟨hμ0, hμ1⟩
  let iDefault : Fin m := ⟨0, by omega⟩
  let W : Fin m → Fin m → ℝ := fun i j ↦
    if μ i = 0 then (if j = i then 1 else 0) else ρ.real {(i, j)} / μ i
  have hfst_sum : ∀ i, μ i = ∑ j : Fin m, ρ.real {(i, j)} := fun i ↦ by
    dsimp [μ]; rw [Measure.real, Measure.fst_apply (measurableSet_singleton i)]
    have hpre : Prod.fst ⁻¹' ({i} : Set (Fin m)) =
        ((({i} : Finset (Fin m)) ×ˢ Finset.univ : Finset (Fin m × Fin m)) :
          Set (Fin m × Fin m)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]; rfl
  have hsnd_sum : ∀ j, ρ.snd.real {j} = ∑ i : Fin m, ρ.real {(i, j)} := fun j ↦ by
    rw [Measure.real, Measure.snd_apply (measurableSet_singleton j)]
    have hpre : Prod.snd ⁻¹' ({j} : Set (Fin m)) =
        ((Finset.univ ×ˢ ({j} : Finset (Fin m)) : Finset (Fin m × Fin m)) :
          Set (Fin m × Fin m)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hpre, ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]; rfl
  have hW0 : ∀ i j, 0 ≤ W i j := fun i j ↦ by
    dsimp [W]; split_ifs; exacts [zero_le_one, le_rfl, div_nonneg measureReal_nonneg (hμ0 i)]
  have hW1 : ∀ i, ∑ j : Fin m, W i j = 1 := fun i ↦ by
    dsimp [W]; split_ifs with h0
    · simp
    · rw [← Finset.sum_div, ← hfst_sum i, div_self h0]
  have hρ_eq_μW : ∀ i j, ρ.real {(i, j)} = μ i * W i j := fun i j ↦ by
    by_cases h0 : μ i = 0
    · have hall : ρ.real {(i, j)} = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp
          ((hfst_sum i).symm.trans h0) j (Finset.mem_univ j)
      simp [h0, hall]
    · simp [W, h0, mul_div_cancel₀ _ h0]
  have hH_eq : InformationTheory.condEntropyReal ρ = posteriorCondEnt W μ := by
    rw [InformationTheory.condEntropyReal_def, posteriorCondEnt_eq]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hnum : ∑ i' : Fin m, ρ.real {(i', j)} = ∑ i' : Fin m, μ i' * W i' j :=
      Finset.sum_congr rfl fun i' _ ↦ hρ_eq_μW i' j
    rw [hρ_eq_μW i j, hsnd_sum j, hnum]
  let lam : Fin m → ℝ := fun i ↦ coisometryOpWeight U ρ i
  have hlam0 : ∀ i, 0 ≤ lam i := fun i ↦ coisometryOpWeight_nonneg U ρ i
  have hlam2 : ∀ i, lam i ≤ 2 := fun i ↦ coisometryOpWeight_le_two hU.1 ρ i
  have hW_lam : ∀ i,
      ‖(1 / 2 : ℝ) • ∑ j : Fin m, W i j • ((U i - U j) * (U i - U j)ᵀ)‖ ≤ lam i := fun i ↦ by
    dsimp [lam, W]; rw [coisometryOpWeight_def, coisometryCondCov_def]
    change ‖(1 / 2 : ℝ) • ∑ j : Fin m, (if μ i = 0 then (if j = i then (1 : ℝ) else 0)
        else ρ.real {(i, j)} / μ i) • ((U i - U j) * (U i - U j)ᵀ)‖ ≤
      ‖if μ i = 0 then 0 else (1 / 2 : ℝ) • ∑ j : Fin m, (ρ.real {(i, j)} / μ i) •
        ((U i - U j) * (U i - U j)ᵀ)‖
    split_ifs with h0 <;> simp
  have hφ_eq : weightedEntropyPotential lam μ =
      ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i * Real.log (1 / ρ.fst.real {i}) := rfl
  obtain ⟨K, x, hK1, hKcard, hx_unit, hx_net⟩ := exists_unit_direction_net hδ0 hr
  have hlog2K : Real.log (2 * (K : ℝ)) ≤ (r : ℝ) * Lnet := by
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
    have h2K : 2 * (K : ℝ) ≤ (2 + 64 / δ) ^ r := by
      calc 2 * (K : ℝ) ≤ 2 * (1 + 32 / δ) ^ r := mul_le_mul_of_nonneg_left hKcard zero_le_two
        _ ≤ 2 ^ r * (1 + 32 / δ) ^ r :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (by positivity)
        _ = (2 + 64 / δ) ^ r := by rw [← mul_pow]; ring_nf
    exact (Real.log_le_log (by positivity) h2K).trans_eq (Real.log_pow _ r)
  let R : ℕ := Nat.ceil (2 * Real.log m) + 1
  have hR_pos : 1 ≤ R := by omega
  have hR_ge : 2 * Real.log m ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let Q : ℕ := Nat.ceil (32 * (R : ℝ) * ((r : ℝ) + κ) * (Real.log m + 1) ^ 2 / κ ^ 3) + 1
  have hQ_pos : 1 ≤ Q := by omega
  have hQ_ge : 32 * (R : ℝ) * ((r : ℝ) + κ) * (Real.log m + 1) ^ 2 / κ ^ 3 ≤ (Q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  let errQ : ℝ := ((r : ℝ) + κ) * ((16 / κ ^ 2) * Real.log m / (Q : ℝ))
  have herrQ_nonneg : 0 ≤ errQ := by dsimp [errQ]; positivity
  have hR_errQ_le : (R : ℝ) * errQ ≤ κ / 2 := by
    have hQ_pos' : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
    have hlog_sq : Real.log m ≤ (Real.log m + 1) ^ 2 := by nlinarith [sq_nonneg (Real.log m)]
    have hnum1 : (R : ℝ) * (((r : ℝ) + κ) * ((16 / κ ^ 2) * Real.log m)) ≤
        (R : ℝ) * (((r : ℝ) + κ) * ((16 / κ ^ 2) * (Real.log m + 1) ^ 2)) := by gcongr
    have hnum2 : (R : ℝ) * (((r : ℝ) + κ) * ((16 / κ ^ 2) * (Real.log m + 1) ^ 2)) =
        (κ / 2) * (32 * (R : ℝ) * ((r : ℝ) + κ) * (Real.log m + 1) ^ 2 / κ ^ 3) := by
      field_simp [hκ0.ne']; ring
    have hnum3 : (κ / 2) * (32 * (R : ℝ) * ((r : ℝ) + κ) * (Real.log m + 1) ^ 2 / κ ^ 3) ≤
        (κ / 2) * (Q : ℝ) := mul_le_mul_of_nonneg_left hQ_ge (by positivity)
    dsimp [errQ]
    calc (R : ℝ) * (((r : ℝ) + κ) * ((16 / κ ^ 2) * Real.log m / (Q : ℝ)))
        = ((R : ℝ) * (((r : ℝ) + κ) * ((16 / κ ^ 2) * Real.log m))) / (Q : ℝ) := by ring
      _ ≤ ((κ / 2) * (Q : ℝ)) / (Q : ℝ) := div_le_div_of_nonneg_right (by linarith) hQ_pos'.le
      _ = κ / 2 := mul_div_cancel_right₀ _ hQ_pos'.ne'
  have hround_ent : ∀ {ν : Fin m → ℝ}, IsProbVec ν →
      posteriorCondEnt W ν - (16 / κ ^ 2) * weightedEntropyPotential lam ν ≤
        roundOp U δ κ x hK1 Q
          (fun ν' ↦ posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν') ν +
          ((r : ℝ) * Lnet) * notPointMassInd ν :=
    fun hν ↦ roundOp_ent_progress hm1 hU.1 hU.2 hκ0 hx_unit hlog2K hW0 hW1 hlam0 hlam2 hW_lam
      Q iDefault hν
  have hround_var : ∀ {ν : Fin m → ℝ}, IsProbVec ν →
      κ * roundOp U δ κ x hK1 Q notPointMassInd ν - errQ ≤
        posteriorMatVar U ν - roundOp U δ κ x hK1 Q (posteriorMatVar U) ν :=
    fun hν ↦ roundOp_var_progress hm1 hU.1 hδ0 hb0 hκ0 rfl (by dsimp [κ]; ring : b ^ 2 = 2 * κ)
      hx_unit hx_net hQ_pos iDefault hν
  let F_pot : (Fin m → ℝ) → ℝ := fun ν' ↦
    posteriorCondEnt W ν' - (16 / κ ^ 2) * weightedEntropyPotential lam ν'
  let B_F : ℝ := Real.log m + (16 / κ ^ 2) * (2 * Real.log m)
  have hB_F0 : 0 ≤ B_F := by positivity
  have hmeas_F : Measurable F_pot :=
    (measurable_posteriorCondEnt W).sub
      (measurable_const.mul (measurable_weightedEntropyPotential lam))
  have hB_F : ∀ ν', IsProbVec ν' → |F_pot ν'| ≤ B_F := by
    intro ν' hν'
    have hH1 := posteriorCondEnt_nonneg hW0 hν'
    have hH2 := posteriorCondEnt_le_log hm1 hW0 hW1 hν'
    have hP1 := weightedEntropyPotential_nonneg hlam0 hν'.1 (isProbVec_le_one hν')
    have hP2 : weightedEntropyPotential lam ν' ≤ 2 * Real.log m := by
      calc weightedEntropyPotential lam ν'
          ≤ 2 * posteriorShannon ν' := by
            rw [posteriorShannon_eq, weightedEntropyPotential_eq, weightedEntropyPotential_eq,
              Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rcases (hν'.1 i).eq_or_lt with h0 | hpos
            · simp [← h0]
            · have hlog1 : 0 ≤ Real.log (1 / ν' i) :=
                Real.log_nonneg ((one_le_div hpos).mpr (isProbVec_le_one hν' i))
              have hlam2' : lam i ≤ 2 := hlam2 i
              simp only [mul_one]
              calc ν' i * lam i * Real.log (1 / ν' i)
                  = lam i * (ν' i * Real.log (1 / ν' i)) := by ring
                _ ≤ 2 * (ν' i * Real.log (1 / ν' i)) :=
                    mul_le_mul_of_nonneg_right hlam2' (mul_nonneg hpos.le hlog1)
        _ ≤ 2 * Real.log m :=
            mul_le_mul_of_nonneg_left (posteriorShannon_le_log hm1 hν') zero_le_two
    have hH_abs : |posteriorCondEnt W ν'| ≤ Real.log m := by rw [abs_of_nonneg hH1]; exact hH2
    have hP_abs : |weightedEntropyPotential lam ν'| ≤ 2 * Real.log m := by
      rw [abs_of_nonneg hP1]; exact hP2
    calc |F_pot ν'|
        ≤ |posteriorCondEnt W ν'| + |(16 / κ ^ 2) * weightedEntropyPotential lam ν'| :=
          abs_sub _ _
      _ = |posteriorCondEnt W ν'| + (16 / κ ^ 2) * |weightedEntropyPotential lam ν'| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 16 / κ ^ 2)]
      _ ≤ B_F := by dsimp [B_F]; gcongr
  have hiter_npm := roundOp_iter_notPointMassInd_bounds U δ κ x hK1 Q
  let D_ent : (Fin m → ℝ) → ℝ := fun ν' ↦ ((r : ℝ) * Lnet) * notPointMassInd ν'
  have hmeas_Dent : Measurable D_ent := measurable_const.mul measurable_notPointMassInd
  have hBD_ent : ∀ ν', IsProbVec ν' → |D_ent ν'| ≤ (r : ℝ) * Lnet := fun ν' _ ↦ by
    dsimp [D_ent]; rw [abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (notPointMassInd_bounds ν').1]
    exact mul_le_of_le_one_right (by positivity) (notPointMassInd_bounds ν').2
  have hiter_ent := roundOp_iter_submartingale U δ κ x hK1 Q hB_F0
    (by positivity : 0 ≤ (r : ℝ) * Lnet) hmeas_F hmeas_Dent hB_F hBD_ent hround_ent
  have hDent_sum : ∀ (t : ℕ) {ν' : Fin m → ℝ}, IsProbVec ν' →
      ∑ s ∈ Finset.range t, (roundOp U δ κ x hK1 Q)^[s] D_ent ν' =
        ((r : ℝ) * Lnet) *
          ∑ s ∈ Finset.range t, (roundOp U δ κ x hK1 Q)^[s] notPointMassInd ν' := by
    have hDent_term : ∀ (s : ℕ) {ν' : Fin m → ℝ}, IsProbVec ν' →
        (roundOp U δ κ x hK1 Q)^[s] D_ent ν' =
          ((r : ℝ) * Lnet) * (roundOp U δ κ x hK1 Q)^[s] notPointMassInd ν' := by
      intro s
      induction s with
      | zero => intro _ _; rfl
      | succ s ihs =>
        intro ν' hν'
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨hm_s, hb_s⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q zero_le_one
          measurable_notPointMassInd
          (fun ν'' _ ↦ by
            rw [abs_of_nonneg (notPointMassInd_bounds ν'').1]
            exact (notPointMassInd_bounds ν'').2) s
        obtain ⟨hm_ds, hb_ds⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q
          (by positivity : 0 ≤ (r : ℝ) * Lnet) hmeas_Dent hBD_ent s
        have hle := roundOp_mono U δ κ x hK1 Q (by positivity : 0 ≤ (r : ℝ) * Lnet) hm_ds
          (measurable_const.mul hm_s) hb_ds
          (fun ν'' hν'' ↦ by
            dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (hb_s ν'' hν''))
          (fun ν'' hν'' ↦ le_of_eq (ihs hν'')) hν'
        have hge := roundOp_mono U δ κ x hK1 Q (by positivity : 0 ≤ (r : ℝ) * Lnet)
          (measurable_const.mul hm_s) hm_ds
          (fun ν'' hν'' ↦ by
            dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (hb_s ν'' hν'')) hb_ds
          (fun ν'' hν'' ↦ ge_of_eq (ihs hν'')) hν'
        have hmul_s : ((fun _ : Fin m → ℝ ↦ (r : ℝ) * Lnet) *
            (roundOp U δ κ x hK1 Q)^[s] notPointMassInd) =
            fun ν'' ↦ ((r : ℝ) * Lnet) * (roundOp U δ κ x hK1 Q)^[s] notPointMassInd ν'' := rfl
        rw [hmul_s, roundOp_const_mul U δ κ ((r : ℝ) * Lnet) x hK1 Q _ hν'] at hle hge
        exact le_antisymm hle hge
    intro t ν' hν'
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ hDent_term s hν'
  have hr0 : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hB_V0 : ∀ ν', IsProbVec ν' → |posteriorMatVar U ν'| ≤ (r : ℝ) := fun ν' hν' ↦ by
    rw [abs_of_nonneg (posteriorMatVar_bounds hU.1 hν').1]
    exact (posteriorMatVar_bounds hU.1 hν').2
  let negV : (Fin m → ℝ) → ℝ := fun ν' ↦ -posteriorMatVar U ν'
  let D_var : (Fin m → ℝ) → ℝ := fun ν' ↦ errQ - κ * roundOp U δ κ x hK1 Q notPointMassInd ν'
  have hmeas_negV : Measurable negV := (measurable_posteriorMatVar U).neg
  have hB_negV : ∀ ν', IsProbVec ν' → |negV ν'| ≤ (r : ℝ) := fun ν' hν' ↦ by
    dsimp [negV]; rw [abs_neg]; exact hB_V0 ν' hν'
  obtain ⟨hm_npm1, hb_npm1⟩ := roundOp_preserves_bounded_measurable U δ κ x hK1 Q zero_le_one
    measurable_notPointMassInd
    (fun ν'' _ ↦ by
      rw [abs_of_nonneg (notPointMassInd_bounds ν'').1]; exact (notPointMassInd_bounds ν'').2)
  have hmeas_Dvar : Measurable D_var := measurable_const.sub (measurable_const.mul hm_npm1)
  have hBD_var : ∀ ν', IsProbVec ν' → |D_var ν'| ≤ errQ + κ := fun ν' hν' ↦ by
    dsimp [D_var]
    calc |errQ - κ * roundOp U δ κ x hK1 Q notPointMassInd ν'|
        ≤ |errQ| + |κ * roundOp U δ κ x hK1 Q notPointMassInd ν'| := abs_sub _ _
      _ = errQ + κ * |roundOp U δ κ x hK1 Q notPointMassInd ν'| := by
          rw [abs_of_nonneg herrQ_nonneg, abs_mul, abs_of_pos hκ0]
      _ ≤ errQ + κ * 1 := by gcongr; exact hb_npm1 ν' hν'
      _ = errQ + κ := by ring
  have hstep_negV : ∀ {ν' : Fin m → ℝ}, IsProbVec ν' →
      negV ν' ≤ roundOp U δ κ x hK1 Q negV ν' + D_var ν' := by
    intro ν' hν'
    have h1 := hround_var hν'
    have hneg_eq : roundOp U δ κ x hK1 Q negV ν' =
        -roundOp U δ κ x hK1 Q (posteriorMatVar U) ν' := by
      have heq : negV = fun ν'' ↦ (-1 : ℝ) * posteriorMatVar U ν'' := by ext ν''; dsimp [negV]; ring
      rw [heq, roundOp_const_mul U δ κ (-1) x hK1 Q _ hν']; ring
    dsimp [negV, D_var] at hneg_eq ⊢; linarith
  have hiter_negV := roundOp_iter_submartingale U δ κ x hK1 Q hr0 (by positivity)
    hmeas_negV hmeas_Dvar hB_negV hBD_var hstep_negV
  have hDvar_sum : ∀ (t : ℕ) {ν' : Fin m → ℝ}, IsProbVec ν' →
      ∑ s ∈ Finset.range t, (roundOp U δ κ x hK1 Q)^[s] D_var ν' =
        (t : ℝ) * errQ -
          κ * ∑ s ∈ Finset.range t, (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd ν' := by
    intro t ν' hν'
    have hterm : ∀ (s : ℕ) {ν'' : Fin m → ℝ}, IsProbVec ν'' →
        (roundOp U δ κ x hK1 Q)^[s] D_var ν'' =
          errQ - κ * (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd ν'' := by
      intro s
      induction s with
      | zero => intro ν'' _; rfl
      | succ s ihs =>
        intro ν'' hν''
        rw [Function.iterate_succ_apply']
        obtain ⟨hm_ds, hb_ds⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q
          (by positivity) hmeas_Dvar hBD_var s
        obtain ⟨hm_ns, hb_ns⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q
          zero_le_one measurable_notPointMassInd
          (fun ν''' _ ↦ by
            rw [abs_of_nonneg (notPointMassInd_bounds ν''').1]
            exact (notPointMassInd_bounds ν''').2) (s + 1)
        let rhs_fn : (Fin m → ℝ) → ℝ :=
          fun ν''' ↦ errQ + (-κ) * (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd ν'''
        have hm_rhs : Measurable rhs_fn := measurable_const.add (measurable_const.mul hm_ns)
        have hb_rhs : ∀ ν''', IsProbVec ν''' → |rhs_fn ν'''| ≤ errQ + κ := fun ν''' hν''' ↦ by
          dsimp [rhs_fn]
          calc |errQ + (-κ) * (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd ν'''|
              ≤ |errQ| + |(-κ) * (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd ν'''| :=
                abs_add_le _ _
            _ = errQ + κ * |(roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd ν'''| := by
                rw [abs_of_nonneg herrQ_nonneg, abs_mul, abs_neg, abs_of_pos hκ0]
            _ ≤ errQ + κ * 1 := by gcongr; exact hb_ns ν''' hν'''
            _ = errQ + κ := by ring
        have hle := roundOp_mono U δ κ x hK1 Q (by positivity) hm_ds hm_rhs hb_ds hb_rhs
          (fun ν''' hν''' ↦ by dsimp only [rhs_fn]; linarith [ihs hν''']) hν''
        have hge := roundOp_mono U δ κ x hK1 Q (by positivity) hm_rhs hm_ds hb_rhs hb_ds
          (fun ν''' hν''' ↦ by dsimp only [rhs_fn]; linarith [ihs hν''']) hν''
        have hrhs_eval : roundOp U δ κ x hK1 Q rhs_fn ν'' =
            errQ - κ * (roundOp U δ κ x hK1 Q)^[s + 1 + 1] notPointMassInd ν'' := by
          have hrhs_eq : rhs_fn = fun ν''' ↦ errQ +
              ((fun _ : Fin m → ℝ ↦ -κ) * (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd) ν''' :=
            rfl
          have hmul_rhs : ((fun _ : Fin m → ℝ ↦ -κ) *
              (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd) =
              fun ν''' ↦ (-κ) * (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd ν''' := rfl
          rw [hrhs_eq, roundOp_add U δ κ x hK1 Q herrQ_nonneg hκ0.le measurable_const
            (measurable_const.mul hm_ns) (fun _ _ ↦ by rw [abs_of_nonneg herrQ_nonneg])
            (fun ν''' hν''' ↦ by
              dsimp only [Pi.mul_apply]; rw [abs_mul, abs_neg, abs_of_pos hκ0]
              exact mul_le_of_le_one_right hκ0.le (hb_ns ν''' hν''')) hν'',
            roundOp_const U δ κ errQ x hK1 Q hν'',
            hmul_rhs, roundOp_const_mul U δ κ (-κ) x hK1 Q _ hν'',
            ← Function.iterate_succ_apply' (roundOp U δ κ x hK1 Q) (s + 1) notPointMassInd]
          ring
        rw [hrhs_eval] at hle hge
        exact le_antisymm hle hge
    simp_rw [hterm _ hν', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hnegV_R : ∀ {ν' : Fin m → ℝ}, IsProbVec ν' →
      (roundOp U δ κ x hK1 Q)^[R] negV ν' =
        -(roundOp U δ κ x hK1 Q)^[R] (posteriorMatVar U) ν' := by
    induction R with
    | zero => intro _ _; rfl
    | succ k ihk =>
      intro ν' hν'
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      obtain ⟨hm_nk, hb_nk⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hr0
        hmeas_negV hB_negV k
      obtain ⟨hm_vk, hb_vk⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hr0
        (measurable_posteriorMatVar U) hB_V0 k
      let neg_vk : (Fin m → ℝ) → ℝ :=
        fun ν'' ↦ (-1 : ℝ) * (roundOp U δ κ x hK1 Q)^[k] (posteriorMatVar U) ν''
      have hle := roundOp_mono U δ κ x hK1 Q hr0 hm_nk (measurable_const.mul hm_vk) hb_nk
        (fun ν'' hν'' ↦ by
          dsimp [neg_vk]; rw [abs_mul, abs_neg, abs_one, one_mul]; exact hb_vk ν'' hν'')
        (fun ν'' hν'' ↦ by dsimp [neg_vk]; linarith [ihk hν'']) hν'
      have hge := roundOp_mono U δ κ x hK1 Q hr0 (measurable_const.mul hm_vk) hm_nk
        (fun ν'' hν'' ↦ by
          dsimp [neg_vk]; rw [abs_mul, abs_neg, abs_one, one_mul]; exact hb_vk ν'' hν'') hb_nk
        (fun ν'' hν'' ↦ by dsimp [neg_vk]; linarith [ihk hν'']) hν'
      have hmul1 : ((fun _ : Fin m → ℝ ↦ (-1 : ℝ)) *
          (roundOp U δ κ x hK1 Q)^[k] (posteriorMatVar U)) =
          fun ν'' ↦ (-1 : ℝ) * (roundOp U δ κ x hK1 Q)^[k] (posteriorMatVar U) ν'' := rfl
      rw [hmul1, roundOp_const_mul U δ κ (-1) x hK1 Q _ hν'] at hle hge
      linarith
  have hV_R_nonneg : 0 ≤ (roundOp U δ κ x hK1 Q)^[R] (posteriorMatVar U) μ := by
    rw [← roundOp_iter_zero U δ κ x hK1 Q R hμ_prob]
    exact roundOp_iter_mono U δ κ x hK1 Q hr0 measurable_const (measurable_posteriorMatVar U)
      (fun _ _ ↦ by simp only [abs_zero, hr0]) hB_V0
      (fun ν' hν' ↦ (posteriorMatVar_bounds hU.1 hν').1) R hμ_prob
  have hsum_npm_le : ∑ s ∈ Finset.range R,
      (roundOp U δ κ x hK1 Q)^[s] notPointMassInd μ ≤ (1 + 2 / κ) * (r : ℝ) := by
    have h1 := hiter_negV R hμ_prob
    rw [hnegV_R hμ_prob, hDvar_sum R hμ_prob] at h1
    dsimp [negV] at h1
    change -posteriorMatVar U μ ≤
      -(roundOp U δ κ x hK1 Q)^[R] (posteriorMatVar U) μ +
        ((R : ℝ) * errQ - κ * ∑ s ∈ Finset.range R,
          (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd μ) at h1
    have hV0 : posteriorMatVar U μ ≤ (r : ℝ) := (posteriorMatVar_bounds hU.1 hμ_prob).2
    have htail : κ * ∑ s ∈ Finset.range R,
        (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd μ ≤ 2 * (r : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith [h1, hV0, hV_R_nonneg, hR_errQ_le, hr1]
    have htail_div : ∑ s ∈ Finset.range R,
        (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd μ ≤ (2 / κ) * (r : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hκ0]; linarith [htail]
    have hshift : ∑ s ∈ Finset.range (R + 1),
        (roundOp U δ κ x hK1 Q)^[s] notPointMassInd μ =
        (roundOp U δ κ x hK1 Q)^[0] notPointMassInd μ +
          ∑ s ∈ Finset.range R, (roundOp U δ κ x hK1 Q)^[s + 1] notPointMassInd μ := by
      rw [Finset.sum_range_succ', add_comm]
    have hle_R : ∑ s ∈ Finset.range R, (roundOp U δ κ x hK1 Q)^[s] notPointMassInd μ ≤
        ∑ s ∈ Finset.range (R + 1), (roundOp U δ κ x hK1 Q)^[s] notPointMassInd μ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ R))
        fun s _ _ ↦ (hiter_npm s hμ_prob).1
    have h0 : (roundOp U δ κ x hK1 Q)^[0] notPointMassInd μ ≤ 1 := (hiter_npm 0 hμ_prob).2
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsum_step : ∑ s ∈ Finset.range R, (roundOp U δ κ x hK1 Q)^[s] notPointMassInd μ ≤
        1 + (2 / κ) * (r : ℝ) := by linarith [htail_div, hshift, hle_R, h0]
    have hmul_r : (1 + 2 / κ) * (r : ℝ) = (r : ℝ) + (2 / κ) * (r : ℝ) := by ring
    linarith [hsum_step, hmul_r, hr1]
  have hR_npm_R : (R : ℝ) * (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ ≤
      (1 + 2 / κ) * (r : ℝ) := by
    calc (R : ℝ) * (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ
        = ∑ _s ∈ Finset.range R, (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ := by simp
      _ ≤ ∑ s ∈ Finset.range R, (roundOp U δ κ x hK1 Q)^[s] notPointMassInd μ :=
          Finset.sum_le_sum fun s hs ↦
            roundOp_iter_notPointMassInd_anti U δ κ x hK1 Q (Finset.mem_range.mp hs).le hμ_prob
      _ ≤ (1 + 2 / κ) * (r : ℝ) := hsum_npm_le
  have hterm_R_le : (roundOp U δ κ x hK1 Q)^[R] F_pot μ ≤ (2 / κ + 1) * (r : ℝ) := by
    have hpt_npm : ∀ ν', IsProbVec ν' → F_pot ν' ≤ (Real.log m) * notPointMassInd ν' := by
      intro ν' hν'
      have hP1 := weightedEntropyPotential_nonneg hlam0 hν'.1 (isProbVec_le_one hν')
      dsimp only [F_pot]; rw [notPointMassInd_eq]
      split_ifs with hpm
      · obtain ⟨i₀, hi₀⟩ := hpm
        have hν'_eq : ν' = fun i : Fin m ↦ if i = i₀ then 1 else 0 := by
          ext i; by_cases hi : i = i₀
          · subst hi; simp only [ite_true, hi₀]
          · simp only [hi, ite_false]
            by_contra hne
            have hpos : 0 < ν' i := lt_of_le_of_ne (hν'.1 i) (Ne.symm hne)
            have hsum_ge : ν' i₀ + ν' i ≤ ∑ j : Fin m, ν' j :=
              Finset.add_le_sum (fun j _ ↦ hν'.1 j) (Finset.mem_univ i₀)
                (Finset.mem_univ i) (Ne.symm hi)
            linarith [hν'.2]
        rw [hν'_eq, posteriorCondEnt_single, weightedEntropyPotential_single]; linarith
      · rw [mul_one]
        have hH_le := posteriorCondEnt_le_log hm1 hW0 hW1 hν'
        have hP_nn : 0 ≤ (16 / κ ^ 2) * weightedEntropyPotential lam ν' :=
          mul_nonneg (by positivity) hP1
        linarith
    let G_npm : (Fin m → ℝ) → ℝ := fun ν'' ↦ (Real.log m) * notPointMassInd ν''
    have hmeas_G : Measurable G_npm := measurable_const.mul measurable_notPointMassInd
    have hB_G : ∀ ν', IsProbVec ν' → |G_npm ν'| ≤ Real.log m := fun ν' _ ↦ by
      dsimp [G_npm]
      rw [abs_mul, abs_of_nonneg hlogm_nn, abs_of_nonneg (notPointMassInd_bounds ν').1]
      exact mul_le_of_le_one_right hlogm_nn (notPointMassInd_bounds ν').2
    have hlin_R : ∀ (k : ℕ) {ν' : Fin m → ℝ}, IsProbVec ν' →
        (roundOp U δ κ x hK1 Q)^[k] G_npm ν' ≤
          (Real.log m) * (roundOp U δ κ x hK1 Q)^[k] notPointMassInd ν' := by
      intro k
      induction k with
      | zero => intro _ _; exact le_rfl
      | succ k ih =>
        intro ν' hν'
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨hm_k, hb_k⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q zero_le_one
          measurable_notPointMassInd
          (fun ν'' _ ↦ by
            rw [abs_of_nonneg (notPointMassInd_bounds ν'').1]
            exact (notPointMassInd_bounds ν'').2) k
        obtain ⟨hm_lk, hb_lk⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hlogm_nn
          hmeas_G hB_G k
        have hle := roundOp_mono U δ κ x hK1 Q hlogm_nn hm_lk
          (measurable_const.mul hm_k) hb_lk
          (fun ν'' hν'' ↦ by
            dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_nonneg hlogm_nn]
            exact mul_le_of_le_one_right hlogm_nn (hb_k ν'' hν''))
          (fun ν'' hν'' ↦ ih hν'') hν'
        have hmul_fn : ((fun _ : Fin m → ℝ ↦ Real.log m) *
            (roundOp U δ κ x hK1 Q)^[k] notPointMassInd) =
            fun ν'' ↦ Real.log m * (roundOp U δ κ x hK1 Q)^[k] notPointMassInd ν'' := rfl
        rw [hmul_fn, roundOp_const_mul U δ κ (Real.log m) x hK1 Q _ hν'] at hle
        exact hle
    have hR_bound : (roundOp U δ κ x hK1 Q)^[R] F_pot μ ≤
        (Real.log m) * (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ :=
      (roundOp_iter_mono U δ κ x hK1 Q (by positivity : 0 ≤ B_F + Real.log m)
        hmeas_F hmeas_G (fun ν' hν' ↦ (hB_F ν' hν').trans (by linarith))
        (fun ν' hν' ↦ (hB_G ν' hν').trans (by linarith)) hpt_npm R hμ_prob).trans (hlin_R R hμ_prob)
    have h2logm_npm : 2 * (Real.log m) * (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ ≤
        (1 + 2 / κ) * (r : ℝ) := by
      calc 2 * (Real.log m) * (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ
          ≤ (R : ℝ) * (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ :=
            mul_le_mul_of_nonneg_right hR_ge (hiter_npm R hμ_prob).1
        _ ≤ (1 + 2 / κ) * (r : ℝ) := hR_npm_R
    have hlogm_npm : (Real.log m) * (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ ≤
        (2 / κ + 1) * (r : ℝ) := by
      have hdiv : (Real.log m) * (roundOp U δ κ x hK1 Q)^[R] notPointMassInd μ ≤
          ((1 + 2 / κ) / 2) * (r : ℝ) := by linarith
      have hconst_le : (1 + 2 / κ) / 2 ≤ 2 / κ + 1 := by
        have h1 : (1 + 2 / κ) / 2 = 1 / 2 + 1 / κ := by ring
        have hκ_inv : 0 ≤ 1 / κ := by positivity
        linarith
      exact hdiv.trans (mul_le_mul_of_nonneg_right hconst_le hr0)
    linarith
  have hent_R := hiter_ent R hμ_prob
  rw [hDent_sum R hμ_prob] at hent_R
  have hr_le_sq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hφ_nn : 0 ≤ weightedEntropyPotential lam μ :=
    weightedEntropyPotential_nonneg hlam0 hμ0 (isProbVec_le_one hμ_prob)
  have hC1 : 16 / κ ^ 2 ≤ C_δ := le_max_left _ _
  have hC2 : (1 + 2 / κ) * Lnet + 2 / κ + 1 ≤ C_δ := le_max_right _ _
  rw [hH_eq, ← hφ_eq]
  have hterm_sq : (2 / κ + 1) * (r : ℝ) ≤ (2 / κ + 1) * (r : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hr_le_sq (by positivity)
  have hprod_sq : ((r : ℝ) * Lnet) * ((1 + 2 / κ) * (r : ℝ)) =
      ((1 + 2 / κ) * Lnet) * (r : ℝ) ^ 2 := by ring
  calc posteriorCondEnt W μ
      ≤ (roundOp U δ κ x hK1 Q)^[R] F_pot μ +
          ((r : ℝ) * Lnet) * ∑ s ∈ Finset.range R,
            (roundOp U δ κ x hK1 Q)^[s] notPointMassInd μ +
          (16 / κ ^ 2) * weightedEntropyPotential lam μ := by dsimp [F_pot] at hent_R; linarith
    _ ≤ (2 / κ + 1) * (r : ℝ) + ((r : ℝ) * Lnet) * ((1 + 2 / κ) * (r : ℝ)) +
          (16 / κ ^ 2) * weightedEntropyPotential lam μ := by gcongr
    _ ≤ ((1 + 2 / κ) * Lnet + 2 / κ + 1) * (r : ℝ) ^ 2 +
          (16 / κ ^ 2) * weightedEntropyPotential lam μ := by linarith
    _ ≤ C_δ * (r : ℝ) ^ 2 + C_δ * weightedEntropyPotential lam μ := by gcongr

/-- **Stationary conditional-entropy inequality for separated coisometries (`thm:entropy`)**:
when $\rho$ is stationary
($\rho.\mathrm{fst} = \rho.\mathrm{snd}$),
$H(I \mid J) \le C_\delta r^2 + C_\delta (\log m) \sum_i \mu_i \lambda_i$. -/
theorem coisometry_stationary_condEntropy_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ {r n m : ℕ} (_hr : 1 ≤ r) {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
        (_hU : IsSeparatedCoisometryFamily δ U)
        (ρ : Measure (Fin m × Fin m)) [IsProbabilityMeasure ρ],
        ρ.fst = ρ.snd →
        InformationTheory.condEntropyReal ρ ≤
          C_δ * (r : ℝ) ^ 2 +
            C_δ * Real.log m *
              ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i := by
  obtain ⟨C₀, hC₀_pos, hmain⟩ := coisometry_condEntropyReal_le hδ0 hδ2
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro r n m hr U hU ρ _ _
  by_cases hm0 : m = 0
  · subst hm0
    simp only [InformationTheory.condEntropyReal_def, Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  have hpot_le : ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i *
      Real.log (1 / ρ.fst.real {i}) ≤
      Real.log m * (∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i) + 2 := by
    have hsplit : ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i *
        Real.log (1 / ρ.fst.real {i}) =
        Real.log m * (∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i) +
          ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i *
            Real.log (1 / ((m : ℝ) * ρ.fst.real {i})) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (measureReal_nonneg : 0 ≤ ρ.fst.real {i}).eq_or_lt with h0 | hpos
      · simp [← h0]
      · have hlog : Real.log (1 / ρ.fst.real {i}) =
            Real.log m + Real.log (1 / ((m : ℝ) * ρ.fst.real {i})) := by
          rw [one_div, one_div, Real.log_inv, Real.log_inv,
            Real.log_mul hm_pos.ne' hpos.ne']; ring
        rw [hlog]; ring
    have hrem : ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i *
        Real.log (1 / ((m : ℝ) * ρ.fst.real {i})) ≤ 2 := by
      calc ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i *
              Real.log (1 / ((m : ℝ) * ρ.fst.real {i}))
          ≤ ∑ _i : Fin m, (2 / (m : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rcases (measureReal_nonneg : 0 ≤ ρ.fst.real {i}).eq_or_lt with h0 | hpos
            · simp only [← h0, zero_mul]; positivity
            · set t : ℝ := (m : ℝ) * ρ.fst.real {i}
              have ht_pos : 0 < t := mul_pos hm_pos hpos
              have hlog_t : t * Real.log (1 / t) ≤ 1 := by
                have h1 := mul_le_mul_of_nonneg_left
                  (Real.log_le_sub_one_of_pos (one_div_pos.mpr ht_pos)) ht_pos.le
                rw [mul_sub, mul_one_div_cancel ht_pos.ne', mul_one] at h1; linarith
              have hprod : ρ.fst.real {i} * Real.log (1 / t) ≤ 1 / (m : ℝ) := by
                rw [le_div_iff₀' hm_pos]; linarith
              calc ρ.fst.real {i} * coisometryOpWeight U ρ i * Real.log (1 / t)
                  = coisometryOpWeight U ρ i * (ρ.fst.real {i} * Real.log (1 / t)) := by ring
                _ ≤ 2 * (1 / (m : ℝ)) := by
                    rcases le_or_gt 0 (Real.log (1 / t)) with hlg | hlg
                    · exact mul_le_mul (coisometryOpWeight_le_two hU.1 ρ i) hprod
                        (mul_nonneg hpos.le hlg) zero_le_two
                    · exact (mul_nonpos_of_nonneg_of_nonpos (coisometryOpWeight_nonneg U ρ i)
                        (mul_nonpos_of_nonneg_of_nonpos hpos.le hlg.le)).trans (by positivity)
                _ = 2 / (m : ℝ) := by ring
        _ = 2 := by simp; field_simp [hm_pos.ne']
    linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_sq : (2 : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
  have h0 := hmain hr hU ρ
  have hmul_pot := mul_le_mul_of_nonneg_left hpot_le hC₀_pos.le
  have hC0_r2 : 2 * C₀ ≤ 2 * C₀ * (r : ℝ) ^ 2 := by nlinarith
  have hsum_nn : 0 ≤ ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg measureReal_nonneg (coisometryOpWeight_nonneg U ρ i)
  have hC0_log_nn : 0 ≤ C₀ * Real.log m * ∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i :=
    mul_nonneg (mul_nonneg hC₀_pos.le hlogm_nn) hsum_nn
  linarith

/-- **Matrix form of the stationary entropy inequality (`thm:entropy`)**:
$H(I \mid J) \le C_\delta r^2 + C_\delta (\log m) \sum_i \|\frac{1}{2} \sum_j \rho_{ij}
(U_i - U_j)(U_i - U_j)^T\|_{\mathrm{op}}$. -/
theorem coisometry_stationary_matrix_entropy_le {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    ∃ C_δ : ℝ, 0 < C_δ ∧
      ∀ {r n m : ℕ} (_hr : 1 ≤ r) {U : Fin m → Matrix (Fin r) (Fin n) ℝ}
        (_hU : IsSeparatedCoisometryFamily δ U)
        (ρ : Measure (Fin m × Fin m)) [IsProbabilityMeasure ρ],
        ρ.fst = ρ.snd →
        InformationTheory.condEntropyReal ρ ≤
          C_δ * (r : ℝ) ^ 2 +
            C_δ * Real.log m *
              ∑ i : Fin m,
                ‖(1 / 2 : ℝ) • ∑ j : Fin m, ρ.real {(i, j)} • ((U i - U j) * (U i - U j)ᵀ)‖ := by
  obtain ⟨C_δ, hC_pos, hstat⟩ := coisometry_stationary_condEntropy_le hδ0 hδ2
  refine ⟨C_δ, hC_pos, ?_⟩
  intro r n m hr U hU ρ _ hst
  have h := hstat hr hU ρ hst
  have hsum_eq : (∑ i : Fin m, ρ.fst.real {i} * coisometryOpWeight U ρ i) =
      ∑ i : Fin m,
        ‖(1 / 2 : ℝ) • ∑ j : Fin m, ρ.real {(i, j)} • ((U i - U j) * (U i - U j)ᵀ)‖ :=
    Finset.sum_congr rfl fun i _ ↦ fst_real_mul_coisometryOpWeight U ρ i
  rwa [hsum_eq] at h

end MultiRoundTheorem

end Papers.arxiv_2609_23558
