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

public import Papers.arxiv_2609_23558.CoisometryBlock

/-!
# Single-Round Adaptive Experiment Operator for Coisometries

This module defines the single-round adaptive experiment Markov operator `roundOp` for Section 2
(`sec:information`) of `arXiv:2609.23558v2` and establishes its boundedness, measurability,
monotonicity, linearity, and submartingale iteration properties.

## Main declarations

- `Papers.arxiv_2609_23558.roundOp`
- `Papers.arxiv_2609_23558.roundOp_preserves_bounded_measurable`
- `Papers.arxiv_2609_23558.roundOp_mono`
- `Papers.arxiv_2609_23558.roundOp_iter_submartingale`

## Source correspondence

- `nowy_operator_sudakov_gaussian_chaos.tex`, subsection *The adaptive experiment* and
  `(2.8)`–`(2.16)`:
  `roundOp`, `roundOp_iter_submartingale`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_23558

section RoundOperator

private lemma posteriorMeanMat_eq {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (ν : Fin m → ℝ) :
    posteriorMeanMat U ν = ∑ i : Fin m, ν i • U i := rfl

/-- Indicator of whether `ν` is not yet concentrated at a single point mass. -/
@[expose] def notPointMassInd {m : ℕ} (ν : Fin m → ℝ) : ℝ :=
  if ∃ i₀ : Fin m, ν i₀ = 1 then 0 else 1

theorem measurable_notPointMassInd {m : ℕ} : Measurable (notPointMassInd (m := m)) := by
  have hset : MeasurableSet {ν : Fin m → ℝ | ∃ i₀ : Fin m, ν i₀ = 1} := by
    have heq : {ν : Fin m → ℝ | ∃ i₀ : Fin m, ν i₀ = 1} =
        ⋃ i₀ : Fin m, {ν : Fin m → ℝ | ν i₀ = 1} := by ext ν; simp
    rw [heq]
    exact MeasurableSet.iUnion fun i₀ ↦
      measurableSet_eq_fun (measurable_pi_apply i₀) measurable_const
  exact Measurable.ite hset measurable_const measurable_const

theorem notPointMassInd_bounds {m : ℕ} (ν : Fin m → ℝ) :
    0 ≤ notPointMassInd ν ∧ notPointMassInd ν ≤ 1 := by
  dsimp [notPointMassInd]; split_ifs <;> norm_num

/-- Helper for measurability of piecewise functions indexed by a finite type. -/
private lemma measurable_of_fintype_piecewise {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Finite ι] (idx : α → ι)
    (hidx : ∀ a : ι, MeasurableSet {x : α | idx x = a})
    (g : ι → α → β) (hg : ∀ a : ι, Measurable (g a)) :
    Measurable (fun x : α ↦ g (idx x) x) := by
  cases nonempty_fintype ι
  intro s hs
  have heq : (fun x : α ↦ g (idx x) x) ⁻¹' s =
      ⋃ a : ι, ({x : α | idx x = a} ∩ g a ⁻¹' s) := by
    ext x; simp
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ (hidx a).inter (hg a hs)

/-- Terminal indices within `δ/2` of the current posterior mean `posteriorMeanMat U ν`. -/
@[expose] def roundTermSet {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (ν : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m ↦ ‖U i - posteriorMeanMat U ν‖ < δ / 2)

/-- Direction index selected for hypothesis `i` at posterior `ν`. -/
@[expose] def roundDirChoice {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K)
    (ν : Fin m → ℝ) (i : Fin m) : Fin K :=
  if h : ∃ k : Fin K, δ / 4 ≤ ‖(U i - posteriorMeanMat U ν)ᵀ.toEuclideanLin (x k)‖
  then Classical.choose h else ⟨0, hK1⟩

/-- Total posterior mass routed to direction `k` among nonterminal hypotheses. -/
@[expose] def roundDirWeight {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K)
    (ν : Fin m → ℝ) (k : Fin K) : ℝ :=
  ∑ i ∈ (roundTermSet U δ ν)ᶜ.filter (fun i ↦ roundDirChoice U δ x hK1 ν i = k), ν i

/-- Conditional posterior distribution given direction message `k` (when `roundDirWeight > 0`). -/
@[expose] def roundDirPost {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K)
    (ν : Fin m → ℝ) (k : Fin K) (i : Fin m) : ℝ :=
  if i ∈ (roundTermSet U δ ν)ᶜ ∧ roundDirChoice U δ x hK1 ν i = k then
    ν i / roundDirWeight U δ x hK1 ν k
  else 0

theorem roundDirWeight_nonneg {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) (k : Fin K) :
    0 ≤ roundDirWeight U δ x hK1 ν k :=
  Finset.sum_nonneg fun i _ ↦ hν.1 i

theorem roundDirPost_probVec {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) {k : Fin K}
    (hwk : roundDirWeight U δ x hK1 ν k ≠ 0) :
    IsProbVec (roundDirPost U δ x hK1 ν k) := by
  have hwk_pos : 0 < roundDirWeight U δ x hK1 ν k :=
    lt_of_le_of_ne (roundDirWeight_nonneg U δ x hK1 hν k) (Ne.symm hwk)
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp [roundDirPost]
    split_ifs
    · exact div_nonneg (hν.1 i) hwk_pos.le
    · exact le_rfl
  · dsimp [roundDirPost]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter
        (fun i ↦ i ∈ (roundTermSet U δ ν)ᶜ ∧ roundDirChoice U δ x hK1 ν i = k) =
        (roundTermSet U δ ν)ᶜ.filter (fun i ↦ roundDirChoice U δ x hK1 ν i = k) := by
      ext i; simp [and_comm]
    rw [hfilt, ← Finset.sum_div]
    exact div_self hwk

theorem roundDirWeight_sum_eq_compl {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (ν : Fin m → ℝ) :
    ∑ k : Fin K, roundDirWeight U δ x hK1 ν k = ∑ i ∈ (roundTermSet U δ ν)ᶜ, ν i := by
  dsimp [roundDirWeight]
  rw [← Finset.sum_biUnion]
  · congr 1; ext i; simp
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [Finset.mem_filter] at hi1 hi2
      exact hab (hi1.2.symm.trans hi2.2)

/-- Single round of the adaptive experiment: terminal check + direction message + `Q` Gaussian
queries. -/
@[expose] def roundOp {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    (F : (Fin m → ℝ) → ℝ) (ν : Fin m → ℝ) : ℝ :=
  if ∃ i₀ : Fin m, ν i₀ = 1 then F ν
  else
    (∑ i ∈ roundTermSet U δ ν, ν i * F (fun j ↦ if j = i then 1 else 0)) +
      ∑ k : Fin K,
        if roundDirWeight U δ x hK1 ν k = 0 then 0
        else roundDirWeight U δ x hK1 ν k *
          queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k)

theorem roundOp_preserves_bounded_measurable {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {F : (Fin m → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hFm : Measurable F) (hFB : ∀ ν, IsProbVec ν → |F ν| ≤ B) :
    Measurable (roundOp U δ κ x hK1 Q F) ∧
      (∀ ν, IsProbVec ν → |roundOp U δ κ x hK1 Q F ν| ≤ B) := by
  classical
  have hM_cont : Continuous (posteriorMeanMat U) := by
    have heq : posteriorMeanMat U = fun ν : Fin m → ℝ ↦ ∑ i : Fin m, ν i • U i := rfl
    rw [heq]; fun_prop
  have hT_meas : ∀ S : Finset (Fin m),
      MeasurableSet {ν : Fin m → ℝ | roundTermSet U δ ν = S} := by
    intro S
    have heq : {ν : Fin m → ℝ | roundTermSet U δ ν = S} =
        (⋂ i ∈ S, {ν : Fin m → ℝ | ‖U i - posteriorMeanMat U ν‖ < δ / 2}) ∩
        (⋂ i ∈ Sᶜ, {ν : Fin m → ℝ | δ / 2 ≤ ‖U i - posteriorMeanMat U ν‖}) := by
      ext ν
      simp only [roundTermSet, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_iInter,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.ext_iff]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ not_lt.mp fun hlt ↦ hi ((h i).mp hlt)⟩,
        fun ⟨h1, h2⟩ i ↦ ⟨fun hlt ↦ by_contra fun hi ↦ not_lt.mpr (h2 i hi) hlt, h1 i⟩⟩
    rw [heq]
    refine (Finset.measurableSet_biInter _ fun i _ ↦ ?_).inter
      (Finset.measurableSet_biInter _ fun i _ ↦ ?_)
    · exact (isOpen_lt (continuous_const.sub hM_cont).norm continuous_const).measurableSet
    · exact (isClosed_le continuous_const (continuous_const.sub hM_cont).norm).measurableSet
  have hc_meas : ∀ c : Fin m → Fin K,
      MeasurableSet {ν : Fin m → ℝ | roundDirChoice U δ x hK1 ν = c} := by
    intro c
    have heq : {ν : Fin m → ℝ | roundDirChoice U δ x hK1 ν = c} =
        ⋂ i : Fin m, {ν : Fin m → ℝ | roundDirChoice U δ x hK1 ν i = c i} := by
      ext ν; simp [funext_iff]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ ?_
    let P_cond : Fin K → Set (Fin m → ℝ) := fun k ↦
      {ν : Fin m → ℝ | δ / 4 ≤ ‖(U i - posteriorMeanMat U ν)ᵀ.toEuclideanLin (x k)‖}
    have hP_meas : ∀ k : Fin K, MeasurableSet (P_cond k) := fun k ↦ by
      have hlin : Continuous (fun ν : Fin m → ℝ ↦
          (U i - posteriorMeanMat U ν)ᵀ.toEuclideanLin (x k)) := by
        have h1 : ∀ ν : Fin m → ℝ, (U i - posteriorMeanMat U ν)ᵀ.toEuclideanLin (x k) =
            (U i)ᵀ.toEuclideanLin (x k) -
              ∑ j : Fin m, ν j • (U j)ᵀ.toEuclideanLin (x k) := fun ν ↦ by
          simp only [posteriorMeanMat_eq, Matrix.transpose_sub, Matrix.transpose_sum,
            Matrix.transpose_smul, map_sub, map_sum, map_smul, LinearMap.sub_apply,
            LinearMap.sum_apply, LinearMap.smul_apply]
        simp_rw [h1]; fun_prop
      exact (isClosed_le continuous_const hlin.norm).measurableSet
    let S_of : (Fin m → ℝ) → Finset (Fin K) := fun ν ↦ Finset.univ.filter (fun k ↦ ν ∈ P_cond k)
    have hS_meas : ∀ A : Finset (Fin K), MeasurableSet {ν : Fin m → ℝ | S_of ν = A} := by
      intro A
      have heqA : {ν : Fin m → ℝ | S_of ν = A} =
          (⋂ k ∈ A, P_cond k) ∩ (⋂ k ∈ Aᶜ, (P_cond k)ᶜ) := by
        ext ν
        simp only [S_of, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_iInter, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_compl, Finset.ext_iff, Set.mem_compl_iff]
        exact ⟨fun h ↦ ⟨fun k hk ↦ (h k).mpr hk, fun k hk hm ↦ hk ((h k).mp hm)⟩,
          fun ⟨h1, h2⟩ k ↦ ⟨fun hm ↦ by_contra fun hk ↦ h2 k hk hm, h1 k⟩⟩
      rw [heqA]
      exact (Finset.measurableSet_biInter _ fun k _ ↦ hP_meas k).inter
        (Finset.measurableSet_biInter _ fun k _ ↦ (hP_meas k).compl)
    have h_const_on_fiber : ∀ (A : Finset (Fin K)) (ν₁ ν₂ : Fin m → ℝ),
        S_of ν₁ = A → S_of ν₂ = A →
        roundDirChoice U δ x hK1 ν₁ i = roundDirChoice U δ x hK1 ν₂ i := by
      intro A ν₁ ν₂ h1 h2
      have hp_iff : ∀ k : Fin K, ν₁ ∈ P_cond k ↔ ν₂ ∈ P_cond k := fun k ↦ by
        have := Finset.ext_iff.mp (h1.trans h2.symm) k
        simpa [S_of] using this
      have hex_iff : (∃ k : Fin K, ν₁ ∈ P_cond k) ↔ (∃ k : Fin K, ν₂ ∈ P_cond k) :=
        exists_congr hp_iff
      by_cases h₁ : ∃ k : Fin K, ν₁ ∈ P_cond k <;> by_cases h₂ : ∃ k : Fin K, ν₂ ∈ P_cond k
      · dsimp [P_cond] at h₁ h₂
        dsimp [roundDirChoice]
        simp only [h₁, h₂, dite_true]
        congr 1; exact funext fun k ↦ propext (hp_iff k)
      · exact False.elim (h₂ (hex_iff.mp h₁))
      · exact False.elim (h₁ (hex_iff.mpr h₂))
      · dsimp [P_cond] at h₁ h₂
        dsimp [roundDirChoice]
        simp only [h₁, h₂, dite_false]
    have h_fiber_union : {ν : Fin m → ℝ | roundDirChoice U δ x hK1 ν i = c i} =
        ⋃ A ∈ Finset.univ.filter (fun A : Finset (Fin K) ↦
          ∃ ν₀, S_of ν₀ = A ∧ roundDirChoice U δ x hK1 ν₀ i = c i),
          {ν : Fin m → ℝ | S_of ν = A} := by
      ext ν
      simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨S_of ν, ⟨ν, rfl, h⟩, rfl⟩, ?_⟩
      rintro ⟨A, ⟨ν₀, hA0, hc0'⟩, hA⟩
      exact (h_const_on_fiber A ν ν₀ hA hA0).trans hc0'
    rw [h_fiber_union]
    exact Finset.measurableSet_biUnion _ fun A _ ↦ hS_meas A
  have hpm_meas : MeasurableSet {ν : Fin m → ℝ | ∃ i₀ : Fin m, ν i₀ = 1} := by
    have heq : {ν : Fin m → ℝ | ∃ i₀ : Fin m, ν i₀ = 1} =
        ⋃ i₀ : Fin m, {ν : Fin m → ℝ | ν i₀ = 1} := by ext ν; simp
    rw [heq]
    exact MeasurableSet.iUnion fun i₀ ↦
      measurableSet_eq_fun (measurable_pi_apply i₀) measurable_const
  have hpiece_meas : Measurable (fun ν : Fin m → ℝ ↦
      (∑ i ∈ roundTermSet U δ ν, ν i * F (fun j ↦ if j = i then 1 else 0)) +
        ∑ k : Fin K,
          if roundDirWeight U δ x hK1 ν k = 0 then 0
          else roundDirWeight U δ x hK1 ν k *
            queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k)) := by
    let g_piece : Finset (Fin m) × (Fin m → Fin K) → (Fin m → ℝ) → ℝ := fun p ν ↦
      (∑ i ∈ p.1, ν i * F (fun j ↦ if j = i then 1 else 0)) +
        ∑ k : Fin K,
          let wk := ∑ i ∈ p.1ᶜ.filter (fun i ↦ p.2 i = k), ν i
          if wk = 0 then 0
          else wk * queryBlockOp U κ (x k) Q F
            (fun i ↦ if i ∈ p.1ᶜ ∧ p.2 i = k then ν i / wk else 0)
    have hfun_eq : (fun ν : Fin m → ℝ ↦
        (∑ i ∈ roundTermSet U δ ν, ν i * F (fun j ↦ if j = i then 1 else 0)) +
          ∑ k : Fin K,
            if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k *
              queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k)) =
        fun ν ↦ g_piece (roundTermSet U δ ν, roundDirChoice U δ x hK1 ν) ν := by
      ext ν; rfl
    rw [hfun_eq]
    refine measurable_of_fintype_piecewise
      (fun ν ↦ (roundTermSet U δ ν, roundDirChoice U δ x hK1 ν))
      (fun p ↦ ?_) g_piece (fun p ↦ ?_)
    · have heq : {ν : Fin m → ℝ |
          (roundTermSet U δ ν, roundDirChoice U δ x hK1 ν) = p} =
          {ν : Fin m → ℝ | roundTermSet U δ ν = p.1} ∩
          {ν : Fin m → ℝ | roundDirChoice U δ x hK1 ν = p.2} := by
        ext ν; simp [Prod.ext_iff]
      rw [heq]; exact (hT_meas p.1).inter (hc_meas p.2)
    · dsimp only [g_piece]
      refine (Finset.measurable_sum p.1 fun i _ ↦
        (measurable_pi_apply i).mul measurable_const).add ?_
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hq_meas := (queryBlockOp_preserves_bounded_measurable U κ (x k) Q hB0 hFm hFB).1
      have hwk_meas : Measurable (fun ν : Fin m → ℝ ↦
          ∑ i ∈ p.1ᶜ.filter (fun i ↦ p.2 i = k), ν i) :=
        Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      have hνk_meas : Measurable (fun ν : Fin m → ℝ ↦
          fun i : Fin m ↦ if i ∈ p.1ᶜ ∧ p.2 i = k then
            ν i / (∑ j ∈ p.1ᶜ.filter (fun j ↦ p.2 j = k), ν j) else 0) := by
        rw [measurable_pi_iff]; intro i
        by_cases hi : i ∈ p.1ᶜ ∧ p.2 i = k
        · simp only [hi, and_self, ↓reduceIte]
          exact (measurable_pi_apply i).div hwk_meas
        · simp only [hi, ↓reduceIte]; exact measurable_const
      exact Measurable.ite (measurableSet_eq_fun hwk_meas measurable_const)
        measurable_const (hwk_meas.mul (hq_meas.comp hνk_meas))
  refine ⟨Measurable.ite hpm_meas hFm hpiece_meas, fun ν hν ↦ ?_⟩
  dsimp only [roundOp]
  split_ifs with hpm
  · exact hFB ν hν
  · have hT_bound : |∑ i ∈ roundTermSet U δ ν, ν i * F (fun j ↦ if j = i then 1 else 0)| ≤
        (∑ i ∈ roundTermSet U δ ν, ν i) * B := by
      calc |∑ i ∈ roundTermSet U δ ν, ν i * F (fun j ↦ if j = i then 1 else 0)|
          ≤ ∑ i ∈ roundTermSet U δ ν, |ν i * F (fun j ↦ if j = i then 1 else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ roundTermSet U δ ν, ν i * B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hν.1 i)]
            exact mul_le_mul_of_nonneg_left (hFB _ (isProbVec_single i)) (hν.1 i)
        _ = (∑ i ∈ roundTermSet U δ ν, ν i) * B := (Finset.sum_mul _ _ _).symm
    have hdir_bound : |∑ k : Fin K,
        if roundDirWeight U δ x hK1 ν k = 0 then 0
        else roundDirWeight U δ x hK1 ν k *
          queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k)| ≤
        (∑ i ∈ (roundTermSet U δ ν)ᶜ, ν i) * B := by
      calc |∑ k : Fin K,
            if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k *
              queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k)|
          ≤ ∑ k : Fin K, |if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k *
              queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin K, roundDirWeight U δ x hK1 ν k * B := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs with hwk
            · simp [hwk]
            · have hwk_nn := roundDirWeight_nonneg U δ x hK1 hν k
              rw [abs_mul, abs_of_nonneg hwk_nn]
              exact mul_le_mul_of_nonneg_left
                ((queryBlockOp_preserves_bounded_measurable U κ (x k) Q hB0 hFm hFB).2 _
                  (roundDirPost_probVec U δ x hK1 hν hwk)) hwk_nn
        _ = (∑ k : Fin K, roundDirWeight U δ x hK1 ν k) * B := (Finset.sum_mul _ _ _).symm
        _ = (∑ i ∈ (roundTermSet U δ ν)ᶜ, ν i) * B := by
            rw [roundDirWeight_sum_eq_compl]
    calc |(∑ i ∈ roundTermSet U δ ν, ν i * F (fun j ↦ if j = i then 1 else 0)) +
          ∑ k : Fin K,
            if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k *
              queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k)|
        ≤ (∑ i ∈ roundTermSet U δ ν, ν i) * B +
            (∑ i ∈ (roundTermSet U δ ν)ᶜ, ν i) * B :=
          (abs_add_le _ _).trans (add_le_add hT_bound hdir_bound)
      _ = ((∑ i ∈ roundTermSet U δ ν, ν i) +
            (∑ i ∈ (roundTermSet U δ ν)ᶜ, ν i)) * B := (add_mul _ _ _).symm
      _ = B := by rw [Finset.sum_add_sum_compl, hν.2, one_mul]

theorem roundOp_mono {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {F G : (Fin m → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hFm : Measurable F) (hGm : Measurable G)
    (hFB : ∀ ν, IsProbVec ν → |F ν| ≤ B) (hGB : ∀ ν, IsProbVec ν → |G ν| ≤ B)
    (hFG : ∀ ν, IsProbVec ν → F ν ≤ G ν)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    roundOp U δ κ x hK1 Q F ν ≤ roundOp U δ κ x hK1 Q G ν := by
  classical
  dsimp only [roundOp]
  split_ifs with hpm
  · exact hFG ν hν
  · refine add_le_add
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hFG _ (isProbVec_single i)) (hν.1 i))
      (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs with hwk
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left
        (queryBlockOp_mono U κ (x k) Q hB0 hFm hGm hFB hGB hFG _
          (roundDirPost_probVec U δ x hK1 hν hwk))
        (roundDirWeight_nonneg U δ x hK1 hν k)

theorem roundOp_iter_preserves_bounded_measurable {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {F : (Fin m → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hFm : Measurable F) (hFB : ∀ ν, IsProbVec ν → |F ν| ≤ B) :
    ∀ k : ℕ, Measurable ((roundOp U δ κ x hK1 Q)^[k] F) ∧
      (∀ ν, IsProbVec ν → |(roundOp U δ κ x hK1 Q)^[k] F ν| ≤ B)
  | 0 => ⟨hFm, hFB⟩
  | k + 1 => by
    obtain ⟨hm, hb⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hB0 hFm hFB k
    rw [Function.iterate_succ_apply']
    exact roundOp_preserves_bounded_measurable U δ κ x hK1 Q hB0 hm hb

theorem roundOp_iter_mono {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {F G : (Fin m → ℝ) → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hFm : Measurable F) (hGm : Measurable G)
    (hFB : ∀ ν, IsProbVec ν → |F ν| ≤ B) (hGB : ∀ ν, IsProbVec ν → |G ν| ≤ B)
    (hFG : ∀ ν, IsProbVec ν → F ν ≤ G ν) :
    ∀ (k : ℕ) {ν : Fin m → ℝ}, IsProbVec ν →
      (roundOp U δ κ x hK1 Q)^[k] F ν ≤ (roundOp U δ κ x hK1 Q)^[k] G ν
  | 0, ν, hν => hFG ν hν
  | k + 1, ν, hν => by
    obtain ⟨hmF, hbF⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hB0 hFm hFB k
    obtain ⟨hmG, hbG⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hB0 hGm hGB k
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact roundOp_mono U δ κ x hK1 Q hB0 hmF hmG hbF hbG
      (fun ν' hν' ↦ roundOp_iter_mono U δ κ x hK1 Q hB0 hFm hGm hFB hGB hFG k hν') hν

theorem roundOp_notPointMassInd_le {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    0 ≤ roundOp U δ κ x hK1 Q notPointMassInd ν ∧
      roundOp U δ κ x hK1 Q notPointMassInd ν ≤ notPointMassInd ν := by
  classical
  dsimp only [roundOp, notPointMassInd]
  split_ifs with hpm
  · simp
  · have hterm0 : ∑ i ∈ roundTermSet U δ ν, ν i *
        (if ∃ i₀ : Fin m, (if i₀ = i then (1 : ℝ) else 0) = 1 then (0 : ℝ) else 1) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hex : ∃ i₀ : Fin m, (if i₀ = i then (1 : ℝ) else 0) = 1 := ⟨i, by simp⟩
        simp only [hex, ite_true, mul_zero]
    rw [hterm0, zero_add]
    have hqb_bounds : ∀ (k : Fin K) {ν' : Fin m → ℝ}, IsProbVec ν' →
        0 ≤ queryBlockOp U κ (x k) Q notPointMassInd ν' ∧
          queryBlockOp U κ (x k) Q notPointMassInd ν' ≤ 1 := fun k {ν'} hν' ↦ by
      have h0 := queryBlockOp_mono U κ (x k) Q zero_le_one measurable_const
        measurable_notPointMassInd (fun _ _ ↦ by simp)
        (fun ν'' _ ↦ by
          rw [abs_of_nonneg (notPointMassInd_bounds ν'').1]; exact (notPointMassInd_bounds ν'').2)
        (fun ν'' _ ↦ (notPointMassInd_bounds ν'').1) ν' hν'
      have h1 := queryBlockOp_mono U κ (x k) Q zero_le_one measurable_notPointMassInd
        measurable_const
        (fun ν'' _ ↦ by
          rw [abs_of_nonneg (notPointMassInd_bounds ν'').1]; exact (notPointMassInd_bounds ν'').2)
        (fun _ _ ↦ by simp)
        (fun ν'' _ ↦ (notPointMassInd_bounds ν'').2) ν' hν'
      rw [queryBlockOp_const U κ (x k) 0 Q ν' hν'] at h0
      rw [queryBlockOp_const U κ (x k) 1 Q ν' hν'] at h1
      exact ⟨h0, h1⟩
    constructor
    · refine Finset.sum_nonneg fun k _ ↦ ?_
      split_ifs with hwk
      · exact le_rfl
      · exact mul_nonneg (roundDirWeight_nonneg U δ x hK1 hν k)
          (hqb_bounds k (roundDirPost_probVec U δ x hK1 hν hwk)).1
    · calc ∑ k : Fin K,
            (if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k *
              queryBlockOp U κ (x k) Q
                (fun ν' ↦ if ∃ i₀ : Fin m, ν' i₀ = 1 then (0 : ℝ) else 1)
                (roundDirPost U δ x hK1 ν k))
          ≤ ∑ k : Fin K, roundDirWeight U δ x hK1 ν k := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            split_ifs with hwk
            · simp [hwk]
            · exact mul_le_of_le_one_right (roundDirWeight_nonneg U δ x hK1 hν k)
                (hqb_bounds k (roundDirPost_probVec U δ x hK1 hν hwk)).2
        _ = ∑ i ∈ (roundTermSet U δ ν)ᶜ, ν i := roundDirWeight_sum_eq_compl U δ x hK1 ν
        _ ≤ 1 := hν.2 ▸ Finset.sum_le_univ_sum_of_nonneg hν.1

theorem roundOp_add {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {F G : (Fin m → ℝ) → ℝ} {B_F B_G : ℝ} (hBF : 0 ≤ B_F) (hBG : 0 ≤ B_G)
    (hFm : Measurable F) (hGm : Measurable G)
    (hFB : ∀ ν, IsProbVec ν → |F ν| ≤ B_F) (hGB : ∀ ν, IsProbVec ν → |G ν| ≤ B_G)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    roundOp U δ κ x hK1 Q (fun ν' ↦ F ν' + G ν') ν =
      roundOp U δ κ x hK1 Q F ν + roundOp U δ κ x hK1 Q G ν := by
  classical
  dsimp only [roundOp]
  split_ifs with hpm
  · rfl
  · simp only [mul_add, Finset.sum_add_distrib]
    have hdir : (∑ k : Fin K,
        if roundDirWeight U δ x hK1 ν k = 0 then 0
        else roundDirWeight U δ x hK1 ν k *
          queryBlockOp U κ (x k) Q (fun ν' ↦ F ν' + G ν') (roundDirPost U δ x hK1 ν k)) =
        (∑ k : Fin K,
          if roundDirWeight U δ x hK1 ν k = 0 then 0
          else roundDirWeight U δ x hK1 ν k *
            queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k)) +
        (∑ k : Fin K,
          if roundDirWeight U δ x hK1 ν k = 0 then 0
          else roundDirWeight U δ x hK1 ν k *
            queryBlockOp U κ (x k) Q G (roundDirPost U δ x hK1 ν k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hwk
      · ring
      · rw [queryBlockOp_add U κ (x k) Q hBF hBG hFm hGm hFB hGB _
          (roundDirPost_probVec U δ x hK1 hν hwk)]
        ring
    rw [hdir]; ring

theorem roundOp_const {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ c : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    roundOp U δ κ x hK1 Q (fun _ ↦ c) ν = c := by
  classical
  dsimp only [roundOp]
  split_ifs with hpm
  · rfl
  · rw [← Finset.sum_mul]
    have hdir : (∑ k : Fin K,
        if roundDirWeight U δ x hK1 ν k = 0 then 0
        else roundDirWeight U δ x hK1 ν k *
          queryBlockOp U κ (x k) Q (fun _ ↦ c) (roundDirPost U δ x hK1 ν k)) =
        (∑ i ∈ (roundTermSet U δ ν)ᶜ, ν i) * c := by
      calc ∑ k : Fin K,
            (if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k *
              queryBlockOp U κ (x k) Q (fun _ ↦ c) (roundDirPost U δ x hK1 ν k))
          = ∑ k : Fin K, roundDirWeight U δ x hK1 ν k * c := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs with hwk
            · simp [hwk]
            · rw [queryBlockOp_const U κ (x k) c Q _ (roundDirPost_probVec U δ x hK1 hν hwk)]
        _ = (∑ k : Fin K, roundDirWeight U δ x hK1 ν k) * c := (Finset.sum_mul _ _ _).symm
        _ = (∑ i ∈ (roundTermSet U δ ν)ᶜ, ν i) * c := by rw [roundDirWeight_sum_eq_compl]
    rw [hdir, ← add_mul, Finset.sum_add_sum_compl, hν.2, one_mul]

theorem roundOp_const_mul {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ c : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    (F : (Fin m → ℝ) → ℝ) {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    roundOp U δ κ x hK1 Q (fun ν' ↦ c * F ν') ν = c * roundOp U δ κ x hK1 Q F ν := by
  classical
  dsimp only [roundOp]
  split_ifs with hpm
  · rfl
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hwk
      · simp
      · rw [queryBlockOp_const_mul U κ (x k) c Q _ (roundDirPost_probVec U δ x hK1 hν hwk)]
        ring

theorem roundOp_iter_notPointMassInd_bounds {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ) :
    ∀ (t : ℕ) {ν : Fin m → ℝ}, IsProbVec ν →
      0 ≤ (roundOp U δ κ x hK1 Q)^[t] notPointMassInd ν ∧
        (roundOp U δ κ x hK1 Q)^[t] notPointMassInd ν ≤ 1
  | 0, ν, _ => notPointMassInd_bounds ν
  | t + 1, ν, hν => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hm, hb⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q zero_le_one
      measurable_notPointMassInd
      (fun ν' _ ↦ by
        rw [abs_of_nonneg (notPointMassInd_bounds ν').1]; exact (notPointMassInd_bounds ν').2) t
    have h1 := roundOp_mono U δ κ x hK1 Q zero_le_one hm measurable_const
      hb (fun _ _ ↦ by simp)
      (fun ν' hν' ↦ (roundOp_iter_notPointMassInd_bounds U δ κ x hK1 Q t hν').2) hν
    have h0 := roundOp_mono U δ κ x hK1 Q zero_le_one measurable_const hm
      (fun _ _ ↦ by simp) hb
      (fun ν' hν' ↦ (roundOp_iter_notPointMassInd_bounds U δ κ x hK1 Q t hν').1) hν
    rw [roundOp_const U δ κ 0 x hK1 Q hν] at h0
    rw [roundOp_const U δ κ 1 x hK1 Q hν] at h1
    exact ⟨h0, h1⟩

theorem roundOp_iter_notPointMassInd_anti {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {s t : ℕ} (hst : s ≤ t) {ν : Fin m → ℝ} (hν : IsProbVec ν) :
    (roundOp U δ κ x hK1 Q)^[t] notPointMassInd ν ≤
      (roundOp U δ κ x hK1 Q)^[s] notPointMassInd ν := by
  induction hst with
  | refl => exact le_rfl
  | @step m' _ ih =>
    rw [Function.iterate_succ_apply]
    have hstep := roundOp_iter_mono U δ κ x hK1 Q zero_le_one
      (roundOp_preserves_bounded_measurable U δ κ x hK1 Q zero_le_one measurable_notPointMassInd
        (fun ν' _ ↦ by
          rw [abs_of_nonneg (notPointMassInd_bounds ν').1]; exact (notPointMassInd_bounds ν').2)).1
      measurable_notPointMassInd
      (roundOp_preserves_bounded_measurable U δ κ x hK1 Q zero_le_one measurable_notPointMassInd
        (fun ν' _ ↦ by
          rw [abs_of_nonneg (notPointMassInd_bounds ν').1]; exact (notPointMassInd_bounds ν').2)).2
      (fun ν' _ ↦ by
        rw [abs_of_nonneg (notPointMassInd_bounds ν').1]; exact (notPointMassInd_bounds ν').2)
      (fun ν' hν' ↦ (roundOp_notPointMassInd_le U δ κ x hK1 Q hν').2) m' hν
    exact hstep.trans ih

theorem roundOp_iter_zero {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ) :
    ∀ (k : ℕ) {ν : Fin m → ℝ}, IsProbVec ν →
      (roundOp U δ κ x hK1 Q)^[k] (fun _ : Fin m → ℝ ↦ (0 : ℝ)) ν = 0
  | 0, _, _ => rfl
  | k + 1, ν, hν => by
    rw [Function.iterate_succ_apply']
    obtain ⟨hm0, hb0'⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q zero_le_one
      measurable_const (fun _ _ ↦ by rw [abs_zero]; exact zero_le_one) k
    have hle := roundOp_mono U δ κ x hK1 Q zero_le_one hm0 measurable_const hb0'
      (fun _ _ ↦ by rw [abs_zero]; exact zero_le_one)
      (fun ν' hν' ↦ le_of_eq (roundOp_iter_zero U δ κ x hK1 Q k hν')) hν
    have hge := roundOp_mono U δ κ x hK1 Q zero_le_one measurable_const hm0
      (fun _ _ ↦ by rw [abs_zero]; exact zero_le_one) hb0'
      (fun ν' hν' ↦ ge_of_eq (roundOp_iter_zero U δ κ x hK1 Q k hν')) hν
    rw [roundOp_const U δ κ 0 x hK1 Q hν] at hle hge
    exact le_antisymm hle hge

theorem roundOp_iter_submartingale {r n m K : ℕ}
    (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    {F D : (Fin m → ℝ) → ℝ} {B_F B_D : ℝ} (hBF : 0 ≤ B_F) (hBD : 0 ≤ B_D)
    (hFm : Measurable F) (hDm : Measurable D)
    (hFB : ∀ ν, IsProbVec ν → |F ν| ≤ B_F) (hDB : ∀ ν, IsProbVec ν → |D ν| ≤ B_D)
    (hstep : ∀ {ν : Fin m → ℝ}, IsProbVec ν →
      F ν ≤ roundOp U δ κ x hK1 Q F ν + D ν) :
    ∀ (t : ℕ) {ν : Fin m → ℝ}, IsProbVec ν →
      F ν ≤ (roundOp U δ κ x hK1 Q)^[t] F ν +
        ∑ s ∈ Finset.range t, (roundOp U δ κ x hK1 Q)^[s] D ν
  | 0, ν, _ => by simp
  | t + 1, ν, hν => by
    rw [Finset.sum_range_succ', Function.iterate_succ_apply']
    have hsum_mb : ∀ (k : ℕ),
        Measurable (fun ν' ↦ ∑ s ∈ Finset.range k, (roundOp U δ κ x hK1 Q)^[s] D ν') ∧
          ∀ ν', IsProbVec ν' →
            |∑ s ∈ Finset.range k, (roundOp U δ κ x hK1 Q)^[s] D ν'| ≤ (k : ℝ) * B_D := by
      intro k
      induction k with
      | zero => exact ⟨measurable_const, fun _ _ ↦ by simp⟩
      | succ k ihk =>
        obtain ⟨hm_k, hb_k⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hBD hDm hDB k
        refine ⟨?_, fun ν' hν' ↦ ?_⟩
        · simp only [Finset.sum_range_succ]
          exact ihk.1.add hm_k
        · simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          exact (abs_add_le _ _).trans (add_le_add (ihk.2 ν' hν') (hb_k ν' hν'))
    have hsum_round : ∀ (k : ℕ), roundOp U δ κ x hK1 Q
        (fun ν' ↦ ∑ s ∈ Finset.range k, (roundOp U δ κ x hK1 Q)^[s] D ν') ν =
        ∑ s ∈ Finset.range k, (roundOp U δ κ x hK1 Q)^[s + 1] D ν := by
      intro k
      induction k with
      | zero => simpa using roundOp_const U δ κ 0 x hK1 Q hν
      | succ k ihk =>
        obtain ⟨hm_k, hb_k⟩ := roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hBD hDm hDB k
        obtain ⟨hm_Sk, hb_Sk⟩ := hsum_mb k
        have heq1 : (fun ν' ↦ ∑ s ∈ Finset.range (k + 1), (roundOp U δ κ x hK1 Q)^[s] D ν') =
            fun ν' ↦ (∑ s ∈ Finset.range k, (roundOp U δ κ x hK1 Q)^[s] D ν') +
              (roundOp U δ κ x hK1 Q)^[k] D ν' := by
          ext ν'; exact Finset.sum_range_succ _ k
        have hSk_nn : 0 ≤ (k : ℝ) * B_D := mul_nonneg (Nat.cast_nonneg k) hBD
        rw [heq1, roundOp_add U δ κ x hK1 Q hSk_nn hBD hm_Sk hm_k hb_Sk hb_k hν,
          ihk, Finset.sum_range_succ, Function.iterate_succ_apply']
    obtain ⟨hm_Ft, hb_Ft⟩ :=
      roundOp_iter_preserves_bounded_measurable U δ κ x hK1 Q hBF hFm hFB t
    obtain ⟨hm_St, hb_St⟩ := hsum_mb t
    have hSt_nn : 0 ≤ (t : ℝ) * B_D := mul_nonneg (Nat.cast_nonneg t) hBD
    have hmono := roundOp_mono U δ κ x hK1 Q (add_nonneg hBF hSt_nn)
      hFm (hm_Ft.add hm_St)
      (fun ν' hν' ↦ (hFB ν' hν').trans (le_add_of_nonneg_right hSt_nn))
      (fun ν' hν' ↦ (abs_add_le _ _).trans (add_le_add (hb_Ft ν' hν') (hb_St ν' hν')))
      (fun ν' hν' ↦ roundOp_iter_submartingale U δ κ x hK1 Q hBF hBD hFm hDm hFB hDB hstep t hν') hν
    have hadd_eq : ((roundOp U δ κ x hK1 Q)^[t] F +
        fun ν' ↦ ∑ s ∈ Finset.range t, (roundOp U δ κ x hK1 Q)^[s] D ν') =
        fun ν' ↦ (roundOp U δ κ x hK1 Q)^[t] F ν' +
          ∑ s ∈ Finset.range t, (roundOp U δ κ x hK1 Q)^[s] D ν' := rfl
    rw [hadd_eq, roundOp_add U δ κ x hK1 Q hBF hSt_nn hm_Ft hm_St hb_Ft hb_St hν,
      hsum_round t] at hmono
    have h0 : (roundOp U δ κ x hK1 Q)^[0] D ν = D ν := rfl
    rw [h0]
    linarith [hstep hν]

theorem notPointMassInd_eq {m : ℕ} (ν : Fin m → ℝ) :
    notPointMassInd ν = if ∃ i₀ : Fin m, ν i₀ = 1 then 0 else 1 := rfl

theorem roundTermSet_eq {r n m : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (ν : Fin m → ℝ) :
    roundTermSet U δ ν =
      Finset.univ.filter (fun i : Fin m ↦ ‖U i - posteriorMeanMat U ν‖ < δ / 2) := rfl

theorem roundDirWeight_eq {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K)
    (ν : Fin m → ℝ) (k : Fin K) :
    roundDirWeight U δ x hK1 ν k =
      ∑ i ∈ (roundTermSet U δ ν)ᶜ.filter (fun i ↦ roundDirChoice U δ x hK1 ν i = k), ν i := rfl

theorem roundDirPost_eq {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K)
    (ν : Fin m → ℝ) (k : Fin K) (i : Fin m) :
    roundDirPost U δ x hK1 ν k i =
      if i ∈ (roundTermSet U δ ν)ᶜ ∧ roundDirChoice U δ x hK1 ν i = k then
        ν i / roundDirWeight U δ x hK1 ν k
      else 0 := rfl

theorem roundOp_eq {r n m K : ℕ} (U : Fin m → Matrix (Fin r) (Fin n) ℝ)
    (δ κ : ℝ) (x : Fin K → EuclideanSpace ℝ (Fin r)) (hK1 : 1 ≤ K) (Q : ℕ)
    (F : (Fin m → ℝ) → ℝ) (ν : Fin m → ℝ) :
    roundOp U δ κ x hK1 Q F ν =
      if ∃ i₀ : Fin m, ν i₀ = 1 then F ν
      else
        (∑ i ∈ roundTermSet U δ ν, ν i * F (fun j ↦ if j = i then 1 else 0)) +
          ∑ k : Fin K,
            if roundDirWeight U δ x hK1 ν k = 0 then 0
            else roundDirWeight U δ x hK1 ν k *
              queryBlockOp U κ (x k) Q F (roundDirPost U δ x hK1 ν k) := rfl

end RoundOperator

end Papers.arxiv_2609_23558
