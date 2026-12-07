module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Anzhi Sheng, Xin Mao, Can Chen,
   "Maximum-Entropy Random Walks on Hypergraphs", arXiv:2603.12098 (v2),
   https://arxiv.org/abs/2603.12098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12098.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries, Graph Ergodicity, Projected Broadcasting, and Many-to-Many Reductions

This module proves the preliminary tensor, directed-hypergraph, Markov-ergodicity, projected
broadcasting (Lemma 1), and `(r, s)` many-to-many MERW results from Sections II, III.C, and VI
of `arXiv:2603.12098v2` under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2603_12098.modeContract_add_right`, `Papers.arxiv_2603_12098.homogPoly_smul`,
  `Papers.arxiv_2603_12098.modeContract_one_eq_mulVec`,
  `Papers.arxiv_2603_12098.modeContract_zero_eq_transpose_mulVec`.
* `Papers.arxiv_2603_12098.broadcastRowSum_broadcastAdjTensor`,
  `Papers.arxiv_2603_12098.mergeOutSum_mergeAdjTensor`,
  `Papers.arxiv_2603_12098.isErgodicMarkovMatrix_iff_isPrimitive`,
  `Papers.arxiv_2603_12098.tensorKL_eq_sum_klDivEntry`.
* `Papers.arxiv_2603_12098.projectedBroadcastKernel_rowStochastic_and_stationary`,
  `Papers.arxiv_2603_12098.tendsto_nonuniformBroadcastStep_of_isPrimitive`.
* `Papers.arxiv_2603_12098.manyToManyStep_mem_probSimplex`,
  `Papers.arxiv_2603_12098.manyToManyStep_one_left`,
  `Papers.arxiv_2603_12098.manyToManyStep_one_right`,
  `Papers.arxiv_2603_12098.completeOneTailHypergraph3_4_sanity`.

## Source correspondence
* `main.tex:120-192`, `main.tex:373-393`, `main.tex:1442-1466`.

## Formalization notes
None in the results proved in this module; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators Matrix Convexity

/-! ### Section II.A: Tensor Contractions, Homogeneity, and Symmetry -/

/-- Mode-`p` contraction is additive in the contracted vector `v`. -/
theorem modeContract_add_right {k : ℕ} {dims : Fin (k + 1) → ℕ} (T : Tensor (k + 1) dims)
    (p : Fin (k + 1)) (u v : Fin (dims p) → ℝ) :
    modeContract T p (u + v) = modeContract T p u + modeContract T p v := by
  ext j; simp only [Pi.add_apply, modeContract_apply, mul_add, Finset.sum_add_distrib]

/-- Mode-`p` contraction is homogeneous in the contracted vector `v`. -/
theorem modeContract_smul_right {k : ℕ} {dims : Fin (k + 1) → ℕ} (T : Tensor (k + 1) dims)
    (p : Fin (k + 1)) (c : ℝ) (v : Fin (dims p) → ℝ) :
    modeContract T p (c • v) = c • modeContract T p v := by
  ext j; simp only [Pi.smul_apply, smul_eq_mul, modeContract_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mode-`p` contraction is additive in the tensor `T`. -/
theorem modeContract_add_left {k : ℕ} {dims : Fin (k + 1) → ℕ} (S T : Tensor (k + 1) dims)
    (p : Fin (k + 1)) (v : Fin (dims p) → ℝ) :
    modeContract (S + T) p v = modeContract S p v + modeContract T p v := by
  ext j; simp only [Pi.add_apply, modeContract_apply, add_mul, Finset.sum_add_distrib]

/-- Mode-`p` contraction is homogeneous in the tensor `T`. -/
theorem modeContract_smul_left {k : ℕ} {dims : Fin (k + 1) → ℕ} (c : ℝ) (T : Tensor (k + 1) dims)
    (p : Fin (k + 1)) (v : Fin (dims p) → ℝ) :
    modeContract (c • T) p v = c • modeContract T p v := by
  ext j; simp only [Pi.smul_apply, smul_eq_mul, modeContract_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Degree-`k` homogeneity of the tensor homogeneous polynomial `homogPoly T (c • v)`. -/
theorem homogPoly_smul {k n : ℕ} (T : CubicalTensor k n) (c : ℝ) (v : Fin n → ℝ) :
    homogPoly T (c • v) = c ^ k * homogPoly T v := by
  simp only [homogPoly_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contracting mode `1` of an order-`2` cubical tensor agrees with `M *ᵥ v`. -/
theorem modeContract_one_eq_mulVec {n : ℕ} (T : CubicalTensor 2 n) (v : Fin n → ℝ) (i : Fin n) :
    modeContract (dims := fun _ ↦ n) T 1 v (fun _ ↦ i) =
      (Matrix.of (fun a b ↦ T ![a, b]) *ᵥ v) i := by
  simp only [modeContract_apply, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by congr 2; funext m; fin_cases m <;> rfl

/-- Contracting mode `0` of an order-`2` cubical tensor agrees with `Mᵀ *ᵥ v`. -/
theorem modeContract_zero_eq_transpose_mulVec {n : ℕ} (T : CubicalTensor 2 n) (v : Fin n → ℝ)
    (j : Fin n) : modeContract (dims := fun _ ↦ n) T 0 v (fun _ ↦ j) =
      ((Matrix.of (fun a b ↦ T ![a, b]))ᵀ *ᵥ v) j := by
  simp only [modeContract_apply, mulVec, dotProduct, transpose_apply, of_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by congr 2; funext m; fin_cases m <;> rfl

/-- A fully symmetric cubical tensor is front-symmetric. -/
theorem IsSymmetricTensor.isFrontSymmetric {k n : ℕ} {T : CubicalTensor k n}
    (hT : IsSymmetricTensor T) : IsFrontSymmetric T :=
  isFrontSymmetric_iff.mpr fun σ _ j ↦ isSymmetricTensor_iff.mp hT σ j

/-- A fully symmetric cubical tensor is back-symmetric. -/
theorem IsSymmetricTensor.isBackSymmetric {k n : ℕ} {T : CubicalTensor k n}
    (hT : IsSymmetricTensor T) : IsBackSymmetric T :=
  isBackSymmetric_iff.mpr fun σ _ j ↦ isSymmetricTensor_iff.mp hT σ j

/-! ### Section II.B: Directed Hypergraphs and Degree-Normalized Adjacency Tensors -/

/-- The degree-normalized broadcasting adjacency tensor has nonnegative entries. -/
theorem isNonnegTensor_broadcastAdjTensor (k n : ℕ) (H : DirectedHypergraph (Fin n)) :
    IsNonnegTensor (broadcastAdjTensor k n H) :=
  isNonnegTensor_iff.mpr fun j ↦ by
    rw [congr_fun (broadcastAdjTensor_def k n H) j]; split_ifs <;> positivity

private lemma receiverFinset_comp_of_fix_zero {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i : Fin k, i.val = 0 → σ i = i) (j : Fin k → Fin n) :
    receiverFinset (j ∘ σ) = receiverFinset j := by
  ext x; simp only [receiverFinset_apply, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  refine ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨σ i, ?_, hxi⟩, fun ⟨m, hm, hxm⟩ ↦ ⟨σ.symm m, ?_, by simp [hxm]⟩⟩
  · by_contra hle; have hz : (σ i).val = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hle)
    have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have : i = ⟨0, hk0⟩ := σ.injective ((Fin.ext hz).trans (hσ ⟨0, hk0⟩ rfl).symm)
    rw [this] at hi; simp at hi
  · by_contra hle; have hz : (σ.symm m).val = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hle)
    have hfix := hσ (σ.symm m) hz; rw [σ.apply_symm_apply] at hfix; rw [← hfix] at hz; omega

/-- The degree-normalized broadcasting adjacency tensor is front-symmetric. -/
theorem isFrontSymmetric_broadcastAdjTensor (k n : ℕ) (H : DirectedHypergraph (Fin n)) :
    IsFrontSymmetric (broadcastAdjTensor k n H) := by
  classical
  rw [isFrontSymmetric_iff]; intro σ hσ j
  have hd := broadcastAdjTensor_def k n H; rw [congr_fun hd (j ∘ σ), congr_fun hd j]
  split_ifs with h0
  · have h1 : (j ∘ σ) ⟨0, h0⟩ = j ⟨0, h0⟩ := by simp [hσ ⟨0, h0⟩ rfl]
    have h2 : receiverFinset (j ∘ σ) = receiverFinset j := receiverFinset_comp_of_fix_zero σ hσ j
    refine if_congr (by rw [h1, h2]) (by rw [h1]) rfl
  · rfl

private lemma card_surj_fin_eq_factorial {m n : ℕ} {s : Finset (Fin n)} (hs : #s = m) :
    #(Finset.univ.filter fun g : Fin m → Fin n ↦ Finset.univ.image g = s) = m.factorial := by
  classical
  let e₀ : Fin m ≃ ↥s := (s.equivFinOfCardEq hs).symm
  have hg_mem (g : Fin m → Fin n) (hg : Finset.univ.image g = s) (q : Fin m) : g q ∈ s :=
    hg ▸ Finset.mem_image_of_mem g (Finset.mem_univ q)
  have hg_bij (g : Fin m → Fin n) (hg : Finset.univ.image g = s) :
      Function.Bijective (fun q : Fin m ↦ e₀.symm ⟨g q, hg_mem g hg q⟩) := by
    rw [← Finite.surjective_iff_bijective]; intro p
    rcases Finset.mem_image.mp (hg.symm ▸ (e₀ p).2 : (e₀ p : Fin n) ∈ Finset.univ.image g) with
      ⟨q, _, hq⟩
    exact ⟨q, e₀.injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hq)⟩
  let Φ : Equiv.Perm (Fin m) ≃ {g : Fin m → Fin n // Finset.univ.image g = s} :=
    { toFun := fun σ ↦ ⟨fun q ↦ (e₀ (σ q)).1, by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ (e₀ (σ q)).2, fun hx ↦ ⟨σ.symm (e₀.symm ⟨x, hx⟩), by simp⟩⟩⟩
      invFun := fun g ↦ Equiv.ofBijective _ (hg_bij g.1 g.2)
      left_inv := fun σ ↦ by ext q; simp [Equiv.ofBijective]
      right_inv := fun g ↦ by ext q; simp [Equiv.ofBijective] }
  rw [← Fintype.card_subtype, ← Fintype.card_congr Φ, Fintype.card_perm, Fintype.card_fin]

private lemma card_broadcastFiber_eq_factorial {k n : ℕ} (hk : 0 < k) (a : Fin n)
    {s : Finset (Fin n)} (hs : #s = k - 1) :
    #(Finset.univ.filter fun j : Fin k → Fin n ↦ j ⟨0, hk⟩ = a ∧ receiverFinset j = s) =
      (k - 1).factorial := by
  classical
  have himg (j : Fin k → Fin n) :
      Finset.univ.image (fun q : Fin (k - 1) ↦ j ⟨q.val + 1, by omega⟩) = receiverFinset j := by
    ext x; simp only [receiverFinset_apply, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨⟨q.val + 1, by omega⟩, Nat.succ_pos _, hq⟩,
      fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i.val - 1, by omega⟩,
        (congr_arg j (Fin.ext (by dsimp only; omega))).trans hxi⟩⟩
  let consMap (g : Fin (k - 1) → Fin n) (i : Fin k) : Fin n :=
    if hi : i.val = 0 then a else g ⟨i.val - 1, by omega⟩
  let Ψ : {j : Fin k → Fin n // j ⟨0, hk⟩ = a ∧ receiverFinset j = s} ≃
      {g : Fin (k - 1) → Fin n // Finset.univ.image g = s} :=
    { toFun := fun j ↦ ⟨fun q ↦ j.1 ⟨q.val + 1, by omega⟩, by rw [himg, j.2.2]⟩
      invFun := fun g ↦ ⟨consMap g.1, ⟨by simp [consMap], by
        rw [← himg]; convert g.2 using 2; funext q; simp [consMap]⟩⟩
      left_inv := fun j ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only [consMap]; split_ifs with hi
        · exact ((congr_arg j.1 (Fin.ext hi)).trans j.2.1).symm
        · exact congr_arg j.1 (Fin.ext (by dsimp only; omega))
      right_inv := fun g ↦ Subtype.ext <| funext fun q ↦ by simp [consMap] }
  rw [← Fintype.card_subtype, Fintype.card_congr Ψ, Fintype.card_subtype,
    card_surj_fin_eq_factorial hs]

/-- Row-stochasticity of `broadcastAdjTensor` at vertices of positive outgoing degree. -/
theorem broadcastRowSum_broadcastAdjTensor {k n : ℕ} {H : DirectedHypergraph (Fin n)}
    (hH : IsOneTailUniform k H) {a : Fin n} (ha : 0 < directedOutDegree H a) :
    broadcastRowSum (broadcastAdjTensor k n H) a = 1 := by
  classical
  rcases isOneTailUniform_iff.mp hH with ⟨hk2, hedges⟩
  have hk0 : 0 < k := by omega
  rw [broadcastRowSum_of_pos hk0]
  have : Finite (DirectedHyperedge (Fin n)) := finite_directedHyperedge
  let Ea := (Set.toFinite {e ∈ H.edges | e.tail = {a}}).toFinset
  have hEa_mem (e : DirectedHyperedge (Fin n)) : e ∈ Ea ↔ e ∈ H.edges ∧ e.tail = {a} := by
    simp [Ea]
  have hEa_card : #Ea = directedOutDegree H a := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, directedOutDegree_apply]
  let fiber (e : DirectedHyperedge (Fin n)) :=
    Finset.univ.filter fun j : Fin k → Fin n ↦ j ⟨0, hk0⟩ = a ∧ receiverFinset j = e.head
  let c : ℝ := (1 : ℝ) / ((directedOutDegree H a : ℝ) * ((k - 1).factorial : ℝ))
  let S_a := Finset.univ.filter fun j : Fin k → Fin n ↦ j ⟨0, hk0⟩ = a
  have hterm : ∀ j ∈ S_a, broadcastAdjTensor k n H j =
      if #(receiverFinset j) = k - 1 ∧ ∃ e ∈ H.edges, e.tail = {a} ∧ e.head = receiverFinset j
      then c else 0 := fun j hj ↦ by
    rw [congr_fun (broadcastAdjTensor_def k n H) j]
    simp only [hk0, ↓reduceDIte, (Finset.mem_filter.mp hj).2, c]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hactive_eq : (S_a.filter fun j ↦ #(receiverFinset j) = k - 1 ∧
      ∃ e ∈ H.edges, e.tail = {a} ∧ e.head = receiverFinset j) = Ea.biUnion fiber := by
    ext j; simp only [S_a, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, hEa_mem]
    exact ⟨fun ⟨hja, _, ⟨e, he, het, heh⟩⟩ ↦ ⟨e, ⟨he, het⟩, hja, heh.symm⟩,
      fun ⟨e, ⟨he, het⟩, hja, heh⟩ ↦ ⟨hja, heh ▸ (hedges e he).2, ⟨e, he, het, heh.symm⟩⟩⟩
  have hdisj : (Ea : Set (DirectedHyperedge (Fin n))).PairwiseDisjoint fiber :=
    fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne <|
      DirectedHyperedge.ext
        (((hEa_mem e₁).mp he₁).2.trans ((hEa_mem e₂).mp he₂).2.symm)
        ((Finset.mem_filter.mp hj₁).2.2.symm.trans (Finset.mem_filter.mp hj₂).2.2)
  rw [hactive_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun e he ↦
      card_broadcastFiber_eq_factorial hk0 a (hedges e ((hEa_mem e).mp he).1).2),
    Finset.sum_const, smul_eq_mul, hEa_card]
  have hd_ne : (directedOutDegree H a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hf_ne : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [c, Nat.cast_mul]; field_simp

/-- The degree-normalized merging adjacency tensor has nonnegative entries. -/
theorem isNonnegTensor_mergeAdjTensor (k n : ℕ) (H : DirectedHypergraph (Fin n)) :
    IsNonnegTensor (mergeAdjTensor k n H) := by
  rw [isNonnegTensor_iff]; intro j; rw [mergeAdjTensor_def]; dsimp only; split_ifs <;> positivity

private lemma tailFinset_comp_of_fix_last {k n : ℕ} (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i : Fin k, i.val + 1 = k → σ i = i) (j : Fin k → Fin n) :
    tailFinset (j ∘ σ) = tailFinset j := by
  ext x; simp only [tailFinset_apply, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  refine ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨σ i, ?_, hxi⟩, fun ⟨m, hm, hxm⟩ ↦ ⟨σ.symm m, ?_, by simp [hxm]⟩⟩
  · by_contra hge; have hk1 : k - 1 < k := by omega
    have hfix : σ ⟨k - 1, hk1⟩ = ⟨k - 1, hk1⟩ := hσ ⟨k - 1, hk1⟩ (by dsimp only; omega)
    have : i.val = k - 1 := congr_arg Fin.val
      (σ.injective ((Fin.ext (by dsimp only; omega)).trans hfix.symm))
    omega
  · by_contra hge; have hlast : (σ.symm m).val + 1 = k := by omega
    have hfix := hσ (σ.symm m) hlast; rw [σ.apply_symm_apply] at hfix; rw [← hfix] at hlast; omega

/-- The degree-normalized merging adjacency tensor is back-symmetric across tail modes. -/
theorem isBackSymmetric_mergeAdjTensor (k n : ℕ) (H : DirectedHypergraph (Fin n)) :
    IsBackSymmetric (mergeAdjTensor k n H) := by
  classical
  rw [isBackSymmetric_iff]; intro σ hσ j
  rw [congr_fun (mergeAdjTensor_def k n H) (j ∘ σ), congr_fun (mergeAdjTensor_def k n H) j]
  split_ifs with hk
  · have h1 : (j ∘ σ) ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ =
        j ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
      simp [hσ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ (Nat.sub_add_cancel hk)]
    have h2 : tailFinset (j ∘ σ) = tailFinset j := tailFinset_comp_of_fix_last σ hσ j
    refine if_congr (by rw [h1, h2]) (by rw [h2]) rfl
  · rfl

private lemma tailFinset_snocTuple {k n : ℕ} (hk : 1 ≤ k) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    tailFinset (snocTuple a r) = Finset.univ.image a := by
  ext x; simp only [tailFinset_apply, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨fun ⟨i, hi, hxi⟩ ↦ ⟨⟨i.val, by omega⟩,
      (snocTuple_apply_lt a r i (by omega)).symm.trans hxi⟩,
    fun ⟨q, hqx⟩ ↦ ⟨⟨q.val, by omega⟩, by dsimp only; omega,
      (snocTuple_apply_lt a r _ q.isLt).trans hqx⟩⟩

/-- Output-stochasticity of `mergeAdjTensor` at injective tail tuples of positive degree. -/
theorem mergeOutSum_mergeAdjTensor {k n : ℕ} {H : DirectedHypergraph (Fin n)}
    (hH : IsOneHeadUniform k H) {a : Fin (k - 1) → Fin n} (ha : Function.Injective a)
    (hd : 0 < directedTailSetDegree H (Finset.univ.image a)) :
    mergeOutSum (mergeAdjTensor k n H) a = 1 := by
  classical
  rcases isOneHeadUniform_iff.mp hH with ⟨hk2, hedges⟩
  have hk0 : 0 < k := by omega
  let S := Finset.univ.image a
  have hcardS : #S = k - 1 := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  rw [mergeOutSum_apply]
  have hterm : ∀ r ∈ (Finset.univ : Finset (Fin n)), mergeAdjTensor k n H (snocTuple a r) =
      if ∃ e ∈ H.edges, e.tail = S ∧ e.head = {r} then
        (1 : ℝ) / (directedTailSetDegree H S : ℝ)
      else 0 := fun r _ ↦ by
    rw [congr_fun (mergeAdjTensor_def k n H) (snocTuple a r)]
    simp only [hk0, ↓reduceDIte, tailFinset_snocTuple (by omega) a r,
      snocTuple_apply_last a r ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ (Nat.lt_irrefl _),
      hcardS, true_and, S]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : Finite (DirectedHyperedge (Fin n)) := finite_directedHyperedge
  let ES := (Set.toFinite {e ∈ H.edges | e.tail = S}).toFinset
  have hES_mem (e : DirectedHyperedge (Fin n)) : e ∈ ES ↔ e ∈ H.edges ∧ e.tail = S := by
    simp [ES]
  have hES_card : #ES = directedTailSetDegree H S := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, directedTailSetDegree_apply]
  let RS := Finset.univ.filter fun r : Fin n ↦ ∃ e ∈ H.edges, e.tail = S ∧ e.head = {r}
  have hhead_one (e : DirectedHyperedge (Fin n)) (he : e ∈ ES) : ∃ r : Fin n, e.head = {r} :=
    Finset.card_eq_one.mp (hedges e ((hES_mem e).mp he).1).2
  have hcard_eq : #ES = #RS := Finset.card_bij (fun e he ↦ (hhead_one e he).choose)
    (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, ((hES_mem e).mp he).1,
      ((hES_mem e).mp he).2, (hhead_one e he).choose_spec⟩)
    (fun e₁ he₁ e₂ he₂ hfeq ↦ DirectedHyperedge.ext
      (((hES_mem e₁).mp he₁).2.trans ((hES_mem e₂).mp he₂).2.symm)
      ((hhead_one e₁ he₁).choose_spec.trans (hfeq ▸ (hhead_one e₂ he₂).choose_spec.symm)))
    (fun r hr ↦ by
      rcases (Finset.mem_filter.mp hr).2 with ⟨e, he, het, heh⟩
      have heS : e ∈ ES := (hES_mem e).mpr ⟨he, het⟩
      exact ⟨e, heS, Finset.singleton_injective ((hhead_one e heS).choose_spec.symm.trans heh)⟩)
  change (#RS : ℝ) * ((1 : ℝ) / (directedTailSetDegree H S : ℝ)) = 1
  rw [← hcard_eq, hES_card]
  have hd_ne : (directedTailSetDegree H S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

/-! ### Section II.C: Markov Chain Ergodicity, Primitivity, and KL Divergence -/

/-- The `t`-step iterate of `markovStep T` equals multiplication by `(T ^ t)ᵀ`. -/
theorem markovStep_iterate {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (p₀ : Fin n → ℝ) :
    (markovStep T)^[t] p₀ = (T ^ t)ᵀ *ᵥ p₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, markovStep_def, mulVec_mulVec,
      ← transpose_mul, ← pow_succ]

/-- Row-stochastic transition matrices preserve the probability simplex `ProbSimplex n`. -/
theorem markovStep_mem_probSimplex {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
    (hT : IsRowStochasticMatrix T) {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    markovStep T p ∈ ProbSimplex n := by
  rcases isRowStochasticMatrix_iff.mp hT with ⟨hT_nn, hT_sum⟩
  rcases mem_probSimplex_iff.mp hp with ⟨hp_nn, hp_sum⟩
  refine mem_probSimplex_iff.mpr ⟨fun j ↦ ?_, ?_⟩
  · rw [markovStep_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hT_nn i j) (hp_nn i)
  · simp_rw [markovStep_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hT_sum, one_mul]; exact hp_sum

private lemma l1Norm_markovStep_sub_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS_row : ∀ i, ∑ j, S i j = 1) {ε : ℝ} (hε : ∀ i j, ε ≤ S i j)
    {x y : Fin n → ℝ} (hx : x ∈ ProbSimplex n) (hy : y ∈ ProbSimplex n) :
    l1Norm (markovStep S x - markovStep S y) ≤ (1 - (n : ℝ) * ε) * l1Norm (x - y) := by
  have hsum_xy : ∑ i : Fin n, (x i - y i) = 0 := by
    rw [Finset.sum_sub_distrib, (mem_probSimplex_iff.mp hx).2, (mem_probSimplex_iff.mp hy).2,
      sub_self]
  have hrow (i : Fin n) : ∑ j : Fin n, (S i j - ε) = 1 - (n : ℝ) * ε := by
    rw [Finset.sum_sub_distrib, hS_row i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [l1Norm_apply, l1Norm_apply, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun j _ ↦ congr_arg abs (?_ :
      (markovStep S x - markovStep S y) j = ∑ i : Fin n, (S i j - ε) * (x i - y i))).trans_le ?_
  · simp only [Pi.sub_apply, markovStep_apply, ← Finset.sum_sub_distrib, ← mul_sub, sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_xy, mul_zero, sub_zero]
  · refine (Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hε i j))]).trans_eq ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hrow i]; rfl

private lemma pi_single_mem_probSimplex {n : ℕ} (i : Fin n) :
    Pi.single i (1 : ℝ) ∈ ProbSimplex n :=
  mem_probSimplex_iff.mpr ⟨fun j ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num,
    by simp [Pi.single_apply]⟩

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact
    (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Equivalence of finite Markov ergodicity and primitivity (`main.tex:174-176`, Def. 1). -/
theorem isErgodicMarkovMatrix_iff_isPrimitive {n : ℕ} (hn : 0 < n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsRowStochasticMatrix T) :
    IsErgodicMarkovMatrix T ↔ T.IsPrimitive := by
  refine ⟨fun hErg ↦ ?_, fun hPrim ↦ ?_⟩
  · rw [isErgodicMarkovMatrix_def] at hErg
    rcases hErg with ⟨p, ⟨hp_pos, _, hp_conv⟩, _⟩
    have hev_pair : ∀ ij : Fin n × Fin n, ∀ᶠ t : ℕ in Filter.atTop, 0 < (T ^ t) ij.1 ij.2 :=
      fun ⟨i, j⟩ ↦ by
        have hlim := (tendsto_pi_nhds.mp (hp_conv _ (pi_single_mem_probSimplex i))) j
        have heq : (fun t : ℕ ↦ (markovStep T)^[t] (Pi.single i 1) j) = fun t : ℕ ↦ (T ^ t) i j :=
          funext fun t ↦ by
            rw [markovStep_iterate, ← markovStep_def, markovStep_apply]; simp [Pi.single_apply]
        exact (heq ▸ hlim).eventually (Ioi_mem_nhds ((mem_posProbSimplex_iff.mp hp_pos).2 j))
    rcases ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.mpr hev_pair)).exists
      with ⟨t, ht0, ht_pos⟩
    exact ⟨(isRowStochasticMatrix_iff.mp hT).1, ⟨t, ht0, fun i j ↦ ht_pos (i, j)⟩⟩
  · rcases hPrim.exists_pos_pow with ⟨m, hm_pos, hm_entries⟩
    let S : Matrix (Fin n) (Fin n) ℝ := T ^ m
    have hiterT_mem (r : ℕ) {q : Fin n → ℝ} (hq : q ∈ ProbSimplex n) :
        (markovStep T)^[r] q ∈ ProbSimplex n := by
      induction r with
      | zero => exact hq
      | succ r ih => rw [Function.iterate_succ_apply']; exact markovStep_mem_probSimplex hT ih
    have hiterS_eq : (markovStep T)^[m] = markovStep S :=
      funext fun q ↦ by rw [markovStep_iterate, markovStep_def]
    have hS_row (i : Fin n) : ∑ j : Fin n, S i j = 1 := by
      have h1 := hiterS_eq ▸ hiterT_mem m (pi_single_mem_probSimplex i)
      simpa [markovStep_apply, Pi.single_apply] using (mem_probSimplex_iff.mp h1).2
    have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
      ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    let ε : ℝ := Finset.univ.inf' hne fun ij : Fin n × Fin n ↦ S ij.1 ij.2
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun ij _ ↦ hm_entries ij.1 ij.2
    have hε_le (i j : Fin n) : ε ≤ S i j := Finset.inf'_le _ (Finset.mem_univ (i, j))
    let c : ℝ := 1 - (n : ℝ) * ε
    have hc_lt : c < 1 := by linarith [mul_pos (Nat.cast_pos.mpr hn) hε_pos]
    have hc_nn : 0 ≤ c := by
      have hle : (n : ℝ) * ε ≤ ∑ j : Fin n, S ⟨0, hn⟩ j := by
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
          (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hε_le ⟨0, hn⟩ j)
      linarith [hS_row ⟨0, hn⟩]
    have hS_mem (q : ℕ) {z : Fin n → ℝ} (hz : z ∈ ProbSimplex n) :
        (markovStep S)^[q] z ∈ ProbSimplex n := by
      rw [← hiterS_eq, ← Function.iterate_mul]; exact hiterT_mem (m * q) hz
    have hS_iter (q : ℕ) {x y : Fin n → ℝ} (hx : x ∈ ProbSimplex n) (hy : y ∈ ProbSimplex n) :
        l1Norm ((markovStep S)^[q] x - (markovStep S)^[q] y) ≤ c ^ q * l1Norm (x - y) := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
        exact (l1Norm_markovStep_sub_le hS_row hε_le (hS_mem q hx) (hS_mem q hy)).trans
          ((mul_le_mul_of_nonneg_left ih hc_nn).trans_eq (by ring))
    have habs_le (z : Fin n → ℝ) (i : Fin n) : |z i| ≤ l1Norm z := by
      rw [l1Norm_apply]
      exact Finset.single_le_sum (f := fun j ↦ |z j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    let x₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have hx₀ : x₀ ∈ ProbSimplex n := pi_single_mem_probSimplex ⟨0, hn⟩
    let u (k : ℕ) : Fin n → ℝ := (markovStep S)^[k] x₀
    have hu_mem (k : ℕ) : u k ∈ ProbSimplex n := hS_mem k hx₀
    have hcauchy (i : Fin n) : CauchySeq (fun k ↦ u k i) :=
      cauchySeq_of_le_geometric c (l1Norm (u 1 - u 0)) hc_lt fun k ↦ by
        rw [Real.dist_eq, abs_sub_comm]
        have hstep : u (k + 1) - u k = (markovStep S)^[k] (u 1) - (markovStep S)^[k] (u 0) := by
          dsimp only [u]; rw [Function.iterate_succ_apply]; rfl
        change |(u (k + 1) - u k) i| ≤ l1Norm (u 1 - u 0) * c ^ k
        rw [hstep, mul_comm]; exact (habs_le _ i).trans (hS_iter k (hu_mem 1) hx₀)
    let p (i : Fin n) : ℝ := (cauchySeq_tendsto_of_complete (hcauchy i)).choose
    have hp_coord (i : Fin n) : Filter.Tendsto (fun k ↦ u k i) Filter.atTop (nhds (p i)) :=
      (cauchySeq_tendsto_of_complete (hcauchy i)).choose_spec
    have hp_mem : p ∈ ProbSimplex n := by
      refine mem_probSimplex_iff.mpr ⟨fun i ↦ ge_of_tendsto' (hp_coord i) fun k ↦
        (mem_probSimplex_iff.mp (hu_mem k)).1 i, ?_⟩
      have hsum_lim := tendsto_sum_atTop Finset.univ fun i _ ↦ hp_coord i
      rw [show (fun k ↦ ∑ i : Fin n, u k i) = fun _ ↦ (1 : ℝ) from
        funext fun k ↦ (mem_probSimplex_iff.mp (hu_mem k)).2] at hsum_lim
      exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
    have hSp : markovStep S p = p := by
      ext j
      have h1 : Filter.Tendsto (fun k ↦ markovStep S (u k) j) Filter.atTop (nhds (p j)) := by
        rw [show (fun k ↦ markovStep S (u k) j) = fun k ↦ u (k + 1) j from
          funext fun k ↦ (congr_fun (Function.iterate_succ_apply' (markovStep S) k x₀) j).symm]
        exact (hp_coord j).comp (Filter.tendsto_add_atTop_nat 1)
      simp_rw [markovStep_apply] at h1 ⊢
      exact tendsto_nhds_unique
        (tendsto_sum_atTop Finset.univ fun i _ ↦ tendsto_const_nhds.mul (hp_coord i)) h1
    have hTp : markovStep T p = p := by
      have hSTp : markovStep S (markovStep T p) = markovStep T p := by
        rw [← hiterS_eq, ← Function.iterate_succ_apply, Function.iterate_succ_apply', hiterS_eq,
          hSp]
      have hle : l1Norm (markovStep T p - p) ≤ c * l1Norm (markovStep T p - p) := by
        simpa only [hSTp, hSp] using l1Norm_markovStep_sub_le hS_row hε_le
          (markovStep_mem_probSimplex hT hp_mem) hp_mem
      have hnn : 0 ≤ l1Norm (markovStep T p - p) := by
        rw [l1Norm_apply]; exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      have hzero : l1Norm (markovStep T p - p) = 0 := by nlinarith
      ext i; exact sub_eq_zero.mp (abs_nonpos_iff.mp (hzero ▸ habs_le (markovStep T p - p) i))
    have hp_pos : p ∈ PosProbSimplex n := by
      refine mem_posProbSimplex_iff.mpr ⟨mem_probSimplex_iff.mp hp_mem, fun j ↦ ?_⟩
      rw [← hSp, markovStep_apply]
      have h1 : ε = ∑ i : Fin n, ε * p i := by
        rw [← Finset.mul_sum, (mem_probSimplex_iff.mp hp_mem).2, mul_one]
      exact hε_pos.trans_le (h1.trans_le (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hε_le i j) ((mem_probSimplex_iff.mp hp_mem).1 i)))
    have hl1_two {x : Fin n → ℝ} (hx : x ∈ ProbSimplex n) : l1Norm (x - p) ≤ 2 := by
      rw [l1Norm_apply]; refine (Finset.sum_le_sum fun i _ ↦ abs_sub _ _).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦
        abs_of_nonneg ((mem_probSimplex_iff.mp hx).1 i), Finset.sum_congr rfl fun i _ ↦
        abs_of_nonneg ((mem_probSimplex_iff.mp hp_mem).1 i), (mem_probSimplex_iff.mp hx).2,
        (mem_probSimplex_iff.mp hp_mem).2]; norm_num
    have hconv_all (p₀ : Fin n → ℝ) (hp₀ : p₀ ∈ ProbSimplex n) :
        Filter.Tendsto (fun t : ℕ ↦ (markovStep T)^[t] p₀) Filter.atTop (nhds p) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hpow_lim : Filter.Tendsto (fun t : ℕ ↦ c ^ (t / m)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt).comp
          (Nat.tendsto_div_const_atTop hm_pos.ne')
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
        (by simpa only [zero_mul] using hpow_lim.mul (tendsto_const_nhds (x := (2 : ℝ))))
      have hdiv : (markovStep T)^[t] p₀ = (markovStep S)^[t / m] ((markovStep T)^[t % m] p₀) := by
        conv_lhs => rw [← Nat.div_add_mod t m]
        rw [Function.iterate_add_apply, Function.iterate_mul, hiterS_eq]
      rw [Real.norm_eq_abs, hdiv]
      refine (habs_le ((markovStep S)^[t / m] ((markovStep T)^[t % m] p₀) - p) i).trans ?_
      rw [← Function.IsFixedPt.iterate hSp (t / m)]
      exact (hS_iter (t / m) (hiterT_mem (t % m) hp₀) hp_mem).trans
        (mul_le_mul_of_nonneg_left (hl1_two (hiterT_mem (t % m) hp₀)) (pow_nonneg hc_nn _))
    rw [isErgodicMarkovMatrix_def]
    refine ⟨p, ⟨hp_pos, hTp, hconv_all⟩, fun q ⟨hq_pos, hTq, _⟩ ↦ ?_⟩
    have hq_lim := hconv_all q (mem_probSimplex_iff.mpr (mem_posProbSimplex_iff.mp hq_pos).1)
    rw [show (fun t : ℕ ↦ (markovStep T)^[t] q) = fun _ ↦ q from
      funext fun t ↦ Function.IsFixedPt.iterate hTq t] at hq_lim
    exact tendsto_nhds_unique tendsto_const_nhds hq_lim

private lemma coe_ereal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ x ∈ s, f x : ℝ) : EReal) = ∑ x ∈ s, ((f x : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

/-- Entrywise `klDivEntry` sum equals `tensorKL B A` when `B, A ≥ 0` and `SupportSubset B A`. -/
theorem tensorKL_eq_sum_klDivEntry {k n : ℕ} {B A : CubicalTensor k n}
    (hB : IsNonnegTensor B) (hA : IsNonnegTensor A) (hBA : SupportSubset B A) :
    ((tensorKL B A : ℝ) : EReal) = ∑ j : Fin k → Fin n, klDivEntry (B j) (A j) := by
  rw [tensorKL_apply, coe_ereal_finset_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hBj : B j = 0
  · simp [hBj]
  · exact (klDivEntry_of_pos_of_pos (lt_of_le_of_ne (isNonnegTensor_iff.mp hB j) (Ne.symm hBj))
      (lt_of_le_of_ne (isNonnegTensor_iff.mp hA j)
        (Ne.symm fun h0 ↦ hBj (supportSubset_iff.mp hBA j h0)))).symm

/-! ### Section III.C: Lemma 1 — Projected Broadcasting Kernel and Ergodicity -/

/-- Non-uniform broadcasting dynamics equals `markovStep` under `projectedBroadcastKernel`. -/
theorem nonuniformBroadcastStep_eq_markovStep_projectedBroadcastKernel
    (K n : ℕ) (lam : ℕ → ℝ) (B : LayeredTensor n) (p : Fin n → ℝ) :
    nonuniformBroadcastStep K n lam B p = markovStep (projectedBroadcastKernel K n lam B) p := by
  classical
  ext r; rw [nonuniformBroadcastStep_apply, markovStep_apply]
  simp_rw [projectedBroadcastKernel_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [broadcastStep_of_two_le hk2]
  have hrhs : (∑ a : Fin n, (lam k * if h : 2 ≤ k then
        ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧
          j ⟨1, by omega⟩ = r), B k j else 0) * p a) =
      lam k * ∑ a : Fin n, p a * ∑ j ∈ Finset.univ.filter
        (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧ j ⟨1, by omega⟩ = r), B k j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [hk2, ↓reduceDIte]; ring
  rw [hrhs]; congr 1
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun j : Fin k → Fin n ↦ j ⟨1, by omega⟩ = r)
    (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.filter_filter]
  exact Finset.sum_congr (by ext j; simp [and_comm]) fun j hj ↦ by
    rw [(Finset.mem_filter.mp hj).2.1]

/-- Lemma 1 (part 1): `projectedBroadcastKernel K n lam B` is row-stochastic. -/
theorem isRowStochasticMatrix_projectedBroadcastKernel {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) {p : Fin n → ℝ} {B : LayeredTensor n}
    (hB : B ∈ NonuniformBroadcastAdmissible K n lam p) :
    IsRowStochasticMatrix (projectedBroadcastKernel K n lam B) := by
  classical
  rcases mem_nonuniformBroadcastAdmissible_iff.mp hB with ⟨hB_layers, hB_row, _⟩
  refine isRowStochasticMatrix_iff.mpr ⟨fun a r ↦ ?_, fun a ↦ ?_⟩
  · rw [projectedBroadcastKernel_apply]
    refine Finset.sum_nonneg fun k hk ↦ mul_nonneg (hlam k hk) ?_
    split_ifs with hk2
    · exact Finset.sum_nonneg fun j _ ↦ isNonnegTensor_iff.mp (hB_layers k hk).1 j
    · exact le_rfl
  · simp_rw [projectedBroadcastKernel_apply]; rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.Icc 2 K, (∑ r : Fin n, lam k * if hk2 : 2 ≤ k then
          ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧
            j ⟨1, by omega⟩ = r), B k j else 0) = lam k * broadcastRowSum (B k) a := fun k hk ↦ by
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsimp : (∑ r : Fin n, lam k * if h : 2 ≤ k then
            ∑ j ∈ Finset.univ.filter (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧
              j ⟨1, by omega⟩ = r), B k j else 0) = lam k * ∑ r : Fin n, ∑ j ∈ Finset.univ.filter
            (fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a ∧ j ⟨1, by omega⟩ = r), B k j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [hk2, ↓reduceDIte]
      rw [hsimp, broadcastRowSum_of_pos (by omega)]; congr 1
      rw [← Finset.sum_fiberwise (Finset.univ.filter fun j : Fin k → Fin n ↦ j ⟨0, by omega⟩ = a)
        (fun j : Fin k → Fin n ↦ j ⟨1, by omega⟩)]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hinner]; exact hB_row a

/-- Lemma 1 (`main.tex:384-386`): `projectedBroadcastKernel K n lam B` is row-stochastic
and fixes `p`. -/
theorem projectedBroadcastKernel_rowStochastic_and_stationary {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) {p : Fin n → ℝ} {B : LayeredTensor n}
    (hB : B ∈ NonuniformBroadcastAdmissible K n lam p) :
    IsRowStochasticMatrix (projectedBroadcastKernel K n lam B) ∧
      projectedBroadcastKernel K n lam B *ᵥ 1 = 1 ∧
      markovStep (projectedBroadcastKernel K n lam B) p = p := by
  have hstoch := isRowStochasticMatrix_projectedBroadcastKernel hlam hB
  refine ⟨hstoch, funext fun a ↦ ?_, ?_⟩
  · simp only [mulVec, dotProduct, Pi.one_apply, mul_one]
    exact (isRowStochasticMatrix_iff.mp hstoch).2 a
  · rw [← nonuniformBroadcastStep_eq_markovStep_projectedBroadcastKernel]
    exact (mem_nonuniformBroadcastAdmissible_iff.mp hB).2.2

/-- Ergodic convergence of non-uniform broadcasting dynamics (`main.tex:391-393`). -/
theorem tendsto_nonuniformBroadcastStep_of_isPrimitive {K n : ℕ} (hn : 0 < n)
    {lam : ℕ → ℝ} (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) {p : Fin n → ℝ}
    (hp : p ∈ PosProbSimplex n) {B : LayeredTensor n}
    (hB : B ∈ NonuniformBroadcastAdmissible K n lam p)
    (hPrim : (projectedBroadcastKernel K n lam B).IsPrimitive) :
    IsErgodicMarkovMatrix (projectedBroadcastKernel K n lam B) ∧
      ∀ p₀ ∈ ProbSimplex n, Filter.Tendsto
        (fun t : ℕ ↦ (nonuniformBroadcastStep K n lam B)^[t] p₀) Filter.atTop (nhds p) := by
  rcases projectedBroadcastKernel_rowStochastic_and_stationary hlam hB with ⟨hstoch, _, hstat⟩
  have hErg := (isErgodicMarkovMatrix_iff_isPrimitive hn hstoch).mpr hPrim
  refine ⟨hErg, fun p₀ hp₀ ↦ ?_⟩
  rw [funext (nonuniformBroadcastStep_eq_markovStep_projectedBroadcastKernel K n lam B)]
  rcases isErgodicMarkovMatrix_def _ ▸ hErg with ⟨pStar, ⟨_, _, hconv⟩, _⟩
  have hp_lim := hconv p (mem_probSimplex_iff.mpr (mem_posProbSimplex_iff.mp hp).1)
  rw [show (fun t : ℕ ↦ (markovStep (projectedBroadcastKernel K n lam B))^[t] p) = fun _ ↦ p from
    funext fun t ↦ Function.IsFixedPt.iterate hstat t] at hp_lim
  rw [tendsto_nhds_unique tendsto_const_nhds hp_lim]; exact hconv p₀ hp₀

/-! ### Section VI: Many-to-Many `(r, s)` MERWs, Reductions, and Sanity Witness -/

/-- Fiberwise-stochastic `(r, s)` transition tensors preserve `ProbSimplex n` for `1 ≤ s`. -/
theorem manyToManyStep_mem_probSimplex {r s n : ℕ} (hs : 1 ≤ s) {E : CubicalTensor (r + s) n}
    (hE_nn : IsNonnegTensor E) (hE_sum : ∀ a : Fin r → Fin n, manyToManyOutSum E a = 1)
    {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    manyToManyStep E p ∈ ProbSimplex n := by
  classical
  have hs0 : 0 < s := hs
  rcases mem_probSimplex_iff.mp hp with ⟨hp_nn, hp_sum⟩
  refine mem_probSimplex_iff.mpr ⟨fun w ↦ ?_, ?_⟩
  · rw [manyToManyStep_of_pos hs0]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (Finset.prod_nonneg fun q _ ↦ hp_nn (a q))
      (Finset.sum_nonneg fun b _ ↦ isNonnegTensor_iff.mp hE_nn (Fin.append a b))
  · simp_rw [manyToManyStep_of_pos hs0]; rw [Finset.sum_comm]
    have hinner (a : Fin r → Fin n) : (∑ w : Fin n, (∏ q : Fin r, p (a q)) *
          ∑ b ∈ Finset.univ.filter (fun b : Fin s → Fin n ↦ b ⟨0, hs0⟩ = w),
            E (Fin.append a b)) = ∏ q : Fin r, p (a q) := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ (fun b : Fin s → Fin n ↦ b ⟨0, hs0⟩),
        ← manyToManyOutSum_apply, hE_sum a, mul_one]
    simp_rw [hinner, ← Fintype.prod_sum, hp_sum, Finset.prod_const_one]

/-- For `r = 1` and `1 ≤ s`, `manyToManyStep` equals `broadcastStep` (`main.tex:1465`). -/
theorem manyToManyStep_one_left {s n : ℕ} (hs : 1 ≤ s) (E : CubicalTensor (1 + s) n)
    (p : Fin n → ℝ) :
    manyToManyStep (r := 1) (s := s) E p = broadcastStep (k := 1 + s) E p := by
  classical
  have hs0 : 0 < s := hs
  ext w; rw [manyToManyStep_of_pos hs0, broadcastStep_of_two_le (by omega)]
  have happ (j : Fin (1 + s) → Fin n) : Fin.append (fun _ : Fin 1 ↦ j ⟨0, by omega⟩)
      (fun q : Fin s ↦ j ⟨1 + q.val, by omega⟩) = j := funext fun i ↦ by
    by_cases hi : i.val = 0
    · rw [show i = Fin.castAdd s ⟨0, zero_lt_one⟩ from Fin.ext hi, Fin.append_left]; rfl
    · have his : i = Fin.natAdd 1 ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by dsimp only [Fin.val_natAdd]; omega)
      rw [his, Fin.append_right]; exact congr_arg j (Fin.ext (by dsimp only; omega))
  rw [← Finset.sum_fiberwise
    (Finset.univ.filter fun j : Fin (1 + s) → Fin n ↦ j ⟨1, by omega⟩ = w)
    (fun j : Fin (1 + s) → Fin n ↦ (fun _ : Fin 1 ↦ j ⟨0, by omega⟩))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fin.prod_univ_one, Finset.mul_sum]
  refine Finset.sum_bij (fun b _ ↦ Fin.append a b) (fun b hb ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext fun q ↦ ?_⟩)
    (fun b₁ _ b₂ _ heq ↦ funext fun q ↦ by
      simpa only [Fin.append_right] using congr_fun heq (Fin.natAdd 1 q))
    (fun j hj ↦ ?_) (fun b _ ↦ by
      rw [show (⟨0, by omega⟩ : Fin (1 + s)) = Fin.castAdd s 0 from rfl, Fin.append_left])
  · rw [show (⟨1, by omega⟩ : Fin (1 + s)) = Fin.natAdd 1 ⟨0, hs0⟩ from rfl, Fin.append_right]
    exact (Finset.mem_filter.mp hb).2
  · fin_cases q
    rw [show (⟨0, by omega⟩ : Fin (1 + s)) = Fin.castAdd s 0 from rfl, Fin.append_left]; rfl
  · rcases Finset.mem_filter.mp hj with ⟨hj_w, hj_a⟩
    exact ⟨fun q ↦ j ⟨1 + q.val, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj_w).2⟩, hj_a ▸ happ j⟩

/-- When `s = 1`, `manyToManyStep` reduces to `mergeStep` (`main.tex:1465`). -/
theorem manyToManyStep_one_right {r n : ℕ} (E : CubicalTensor (r + 1) n) (p : Fin n → ℝ) :
    manyToManyStep (r := r) (s := 1) E p = mergeStep (k := r + 1) E p := by
  classical
  ext w; rw [manyToManyStep_of_pos zero_lt_one, mergeStep_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hfilt : Finset.univ.filter (fun b : Fin 1 → Fin n ↦ b ⟨0, zero_lt_one⟩ = w) =
      {fun _ : Fin 1 ↦ w} := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hb ↦ funext fun q ↦ by fin_cases q; exact hb, fun hb ↦ by rw [hb]⟩
  rw [hfilt, Finset.sum_singleton]; congr 2; funext i
  by_cases hi : i.val < r
  · rw [show i = Fin.castAdd 1 ⟨i.val, hi⟩ from rfl, Fin.append_left,
      snocTuple_apply_lt (k := r + 1) a w (Fin.castAdd 1 ⟨i.val, hi⟩) hi]; rfl
  · have his : i = Fin.natAdd r ⟨0, zero_lt_one⟩ := Fin.ext (by dsimp [Fin.val_natAdd]; omega)
    rw [his, Fin.append_right,
      snocTuple_apply_last (k := r + 1) a w _ (by dsimp only [Fin.val_natAdd]; omega)]

/-- Complete `3`-uniform one-tail directed hypergraph on `4` vertices (`12` hyperedges). -/
def completeOneTailHypergraph3x4 : DirectedHypergraph (Fin 4) where
  edges := {e | #e.tail = 1 ∧ #e.head = 2}

/-- Sanity check on `completeOneTailHypergraph3x4`: uniformity, positive out-degrees, and
admissibility of `broadcastAdjTensor` for the uniform distribution. -/
theorem completeOneTailHypergraph3_4_sanity :
    IsOneTailUniform 3 completeOneTailHypergraph3x4 ∧
      (∀ v : Fin 4, 0 < directedOutDegree completeOneTailHypergraph3x4 v) ∧
      broadcastAdjTensor 3 4 completeOneTailHypergraph3x4 ∈
        BroadcastAdmissible 3 4 (fun _ ↦ (1 : ℝ) / 4) := by
  let H₀ := completeOneTailHypergraph3x4
  have hUnif : IsOneTailUniform 3 H₀ :=
    isOneTailUniform_iff.mpr ⟨by omega, fun _ he ↦ he⟩
  have hmem_iff (v : Fin 4) (S : Finset (Fin 4)) :
      (∃ e ∈ H₀.edges, e.tail = {v} ∧ e.head = S) ↔ #S = 2 ∧ v ∉ S :=
    ⟨fun ⟨e, he, het, heh⟩ ↦ ⟨heh ▸ he.2,
        Finset.disjoint_singleton_left.mp (het ▸ heh ▸ e.disjoint)⟩,
      fun ⟨hS2, hvS⟩ ↦ ⟨⟨{v}, S, Finset.singleton_nonempty v, Finset.card_pos.mp (by omega),
        Finset.disjoint_singleton_left.mpr hvS⟩, ⟨by simp, hS2⟩, rfl, rfl⟩⟩
  have hDeg (v : Fin 4) : directedOutDegree H₀ v = 3 := by
    have : Finite (DirectedHyperedge (Fin 4)) := finite_directedHyperedge
    let Ev := (Set.toFinite {e ∈ H₀.edges | e.tail = {v}}).toFinset
    have hEv_mem (e : DirectedHyperedge (Fin 4)) : e ∈ Ev ↔ e ∈ H₀.edges ∧ e.tail = {v} := by
      simp [Ev]
    have hEv_card : #Ev = directedOutDegree H₀ v := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, directedOutDegree_apply]
    have hbij : #Ev = #((Finset.univ.erase v).powersetCard 2) :=
      Finset.card_bij (fun e _ ↦ e.head)
        (fun e he ↦ by
          rcases (hmem_iff v e.head).mp ⟨e, ((hEv_mem e).mp he).1,
            ((hEv_mem e).mp he).2, rfl⟩ with ⟨hc2, hv⟩
          exact Finset.mem_powersetCard.mpr
            ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxv ↦ hv (hxv ▸ hx), Finset.mem_univ x⟩, hc2⟩)
        (fun e₁ he₁ e₂ he₂ hh ↦ DirectedHyperedge.ext
          (((hEv_mem e₁).mp he₁).2.trans ((hEv_mem e₂).mp he₂).2.symm) hh)
        (fun S hS ↦ by
          rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hc2⟩
          rcases (hmem_iff v S).mpr ⟨hc2, fun hvS ↦ (Finset.mem_erase.mp (hsub hvS)).1 rfl⟩
            with ⟨e, he, het, heh⟩
          exact ⟨e, (hEv_mem e).mpr ⟨he, het⟩, heh⟩)
    rw [← hEv_card, hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]; decide
  have hDegPos (v : Fin 4) : 0 < directedOutDegree H₀ v := by rw [hDeg v]; omega
  refine ⟨hUnif, hDegPos, mem_broadcastAdmissible_iff.mpr
    ⟨isNonnegTensor_broadcastAdjTensor 3 4 _, isFrontSymmetric_broadcastAdjTensor 3 4 _,
     fun a ↦ broadcastRowSum_broadcastAdjTensor hUnif (hDegPos a), ?_⟩⟩
  have hcard6 (r : Fin 4) : #(Finset.univ.filter fun j : Fin 3 → Fin 4 ↦
      j ⟨1, by omega⟩ = r ∧ (#(receiverFinset j) = 2 ∧ j 0 ∉ receiverFinset j)) = 6 := by
    have hrec (j : Fin 3 → Fin 4) : receiverFinset j = {j 1, j 2} := by
      have hf : (Finset.univ.filter fun i : Fin 3 ↦ 0 < i.val) = {1, 2} := by decide
      rw [receiverFinset_apply, hf, Finset.image_insert, Finset.image_singleton]
    have hbij : #(Finset.univ.filter fun j : Fin 3 → Fin 4 ↦
        j ⟨1, by omega⟩ = r ∧ (#(receiverFinset j) = 2 ∧ j 0 ∉ receiverFinset j)) =
        #(Finset.univ.erase r : Finset (Fin 4)).offDiag :=
      Finset.card_bij (fun j _ ↦ (j 0, j 2))
        (fun j hj ↦ by
          rcases Finset.mem_filter.mp hj with ⟨_, hj1, hc, h0⟩
          have hj1' : j 1 = r := hj1
          rw [hrec] at hc h0
          have h12 : j 1 ≠ j 2 := fun h ↦ by simp [h] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h0
          exact Finset.mem_offDiag.mpr ⟨Finset.mem_erase.mpr ⟨hj1' ▸ h0.1, Finset.mem_univ _⟩,
            Finset.mem_erase.mpr ⟨hj1' ▸ h12.symm, Finset.mem_univ _⟩, h0.2⟩)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have hj1a : j₁ 1 = r := (Finset.mem_filter.mp hj₁).2.1
          have hj2a : j₂ 1 = r := (Finset.mem_filter.mp hj₂).2.1
          funext i; fin_cases i
          · exact congrArg Prod.fst heq
          · exact hj1a.trans hj2a.symm
          · exact congrArg Prod.snd heq)
        (fun xz hxz ↦ by
          rcases Finset.mem_offDiag.mp hxz with ⟨hx, hz, hne⟩
          refine ⟨![xz.1, r, xz.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩, rfl⟩
          rw [hrec]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          refine ⟨Finset.card_pair (Finset.mem_erase.mp hz).1.symm, ?_⟩
          simp [(Finset.mem_erase.mp hx).1, hne])
    rw [hbij, Finset.offDiag_card, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
  ext r; rw [broadcastStep_of_two_le (by omega)]
  have hterm (j : Fin 3 → Fin 4) : ((1 : ℝ) / 4) * broadcastAdjTensor 3 4 H₀ j =
      if #(receiverFinset j) = 2 ∧ j 0 ∉ receiverFinset j then (1 : ℝ) / 24 else 0 := by
    rw [congr_fun (broadcastAdjTensor_def 3 4 H₀) j]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, hDeg, show (⟨0, Nat.zero_lt_succ 2⟩ : Fin 3) = 0
      from rfl, show (3 - 1).factorial = 2 from rfl, show 3 - 1 = 2 from rfl, Nat.cast_ofNat,
      hmem_iff, and_self_left]; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Finset.filter_filter, hcard6 r]; norm_num

end Papers.arxiv_2603_12098
