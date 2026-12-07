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

public import Papers.arxiv_2603_12098.MergingErgodicity
public import Papers.arxiv_2603_12098.MergePhi
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Merging Sinkhorn-Schrodinger Scaling, Gauge Uniqueness, and Linear Convergence

Formalizes Section IV.D (`prop:bregman-merge-convergence`, `alg:sinkhorn-merge-nonuniform`,
`main.tex:1057-1190`) of `arXiv:2603.12098v2` under standard Lean axioms: fixed-point optimality
and tensor uniqueness, Slater fixed-point existence, cross-layer power-weighted projective gauge
uniqueness from single-layer bipartite support connectedness, iterate positivity and stationarity
invariants, linear convergence of Algorithm 2 via exact finite-dimensional dual block coordinate
ascent, and non-degenerate mixed-arity (`K = 3, n = 2`) witnesses.

## Main declarations

* `Papers.arxiv_2603_12098.MergeLayerIdx`,
  `Papers.arxiv_2603_12098.lam_sum_eq_one_of_feasible`: flattened context index and layer-weight
  normalization.
* `Papers.arxiv_2603_12098.sinkhornMergeStep_fixedPoint_min`,
  `Papers.arxiv_2603_12098.sinkhornMergeStep_fixedPoint_unique_tensor`,
  `Papers.arxiv_2603_12098.exists_sinkhornMergeStep_fixedPoint`,
  `Papers.arxiv_2603_12098.sinkhornMergeStep_fixedPoint_gauge`,
  `Papers.arxiv_2603_12098.sinkhornMergeStep_iterate_pos_and_xi`: fixed-point optimality,
  uniqueness, Slater existence, power-weighted gauge uniqueness, and iterate invariants.
* `Papers.arxiv_2603_12098.mergeSinkhorn_linear_convergence`: global linear convergence of
  Algorithm 2 (`prop:bregman-merge-convergence`, `main.tex:1057-1135`) under Slater relative
  interior.
* `Papers.arxiv_2603_12098.witnessMergeSinkhorn_mixed_arity`,
  `Papers.arxiv_2603_12098.witnessMergeSinkhorn_pos_contraction_k3`: non-degenerate mixed-arity
  intended-domain witnesses.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators

/-! ### Flattened Context Index and Layer-Weight Normalization -/

/-- Flattened context-index type `Σ k : Icc 2 K, (Fin (k - 1) → Fin n)` indexing all layer-`k`
pivot tuples `(k, a)` across `k ∈ {2, ..., K}`. -/
abbrev MergeLayerIdx (K n : ℕ) := Σ k : Finset.Icc 2 K, (Fin (k.1 - 1) → Fin n)

/-- Any feasible non-uniform merging family enforces `∑ k ∈ Icc 2 K, λ_k = 1` when
`∑ i, p i = 1`. -/
theorem lam_sum_eq_one_of_feasible {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    (hp : ∑ i : Fin n, p i = 1) {A M : LayeredTensor n}
    (hM : M ∈ NonuniformMergeFeasible K n lam p A) :
    ∑ k ∈ Finset.Icc 2 K, lam k = 1 := by
  rcases mem_nonuniformMergeAdmissible_iff.mp (mem_nonuniformMergeFeasible_iff.mp hM).1 with
    ⟨hs, hstep⟩
  have hsum_r : ∑ r : Fin n, nonuniformMergeStep K n lam M p r = ∑ k ∈ Icc 2 K, lam k := by
    simp only [nonuniformMergeStep_apply, mergeStep_apply]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← mul_sum, Finset.sum_comm]
    have h1 : ∑ a : Fin (k - 1) → Fin n, ∑ r : Fin n, (∏ q, p (a q)) * M k (snocTuple a r) =
        1 := by
      calc ∑ a, ∑ r, (∏ q, p (a q)) * M k (snocTuple a r)
          = ∑ a, ∏ q, p (a q) := sum_congr rfl fun a _ ↦ by
            rw [← mul_sum, ← mergeOutSum_apply, (isOutputStochasticMerge_iff.mp (hs k hk)).2.2 a,
              mul_one]
        _ = 1 := by rw [← Fintype.prod_sum fun _ i ↦ p i]; simp [hp]
    rw [h1, mul_one]
  rw [← hsum_r, hstep, hp]

/-! ### Private Tuple, Support, and Fixed-Point Helpers -/

private lemma one_le_Icc {k K : ℕ} (hk : k ∈ Icc 2 K) : 1 ≤ k :=
  le_trans (by decide) (mem_Icc.mp hk).1

private lemma init_snoc' {k n : ℕ} (hk : 1 ≤ k) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    initTuple hk (snocTuple a r) = a :=
  funext fun q ↦ by rw [initTuple_apply, snocTuple_apply_lt _ _ _ q.isLt]

private lemma snoc_last' {k n : ℕ} (hk : 1 ≤ k) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    snocTuple a r ⟨k - 1, by omega⟩ = r :=
  snocTuple_apply_last a r _ (Nat.lt_irrefl _)

private lemma snoc_init' {k n : ℕ} (hk : 1 ≤ k) (j : Fin k → Fin n) :
    snocTuple (initTuple hk j) (j ⟨k - 1, by omega⟩) = j :=
  funext fun i ↦ if hi : i.val < k - 1 then by rw [snocTuple_apply_lt _ _ _ hi, initTuple_apply]
    else by
      rw [snocTuple_apply_last _ _ _ hi]
      exact congrArg j (Fin.ext (by have := i.isLt; dsimp; omega))

private lemma mergePivotWeight_pos' {k n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (a : Fin (k - 1) → Fin n) : 0 < mergePivotWeight p a := by
  rw [mergePivotWeight_apply]; exact Finset.prod_pos fun q _ ↦ hp (a q)

private lemma mergePrior_snoc' {k n : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ) (A : CubicalTensor k n)
    (a : Fin (k - 1) → Fin n) (r : Fin n) :
    mergePrior p A (snocTuple a r) = mergePivotWeight p a * A (snocTuple a r) := by
  rw [mergePrior_apply_of_le hk, init_snoc' hk, mergePivotWeight_apply]

private lemma mergePowScale_snoc' {k n : ℕ} (hk : 1 ≤ k) (K : CubicalTensor k n) (p : Fin n → ℝ)
    (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    mergePowScale K p U v (snocTuple a r) =
      K (snocTuple a r) * U a * (v r) ^ (mergePivotWeight p a) := by
  rw [mergePowScale_apply_of_le hk, init_snoc' hk, snoc_last' hk, ← mergePivotWeight_apply]

private lemma sum_mergeLayerIdx {K n : ℕ} (g : (k : ℕ) → (Fin (k - 1) → Fin n) → ℝ) :
    ∑ idx : MergeLayerIdx K n, g idx.1.1 idx.2 =
      ∑ k ∈ Finset.Icc 2 K, ∑ a : Fin (k - 1) → Fin n, g k a := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_coe_sort (Finset.Icc 2 K) (fun k ↦ ∑ a : Fin (k - 1) → Fin n, g k a)

private lemma ctx_exists_pos_of_feasible {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A : LayeredTensor n} (hA : ∀ k ∈ Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty) :
    ∀ k ∈ Icc 2 K, ∀ a : Fin (k - 1) → Fin n, ∃ r : Fin n, 0 < A k (snocTuple a r) := by
  obtain ⟨M₀, hM₀⟩ := hFeas
  rcases mem_nonuniformMergeFeasible_iff.mp hM₀ with ⟨hAdm, hSupp, _⟩
  intro k hk a
  have hsum : ∑ r : Fin n, M₀ k (snocTuple a r) = 1 := by
    rw [← mergeOutSum_apply]
    exact (isOutputStochasticMerge_iff.mp
      ((mem_nonuniformMergeAdmissible_iff.mp hAdm).1 k hk)).2.2 a
  have hex : ∃ r : Fin n, 0 < M₀ k (snocTuple a r) := by
    by_contra hall; push Not at hall
    have hle : ∑ r : Fin n, M₀ k (snocTuple a r) ≤ 0 := Finset.sum_nonpos fun r _ ↦ hall r
    linarith
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, lt_of_le_of_ne (isNonnegTensor_iff.mp (hA k hk) _) fun h0 ↦ ?_⟩
  linarith [supportSubset_iff.mp (hSupp k hk) (snocTuple a r) h0.symm]

private lemma fixedPoint_mergeZeta_eq_one {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A : LayeredTensor n} {U : (k : ℕ) → CubicalTensor (k - 1) n} {v : Fin n → ℝ}
    (hU : ∀ k ∈ Icc 2 K, IsPosTensor (U k))
    (hfix : sinkhornMergeStep K n lam p A (U, v) = (U, v)) :
    ∀ k ∈ Icc 2 K, ∀ a : Fin (k - 1) → Fin n, mergeZeta k n p (A k) (U k) v a = 1 := by
  intro k hk a
  have hU' := congrFun (congrFun (congrArg Prod.fst hfix) k) a
  rw [sinkhornMergeStep_def] at hU'; dsimp only at hU'
  rw [ite_eq_left_iff.mpr (absurd hk)] at hU'
  have hUa : 0 < U k a := isPosTensor_iff.mp (hU k hk) a
  have hz_ne : mergeZeta k n p (A k) (U k) v a ≠ 0 :=
    fun h0 ↦ by rw [h0, div_zero] at hU'; exact hUa.ne' hU'.symm
  rw [div_eq_iff hz_ne] at hU'
  exact mul_left_cancel₀ hUa.ne' (by linarith)

/-! ### Fixed-Point Optimality, Uniqueness, Slater Existence, Gauge Uniqueness, and Iterates -/

/-- Every strictly positive fixed point `(U, v)` of `sinkhornMergeStep` induces the unique global
minimizer of `nonuniformMergeKL` in `NonuniformMergeFeasible K n lam p A`. -/
theorem sinkhornMergeStep_fixedPoint_min {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    {U : (k : ℕ) → CubicalTensor (k - 1) n} {v : Fin n → ℝ}
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (hv : ∀ r : Fin n, 0 < v r)
    (hfix : sinkhornMergeStep K n lam p A (U, v) = (U, v)) :
    let MStar : LayeredTensor n := fun k ↦
      if k ∈ Finset.Icc 2 K then mergePowScale (mergePrior p (A k)) p (U k) v else 0
    MStar ∈ NonuniformMergeFeasible K n lam p A ∧
      (∀ M ∈ NonuniformMergeFeasible K n lam p A,
        nonuniformMergeKL K n lam MStar A ≤ nonuniformMergeKL K n lam M A) ∧
      ∀ M ∈ NonuniformMergeFeasible K n lam p A,
        nonuniformMergeKL K n lam M A ≤ nonuniformMergeKL K n lam MStar A → M = MStar := by
  intro MStar
  rcases mem_nonuniformMergeFeasible_iff.mp
    ((sinkhornMergeStep_fixedPoint_iff (fun k hk ↦ (hlam k hk).le) hp hA hFeas hU hv).mp hfix)
    with ⟨hAdm, _, hZero⟩
  exact isMin_nonuniformMergeKL_of_mergePowScale hlam hp (fun k hk ↦ (hA k hk).1)
    hAdm hZero hU hv (fun k hk ↦ ite_eq_left_iff.mpr (absurd hk))

/-- Any two strictly positive fixed points `(U₁, v₁)` and `(U₂, v₂)` of `sinkhornMergeStep` induce
the exact same optimal merging tensor family. -/
theorem sinkhornMergeStep_fixedPoint_unique_tensor {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    {U₁ U₂ : (k : ℕ) → CubicalTensor (k - 1) n} {v₁ v₂ : Fin n → ℝ}
    (hU₁ : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U₁ k)) (hv₁ : ∀ r : Fin n, 0 < v₁ r)
    (hU₂ : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U₂ k)) (hv₂ : ∀ r : Fin n, 0 < v₂ r)
    (hfix₁ : sinkhornMergeStep K n lam p A (U₁, v₁) = (U₁, v₁))
    (hfix₂ : sinkhornMergeStep K n lam p A (U₂, v₂) = (U₂, v₂)) :
    (fun k ↦ if k ∈ Finset.Icc 2 K then mergePowScale (mergePrior p (A k)) p (U₁ k) v₁ else 0) =
      fun k ↦ if k ∈ Finset.Icc 2 K then mergePowScale (mergePrior p (A k)) p (U₂ k) v₂ else 0 :=
  let hm₁ := sinkhornMergeStep_fixedPoint_min hlam hp hA hFeas hU₁ hv₁ hfix₁
  let hm₂ := sinkhornMergeStep_fixedPoint_min hlam hp hA hFeas hU₂ hv₂ hfix₂
  hm₂.2.2 _ hm₁.1 (hm₁.2.1 _ hm₂.1)

/-- Existence of a strictly positive, symmetric-`U` fixed point of `sinkhornMergeStep` under a
Slater relative-interior point `M₀` with `HasSameSupport (M₀ k) (A k)`. -/
theorem exists_sinkhornMergeStep_fixedPoint {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hSlater : ∃ M₀ ∈ NonuniformMergeFeasible K n lam p A,
      ∀ k ∈ Finset.Icc 2 K, HasSameSupport (M₀ k) (A k)) :
    ∃ (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ),
      (∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k) ∧ IsSymmetricTensor (U k)) ∧
      (∀ r : Fin n, 0 < v r) ∧
      sinkhornMergeStep K n lam p A (U, v) = (U, v) := by
  rcases hSlater with ⟨M₀, hM₀, hM₀_supp⟩
  have hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty := ⟨M₀, hM₀⟩
  obtain ⟨MStar, ⟨hMStar_feas, hMStar_min⟩, _⟩ :=
    existsUnique_nonuniformMerge_merw_min hlam hFeas
  obtain ⟨U, v, hv, hUv⟩ := exists_mergePowScale_of_nonuniformMerge_min hlam hp hA
    ⟨M₀, hM₀, hM₀_supp⟩ hMStar_feas hMStar_min
  have hU_pos : ∀ k ∈ Icc 2 K, IsPosTensor (U k) := fun k hk ↦ (hUv k hk).1
  have hMeq : (fun k ↦ if k ∈ Icc 2 K then
      mergePowScale (mergePrior p (A k)) p (U k) v else 0) = MStar := by
    ext k j; by_cases hk : k ∈ Icc 2 K
    · simp only [hk, ↓reduceIte, (hUv k hk).2.2]
    · simp only [hk, ↓reduceIte, (mem_nonuniformMergeFeasible_iff.mp hMStar_feas).2.2 k hk]
  exact ⟨U, v, fun k hk ↦ ⟨hU_pos k hk, (hUv k hk).2.1⟩, hv,
    (sinkhornMergeStep_fixedPoint_iff (fun k hk ↦ (hlam k hk).le) hp hA hFeas hU_pos hv).mpr
      (hMeq ▸ hMStar_feas)⟩

/-- Cross-layer power-weighted projective gauge uniqueness of positive fixed points of
`sinkhornMergeStep` whenever at least one layer `k₀ ∈ Icc 2 K` has a connected bipartite support
graph on `(Fin (k₀ - 1) → Fin n) ⊕ Fin n`. -/
theorem sinkhornMergeStep_fixedPoint_gauge {K n : ℕ} (hn : 0 < n) {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hConn : ∃ k₀ ∈ Finset.Icc 2 K,
      ∀ x y : (Fin (k₀ - 1) → Fin n) ⊕ Fin n, Relation.EqvGen
        (fun x y : (Fin (k₀ - 1) → Fin n) ⊕ Fin n ↦
          ∃ (a : Fin (k₀ - 1) → Fin n) (r : Fin n),
            (x = Sum.inl a ∧ y = Sum.inr r ∨ x = Sum.inr r ∧ y = Sum.inl a) ∧
            0 < A k₀ (snocTuple a r)) x y)
    {U₁ U₂ : (k : ℕ) → CubicalTensor (k - 1) n} {v₁ v₂ : Fin n → ℝ}
    (hU₁ : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U₁ k)) (hv₁ : ∀ r : Fin n, 0 < v₁ r)
    (hU₂ : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U₂ k)) (hv₂ : ∀ r : Fin n, 0 < v₂ r)
    (hfix₁ : sinkhornMergeStep K n lam p A (U₁, v₁) = (U₁, v₁))
    (hfix₂ : sinkhornMergeStep K n lam p A (U₂, v₂) = (U₂, v₂)) :
    ∃ c : ℝ, 0 < c ∧
      (∀ k ∈ Finset.Icc 2 K, ∀ a : Fin (k - 1) → Fin n,
        U₂ k a = c ^ (mergePivotWeight p a) * U₁ k a) ∧
      ∀ r : Fin n, v₂ r = c⁻¹ * v₁ r := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have huniq := sinkhornMergeStep_fixedPoint_unique_tensor hlam hp hA hFeas hU₁ hv₁ hU₂ hv₂
    hfix₁ hfix₂
  obtain ⟨k₀, hk₀, hConn₀⟩ := hConn
  have hk₀1 : 1 ≤ k₀ := one_le_Icc hk₀
  let g : (Fin (k₀ - 1) → Fin n) ⊕ Fin n → ℝ :=
    Sum.elim (fun a ↦ Real.log (U₂ k₀ a / U₁ k₀ a) / mergePivotWeight p a)
      (fun r ↦ Real.log (v₁ r / v₂ r))
  have hedge (a : Fin (k₀ - 1) → Fin n) (r : Fin n) (hpos : 0 < A k₀ (snocTuple a r)) :
      g (Sum.inl a) = g (Sum.inr r) := by
    have hM := congrFun (congrFun huniq k₀) (snocTuple a r)
    simp only [hk₀, ↓reduceIte, mergePowScale_snoc' hk₀1] at hM
    have hKpos : 0 < mergePrior p (A k₀) (snocTuple a r) := by
      rw [mergePrior_snoc' hk₀1]; exact mul_pos (mergePivotWeight_pos' hp_pos a) hpos
    have hmul : U₁ k₀ a * (v₁ r) ^ (mergePivotWeight p a) =
        U₂ k₀ a * (v₂ r) ^ (mergePivotWeight p a) :=
      mul_left_cancel₀ hKpos.ne' (by linarith)
    have hU₁a : 0 < U₁ k₀ a := isPosTensor_iff.mp (hU₁ k₀ hk₀) a
    have hω : 0 < mergePivotWeight p a := mergePivotWeight_pos' hp_pos a
    have hpow : U₂ k₀ a / U₁ k₀ a = (v₁ r / v₂ r) ^ (mergePivotWeight p a) := by
      rw [Real.div_rpow (hv₁ r).le (hv₂ r).le,
        div_eq_div_iff hU₁a.ne' (Real.rpow_pos_of_pos (hv₂ r) _).ne']
      linarith
    dsimp only [g, Sum.elim_inl, Sum.elim_inr]
    rw [hpow, Real.log_rpow (div_pos (hv₁ r) (hv₂ r)), mul_div_cancel_left₀ _ hω.ne']
  have hg_const : ∀ x y, g x = g y := fun x y ↦ by
    induction hConn₀ x y with
    | rel u v h =>
      rcases h with ⟨a, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hp'⟩
      · exact hedge a r hp'
      · exact (hedge a r hp').symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let r₀ : Fin n := ⟨0, hn⟩
  let c : ℝ := v₁ r₀ / v₂ r₀
  have hc : 0 < c := div_pos (hv₁ r₀) (hv₂ r₀)
  have hv_eq (r : Fin n) : v₂ r = c⁻¹ * v₁ r := by
    have hdiv : v₁ r / v₂ r = c := Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos (hv₁ r) (hv₂ r)))
      (Set.mem_Ioi.mpr hc) (hg_const (Sum.inr r) (Sum.inr r₀))
    have h1 : v₁ r = c * v₂ r := (div_eq_iff (hv₂ r).ne').mp hdiv
    calc v₂ r = c⁻¹ * (c * v₂ r) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ = c⁻¹ * v₁ r := by rw [← h1]
  have hz₁ := fixedPoint_mergeZeta_eq_one hU₁ hfix₁
  have hz₂ := fixedPoint_mergeZeta_eq_one hU₂ hfix₂
  refine ⟨c, hc, fun k hk a ↦ ?_, hv_eq⟩
  have hk1 : 1 ≤ k := one_le_Icc hk
  set ω := mergePivotWeight p a
  let S₁ := ∑ r : Fin n, mergePrior p (A k) (snocTuple a r) * (v₁ r) ^ ω
  let S₂ := ∑ r : Fin n, mergePrior p (A k) (snocTuple a r) * (v₂ r) ^ ω
  have h1 : U₁ k a * S₁ = 1 := by
    dsimp only [S₁, ω]; rw [← mergeZeta_eq_mul_sum hk1]; exact hz₁ k hk a
  have h2 : U₂ k a * S₂ = 1 := by
    dsimp only [S₂, ω]; rw [← mergeZeta_eq_mul_sum hk1]; exact hz₂ k hk a
  have hS₂ : S₂ = (c⁻¹) ^ ω * S₁ := by
    dsimp only [S₁, S₂]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hv_eq r, Real.mul_rpow (inv_pos.mpr hc).le (hv₁ r).le]; ring
  have hS₁_ne : S₁ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h1; norm_num at h1
  have hU_rel : U₂ k a * (c⁻¹) ^ ω = U₁ k a :=
    mul_right_cancel₀ hS₁_ne (by calc
      U₂ k a * (c⁻¹) ^ ω * S₁ = U₂ k a * ((c⁻¹) ^ ω * S₁) := by ring
      _ = U₂ k a * S₂ := by rw [← hS₂]
      _ = 1 := h2
      _ = U₁ k a * S₁ := h1.symm)
  calc U₂ k a = U₂ k a * ((c⁻¹ * c) ^ ω) := by rw [inv_mul_cancel₀ hc.ne', Real.one_rpow, mul_one]
    _ = (U₂ k a * (c⁻¹) ^ ω) * c ^ ω := by rw [Real.mul_rpow (inv_pos.mpr hc).le hc.le]; ring
    _ = c ^ ω * U₁ k a := by rw [hU_rel]; ring

/-- Iterating `sinkhornMergeStep` preserves strict positivity for all `t`, and yields symmetric
`U^{(k)}`, normalized `ζ^{(k)}(U_{t+1}, v_t) = 1`, and exact stationarity
`ξ(U_{t+1}, v_{t+1}) = p` at every iterate `t + 1`. -/
theorem sinkhornMergeStep_iterate_pos_and_xi {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A : LayeredTensor n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k)
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    {U₀ : (k : ℕ) → CubicalTensor (k - 1) n} {v₀ : Fin n → ℝ}
    (hU₀ : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U₀ k)) (hv₀ : ∀ r : Fin n, 0 < v₀ r) :
    let step := sinkhornMergeStep K n lam p A
    (∀ t : ℕ, (∀ k ∈ Finset.Icc 2 K, IsPosTensor ((step^[t] (U₀, v₀)).1 k)) ∧
      (∀ r : Fin n, 0 < (step^[t] (U₀, v₀)).2 r)) ∧
    ∀ t : ℕ,
      (∀ k ∈ Finset.Icc 2 K, IsSymmetricTensor ((step^[t + 1] (U₀, v₀)).1 k)) ∧
      (∀ k ∈ Finset.Icc 2 K, ∀ a : Fin (k - 1) → Fin n,
        mergeZeta k n p (A k) ((step^[t + 1] (U₀, v₀)).1 k) ((step^[t] (U₀, v₀)).2) a = 1) ∧
      mergeXi K n lam p A ((step^[t + 1] (U₀, v₀)).1) ((step^[t + 1] (U₀, v₀)).2) = p := by
  intro step
  have hpos : ∀ t : ℕ, (∀ k ∈ Icc 2 K, IsPosTensor ((step^[t] (U₀, v₀)).1 k)) ∧
      ∀ r : Fin n, 0 < (step^[t] (U₀, v₀)).2 r := fun t ↦ by
    induction t with
    | zero => exact ⟨hU₀, hv₀⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hs := sinkhornMergeStep_pos_symm_zeta_xi hp hlam hA hFeas ih.1 ih.2
      exact ⟨fun k hk ↦ (hs.1 k hk).1, hs.2.1⟩
  refine ⟨hpos, fun t ↦ ?_⟩
  have hs := sinkhornMergeStep_pos_symm_zeta_xi hp hlam hA hFeas (hpos t).1 (hpos t).2
  rw [Function.iterate_succ_apply']
  exact ⟨fun k hk ↦ (hs.1 k hk).2, hs.2.2.1, hs.2.2.2⟩

/-! ### Private Elementary Convexity, Sublevel, and Linear-Lift Lemmas -/

private lemma exp_convex_lower (a b : ℝ) :
    Real.exp a * (b - a) ≤ Real.exp b - Real.exp a := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b - a)) (Real.exp_pos a).le
  rw [← Real.exp_add, add_sub_cancel] at h; linarith

private lemma exp_strong_convex_lower {m a b : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
    Real.exp a * (b - a) + Real.exp m / 2 * (b - a) ^ 2 ≤ Real.exp b - Real.exp a := by
  let ψ : ℝ → ℝ := fun u ↦ Real.exp u - Real.exp m * u
  have hψ_d (u : ℝ) : HasDerivAt ψ (Real.exp u - Real.exp m) u := by
    simpa [ψ] using (Real.hasDerivAt_exp u).fun_sub ((hasDerivAt_id u).const_mul (Real.exp m))
  have hψ_mono : MonotoneOn ψ (Set.Ici m) := monotoneOn_of_deriv_nonneg (convex_Ici m)
    (fun u _ ↦ (hψ_d u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hψ_d u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
      rw [(hψ_d u).deriv]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset hu))
  let φ : ℝ → ℝ := fun u ↦
    Real.exp u - Real.exp a - Real.exp a * (u - a) - Real.exp m / 2 * (u - a) ^ 2
  have hφ_d (u : ℝ) : HasDerivAt φ (Real.exp u - Real.exp a - Real.exp m * (u - a)) u := by
    have h1 := (Real.hasDerivAt_exp u).sub_const (Real.exp a)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp a * (x - a)) (Real.exp a) u := by
      simpa using ((hasDerivAt_id u).sub_const a).const_mul (Real.exp a)
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp m / 2 * (x - a) ^ 2) (Real.exp m * (u - a)) u := by
      have hp : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) (2 * (u - a)) u := by
        simpa using ((hasDerivAt_id u).sub_const a).fun_pow 2
      convert hp.const_mul (Real.exp m / 2) using 1
      ring
    exact (h1.sub h2).sub h3
  have hφa : φ a = 0 := by simp [φ]
  have hφb : 0 ≤ φ b := by
    rcases le_total a b with hab | hba
    · have hmono : MonotoneOn φ (Set.Ici a) := monotoneOn_of_deriv_nonneg (convex_Ici a)
        (fun u _ ↦ (hφ_d u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφ_d u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [(hφ_d u).deriv]; have hua : a ≤ u := interior_subset hu
          have hle := hψ_mono ha (ha.trans hua) hua; dsimp only [ψ] at hle; linarith
      rw [← hφa]; exact hmono le_rfl hab hab
    · have hanti : AntitoneOn φ (Set.Icc m a) := antitoneOn_of_deriv_nonpos (convex_Icc m a)
        (fun u _ ↦ (hφ_d u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφ_d u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
          rw [(hφ_d u).deriv]
          have hle := hψ_mono (interior_subset hu).1 ha (interior_subset hu).2
          dsimp only [ψ] at hle; linarith
      rw [← hφa]; exact hanti ⟨hb, hba⟩ ⟨ha, le_rfl⟩ hba
  dsimp only [φ] at hφb; linarith

private lemma exp_lipschitz_le {M a b : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp b - Real.exp a| ≤ Real.exp M * |b - a| := by
  let η : ℝ → ℝ := fun u ↦ Real.exp M * u - Real.exp u
  have hη_d (u : ℝ) : HasDerivAt η (Real.exp M - Real.exp u) u := by
    simpa [η] using ((hasDerivAt_id u).const_mul (Real.exp M)).fun_sub (Real.hasDerivAt_exp u)
  have hη_mono : MonotoneOn η (Set.Iic M) := monotoneOn_of_deriv_nonneg (convex_Iic M)
    (fun u _ ↦ (hη_d u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hη_d u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
      rw [(hη_d u).deriv]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset hu))
  rcases le_total a b with hab | hba
  · have hle := hη_mono ha hb hab; dsimp only [η] at hle
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]; linarith
  · have hle := hη_mono hb ha hba; dsimp only [η] at hle
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonpos (sub_nonpos.mpr hba)]; linarith

private lemma exp_sub_one_sub_bounds {d M : ℝ} (hM : 0 ≤ M) (hd : Real.exp d - 1 - d ≤ M) :
    -1 - M ≤ d ∧ d ≤ 1 + 4 * M := by
  refine ⟨by linarith [Real.exp_pos d], ?_⟩
  rcases le_total d 1 with hd1 | hd1
  · linarith
  · have hexp : 1 + d / 2 ≤ Real.exp (d / 2) := by linarith [Real.add_one_le_exp (d / 2)]
    have hsq : (1 + d / 2) ^ 2 ≤ Real.exp d := by
      calc (1 + d / 2) ^ 2 ≤ (Real.exp (d / 2)) ^ 2 := by nlinarith
        _ = Real.exp (d / 2 + d / 2) := by rw [sq, ← Real.exp_add]
        _ = Real.exp d := by ring_nf
    have hdsq : d ^ 2 ≤ 4 * M := by nlinarith
    nlinarith

private lemma dual_sublevel_bounds {ι : Type*} [Fintype ι] [Nonempty ι]
    {w m0 : ι → ℝ} (hw : ∀ e, 0 < w e) (hm0 : ∀ e, 0 < m0 e) (B : ℝ) :
    ∃ t_min t_max : ℝ, ∀ t : ι → ℝ,
      (∑ e : ι, (w e * Real.exp (t e) - m0 e * t e)) ≤ B →
      ∀ e : ι, t_min ≤ t e ∧ t e ≤ t_max := by
  let u₀ : ι → ℝ := fun e ↦ Real.log (m0 e / w e)
  have hu₀ (e : ι) : w e * Real.exp (u₀ e) = m0 e := by
    rw [Real.exp_log (div_pos (hm0 e) (hw e)), mul_div_cancel₀ _ (hw e).ne']
  have hterm (t : ι → ℝ) (e : ι) :
      w e * Real.exp (t e) - m0 e * t e - (m0 e - m0 e * u₀ e) =
        m0 e * (Real.exp (t e - u₀ e) - 1 - (t e - u₀ e)) := by
    have hexp : w e * Real.exp (t e) = m0 e * Real.exp (t e - u₀ e) := by
      calc w e * Real.exp (t e) = w e * Real.exp (u₀ e + (t e - u₀ e)) := by ring_nf
        _ = w e * Real.exp (u₀ e) * Real.exp (t e - u₀ e) := by rw [Real.exp_add]; ring
        _ = m0 e * Real.exp (t e - u₀ e) := by rw [hu₀ e]
    linarith
  have hge (t : ι → ℝ) (e : ι) : 0 ≤ m0 e * (Real.exp (t e - u₀ e) - 1 - (t e - u₀ e)) :=
    mul_nonneg (hm0 e).le (by linarith [Real.add_one_le_exp (t e - u₀ e)])
  let cmin : ℝ := ∑ e : ι, (m0 e - m0 e * u₀ e)
  let D : ℝ := max 0 (B - cmin)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun e ↦ u₀ e - 1 - D / m0 e),
    Finset.univ.sup' Finset.univ_nonempty (fun e ↦ u₀ e + 1 + 4 * (D / m0 e)), fun t ht e ↦ ?_⟩
  have hsum_le : ∑ e' : ι, m0 e' * (Real.exp (t e' - u₀ e') - 1 - (t e' - u₀ e')) ≤ D := by
    have hdiff : ∑ e' : ι, m0 e' * (Real.exp (t e' - u₀ e') - 1 - (t e' - u₀ e')) =
        (∑ e' : ι, (w e' * Real.exp (t e') - m0 e' * t e')) - cmin := by
      dsimp only [cmin]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e' _ ↦ (hterm t e').symm
    rw [hdiff]; exact le_trans (sub_le_sub_right ht cmin) (le_max_right _ _)
  have hsingle := le_trans (Finset.single_le_sum (fun e' _ ↦ hge t e') (Finset.mem_univ e)) hsum_le
  have hb := exp_sub_one_sub_bounds (div_nonneg (le_max_left _ _) (hm0 e).le)
    ((le_div_iff₀ (hm0 e)).mpr (by linarith))
  exact ⟨le_trans (Finset.inf'_le (f := fun e' ↦ u₀ e' - 1 - D / m0 e') (Finset.mem_univ e))
      (by linarith [hb.1]),
    le_trans (by linarith [hb.2])
      (Finset.le_sup' (f := fun e' ↦ u₀ e' + 1 + 4 * (D / m0 e')) (Finset.mem_univ e))⟩

private lemma dual_convex_sub {ι : Type*} [Fintype ι] {w m0 : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    (t s : ι → ℝ) :
    ∑ e : ι, (w e * Real.exp (t e) - m0 e) * (s e - t e) ≤
      (∑ e : ι, (w e * Real.exp (s e) - m0 e * s e)) -
        (∑ e : ι, (w e * Real.exp (t e) - m0 e * t e)) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  linarith [mul_le_mul_of_nonneg_left (exp_convex_lower (t e) (s e)) (hw e)]

private lemma dual_strong_convex_sub {ι : Type*} [Fintype ι] {w m0 : ι → ℝ}
    {w_min t_min : ℝ} (hw : ∀ e, w_min ≤ w e) (hw_min : 0 ≤ w_min)
    {t s : ι → ℝ} (ht : ∀ e, t_min ≤ t e) (hs : ∀ e, t_min ≤ s e) :
    (∑ e : ι, (w e * Real.exp (t e) - m0 e) * (s e - t e)) +
      (w_min * Real.exp t_min / 2) * ∑ e : ι, (s e - t e) ^ 2 ≤
      (∑ e : ι, (w e * Real.exp (s e) - m0 e * s e)) -
        (∑ e : ι, (w e * Real.exp (t e) - m0 e * t e)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (exp_strong_convex_lower (ht e) (hs e))
    (hw_min.trans (hw e))
  have hnonneg : 0 ≤ Real.exp t_min / 2 * (s e - t e) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_right (hw e) hnonneg
  linarith

private lemma exists_linear_lift_bound {α β ι : Type*} [Fintype α] [Finite β] [Fintype ι]
    (L : ((α → ℝ) × (β → ℝ)) →ₗ[ℝ] (ι → ℝ)) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ v ∈ LinearMap.range L,
      ∃ yz : (α → ℝ) × (β → ℝ), L yz = v ∧
        ∑ a : α, (yz.1 a) ^ 2 ≤ C_L * ∑ e : ι, (v e) ^ 2 := by
  have : Fintype β := Fintype.ofFinite β
  let L_clm := L.rangeRestrict.toContinuousLinearMap
  have hrange : (L_clm : ((α → ℝ) × (β → ℝ)) →ₗ[ℝ] LinearMap.range L).range = ⊤ :=
    LinearMap.range_eq_top.mpr fun y ↦ let ⟨x, hx⟩ := L.surjective_rangeRestrict y
      ⟨x, by simpa [L_clm, LinearMap.coe_toContinuousLinearMap'] using hx⟩
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective L_clm hrange
  refine ⟨(Fintype.card α : ℝ) * ‖R‖ ^ 2, by positivity, fun v hv ↦ ?_⟩
  let yz := R ⟨v, hv⟩
  have hnorm_v : ‖v‖ ^ 2 ≤ ∑ e : ι, (v e) ^ 2 := by
    have hv_le : ‖v‖ ≤ Real.sqrt (∑ e : ι, (v e) ^ 2) := (pi_norm_le_iff_of_nonneg
      (Real.sqrt_nonneg _)).mpr fun e ↦ by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun e' _ ↦ sq_nonneg (v e')) (Finset.mem_univ e))
    calc ‖v‖ ^ 2 ≤ (Real.sqrt (∑ e : ι, (v e) ^ 2)) ^ 2 := by nlinarith [norm_nonneg v]
      _ = ∑ e : ι, (v e) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun e _ ↦ sq_nonneg (v e))
  have hnorm_yz : ‖yz‖ ≤ ‖R‖ * ‖v‖ := by simpa [yz] using R.le_opNorm ⟨v, hv⟩
  have hterm (a : α) : (yz.1 a) ^ 2 ≤ ‖R‖ ^ 2 * ∑ e : ι, (v e) ^ 2 := by
    have ha : |yz.1 a| ≤ ‖R‖ * ‖v‖ := le_trans
      ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm yz.1 a).trans (le_max_left _ _)))
      hnorm_yz
    calc (yz.1 a) ^ 2 = |yz.1 a| ^ 2 := (sq_abs _).symm
      _ ≤ (‖R‖ * ‖v‖) ^ 2 := by nlinarith [abs_nonneg (yz.1 a)]
      _ = ‖R‖ ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ ‖R‖ ^ 2 * ∑ e : ι, (v e) ^ 2 := mul_le_mul_of_nonneg_left hnorm_v (sq_nonneg _)
  refine ⟨yz, ?_, (Finset.sum_le_sum fun a _ ↦ hterm a).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring)⟩
  have h1 : L_clm yz = ⟨v, hv⟩ := DFunLike.congr_fun hR ⟨v, hv⟩
  have h2 : L yz = (L_clm yz).1 := by simp [L_clm, LinearMap.coe_toContinuousLinearMap']
  exact h2.trans (congrArg Subtype.val h1)

/-! ### Private Dual Coordinate-Ascent Linear Convergence Helpers -/

private lemma dual_inner_grad_eq {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A M₀ : LayeredTensor n} (hA : ∀ k ∈ Icc 2 K, IsNonnegTensor (A k))
    (hM₀ : M₀ ∈ NonuniformMergeFeasible K n lam p A)
    (y y' : MergeLayerIdx K n → ℝ) (z z' : Fin n → ℝ) :
    let E := {e : MergeLayerIdx K n × Fin n // 0 < A e.1.1.1 (snocTuple e.1.2 e.2)}
    let w : E → ℝ := fun e ↦
      lam e.1.1.1.1 * mergePrior p (A e.1.1.1.1) (snocTuple e.1.1.2 e.1.2)
    let m0 : E → ℝ := fun e ↦ lam e.1.1.1.1 * M₀ e.1.1.1.1 (snocTuple e.1.1.2 e.1.2)
    let L : (MergeLayerIdx K n → ℝ) × (Fin n → ℝ) → E → ℝ :=
      fun yz e ↦ yz.1 e.1.1 + mergePivotWeight p e.1.1.2 * yz.2 e.1.2
    let U : (k : ℕ) → CubicalTensor (k - 1) n := fun k a ↦
      if hk : k ∈ Icc 2 K then Real.exp (y ⟨⟨k, hk⟩, a⟩) else 1
    let v : Fin n → ℝ := fun r ↦ Real.exp (z r)
    ∑ e : E, (w e * Real.exp (L (y, z) e) - m0 e) * L (y', z') e =
      (∑ idx : MergeLayerIdx K n,
        lam idx.1.1 * (mergeZeta idx.1.1 n p (A idx.1.1) (U idx.1.1) v idx.2 - 1) * y' idx) +
      ∑ r : Fin n, (mergeXi K n lam p A U v r - p r) * z' r := by
  intro E w m0 L U v
  rcases mem_nonuniformMergeFeasible_iff.mp hM₀ with ⟨hAdm, hSupp, _⟩
  rcases mem_nonuniformMergeAdmissible_iff.mp hAdm with ⟨hStoch, hStep⟩
  have hM_term (idx : MergeLayerIdx K n) (r : Fin n) :
      lam idx.1.1 * mergePrior p (A idx.1.1) (snocTuple idx.2 r) *
        Real.exp (y idx + mergePivotWeight p idx.2 * z r) =
      lam idx.1.1 *
        mergePowScale (mergePrior p (A idx.1.1)) p (U idx.1.1) v (snocTuple idx.2 r) := by
    rw [mergePowScale_snoc' (one_le_Icc idx.1.2), Real.exp_add,
      Real.rpow_def_of_pos (Real.exp_pos (z r)), Real.log_exp]
    simp only [U, idx.1.2, ↓reduceDIte]; ring_nf
  let Ffull : MergeLayerIdx K n × Fin n → ℝ := fun pr ↦
    (lam pr.1.1.1 * mergePowScale (mergePrior p (A pr.1.1.1)) p (U pr.1.1.1) v
        (snocTuple pr.1.2 pr.2) - lam pr.1.1.1 * M₀ pr.1.1.1 (snocTuple pr.1.2 pr.2)) *
      (y' pr.1 + mergePivotWeight p pr.1.2 * z' pr.2)
  have h1 : ∑ e : E, (w e * Real.exp (L (y, z) e) - m0 e) * L (y', z') e =
      ∑ pr : MergeLayerIdx K n × Fin n, Ffull pr := by
    classical
    have hsub : ∑ e : E, Ffull e.1 = ∑ pr : MergeLayerIdx K n × Fin n, Ffull pr := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun p' : MergeLayerIdx K n × Fin n ↦
          0 < A p'.1.1.1 (snocTuple p'.1.2 p'.2)) (fun _ ↦ by simp)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun pr _ hpr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hpr
      have hA0 : A pr.1.1.1 (snocTuple pr.1.2 pr.2) = 0 :=
        le_antisymm hpr (isNonnegTensor_iff.mp (hA pr.1.1.1 pr.1.1.2) _)
      have hM0 := supportSubset_iff.mp (hSupp pr.1.1.1 pr.1.1.2) _ hA0
      dsimp only [Ffull]
      rw [mergePowScale_snoc' (one_le_Icc pr.1.1.2), mergePrior_snoc' (one_le_Icc pr.1.1.2),
        hA0, hM0]; ring
    rw [← hsub]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp only [Ffull, w, m0, L]; rw [hM_term e.1.1 e.1.2]
  rw [h1]
  have hsplit : ∑ pr : MergeLayerIdx K n × Fin n, Ffull pr =
      (∑ pr : MergeLayerIdx K n × Fin n,
        (lam pr.1.1.1 * mergePowScale (mergePrior p (A pr.1.1.1)) p
            (U pr.1.1.1) v (snocTuple pr.1.2 pr.2) -
          lam pr.1.1.1 * M₀ pr.1.1.1 (snocTuple pr.1.2 pr.2)) * y' pr.1) +
      ∑ pr : MergeLayerIdx K n × Fin n,
        (lam pr.1.1.1 * mergePowScale (mergePrior p (A pr.1.1.1)) p
            (U pr.1.1.1) v (snocTuple pr.1.2 pr.2) -
          lam pr.1.1.1 * M₀ pr.1.1.1 (snocTuple pr.1.2 pr.2)) *
          (mergePivotWeight p pr.1.2 * z' pr.2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun pr _ ↦ by dsimp only [Ffull]; ring
  rw [hsplit]; congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hZ : ∑ r : Fin n, mergePowScale (mergePrior p (A idx.1.1)) p
        (U idx.1.1) v (snocTuple idx.2 r) =
        mergeZeta idx.1.1 n p (A idx.1.1) (U idx.1.1) v idx.2 := by
      rw [mergeZeta_apply, mergeOutSum_apply]
    have hM1 : ∑ r : Fin n, M₀ idx.1.1 (snocTuple idx.2 r) = 1 := by
      rw [← mergeOutSum_apply]
      exact (isOutputStochasticMerge_iff.mp (hStoch idx.1.1 idx.1.2)).2.2 idx.2
    rw [hZ, hM1]; ring
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrew : ∑ idx : MergeLayerIdx K n,
        (lam idx.1.1 * mergePowScale (mergePrior p (A idx.1.1)) p
            (U idx.1.1) v (snocTuple idx.2 r) -
          lam idx.1.1 * M₀ idx.1.1 (snocTuple idx.2 r)) *
          (mergePivotWeight p idx.2 * z' r) =
        ((∑ idx : MergeLayerIdx K n, lam idx.1.1 * (mergePivotWeight p idx.2 *
            mergePowScale (mergePrior p (A idx.1.1)) p (U idx.1.1) v (snocTuple idx.2 r))) -
        (∑ idx : MergeLayerIdx K n,
          lam idx.1.1 * (mergePivotWeight p idx.2 * M₀ idx.1.1 (snocTuple idx.2 r)))) * z' r := by
      rw [sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]; congr 1; congr 1
    · rw [sum_mergeLayerIdx (fun k a ↦ lam k * (mergePivotWeight p a *
        mergePowScale (mergePrior p (A k)) p (U k) v (snocTuple a r))), mergeXi_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, mergeStep_apply]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [mergePivotWeight_apply]
    · rw [sum_mergeLayerIdx (fun k a ↦ lam k * (mergePivotWeight p a * M₀ k (snocTuple a r)))]
      have hns := congrFun hStep r; rw [nonuniformMergeStep_apply] at hns; rw [← hns]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, mergeStep_apply]
      congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [mergePivotWeight_apply]

private lemma gradY_sq_sum_le {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A : LayeredTensor n} (hA : ∀ k ∈ Icc 2 K, IsNonnegTensor (A k))
    (y₂ : MergeLayerIdx K n → ℝ) (z₁ z₂ : Fin n → ℝ)
    {w_max t_max : ℝ} (hw_max_nn : 0 ≤ w_max)
    (U₂ : (k : ℕ) → CubicalTensor (k - 1) n)
    (hU₂_eq : ∀ idx : MergeLayerIdx K n, U₂ idx.1.1 idx.2 = Real.exp (y₂ idx))
    (hzeta₁ : ∀ idx : MergeLayerIdx K n,
      mergeZeta idx.1.1 n p (A idx.1.1) (U₂ idx.1.1) (fun r ↦ Real.exp (z₁ r)) idx.2 = 1) :
    let E := {e : MergeLayerIdx K n × Fin n // 0 < A e.1.1.1 (snocTuple e.1.2 e.2)}
    let w : E → ℝ := fun e ↦
      lam e.1.1.1.1 * mergePrior p (A e.1.1.1.1) (snocTuple e.1.1.2 e.1.2)
    let L : (MergeLayerIdx K n → ℝ) × (Fin n → ℝ) → E → ℝ :=
      fun yz e ↦ yz.1 e.1.1 + mergePivotWeight p e.1.1.2 * yz.2 e.1.2
    (∀ e : E, 0 ≤ w e ∧ w e ≤ w_max) →
    (∀ e : E, L (y₂, z₁) e ≤ t_max ∧ L (y₂, z₂) e ≤ t_max) →
    ∑ idx : MergeLayerIdx K n,
        (lam idx.1.1 *
          (mergeZeta idx.1.1 n p (A idx.1.1) (U₂ idx.1.1) (fun r ↦ Real.exp (z₂ r)) idx.2 - 1)) ^ 2
      ≤ (n : ℝ) * (w_max * Real.exp t_max) ^ 2 *
          ∑ e : E, (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2 := by
  classical
  intro E w L hw_bnd ht_bnd
  have hterm_eq (idx : MergeLayerIdx K n) (z : Fin n → ℝ) (r : Fin n) :
      lam idx.1.1 * mergePowScale (mergePrior p (A idx.1.1)) p (U₂ idx.1.1)
          (fun r' ↦ Real.exp (z r')) (snocTuple idx.2 r) =
      lam idx.1.1 * mergePrior p (A idx.1.1) (snocTuple idx.2 r) *
        Real.exp (y₂ idx + mergePivotWeight p idx.2 * z r) := by
    rw [mergePowScale_snoc' (one_le_Icc idx.1.2), hU₂_eq idx, Real.exp_add,
      Real.rpow_def_of_pos (Real.exp_pos (z r)), Real.log_exp]; ring_nf
  have hgy_eq (idx : MergeLayerIdx K n) :
      lam idx.1.1 *
        (mergeZeta idx.1.1 n p (A idx.1.1) (U₂ idx.1.1) (fun r ↦ Real.exp (z₂ r)) idx.2 - 1) =
      ∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = idx),
        w e * (Real.exp (L (y₂, z₂) e) - Real.exp (L (y₂, z₁) e)) := by
    rw [← hzeta₁ idx, mul_sub]
    simp only [mergeZeta_apply, mergeOutSum_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    have hdiff_r (r : Fin n) :
        lam idx.1.1 * mergePowScale (mergePrior p (A idx.1.1)) p (U₂ idx.1.1)
            (fun r' ↦ Real.exp (z₂ r')) (snocTuple idx.2 r) -
        lam idx.1.1 * mergePowScale (mergePrior p (A idx.1.1)) p (U₂ idx.1.1)
            (fun r' ↦ Real.exp (z₁ r')) (snocTuple idx.2 r) =
        lam idx.1.1 * mergePrior p (A idx.1.1) (snocTuple idx.2 r) *
          (Real.exp (y₂ idx + mergePivotWeight p idx.2 * z₂ r) -
            Real.exp (y₂ idx + mergePivotWeight p idx.2 * z₁ r)) := by
      rw [hterm_eq idx z₂ r, hterm_eq idx z₁ r]; ring
    simp_rw [hdiff_r]
    let S_r := Finset.univ.filter (fun r : Fin n ↦ 0 < A idx.1.1 (snocTuple idx.2 r))
    have hsub :
        ∑ r ∈ S_r, lam idx.1.1 * mergePrior p (A idx.1.1) (snocTuple idx.2 r) *
            (Real.exp (y₂ idx + mergePivotWeight p idx.2 * z₂ r) -
              Real.exp (y₂ idx + mergePivotWeight p idx.2 * z₁ r)) =
        ∑ r : Fin n, lam idx.1.1 * mergePrior p (A idx.1.1) (snocTuple idx.2 r) *
            (Real.exp (y₂ idx + mergePivotWeight p idx.2 * z₂ r) -
              Real.exp (y₂ idx + mergePivotWeight p idx.2 * z₁ r)) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
      simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      have hA0 : A idx.1.1 (snocTuple idx.2 r) = 0 :=
        le_antisymm hr (isNonnegTensor_iff.mp (hA idx.1.1 idx.1.2) _)
      rw [mergePrior_snoc' (one_le_Icc idx.1.2), hA0, mul_zero, mul_zero, zero_mul]
    rw [← hsub]; symm
    refine Finset.sum_bij (fun (e : E) _ ↦ e.1.2)
      (fun e he ↦ by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp he).2 ▸ e.2⟩)
      (fun e₁ he₁ e₂ he₂ h12 ↦ Subtype.ext (Prod.ext
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) h12))
      (fun r hr ↦ ⟨⟨(idx, r), (Finset.mem_filter.mp hr).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun e he ↦ by dsimp only [w, L]; rw [(Finset.mem_filter.mp he).2])
  have hcard (idx : MergeLayerIdx K n) : #(Finset.univ.filter fun e : E ↦ e.1.1 = idx) ≤ n :=
    (Finset.card_le_card_of_injOn (fun e : E ↦ e.1.2)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) fun e₁ he₁ e₂ he₂ h12 ↦
      Subtype.ext (Prod.ext ((Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2.trans
        (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2.symm) h12)).trans_eq (Finset.card_fin n)
  have hterm_sq (idx : MergeLayerIdx K n) :
      (lam idx.1.1 * (mergeZeta idx.1.1 n p (A idx.1.1) (U₂ idx.1.1)
          (fun r ↦ Real.exp (z₂ r)) idx.2 - 1)) ^ 2 ≤
        (n : ℝ) * (w_max * Real.exp t_max) ^ 2 *
          ∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = idx),
            (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2 := by
    rw [hgy_eq idx]
    let F_idx := Finset.univ.filter (fun e : E ↦ e.1.1 = idx)
    have hpt (e : E) : (w e * (Real.exp (L (y₂, z₂) e) - Real.exp (L (y₂, z₁) e))) ^ 2 ≤
          (w_max * Real.exp t_max) ^ 2 * (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2 := by
      have habs : |w e * (Real.exp (L (y₂, z₂) e) - Real.exp (L (y₂, z₁) e))| ≤
          w_max * Real.exp t_max * |L (y₂, z₂) e - L (y₂, z₁) e| := by
        rw [abs_mul, abs_of_nonneg (hw_bnd e).1]; conv_rhs => rw [mul_assoc]
        exact mul_le_mul (hw_bnd e).2 (exp_lipschitz_le (ht_bnd e).1 (ht_bnd e).2)
          (abs_nonneg _) hw_max_nn
      calc (w e * (Real.exp (L (y₂, z₂) e) - Real.exp (L (y₂, z₁) e))) ^ 2
          = |w e * (Real.exp (L (y₂, z₂) e) - Real.exp (L (y₂, z₁) e))| ^ 2 := (sq_abs _).symm
        _ ≤ (w_max * Real.exp t_max * |L (y₂, z₂) e - L (y₂, z₁) e|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (w_max * Real.exp t_max) ^ 2 * (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2 := by
          rw [mul_pow, sq_abs]
    calc (∑ e ∈ F_idx, w e * (Real.exp (L (y₂, z₂) e) - Real.exp (L (y₂, z₁) e))) ^ 2
        ≤ (F_idx.card : ℝ) * ∑ e ∈ F_idx,
            (w e * (Real.exp (L (y₂, z₂) e) - Real.exp (L (y₂, z₁) e))) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ (n : ℝ) * ∑ e ∈ F_idx,
            ((w_max * Real.exp t_max) ^ 2 * (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2) :=
          mul_le_mul (Nat.cast_le.mpr (hcard idx)) (Finset.sum_le_sum fun e _ ↦ hpt e)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
      _ = (n : ℝ) * (w_max * Real.exp t_max) ^ 2 *
            ∑ e ∈ F_idx, (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2 := by rw [← Finset.mul_sum]; ring
  calc ∑ idx : MergeLayerIdx K n, (lam idx.1.1 * (mergeZeta idx.1.1 n p (A idx.1.1) (U₂ idx.1.1)
          (fun r ↦ Real.exp (z₂ r)) idx.2 - 1)) ^ 2
      ≤ ∑ idx : MergeLayerIdx K n, (n : ℝ) * (w_max * Real.exp t_max) ^ 2 *
          ∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.1 = idx), (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2 :=
        Finset.sum_le_sum fun idx _ ↦ hterm_sq idx
    _ = (n : ℝ) * (w_max * Real.exp t_max) ^ 2 * ∑ e : E, (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise (Finset.univ : Finset E) (fun e ↦ e.1.1)
          (fun e ↦ (L (y₂, z₂) e - L (y₂, z₁) e) ^ 2)]

/-! ### Proposition (`prop:bregman-merge-convergence`): Global Linear Convergence -/

private noncomputable def mergeSnocEquiv {k n : ℕ} (hk : 1 ≤ k) :
    ((Fin (k - 1) → Fin n) × Fin n) ≃ (Fin k → Fin n) :=
  ⟨fun ar ↦ snocTuple ar.1 ar.2, fun j ↦ (initTuple hk j, j ⟨k - 1, by omega⟩),
   fun ar ↦ Prod.ext (init_snoc' hk ar.1 ar.2) (snoc_last' hk ar.1 ar.2), snoc_init' hk⟩

/-- Global linear convergence of Algorithm 2 (`prop:bregman-merge-convergence`,
`alg:sinkhorn-merge-nonuniform`, `main.tex:1057-1190`) under a Slater relative-interior family
`M₀ ∈ NonuniformMergeFeasible K n lam p A` with `HasSameSupport (M₀ k) (A k)`. -/
theorem mergeSinkhorn_linear_convergence {K n : ℕ} (hK : 2 ≤ K) {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 < lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hSlater : ∃ M₀ ∈ NonuniformMergeFeasible K n lam p A,
      ∀ k ∈ Finset.Icc 2 K, HasSameSupport (M₀ k) (A k))
    {U₀ : (k : ℕ) → CubicalTensor (k - 1) n} {v₀ : Fin n → ℝ}
    (hU₀ : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U₀ k)) (hv₀ : ∀ r : Fin n, 0 < v₀ r) :
    let step := sinkhornMergeStep K n lam p A
    let M_t : ℕ → LayeredTensor n := fun t k ↦
      if k ∈ Finset.Icc 2 K then
        mergePowScale (mergePrior p (A k)) p ((step^[t] (U₀, v₀)).1 k) ((step^[t] (U₀, v₀)).2)
      else 0
    ∃ (MStar : LayeredTensor n) (C ρ : ℝ),
      0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      MStar ∈ NonuniformMergeFeasible K n lam p A ∧
      (∀ M ∈ NonuniformMergeFeasible K n lam p A,
        nonuniformMergeKL K n lam MStar A ≤ nonuniformMergeKL K n lam M A) ∧
      (∀ t : ℕ, (∀ k ∈ Finset.Icc 2 K, IsPosTensor ((step^[t] (U₀, v₀)).1 k)) ∧
        (∀ r : Fin n, 0 < (step^[t] (U₀, v₀)).2 r)) ∧
      (∀ t : ℕ, (∀ k ∈ Finset.Icc 2 K, IsSymmetricTensor ((step^[t + 1] (U₀, v₀)).1 k)) ∧
        (∀ k ∈ Finset.Icc 2 K, ∀ a : Fin (k - 1) → Fin n,
          mergeZeta k n p (A k) ((step^[t + 1] (U₀, v₀)).1 k) ((step^[t] (U₀, v₀)).2) a = 1) ∧
        mergeXi K n lam p A ((step^[t + 1] (U₀, v₀)).1) ((step^[t + 1] (U₀, v₀)).2) = p) ∧
      (∀ t : ℕ, ∑ k ∈ Finset.Icc 2 K, ∑ j : Fin k → Fin n,
        |M_t t k j - MStar k j| ≤ C * ρ ^ t) ∧
      Filter.Tendsto M_t Filter.atTop (nhds MStar) := by
  classical
  intro step M_t
  rcases hSlater with ⟨M₀, hM₀_feas, hM₀_supp⟩
  have hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty := ⟨M₀, hM₀_feas⟩
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hp_sum := (mem_posProbSimplex_iff.mp hp).1.2
  have hn : 0 < n := by
    by_contra hn0; have hn' : n = 0 := by omega
    subst hn'; simp at hp_sum
  have hA_nn : ∀ k ∈ Icc 2 K, IsNonnegTensor (A k) := fun k hk ↦ (hA k hk).1
  have hk2 : (2 : ℕ) ∈ Icc 2 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
  obtain ⟨r₀, hr₀⟩ := ctx_exists_pos_of_feasible hA_nn hFeas 2 hk2 (fun _ ↦ ⟨0, hn⟩)
  obtain ⟨UStar, vStar, hUStar, hvStar, hfixStar⟩ :=
    exists_sinkhornMergeStep_fixedPoint hlam hp hA ⟨M₀, hM₀_feas, hM₀_supp⟩
  have hUStar_pos : ∀ k ∈ Icc 2 K, IsPosTensor (UStar k) := fun k hk ↦ (hUStar k hk).1
  let MStar : LayeredTensor n := fun k ↦
    if k ∈ Icc 2 K then mergePowScale (mergePrior p (A k)) p (UStar k) vStar else 0
  obtain ⟨hMStar_feas, hMStar_min, _⟩ :=
    sinkhornMergeStep_fixedPoint_min hlam hp hA hFeas hUStar_pos hvStar hfixStar
  have hzetaStar := fixedPoint_mergeZeta_eq_one hUStar_pos hfixStar
  have hxiStar : mergeXi K n lam p A UStar vStar = p := by
    have hst := (mem_nonuniformMergeAdmissible_iff.mp
      (mem_nonuniformMergeFeasible_iff.mp hMStar_feas).1).2
    ext r; rw [← congrFun hst r, nonuniformMergeStep_apply, mergeXi_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  obtain ⟨hpos_iter, hstep_iter⟩ :=
    sinkhornMergeStep_iterate_pos_and_xi hp (fun k hk ↦ (hlam k hk).le) hA hFeas hU₀ hv₀
  let E := {e : MergeLayerIdx K n × Fin n // 0 < A e.1.1.1 (snocTuple e.1.2 e.2)}
  let e₀ : E := ⟨(⟨⟨2, hk2⟩, fun _ ↦ ⟨0, hn⟩⟩, r₀), hr₀⟩
  have hE_ne : Nonempty E := ⟨e₀⟩
  let w : E → ℝ := fun e ↦
    lam e.1.1.1.1 * mergePrior p (A e.1.1.1.1) (snocTuple e.1.1.2 e.1.2)
  let m0 : E → ℝ := fun e ↦ lam e.1.1.1.1 * M₀ e.1.1.1.1 (snocTuple e.1.1.2 e.1.2)
  let L : ((MergeLayerIdx K n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun yz e ↦ yz.1 e.1.1 + mergePivotWeight p e.1.1.2 * yz.2 e.1.2
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp; ring }
  let g : (E → ℝ) → ℝ := fun u ↦ ∑ e : E, (w e * Real.exp (u e) - m0 e * u e)
  have hw_pos : ∀ e : E, 0 < w e := fun e ↦ by
    dsimp only [w]; rw [mergePrior_snoc' (one_le_Icc e.1.1.1.2)]
    exact mul_pos (hlam _ e.1.1.1.2) (mul_pos (mergePivotWeight_pos' hp_pos _) e.2)
  have hm0_pos : ∀ e : E, 0 < m0 e := fun e ↦ by
    dsimp only [m0]
    have hM₀_nn : 0 ≤ M₀ e.1.1.1.1 (snocTuple e.1.1.2 e.1.2) := isNonnegTensor_iff.mp
      (isOutputStochasticMerge_iff.mp ((mem_nonuniformMergeAdmissible_iff.mp
        (mem_nonuniformMergeFeasible_iff.mp hM₀_feas).1).1 _ e.1.1.1.2)).1 _
    have hM₀_ne : M₀ e.1.1.1.1 (snocTuple e.1.1.2 e.1.2) ≠ 0 :=
      fun h0 ↦ e.2.ne' ((hasSameSupport_iff.mp (hM₀_supp _ e.1.1.1.2) _).mp h0)
    exact mul_pos (hlam _ e.1.1.1.2) (lt_of_le_of_ne hM₀_nn hM₀_ne.symm)
  let w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  let w_max : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hw_min_pos : 0 < w_min := by
    obtain ⟨e_m, _, he_m⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
    rw [show w_min = w e_m from he_m]; exact hw_pos e_m
  have hw_min_le : ∀ e : E, w_min ≤ w e := fun e ↦ Finset.inf'_le w (Finset.mem_univ e)
  have hw_le_max : ∀ e : E, w e ≤ w_max := fun e ↦ Finset.le_sup' w (Finset.mem_univ e)
  have hw_max_nn : 0 ≤ w_max := (hw_pos e₀).le.trans (hw_le_max e₀)
  let y_t : ℕ → MergeLayerIdx K n → ℝ := fun t idx ↦
    Real.log ((step^[t] (U₀, v₀)).1 idx.1.1 idx.2)
  let z_t : ℕ → Fin n → ℝ := fun t r ↦ Real.log ((step^[t] (U₀, v₀)).2 r)
  let yStar : MergeLayerIdx K n → ℝ := fun idx ↦ Real.log (UStar idx.1.1 idx.2)
  let zStar : Fin n → ℝ := fun r ↦ Real.log (vStar r)
  have hL_sub (y₁ y₂ : MergeLayerIdx K n → ℝ) (z₁ z₂ : Fin n → ℝ) (e : E) :
      L (y₁, z₁) e - L (y₂, z₂) e = L (y₁ - y₂, z₁ - z₂) e := by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply]; ring
  have hgrad_at (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ)
      (y : MergeLayerIdx K n → ℝ) (z : Fin n → ℝ)
      (hU_eq : ∀ k (hk : k ∈ Icc 2 K) a, Real.exp (y ⟨⟨k, hk⟩, a⟩) = U k a)
      (hv_eq : ∀ r, Real.exp (z r) = v r) (y' : MergeLayerIdx K n → ℝ) (z' : Fin n → ℝ) :
      ∑ e : E, (w e * Real.exp (L (y, z) e) - m0 e) * L (y', z') e =
        (∑ idx : MergeLayerIdx K n,
          lam idx.1.1 * (mergeZeta idx.1.1 n p (A idx.1.1) (U idx.1.1) v idx.2 - 1) * y' idx) +
        ∑ r : Fin n, (mergeXi K n lam p A U v r - p r) * z' r := by
    let U' : (k : ℕ) → CubicalTensor (k - 1) n := fun k a ↦
      if hk : k ∈ Icc 2 K then Real.exp (y ⟨⟨k, hk⟩, a⟩) else 1
    have hU_k : ∀ k ∈ Icc 2 K, U' k = U k := fun k hk ↦ funext fun a ↦ by
      dsimp only [U']; split_ifs; exact hU_eq k hk a
    have hv' : (fun r ↦ Real.exp (z r)) = v := funext hv_eq
    have hdig := dual_inner_grad_eq hA_nn hM₀_feas y y' z z'; dsimp only at hdig
    change ∑ e : E, (w e * Real.exp (L (y, z) e) - m0 e) * L (y', z') e =
      (∑ idx : MergeLayerIdx K n, lam idx.1.1 * (mergeZeta idx.1.1 n p (A idx.1.1) (U' idx.1.1)
          (fun r ↦ Real.exp (z r)) idx.2 - 1) * y' idx) +
      ∑ r : Fin n, (mergeXi K n lam p A U' (fun r' ↦ Real.exp (z r')) r - p r) * z' r at hdig
    rw [hdig]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun idx _ ↦ by rw [hU_k idx.1.1 idx.1.2, hv'])
      (Finset.sum_congr rfl fun r _ ↦ by
        rw [mergeXi_apply, mergeXi_apply]
        congr 2; exact Finset.sum_congr rfl fun k hk ↦ by rw [hU_k k hk, hv'])
  have hy_exp (t k : ℕ) (hk : k ∈ Icc 2 K) (a : Fin (k - 1) → Fin n) :
      Real.exp (y_t t ⟨⟨k, hk⟩, a⟩) = (step^[t] (U₀, v₀)).1 k a :=
    Real.exp_log (isPosTensor_iff.mp ((hpos_iter t).1 k hk) a)
  have hz_exp (t : ℕ) (r : Fin n) : Real.exp (z_t t r) = (step^[t] (U₀, v₀)).2 r :=
    Real.exp_log ((hpos_iter t).2 r)
  have hyStar_exp (k : ℕ) (hk : k ∈ Icc 2 K) (a : Fin (k - 1) → Fin n) :
      Real.exp (yStar ⟨⟨k, hk⟩, a⟩) = UStar k a :=
    Real.exp_log (isPosTensor_iff.mp (hUStar_pos k hk) a)
  have hzStar_exp (r : Fin n) : Real.exp (zStar r) = vStar r := Real.exp_log (hvStar r)
  have hgrad_star (y' : MergeLayerIdx K n → ℝ) (z' : Fin n → ℝ) :
      ∑ e : E, (w e * Real.exp (L (yStar, zStar) e) - m0 e) * L (y', z') e = 0 := by
    rw [hgrad_at UStar vStar yStar zStar hyStar_exp hzStar_exp y' z', hxiStar,
      Finset.sum_eq_zero fun idx _ ↦ by rw [hzetaStar idx.1.1 idx.1.2 idx.2]; ring]; simp
  have hgrad_mid (t : ℕ) (y' : MergeLayerIdx K n → ℝ) :
      ∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t t) e) - m0 e) * L (y', 0) e = 0 := by
    rw [hgrad_at _ _ _ _ (hy_exp (t + 1)) (hz_exp t) y' 0,
      Finset.sum_eq_zero fun idx _ ↦ by rw [(hstep_iter t).2.1 idx.1.1 idx.1.2 idx.2]; ring]; simp
  have hgrad_next_z (t : ℕ) (z' : Fin n → ℝ) :
      ∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e) - m0 e) * L (0, z') e = 0 := by
    rw [hgrad_at _ _ _ _ (hy_exp (t + 1)) (hz_exp (t + 1)) 0 z', (hstep_iter t).2.2]; simp
  have hgrad_next (t : ℕ) (y' : MergeLayerIdx K n → ℝ) (z' : Fin n → ℝ) :
      ∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e) - m0 e) * L (y', z') e =
        ∑ idx : MergeLayerIdx K n, lam idx.1.1 *
          (mergeZeta idx.1.1 n p (A idx.1.1) ((step^[t + 1] (U₀, v₀)).1 idx.1.1)
            ((step^[t + 1] (U₀, v₀)).2) idx.2 - 1) * y' idx := by
    rw [hgrad_at _ _ _ _ (hy_exp (t + 1)) (hz_exp (t + 1)) y' z', (hstep_iter t).2.2]; simp
  have hcv_zero (y₁ y₂ : MergeLayerIdx K n → ℝ) (z₁ z₂ : Fin n → ℝ)
      (h0 : ∑ e : E, (w e * Real.exp (L (y₁, z₁) e) - m0 e) * L (y₂ - y₁, z₂ - z₁) e = 0) :
      g (L (y₁, z₁)) ≤ g (L (y₂, z₂)) := by
    have hcv := dual_convex_sub (m0 := m0) (fun e ↦ (hw_pos e).le) (L (y₁, z₁)) (L (y₂, z₂))
    have hdiff : ∑ e : E, (w e * Real.exp (L (y₁, z₁) e) - m0 e) *
        (L (y₂, z₂) e - L (y₁, z₁) e) = 0 := by simp_rw [hL_sub]; exact h0
    dsimp only [g]; linarith
  have hg_star_le (y : MergeLayerIdx K n → ℝ) (z : Fin n →
    ℝ) : g (L (yStar, zStar)) ≤ g (L (y, z)) :=
    hcv_zero yStar y zStar z (hgrad_star _ _)
  have hg_mid_le (t : ℕ) : g (L (y_t (t + 1), z_t t)) ≤ g (L (y_t t, z_t t)) :=
    hcv_zero (y_t (t + 1)) (y_t t) (z_t t) (z_t t) (by simpa using hgrad_mid t (y_t t - y_t (t +
      1)))
  have hg_next_le (t : ℕ) : g (L (y_t (t + 1), z_t (t + 1))) ≤ g (L (y_t (t + 1), z_t t)) :=
    hcv_zero (y_t (t + 1)) (y_t (t + 1)) (z_t (t + 1)) (z_t t)
      (by simpa using hgrad_next_z t (z_t t - z_t (t + 1)))
  have hg_t_le (t : ℕ) : g (L (y_t t, z_t t)) ≤ g (L (y_t 0, z_t 0)) := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hg_next_le t).trans ((hg_mid_le t).trans ih)
  obtain ⟨t_min, t_max, ht_sub⟩ := dual_sublevel_bounds hw_pos hm0_pos (g (L (y_t 0, z_t 0)))
  have ht_t (t : ℕ) (e : E) := ht_sub _ (hg_t_le t) e
  have ht_mid (t : ℕ) (e : E) := ht_sub _ ((hg_mid_le t).trans (hg_t_le t)) e
  have ht_star (e : E) := ht_sub _ (hg_star_le (y_t 0) (z_t 0)) e
  let σ : ℝ := w_min * Real.exp t_min
  have hσ_pos : 0 < σ := mul_pos hw_min_pos (Real.exp_pos t_min)
  let Δ : ℕ → ℝ := fun t ↦ g (L (y_t t, z_t t)) - g (L (yStar, zStar))
  have hΔ_nn (t : ℕ) : 0 ≤ Δ t := sub_nonneg.mpr (hg_star_le (y_t t) (z_t t))
  have hΔ_drop (t : ℕ) :
      ∑ e : E, (L (y_t (t + 1), z_t (t + 1)) e - L (y_t (t + 1), z_t t) e) ^ 2 ≤
        (2 / σ) * (Δ t - Δ (t + 1)) := by
    have hsc := dual_strong_convex_sub (m0 := m0) hw_min_le hw_min_pos.le
      (fun e ↦ (ht_t (t + 1) e).1) (fun e ↦ (ht_mid t e).1)
    have hdiff : ∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e) - m0 e) *
        (L (y_t (t + 1), z_t t) e - L (y_t (t + 1), z_t (t + 1)) e) = 0 := by
      simp_rw [hL_sub, sub_self]; exact hgrad_next_z t (z_t t - z_t (t + 1))
    have hsq : ∑ e : E, (L (y_t (t + 1), z_t (t + 1)) e - L (y_t (t + 1), z_t t) e) ^ 2 =
        ∑ e : E, (L (y_t (t + 1), z_t t) e - L (y_t (t + 1), z_t (t + 1)) e) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff, zero_add, ← hsq] at hsc
    have hle : (σ / 2) * ∑ e : E, (L (y_t (t + 1), z_t (t + 1)) e - L (y_t (t + 1), z_t t) e) ^ 2 ≤
        Δ t - Δ (t + 1) := by dsimp only [σ, Δ, g]; linarith [hg_mid_le t]
    exact le_of_eq_of_le (by field_simp [hσ_pos.ne'])
      (mul_le_mul_of_nonneg_left hle (by positivity))
  have hΔ_star (t : ℕ) : ∑ e : E, (L (y_t t, z_t t) e - L (yStar, zStar) e) ^ 2 ≤
    (2 / σ) * Δ t := by
    have hsc := dual_strong_convex_sub (m0 := m0) hw_min_le hw_min_pos.le
      (fun e ↦ (ht_star e).1) (fun e ↦ (ht_t t e).1)
    have hdiff : ∑ e : E, (w e * Real.exp (L (yStar, zStar) e) - m0 e) *
        (L (y_t t, z_t t) e - L (yStar, zStar) e) = 0 := by
      simp_rw [hL_sub]; exact hgrad_star (y_t t - yStar) (z_t t - zStar)
    rw [hdiff, zero_add] at hsc
    have hle : (σ / 2) * ∑ e : E, (L (y_t t, z_t t) e - L (yStar, zStar) e) ^ 2 ≤ Δ t := hsc
    exact le_of_eq_of_le (by field_simp [hσ_pos.ne'])
      (mul_le_mul_of_nonneg_left hle (by positivity))
  obtain ⟨C_L, hC_L_nn, hLift⟩ := exists_linear_lift_bound L
  let K_lip : ℝ := (n : ℝ) * (w_max * Real.exp t_max) ^ 2
  let M_c : ℝ := 4 * K_lip * C_L / σ ^ 2
  have hK_lip_nn : 0 ≤ K_lip := by positivity
  have hM_c_nn : 0 ≤ M_c := by positivity
  let r : ℝ := M_c / (1 + M_c)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hΔ_rec (t : ℕ) : Δ (t + 1) ≤ r * Δ t := by
    obtain ⟨⟨y', z'⟩, hLyz', hy'_sq⟩ := hLift _ ⟨(y_t (t + 1) - yStar, z_t (t + 1) - zStar), rfl⟩
    have hΔ_ub : Δ (t + 1) ≤ ∑ idx : MergeLayerIdx K n, lam idx.1.1 *
        (mergeZeta idx.1.1 n p (A idx.1.1) ((step^[t + 1] (U₀, v₀)).1 idx.1.1)
          ((step^[t + 1] (U₀, v₀)).2) idx.2 - 1) * y' idx := by
      have hcv := dual_convex_sub (m0 := m0) (fun e ↦ (hw_pos e).le)
        (L (y_t (t + 1), z_t (t + 1))) (L (yStar, zStar))
      have hsum_neg : ∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e) - m0 e) *
          (L (yStar, zStar) e - L (y_t (t + 1), z_t (t + 1)) e) =
          -∑ e : E, (w e * Real.exp (L (y_t (t + 1), z_t (t + 1)) e) - m0 e) * L (y', z') e := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by
          rw [(congrFun hLyz' e).trans (hL_sub _ _ _ _ e).symm]; ring
      rw [← hgrad_next t y' z']; dsimp only [Δ, g]; linarith
    have hgrad_le : ∑ idx : MergeLayerIdx K n, (lam idx.1.1 * (mergeZeta idx.1.1 n p (A idx.1.1)
          ((step^[t + 1] (U₀, v₀)).1 idx.1.1) ((step^[t + 1] (U₀, v₀)).2) idx.2 - 1)) ^ 2 ≤
        K_lip * ((2 / σ) * (Δ t - Δ (t + 1))) := by
      have hb := gradY_sq_sum_le hA_nn (y_t (t + 1)) (z_t t) (z_t (t + 1)) hw_max_nn
        (step^[t + 1] (U₀, v₀)).1 (fun idx ↦ (hy_exp (t + 1) idx.1.1 idx.1.2 idx.2).symm)
        (fun idx ↦ by rw [show (fun r' ↦ Real.exp (z_t t r')) = (step^[t] (U₀, v₀)).2 from
          funext (hz_exp t)]; exact (hstep_iter t).2.1 idx.1.1 idx.1.2 idx.2)
        (fun e ↦ ⟨(hw_pos e).le, hw_le_max e⟩) (fun e ↦ ⟨(ht_mid t e).2, (ht_t (t + 1) e).2⟩)
      rw [show (fun r' ↦ Real.exp (z_t (t + 1) r')) = (step^[t + 1] (U₀, v₀)).2 from
        funext (hz_exp (t + 1))] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (hΔ_drop t) hK_lip_nn)
    have hy'_le : ∑ idx : MergeLayerIdx K n, (y' idx) ^ 2 ≤ C_L * ((2 / σ) * Δ (t + 1)) := by
      simp_rw [← hL_sub] at hy'_sq
      exact hy'_sq.trans (mul_le_mul_of_nonneg_left (hΔ_star (t + 1)) hC_L_nn)
    have hsub_nn : 0 ≤ Δ t - Δ (t + 1) := by
      have := (hg_next_le t).trans (hg_mid_le t); dsimp only [Δ]; linarith
    have hsq_le : (Δ (t + 1)) ^ 2 ≤ M_c * (Δ t - Δ (t + 1)) * Δ (t + 1) := calc
      (Δ (t + 1)) ^ 2
        ≤ (∑ idx : MergeLayerIdx K n, lam idx.1.1 * (mergeZeta idx.1.1 n p (A idx.1.1)
            ((step^[t + 1] (U₀, v₀)).1 idx.1.1) ((step^[t + 1] (U₀, v₀)).2) idx.2 - 1) *
            y' idx) ^ 2 := pow_le_pow_left₀ (hΔ_nn (t + 1)) hΔ_ub 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (MergeLayerIdx K n))
          (fun idx ↦ lam idx.1.1 * (mergeZeta idx.1.1 n p (A idx.1.1)
            ((step^[t + 1] (U₀, v₀)).1 idx.1.1) ((step^[t + 1] (U₀, v₀)).2) idx.2 - 1)) y'
      _ ≤ (K_lip * ((2 / σ) * (Δ t - Δ (t + 1)))) * (C_L * ((2 / σ) * Δ (t + 1))) :=
          mul_le_mul hgrad_le hy'_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = M_c * (Δ t - Δ (t + 1)) * Δ (t + 1) := by dsimp only [M_c]; field_simp [hσ_pos.ne']; ring
    have hlin : Δ (t + 1) ≤ M_c * (Δ t - Δ (t + 1)) := by
      rcases (hΔ_nn (t + 1)).eq_or_lt with h0 | hpos
      · rw [← h0] at hsub_nn ⊢; exact mul_nonneg hM_c_nn hsub_nn
      · exact le_of_mul_le_mul_right (by simpa [sq] using hsq_le) hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
  have hΔ_geom (t : ℕ) : Δ t ≤ r ^ t * Δ 0 := by
    induction t with
    | zero => simp
    | succ t ih =>
      refine (hΔ_rec t).trans ?_
      exact (mul_le_mul_of_nonneg_left ih hr0).trans_eq (by rw [pow_succ']; ring)
  let p_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun e : E ↦ mergePrior p (A e.1.1.1.1) (snocTuple e.1.1.2 e.1.2))
  have hp_max_nn : 0 ≤ p_max := le_trans (by
    rw [mergePrior_snoc' (one_le_Icc e₀.1.1.1.2)]
    exact mul_nonneg (mergePivotWeight_pos' hp_pos _).le e₀.2.le)
    (Finset.le_sup' _ (Finset.mem_univ e₀))
  let C : ℝ := p_max * Real.exp t_max * Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0)
  let ρ : ℝ := Real.sqrt r
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg r
  have hρ1 : ρ < 1 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt hr0, one_pow]; exact hr1)
  have hM_exp (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ)
      (y : MergeLayerIdx K n → ℝ) (z : Fin n → ℝ)
      (hU : ∀ k (hk : k ∈ Icc 2 K) a, Real.exp (y ⟨⟨k, hk⟩, a⟩) = U k a)
      (hv : ∀ r, Real.exp (z r) = v r) (e : E) :
      mergePowScale (mergePrior p (A e.1.1.1.1)) p (U e.1.1.1.1) v
        (snocTuple e.1.1.2 e.1.2) =
      mergePrior p (A e.1.1.1.1) (snocTuple e.1.1.2 e.1.2) * Real.exp (L (y, z) e) := by
    rw [mergePowScale_snoc' (one_le_Icc e.1.1.1.2), ← hU _ e.1.1.1.2 _, ← hv _,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.exp_add]
    have heq : (⟨⟨e.1.1.1.1, e.1.1.1.2⟩, e.1.1.2⟩ : MergeLayerIdx K n) = e.1.1 := rfl
    rw [heq, mul_comm (z e.1.2) _]; ring
  have hl1_bound (t : ℕ) :
      ∑ k ∈ Finset.Icc 2 K, ∑ j : Fin k → Fin n, |M_t t k j - MStar k j| ≤ C * ρ ^ t := by
    have hsum_prod : ∑ k ∈ Finset.Icc 2 K, ∑ j : Fin k → Fin n, |M_t t k j - MStar k j| =
        ∑ pr : MergeLayerIdx K n × Fin n,
          |M_t t pr.1.1.1 (snocTuple pr.1.2 pr.2) - MStar pr.1.1.1 (snocTuple pr.1.2 pr.2)| := by
      have hk_eq : ∀ k ∈ Finset.Icc 2 K, ∑ j : Fin k → Fin n, |M_t t k j - MStar k j| =
          ∑ a : Fin (k - 1) → Fin n, ∑ r' : Fin n,
            |M_t t k (snocTuple a r') - MStar k (snocTuple a r')| := fun k hk ↦ by
        rw [← (mergeSnocEquiv (one_le_Icc hk)).sum_comp, Fintype.sum_prod_type]; rfl
      rw [Finset.sum_congr rfl hk_eq, ← sum_mergeLayerIdx (fun k a ↦ ∑ r' : Fin n,
        |M_t t k (snocTuple a r') - MStar k (snocTuple a r')|)]
      symm; rw [Fintype.sum_prod_type]
    have hsum_E : ∑ pr : MergeLayerIdx K n × Fin n,
          |M_t t pr.1.1.1 (snocTuple pr.1.2 pr.2) - MStar pr.1.1.1 (snocTuple pr.1.2 pr.2)| =
        ∑ e : E, |M_t t e.1.1.1.1 (snocTuple e.1.1.2 e.1.2) -
            MStar e.1.1.1.1 (snocTuple e.1.1.2 e.1.2)| := by
      let F_E : MergeLayerIdx K n × Fin n → ℝ := fun pr ↦
        |M_t t pr.1.1.1 (snocTuple pr.1.2 pr.2) - MStar pr.1.1.1 (snocTuple pr.1.2 pr.2)|
      change ∑ pr, F_E pr = ∑ e : E, F_E e.1; symm
      rw [← Finset.sum_subtype (Finset.univ.filter fun pr : MergeLayerIdx K n × Fin n ↦
          0 < A pr.1.1.1 (snocTuple pr.1.2 pr.2)) (fun _ ↦ by simp)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun pr _ hpr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hpr
      have hA0 : A pr.1.1.1 (snocTuple pr.1.2 pr.2) = 0 :=
        le_antisymm hpr (isNonnegTensor_iff.mp (hA_nn pr.1.1.1 pr.1.1.2) _)
      have hPr0 : mergePrior p (A pr.1.1.1) (snocTuple pr.1.2 pr.2) = 0 := by
        rw [mergePrior_snoc' (one_le_Icc pr.1.1.2), hA0, mul_zero]
      dsimp only [F_E, M_t, MStar]
      rw [ite_eq_left_iff.mpr (absurd pr.1.1.2), ite_eq_left_iff.mpr (absurd pr.1.1.2),
        mergePowScale_snoc' (one_le_Icc pr.1.1.2), mergePowScale_snoc' (one_le_Icc pr.1.1.2),
        hPr0]; simp
    have hpt (e : E) : |M_t t e.1.1.1.1 (snocTuple e.1.1.2 e.1.2) -
          MStar e.1.1.1.1 (snocTuple e.1.1.2 e.1.2)| ≤
        p_max * Real.exp t_max * |L (y_t t, z_t t) e - L (yStar, zStar) e| := by
      dsimp only [M_t, MStar]
      rw [ite_eq_left_iff.mpr (absurd e.1.1.1.2), ite_eq_left_iff.mpr (absurd e.1.1.1.2),
        hM_exp _ _ (y_t t) (z_t t) (hy_exp t) (hz_exp t) e,
        hM_exp UStar vStar yStar zStar hyStar_exp hzStar_exp e, ← mul_sub, abs_mul]
      have hpr_nn : 0 ≤ mergePrior p (A e.1.1.1.1) (snocTuple e.1.1.2 e.1.2) := by
        rw [mergePrior_snoc' (one_le_Icc e.1.1.1.2)]
        exact mul_nonneg (mergePivotWeight_pos' hp_pos _).le e.2.le
      rw [abs_of_nonneg hpr_nn]; conv_rhs => rw [mul_assoc]
      exact mul_le_mul (Finset.le_sup' (f := fun e' : E ↦
          mergePrior p (A e'.1.1.1.1) (snocTuple e'.1.1.2 e'.1.2)) (Finset.mem_univ e))
        (exp_lipschitz_le (ht_star e).2 (ht_t t e).2) (abs_nonneg _) hp_max_nn
    have hdiff_l1 : ∑ e : E, |L (y_t t, z_t t) e - L (yStar, zStar) e| ≤
        Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0) * ρ ^ t := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
        (fun _ ↦ (1 : ℝ)) (fun e ↦ |L (y_t t, z_t t) e - L (yStar, zStar) e|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        sq_abs] at hcs
      have hsq : (∑ e : E, |L (y_t t, z_t t) e - L (yStar, zStar) e|) ^ 2 ≤
          (Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0) * ρ ^ t) ^ 2 := calc
        (∑ e : E, |L (y_t t, z_t t) e - L (yStar, zStar) e|) ^ 2
          ≤ (Fintype.card E : ℝ) * ∑ e : E, (L (y_t t, z_t t) e - L (yStar, zStar) e) ^ 2 := hcs
        _ ≤ (Fintype.card E : ℝ) * ((2 / σ) * Δ t) :=
            mul_le_mul_of_nonneg_left (hΔ_star t) (Nat.cast_nonneg _)
        _ ≤ (Fintype.card E : ℝ) * ((2 / σ) * (r ^ t * Δ 0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΔ_geom t) (by positivity))
              (Nat.cast_nonneg _)
        _ = (Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0)) ^ 2 * ((ρ ^ 2) ^ t) := by
            rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
              (hΔ_nn 0)), Real.sq_sqrt hr0]; ring
        _ = (Real.sqrt ((Fintype.card E : ℝ) * (2 / σ) * Δ 0) * ρ ^ t) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 t]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    calc ∑ k ∈ Finset.Icc 2 K, ∑ j : Fin k → Fin n, |M_t t k j - MStar k j|
        = ∑ e : E, |M_t t e.1.1.1.1 (snocTuple e.1.1.2 e.1.2) -
            MStar e.1.1.1.1 (snocTuple e.1.1.2 e.1.2)| := hsum_prod.trans hsum_E
      _ ≤ ∑ e : E, p_max * Real.exp t_max * |L (y_t t, z_t t) e - L (yStar, zStar) e| :=
          Finset.sum_le_sum fun e _ ↦ hpt e
      _ = p_max * Real.exp t_max * ∑ e : E, |L (y_t t, z_t t) e - L (yStar, zStar) e| := by
          rw [← Finset.mul_sum]
      _ ≤ C * ρ ^ t := (mul_le_mul_of_nonneg_left hdiff_l1
          (mul_nonneg hp_max_nn (Real.exp_pos _).le)).trans_eq (by dsimp only [C]; ring)
  refine ⟨MStar, C, ρ, by positivity, hρ0, hρ1, hMStar_feas, hMStar_min, hpos_iter, hstep_iter,
    hl1_bound, tendsto_pi_nhds.mpr fun k ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
  by_cases hk : k ∈ Finset.Icc 2 K
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun t : ℕ ↦ C * ρ ^ t)
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul C))
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f := fun j' : Fin k → Fin n ↦ |M_t t k j' - MStar k j'|)
      (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans ((Finset.single_le_sum
        (f := fun k' ↦ ∑ j' : Fin k' → Fin n, |M_t t k' j' - MStar k' j'|)
        (fun k' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hk).trans (hl1_bound t))
  · simp only [M_t, MStar, hk, ↓reduceIte, Pi.zero_apply, tendsto_const_nhds]

/-! ### Non-Degenerate Mixed-Arity Witnesses (`K = 3, n = 2`) -/

private lemma isBackSymmetric_fin2 {T : CubicalTensor 2 2} : IsBackSymmetric T :=
  isBackSymmetric_iff.mpr fun σ hσ j ↦ by
    have h1 : σ 1 = 1 := hσ 1 rfl
    have hne : (σ 0).val ≠ (σ 1).val := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
    have h0 : σ 0 = 0 := Fin.ext (by have := (σ 0).isLt; rw [h1] at hne; omega)
    rw [show j ∘ σ = j from funext fun i ↦ by fin_cases i <;> simp [h0, h1]]

private lemma perm_fin3_fix2 (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ i : Fin 3, i.val + 1 = 3 → σ i = i) :
    σ 2 = 2 ∧ ((σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)) := by
  have h2 : σ 2 = 2 := hσ 2 rfl
  have hne0 : (σ 0).val ≠ 2 := fun h ↦ absurd (σ.injective ((Fin.ext h).trans h2.symm)) (by decide)
  have hne1 : (σ 1).val ≠ 2 := fun h ↦ absurd (σ.injective ((Fin.ext h).trans h2.symm)) (by decide)
  have h01 : (σ 0).val ≠ (σ 1).val := fun h ↦ absurd (σ.injective (Fin.ext h)) (by decide)
  have hv0 := (σ 0).isLt; have hv1 := (σ 1).isLt
  rcases (by omega : ((σ 0).val = 0 ∧ (σ 1).val = 1) ∨ ((σ 0).val = 1 ∧ (σ 1).val = 0)) with
    ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨h2, Or.inl ⟨Fin.ext a, Fin.ext b⟩⟩
  · exact ⟨h2, Or.inr ⟨Fin.ext a, Fin.ext b⟩⟩

private lemma witnessP23_mem : (![(1 / 3 : ℝ), 2 / 3] : Fin 2 → ℝ) ∈ PosProbSimplex 2 :=
  mem_posProbSimplex_iff.mpr ⟨⟨fun i ↦ by fin_cases i <;> norm_num,
    by rw [Fin.sum_univ_two]; norm_num⟩, fun i ↦ by fin_cases i <;> norm_num⟩

private lemma witnessLam23_props :
    let lam : ℕ → ℝ := fun k ↦ if k ∈ Finset.Icc 2 3 then 1 / 2 else 0
    (∀ k ∈ Finset.Icc 2 3, 0 < lam k) ∧ ∑ k ∈ Finset.Icc 2 3, lam k = 1 := by
  intro lam
  refine ⟨fun k hk ↦ by dsimp [lam]; rw [ite_eq_left_iff.mpr (absurd hk)]; norm_num, ?_⟩
  rw [show (Finset.Icc 2 3 : Finset ℕ) = {2, 3} by decide, Finset.sum_pair (by decide)]
  simp [lam]; norm_num

private def rankOneTensor (p : Fin 2 → ℝ) (k : ℕ) : CubicalTensor k 2 :=
  fun j ↦ if hk : 1 ≤ k then p (j ⟨k - 1, by omega⟩) else 0

private lemma rankOneTensor_props {k : ℕ} (hk : k ∈ Finset.Icc 2 3) :
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let M := rankOneTensor p k
    (∀ j, 0 < M j) ∧ IsOutputStochasticMerge M ∧ mergeStep M p = p ∧
      ∀ a (r : Fin 2), M (snocTuple a r) = p r := by
  intro p M
  have hk1 : 1 ≤ k := one_le_Icc hk
  have hp_pos := (mem_posProbSimplex_iff.mp witnessP23_mem).2
  have hp_sum := (mem_posProbSimplex_iff.mp witnessP23_mem).1.2
  have hM_snoc (a : Fin (k - 1) → Fin 2) (r : Fin 2) : M (snocTuple a r) = p r := by
    simp only [M, rankOneTensor, hk1, ↓reduceDIte]; rw [snoc_last' hk1]
  refine ⟨fun j ↦ by simp only [M, rankOneTensor, hk1, ↓reduceDIte]; exact hp_pos _,
    isOutputStochasticMerge_iff.mpr ⟨isNonnegTensor_iff.mpr fun j ↦ by
      simp only [M, rankOneTensor, hk1, ↓reduceDIte]; exact (hp_pos _).le,
      isBackSymmetric_iff.mpr fun σ hσ j ↦ by
        simp only [M, rankOneTensor, hk1, ↓reduceDIte, Function.comp_apply]
        exact congrArg p (congrArg j (hσ _ (Nat.sub_add_cancel hk1))),
      fun a ↦ by rw [mergeOutSum_apply]; simp_rw [hM_snoc]; exact hp_sum⟩,
    funext fun r ↦ ?_, hM_snoc⟩
  rw [mergeStep_apply]
  have hterm (a : Fin (k - 1) → Fin 2) :
      (∏ q : Fin (k - 1), p (a q)) * M (snocTuple a r) = (∏ q : Fin (k - 1), p (a q)) * p r := by
    rw [hM_snoc]
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.sum_mul,
    ← Fintype.prod_sum fun (_ : Fin (k - 1)) i ↦ p i, hp_sum]; simp

/-- Non-degenerate mixed-arity (`K = 3, n = 2`) intended-domain witness with non-uniform
`p = (1/3, 2/3)`, `λ_2 = λ_3 = 1/2`, strictly positive back-symmetric non-constant `A`, Slater
feasibility, connected bipartite support at `k₀ = 2`, fixed point, gauge uniqueness, and linear
convergence of Algorithm 2. -/
theorem witnessMergeSinkhorn_mixed_arity :
    let lam : ℕ → ℝ := fun k ↦ if k ∈ Finset.Icc 2 3 then 1 / 2 else 0
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let A : LayeredTensor 2 := fun k j ↦
      if hk2 : k = 2 then (if j ⟨0, by omega⟩ = j ⟨1, by omega⟩ then 1 / 3 else 2 / 3)
      else if hk3 : k = 3 then
        (if j ⟨0, by omega⟩ = j ⟨1, by omega⟩ then (if j ⟨2, by omega⟩ = 0 then 1 / 2 else 1 / 4)
        else if j ⟨2, by omega⟩ = 0 then 1 / 3 else 2 / 3)
      else 0
    (∀ k ∈ Finset.Icc 2 3, 0 < lam k) ∧ (∑ k ∈ Finset.Icc 2 3, lam k = 1) ∧
      p ∈ PosProbSimplex 2 ∧
      (∀ k ∈ Finset.Icc 2 3, IsPosTensor (A k) ∧ IsBackSymmetric (A k)) ∧
      A 2 ![0, 0] ≠ A 2 ![0, 1] ∧ A 3 ![0, 0, 0] ≠ A 3 ![0, 1, 0] ∧
      (∃ M₀ ∈ NonuniformMergeFeasible 3 2 lam p A,
        ∀ k ∈ Finset.Icc 2 3, HasSameSupport (M₀ k) (A k)) ∧
      (∃ k₀ ∈ Finset.Icc 2 3, ∀ x y : (Fin (k₀ - 1) → Fin 2) ⊕ Fin 2,
        Relation.EqvGen (fun x y : (Fin (k₀ - 1) → Fin 2) ⊕ Fin 2 ↦
          ∃ (a : Fin (k₀ - 1) → Fin 2) (r : Fin 2),
            (x = Sum.inl a ∧ y = Sum.inr r ∨ x = Sum.inr r ∧ y = Sum.inl a) ∧
            0 < A k₀ (snocTuple a r)) x y) ∧
      (∃ UStar vStar,
        (∀ k ∈ Finset.Icc 2 3, IsPosTensor (UStar k) ∧ IsSymmetricTensor (UStar k)) ∧
        (∀ r : Fin 2, 0 < vStar r) ∧
        sinkhornMergeStep 3 2 lam p A (UStar, vStar) = (UStar, vStar) ∧
        ∀ U₂ v₂, (∀ k ∈ Finset.Icc 2 3, IsPosTensor (U₂ k)) → (∀ r : Fin 2, 0 < v₂ r) →
          sinkhornMergeStep 3 2 lam p A (U₂, v₂) = (U₂, v₂) →
          ∃ c : ℝ, 0 < c ∧
            (∀ k ∈ Finset.Icc 2 3, ∀ a : Fin (k - 1) → Fin 2,
              U₂ k a = c ^ (mergePivotWeight p a) * UStar k a) ∧
            ∀ r : Fin 2, v₂ r = c⁻¹ * vStar r) ∧
      (∀ (U₀ : (k : ℕ) → CubicalTensor (k - 1) 2) (v₀ : Fin 2 → ℝ),
        (∀ k ∈ Finset.Icc 2 3, IsPosTensor (U₀ k)) → (∀ r : Fin 2, 0 < v₀ r) →
        let step := sinkhornMergeStep 3 2 lam p A
        let M_t : ℕ → LayeredTensor 2 := fun t k ↦
          if k ∈ Finset.Icc 2 3 then
            mergePowScale (mergePrior p (A k)) p ((step^[t] (U₀, v₀)).1 k) ((step^[t] (U₀, v₀)).2)
          else 0
        ∃ (MStar : LayeredTensor 2) (C ρ : ℝ),
          0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧ MStar ∈ NonuniformMergeFeasible 3 2 lam p A ∧
          (∀ M ∈ NonuniformMergeFeasible 3 2 lam p A,
            nonuniformMergeKL 3 2 lam MStar A ≤ nonuniformMergeKL 3 2 lam M A) ∧
          (∀ t : ℕ, ∑ k ∈ Finset.Icc 2 3, ∑ j : Fin k → Fin 2,
            |M_t t k j - MStar k j| ≤ C * ρ ^ t) ∧
          Filter.Tendsto M_t Filter.atTop (nhds MStar)) := by
  intro lam p A
  obtain ⟨hlam_pos, hlam_sum⟩ := witnessLam23_props
  have hp_mem := witnessP23_mem
  have hA_props : ∀ k ∈ Finset.Icc 2 3, IsPosTensor (A k) ∧ IsBackSymmetric (A k) := fun k hk ↦ by
    rcases (by rw [mem_Icc] at hk; omega : k = 2 ∨ k = 3) with rfl | rfl
    · exact ⟨isPosTensor_iff.mpr fun j ↦ by dsimp [A]; split_ifs <;> norm_num, isBackSymmetric_fin2⟩
    · refine ⟨isPosTensor_iff.mpr fun j ↦ by dsimp [A]; split_ifs <;> norm_num,
        isBackSymmetric_iff.mpr fun σ hσ j ↦ ?_⟩
      rcases perm_fin3_fix2 σ hσ with ⟨h2, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
      · simp only [A, show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte, Function.comp_apply]
        rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
          show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
        simp only [h0, h1, h2]
      · simp only [A, show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte, Function.comp_apply]
        rw [show (⟨0, by omega⟩ : Fin 3) = 0 from rfl, show (⟨1, by omega⟩ : Fin 3) = 1 from rfl,
          show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
        simp only [h0, h1, h2]
        by_cases h01 : j 0 = j 1 <;> simp [h01, eq_comm]
  have hA_bs : ∀ k ∈ Finset.Icc 2 3, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k) := fun k hk ↦
    ⟨isNonnegTensor_iff.mpr fun j ↦ (isPosTensor_iff.mp (hA_props k hk).1 j).le, (hA_props k hk).2⟩
  let M₀ : LayeredTensor 2 := fun k ↦ if k ∈ Finset.Icc 2 3 then rankOneTensor p k else 0
  have hM₀_k (k : ℕ) (hk : k ∈ Finset.Icc 2 3) : M₀ k = rankOneTensor p k :=
    ite_eq_left_iff.mpr (absurd hk)
  have hM₀_feas : M₀ ∈ NonuniformMergeFeasible 3 2 lam p A := by
    refine mem_nonuniformMergeFeasible_iff.mpr ⟨mem_nonuniformMergeAdmissible_iff.mpr
      ⟨fun k hk ↦ by rw [hM₀_k k hk]; exact (rankOneTensor_props hk).2.1, funext fun r ↦ ?_⟩,
      fun k hk ↦ supportSubset_iff.mpr fun j h0 ↦
        absurd h0 (isPosTensor_iff.mp (hA_props k hk).1 j).ne',
      fun k hk ↦ ite_eq_right_iff.mpr (absurd · hk)⟩
    rw [nonuniformMergeStep_apply]
    have hstep (k : ℕ) (hk : k ∈ Finset.Icc 2 3) : lam k * mergeStep (M₀ k) p r = lam k * p r := by
      rw [hM₀_k k hk, (rankOneTensor_props hk).2.2.1]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul, hlam_sum, one_mul]
  have hM₀_supp : ∀ k ∈ Finset.Icc 2 3, HasSameSupport (M₀ k) (A k) := fun k hk ↦
    hasSameSupport_iff.mpr fun j ↦ iff_of_false
      (by rw [hM₀_k k hk]; exact ((rankOneTensor_props hk).1 j).ne')
      (isPosTensor_iff.mp (hA_props k hk).1 j).ne'
  have hSlater : ∃ M₀ ∈ NonuniformMergeFeasible 3 2 lam p A,
      ∀ k ∈ Finset.Icc 2 3, HasSameSupport (M₀ k) (A k) := ⟨M₀, hM₀_feas, hM₀_supp⟩
  have hConn : ∃ k₀ ∈ Finset.Icc 2 3, ∀ x y : (Fin (k₀ - 1) → Fin 2) ⊕ Fin 2,
      Relation.EqvGen (fun x y : (Fin (k₀ - 1) → Fin 2) ⊕ Fin 2 ↦
        ∃ (a : Fin (k₀ - 1) → Fin 2) (r : Fin 2),
          (x = Sum.inl a ∧ y = Sum.inr r ∨ x = Sum.inr r ∧ y = Sum.inl a) ∧
          0 < A k₀ (snocTuple a r)) x y := by
    let rel : (Fin (2 - 1) → Fin 2) ⊕ Fin 2 → (Fin (2 - 1) → Fin 2) ⊕ Fin 2 → Prop :=
      fun x y ↦ ∃ (a : Fin (2 - 1) → Fin 2) (r : Fin 2),
        (x = Sum.inl a ∧ y = Sum.inr r ∨ x = Sum.inr r ∧ y = Sum.inl a) ∧ 0 < A 2 (snocTuple a r)
    have ear (a : Fin (2 - 1) → Fin 2) (r : Fin 2) : Relation.EqvGen rel (Sum.inl a) (Sum.inr r) :=
      Relation.EqvGen.rel _ _ ⟨a, r, Or.inl ⟨rfl, rfl⟩,
        isPosTensor_iff.mp (hA_props 2 (by decide)).1 _⟩
    refine ⟨2, by decide, fun x y ↦ ?_⟩
    rcases x with a | r <;> rcases y with a' | r'
    · exact Relation.EqvGen.trans _ _ _ (ear a 0) (Relation.EqvGen.symm _ _ (ear a' 0))
    · exact ear a r'
    · exact Relation.EqvGen.symm _ _ (ear a' r)
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (ear (fun _ ↦ 0) r))
        (ear (fun _ ↦ 0) r')
  obtain ⟨UStar, vStar, hUStar, hvStar, hfix⟩ :=
    exists_sinkhornMergeStep_fixedPoint hlam_pos hp_mem hA_bs hSlater
  refine ⟨hlam_pos, hlam_sum, hp_mem, hA_props, by simp [A]; norm_num, by simp [A], hSlater, hConn,
    ⟨UStar, vStar, hUStar, hvStar, hfix, fun U₂ v₂ hU₂ hv₂ hfix₂ ↦
      sinkhornMergeStep_fixedPoint_gauge (by decide) hlam_pos hp_mem hA_bs ⟨M₀, hM₀_feas⟩ hConn
        (fun k hk ↦ (hUStar k hk).1) hvStar hU₂ hv₂ hfix hfix₂⟩, fun U₀ v₀ hU₀ hv₀ ↦ ?_⟩
  obtain ⟨MStar, C, ρ, hC0, hρ0, hρ1, hMf, hMmin, _, _, hl1, htend⟩ :=
    mergeSinkhorn_linear_convergence (by decide) hlam_pos hp_mem hA_bs hSlater hU₀ hv₀
  exact ⟨MStar, C, ρ, hC0, hρ0, hρ1, hMf, hMmin, hl1, htend⟩

/-- Non-degenerate mixed-arity (`K = 3, n = 2`) contraction-and-Sinkhorn witness with
`p = (1/3, 2/3)`, `λ_2 = λ_3 = 1/2`, `mergeRowVar (MStar 2) = 1/10`, `mergeRowVar (MStar 3) = 0`,
contraction rate `L = 1/20 ∈ (0, 1)`, strong ergodicity of `nonuniformMergeStep 3 2 lam MStar`,
exact Sinkhorn fixed point `(1, 1)`, and linear convergence of Algorithm 2 to `MStar`. -/
theorem witnessMergeSinkhorn_pos_contraction_k3 :
    let lam : ℕ → ℝ := fun k ↦ if k ∈ Finset.Icc 2 3 then 1 / 2 else 0
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let MStar : LayeredTensor 2 := fun k j ↦
      if hk2 : k = 2 then
        (if j ⟨0, by omega⟩ = 0 then (if j ⟨1, by omega⟩ = 0 then 2 / 5 else 3 / 5)
        else if j ⟨1, by omega⟩ = 0 then 3 / 10 else 7 / 10)
      else if hk3 : k = 3 then p (j ⟨2, by omega⟩) else 0
    let A : LayeredTensor 2 := fun k j ↦
      if hk : k ∈ Finset.Icc 2 3 then
        MStar k j / mergePivotWeight p (initTuple (by have := (Finset.mem_Icc.mp hk).1; omega) j)
      else 0
    (∀ k ∈ Finset.Icc 2 3, 0 < lam k) ∧ (∑ k ∈ Finset.Icc 2 3, lam k = 1) ∧
      p ∈ PosProbSimplex 2 ∧
      (∀ k ∈ Finset.Icc 2 3, IsPosTensor (A k) ∧ IsBackSymmetric (A k)) ∧
      MStar ∈ NonuniformMergeFeasible 3 2 lam p A ∧
      (∀ k ∈ Finset.Icc 2 3, HasSameSupport (MStar k) (A k)) ∧
      mergeRowVar (MStar 2) = 1 / 10 ∧ mergeRowVar (MStar 3) = 0 ∧
      (∑ k ∈ Finset.Icc 2 3, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (MStar k)) = 1 / 20 ∧
      IsStronglyErgodicMerge (nonuniformMergeStep 3 2 lam MStar) ∧
      (let U₁ : (k : ℕ) → CubicalTensor (k - 1) 2 := fun _ _ ↦ 1
       let v₁ : Fin 2 → ℝ := fun _ ↦ 1
       sinkhornMergeStep 3 2 lam p A (U₁, v₁) = (U₁, v₁) ∧
       ∀ k ∈ Finset.Icc 2 3, MStar k = mergePowScale (mergePrior p (A k)) p (U₁ k) v₁) ∧
      (∀ (U₀ : (k : ℕ) → CubicalTensor (k - 1) 2) (v₀ : Fin 2 → ℝ),
        (∀ k ∈ Finset.Icc 2 3, IsPosTensor (U₀ k)) → (∀ r : Fin 2, 0 < v₀ r) →
        let step := sinkhornMergeStep 3 2 lam p A
        let M_t : ℕ → LayeredTensor 2 := fun t k ↦
          if k ∈ Finset.Icc 2 3 then
            mergePowScale (mergePrior p (A k)) p ((step^[t] (U₀, v₀)).1 k) ((step^[t] (U₀, v₀)).2)
          else 0
        ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 1 ∧
          (∀ t : ℕ, ∑ k ∈ Finset.Icc 2 3, ∑ j : Fin k → Fin 2,
            |M_t t k j - MStar k j| ≤ C * ρ ^ t) ∧
          Filter.Tendsto M_t Filter.atTop (nhds MStar)) := by
  intro lam p MStar A
  obtain ⟨hlam_pos, hlam_sum⟩ := witnessLam23_props
  have hp_mem := witnessP23_mem
  have hp_pos := (mem_posProbSimplex_iff.mp hp_mem).2
  have h3 := rankOneTensor_props (by decide : (3 : ℕ) ∈ Finset.Icc 2 3)
  have hM3_eq : MStar 3 = rankOneTensor p 3 := funext fun j ↦ by
    simp only [MStar, rankOneTensor, show (3 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≤ 3 by decide,
      ↓reduceDIte]
  have hM2_snoc (a : Fin 1 → Fin 2) (r : Fin 2) : MStar 2 (snocTuple a r) =
      if a 0 = 0 then (if r = 0 then 2 / 5 else 3 / 5) else (if r = 0 then 3 / 10 else 7 / 10) := by
    simp only [MStar, ↓reduceDIte]
    rw [snocTuple_apply_lt (k := 2) a r ⟨0, by omega⟩ (by decide),
      snocTuple_apply_last (k := 2) a r ⟨1, by omega⟩ (by decide)]; rfl
  have hM3_snoc (a : Fin 2 → Fin 2) (r : Fin 2) : MStar 3 (snocTuple a r) = p r := by
    rw [hM3_eq]; exact h3.2.2.2 a r
  have hM_pos : ∀ k ∈ Finset.Icc 2 3, IsPosTensor (MStar k) := fun k hk ↦ by
    rcases (by rw [mem_Icc] at hk; omega : k = 2 ∨ k = 3) with rfl | rfl
    · exact isPosTensor_iff.mpr fun j ↦ by dsimp [MStar]; split_ifs <;> norm_num
    · rw [hM3_eq]; exact isPosTensor_iff.mpr h3.1
  have hM_stoch : ∀ k ∈ Finset.Icc 2 3, IsOutputStochasticMerge (MStar k) := fun k hk ↦ by
    rcases (by rw [mem_Icc] at hk; omega : k = 2 ∨ k = 3) with rfl | rfl
    · refine isOutputStochasticMerge_iff.mpr
        ⟨isNonnegTensor_iff.mpr fun j ↦ (isPosTensor_iff.mp (hM_pos 2 hk) j).le,
         isBackSymmetric_fin2, fun a ↦ ?_⟩
      rw [mergeOutSum_apply, Fin.sum_univ_two]; simp only [hM2_snoc]
      by_cases ha : a 0 = 0 <;> simp [ha] <;> norm_num
    · rw [hM3_eq]; exact h3.2.1
  have hstep2 : mergeStep (MStar 2) p = p := funext fun r ↦ by
    rw [mergeStep_apply]
    let e : Fin 2 ≃ (Fin (2 - 1) → Fin 2) :=
      ⟨fun x _ ↦ x, fun a ↦ a 0, fun _ ↦ rfl, fun a ↦ funext fun q ↦ by fin_cases q; rfl⟩
    rw [← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [e, Equiv.coe_fn_mk, hM2_snoc]
    fin_cases r <;> simp [p] <;> norm_num
  have hMStar_adm : MStar ∈ NonuniformMergeAdmissible 3 2 lam p := by
    refine mem_nonuniformMergeAdmissible_iff.mpr ⟨hM_stoch, funext fun r ↦ ?_⟩
    rw [nonuniformMergeStep_apply, show (Finset.Icc 2 3 : Finset ℕ) = {2, 3} by decide,
      Finset.sum_pair (by decide), hstep2, hM3_eq, h3.2.2.1]
    simp [lam, p]; ring
  have hA_props : ∀ k ∈ Finset.Icc 2 3, IsPosTensor (A k) ∧ IsBackSymmetric (A k) := fun k hk ↦ by
    refine ⟨isPosTensor_iff.mpr fun j ↦ ?_, ?_⟩
    · simp only [A, hk, ↓reduceDIte]
      exact div_pos (isPosTensor_iff.mp (hM_pos k hk) j) (mergePivotWeight_pos' hp_pos _)
    · rcases (by rw [mem_Icc] at hk; omega : k = 2 ∨ k = 3) with rfl | rfl
      · exact isBackSymmetric_fin2
      · refine isBackSymmetric_iff.mpr fun σ hσ j ↦ ?_
        rcases perm_fin3_fix2 σ hσ with ⟨h2, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
        · simp only [A, hk, ↓reduceDIte, MStar, show (3 : ℕ) ≠ 2 by decide, Function.comp_apply,
            mergePivotWeight_apply, initTuple_apply]
          rw [show (∏ x : Fin (3 - 1), p (j (σ ⟨x.val, by omega⟩))) =
              p (j (σ 0)) * p (j (σ 1)) from Fin.prod_univ_two _,
            show (∏ x : Fin (3 - 1), p (j ⟨x.val, by omega⟩)) =
              p (j 0) * p (j 1) from Fin.prod_univ_two _,
            show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, h0, h1, h2]
        · simp only [A, hk, ↓reduceDIte, MStar, show (3 : ℕ) ≠ 2 by decide, Function.comp_apply,
            mergePivotWeight_apply, initTuple_apply]
          rw [show (∏ x : Fin (3 - 1), p (j (σ ⟨x.val, by omega⟩))) =
              p (j (σ 0)) * p (j (σ 1)) from Fin.prod_univ_two _,
            show (∏ x : Fin (3 - 1), p (j ⟨x.val, by omega⟩)) =
              p (j 0) * p (j 1) from Fin.prod_univ_two _,
            show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, h0, h1, h2, mul_comm (p (j 1)) (p (j 0))]
  have hA_bs : ∀ k ∈ Finset.Icc 2 3, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k) := fun k hk ↦
    ⟨isNonnegTensor_iff.mpr fun j ↦ (isPosTensor_iff.mp (hA_props k hk).1 j).le, (hA_props k hk).2⟩
  have hMStar_feas : MStar ∈ NonuniformMergeFeasible 3 2 lam p A :=
    mem_nonuniformMergeFeasible_iff.mpr ⟨hMStar_adm,
      fun k hk ↦ supportSubset_iff.mpr fun j h0 ↦
        absurd h0 (isPosTensor_iff.mp (hA_props k hk).1 j).ne',
      fun k hk ↦ funext fun j ↦ by
        have hne2 : k ≠ 2 := fun h ↦ hk (by subst h; decide)
        have hne3 : k ≠ 3 := fun h ↦ hk (by subst h; decide)
        dsimp [MStar]; simp [hne2, hne3]⟩
  have hMStar_supp : ∀ k ∈ Finset.Icc 2 3, HasSameSupport (MStar k) (A k) := fun k hk ↦
    hasSameSupport_iff.mpr fun j ↦ iff_of_false
      (isPosTensor_iff.mp (hM_pos k hk) j).ne' (isPosTensor_iff.mp (hA_props k hk).1 j).ne'
  have hrv2 : mergeRowVar (MStar 2) = 1 / 10 := by
    have h2c : 0 < 2 ∧ 1 ≤ 2 := by decide
    have ha0 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
    rw [mergeRowVar_def, dite_eq_left h2c]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ab _ ↦ ?_
      rw [Fin.sum_univ_two]; simp only [hM2_snoc]
      rcases ha0 (ab.1 0) with ha | ha <;> rcases ha0 (ab.2 0) with hb | hb <;>
        simp [ha, hb] <;> norm_num
    · refine le_trans ?_ (Finset.le_sup' (f := fun ab : (Fin 1 → Fin 2) × (Fin 1 → Fin 2) ↦
        (1 / 2 : ℝ) * ∑ r : Fin 2, |MStar 2 (snocTuple ab.1 r) - MStar 2 (snocTuple ab.2 r)|)
        (Finset.mem_univ (fun _ ↦ 0, fun _ ↦ 1)))
      rw [Fin.sum_univ_two]; simp only [hM2_snoc]; norm_num
  have hrv3 : mergeRowVar (MStar 3) = 0 := by
    have h3c : 0 < 2 ∧ 1 ≤ 3 := by decide
    rw [mergeRowVar_def, dite_eq_left h3c]
    refine le_antisymm (Finset.sup'_le _ _ fun ab _ ↦ by simp [hM3_snoc])
      (le_trans (by simp) (Finset.le_sup' (f := fun ab : (Fin 2 → Fin 2) × (Fin 2 → Fin 2) ↦
        (1 / 2 : ℝ) * ∑ r : Fin 2, |MStar 3 (snocTuple ab.1 r) - MStar 3 (snocTuple ab.2 r)|)
        (Finset.mem_univ (fun _ ↦ 0, fun _ ↦ 0))))
  have hL_eq : (∑ k ∈ Finset.Icc 2 3, lam k * ((k - 1 : ℕ) : ℝ) * mergeRowVar (MStar k)) =
    1 / 20 := by
    rw [show (Finset.Icc 2 3 : Finset ℕ) = {2, 3} by decide, Finset.sum_pair (by decide),
      hrv2, hrv3]; simp [lam]; norm_num
  let U₁ : (k : ℕ) → CubicalTensor (k - 1) 2 := fun _ _ ↦ 1
  let v₁ : Fin 2 → ℝ := fun _ ↦ 1
  have hU₁_pos : ∀ k ∈ Finset.Icc 2 3, IsPosTensor (U₁ k) :=
    fun _ _ ↦ isPosTensor_iff.mpr fun _ ↦ one_pos
  have hv₁_pos : ∀ r : Fin 2, 0 < v₁ r := fun _ ↦ one_pos
  have hpow_eq : ∀ k ∈ Finset.Icc 2 3,
      MStar k = mergePowScale (mergePrior p (A k)) p (U₁ k) v₁ := fun k hk ↦ funext fun j ↦ by
    have hk1 := one_le_Icc hk
    rw [mergePowScale_apply_of_le hk1, mergePrior_apply_of_le hk1, ← mergePivotWeight_apply]
    simp only [A, hk, ↓reduceDIte, U₁, v₁, Real.one_rpow, mul_one]
    exact (mul_div_cancel₀ _ (mergePivotWeight_pos' hp_pos _).ne').symm
  have hMeq : (fun k ↦ if k ∈ Finset.Icc 2 3 then
      mergePowScale (mergePrior p (A k)) p (U₁ k) v₁ else 0) = MStar := funext fun k ↦ by
    by_cases hk : k ∈ Finset.Icc 2 3
    · simp [hk, hpow_eq k hk]
    · simp [hk, (mem_nonuniformMergeFeasible_iff.mp hMStar_feas).2.2 k hk]
  have hfix₁ : sinkhornMergeStep 3 2 lam p A (U₁, v₁) = (U₁, v₁) :=
    (sinkhornMergeStep_fixedPoint_iff (fun k hk ↦ (hlam_pos k hk).le) hp_mem hA_bs
      ⟨MStar, hMStar_feas⟩ hU₁_pos hv₁_pos).mpr (hMeq ▸ hMStar_feas)
  refine ⟨hlam_pos, hlam_sum, hp_mem, hA_props, hMStar_feas, hMStar_supp, hrv2, hrv3, hL_eq,
    isStronglyErgodicMerge_nonuniformMergeStep (by decide) (fun k hk ↦ (hlam_pos k hk).le)
      hlam_sum hM_stoch (by linarith [hL_eq]), ⟨hfix₁, hpow_eq⟩, fun U₀ v₀ hU₀ hv₀ ↦ ?_⟩
  obtain ⟨MOpt, C, ρ, hC0, hρ0, hρ1, hMOpt_feas, hMOpt_min, _, _, hl1, htend⟩ :=
    mergeSinkhorn_linear_convergence (by decide) hlam_pos hp_mem hA_bs
      ⟨MStar, hMStar_feas, hMStar_supp⟩ hU₀ hv₀
  obtain ⟨_, _, hM_uniq⟩ := sinkhornMergeStep_fixedPoint_min hlam_pos hp_mem hA_bs
    ⟨MStar, hMStar_feas⟩ hU₁_pos hv₁_pos hfix₁
  have hmin := hMOpt_min MStar hMStar_feas; rw [← hMeq] at hmin
  have hOpt_eq : MOpt = MStar := (hM_uniq MOpt hMOpt_feas hmin).trans hMeq
  exact ⟨C, ρ, hC0, hρ0, hρ1, hOpt_eq ▸ hl1, hOpt_eq ▸ htend⟩

end Papers.arxiv_2603_12098
