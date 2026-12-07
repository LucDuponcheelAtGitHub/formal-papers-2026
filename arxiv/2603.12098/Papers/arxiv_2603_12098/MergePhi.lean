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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Receiver Scaling Well-Posedness and One-Step Merging Sinkhorn-Schrodinger Properties

Formalizes the receiver scaling function `Φ_j` (`eq:Phi-merge`, Lemma `lem:Phi-merge`,
`main.tex:958-1025`) and the one-step, power-weighted gauge symmetry, and fixed-point properties of
Algorithm 2 (`alg:sinkhorn-merge-nonuniform`, `main.tex:1137-1190`) of `arXiv:2603.12098v2` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_12098.mergeXi_eq_mergePhi`,
  `Papers.arxiv_2603_12098.mergeZeta_eq_mul_sum`,
  `Papers.arxiv_2603_12098.isOutputStochasticMerge_powScale`: core power-scaled merging
  marginal and output-stochasticity identities.
* `Papers.arxiv_2603_12098.mergePhi_exists_pos_term`,
  `Papers.arxiv_2603_12098.mergePhi_hasDerivAt`,
  `Papers.arxiv_2603_12098.mergePhi_deriv_pos`,
  `Papers.arxiv_2603_12098.mergePhi_continuousOn_Ioi`,
  `Papers.arxiv_2603_12098.mergePhi_contDiffOn_Ioi`,
  `Papers.arxiv_2603_12098.mergePhi_strictMonoOn_Ioi`,
  `Papers.arxiv_2603_12098.mergePhi_pos_of_pos`,
  `Papers.arxiv_2603_12098.mergePhi_tendsto_zero`,
  `Papers.arxiv_2603_12098.mergePhi_tendsto_atTop`,
  `Papers.arxiv_2603_12098.mergePhi_bijOn_Ioi`,
  `Papers.arxiv_2603_12098.existsUnique_mergePhi_eq`,
  `Papers.arxiv_2603_12098.mergePhiInv_pos`,
  `Papers.arxiv_2603_12098.mergePhi_mergePhiInv`,
  `Papers.arxiv_2603_12098.mergePhiInv_mergePhi`: well-posedness and unique invertibility of the
  scalar receiver scaling function `Φ_j : ℝ_{++} → ℝ_{++}`.
* `Papers.arxiv_2603_12098.sinkhornMergeStep_pos_symm_zeta_xi`,
  `Papers.arxiv_2603_12098.mergePowScale_gauge`,
  `Papers.arxiv_2603_12098.sinkhornMergeStep_gauge`,
  `Papers.arxiv_2603_12098.sinkhornMergeStep_fixedPoint_iff`: Algorithm 2 one-step invariants,
  power-weighted projective gauge symmetry, and fixed-point characterization.
-/

public section

namespace Papers.arxiv_2603_12098

open Finset BigOperators

/-! ### Private Tuple, Symmetry, and Positivity Helpers -/

private lemma one_le_of_mem_Icc {k K : ℕ} (hk : k ∈ Finset.Icc 2 K) : 1 ≤ k := by
  have := (Finset.mem_Icc.mp hk).1
  omega

private lemma init_snoc {k n : ℕ} (hk : 1 ≤ k) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    initTuple hk (snocTuple a r) = a :=
  funext fun q ↦ by rw [initTuple_apply, snocTuple_apply_lt _ _ _ q.isLt]

private lemma snoc_last {k n : ℕ} (hk : 1 ≤ k) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    snocTuple a r ⟨k - 1, by omega⟩ = r :=
  snocTuple_apply_last a r _ (Nat.lt_irrefl _)

private lemma mergePrior_snoc {k n : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ) (A : CubicalTensor k n)
    (a : Fin (k - 1) → Fin n) (r : Fin n) :
    mergePrior p A (snocTuple a r) = mergePivotWeight p a * A (snocTuple a r) := by
  rw [mergePrior_apply_of_le hk, init_snoc hk, mergePivotWeight_apply]

private lemma mergePowScale_snoc {k n : ℕ} (hk : 1 ≤ k) (K : CubicalTensor k n) (p : Fin n → ℝ)
    (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    mergePowScale K p U v (snocTuple a r) =
      K (snocTuple a r) * U a * (v r) ^ (mergePivotWeight p a) := by
  rw [mergePowScale_apply_of_le hk, init_snoc hk, snoc_last hk, ← mergePivotWeight_apply]

private lemma backSymm_snoc {k n : ℕ} {T : CubicalTensor k n} (hT : IsBackSymmetric T)
    (τ : Equiv.Perm (Fin (k - 1))) (a : Fin (k - 1) → Fin n) (r : Fin n) :
    T (snocTuple (a ∘ τ) r) = T (snocTuple a r) := by
  let f (e : Equiv.Perm (Fin (k - 1))) (i : Fin k) : Fin k :=
    if hi : i.val < k - 1 then ⟨(e ⟨i.val, hi⟩).val, by omega⟩ else i
  have hinv (e : Equiv.Perm (Fin (k - 1))) (i : Fin k) : f e.symm (f e i) = i := by
    by_cases hi : i.val < k - 1
    · ext
      simp [f, hi]
    · simp [f, hi]
  let σ : Equiv.Perm (Fin k) := ⟨f τ, f τ.symm, hinv τ, hinv τ.symm⟩
  have hc : snocTuple a r ∘ σ = snocTuple (a ∘ τ) r := funext fun i ↦ by
    dsimp [σ, f]
    split_ifs with hi
    · rw [snocTuple_apply_lt _ _ _ (τ ⟨i.val, hi⟩).isLt, snocTuple_apply_lt _ _ _ hi]
      rfl
    · rw [snocTuple_apply_last _ _ _ hi, snocTuple_apply_last _ _ _ hi]
  rw [← hc, isBackSymmetric_iff.mp hT σ fun i _ ↦ by simp [σ, f, show ¬ i.val < k - 1 by omega]]

private lemma restrictPerm_of_fix_last {k : ℕ} (hk : 1 ≤ k) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i : Fin k, i.val + 1 = k → σ i = i) :
    ∃ τ : Equiv.Perm (Fin (k - 1)),
      ∀ q : Fin (k - 1), σ ⟨q.val, by omega⟩ = ⟨(τ q).val, by omega⟩ := by
  have hk1 : k - 1 < k := Nat.sub_lt hk zero_lt_one
  have hlast : σ ⟨k - 1, hk1⟩ = ⟨k - 1, hk1⟩ := hσ ⟨k - 1, hk1⟩ (Nat.sub_add_cancel hk)
  have hlt (e : Equiv.Perm (Fin k)) (he : e ⟨k - 1, hk1⟩ = ⟨k - 1, hk1⟩)
      (q : Fin (k - 1)) : (e ⟨q.val, by omega⟩).val < k - 1 := by
    have hlt_k : (e ⟨q.val, by omega⟩).val < k := (e ⟨q.val, by omega⟩).isLt
    by_contra hge
    have heq_val : (e ⟨q.val, by omega⟩).val = k - 1 := by omega
    have hinj := e.injective ((Fin.ext heq_val).trans he.symm)
    have hqv : q.val = k - 1 := congrArg Fin.val hinj
    omega
  have hlast_symm : σ.symm ⟨k - 1, hk1⟩ = ⟨k - 1, hk1⟩ :=
    (Equiv.symm_apply_eq σ).mpr hlast.symm
  let fwd (q : Fin (k - 1)) : Fin (k - 1) :=
    ⟨(σ ⟨q.val, by omega⟩).val, hlt σ hlast q⟩
  let bwd (q : Fin (k - 1)) : Fin (k - 1) :=
    ⟨(σ.symm ⟨q.val, by omega⟩).val, hlt σ.symm hlast_symm q⟩
  let τ : Equiv.Perm (Fin (k - 1)) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun q ↦ Fin.ext (by simp [fwd, bwd])
      right_inv := fun q ↦ Fin.ext (by simp [fwd, bwd]) }
  exact ⟨τ, fun q ↦ Fin.ext rfl⟩

private lemma mergePivotWeight_comp_perm {k n : ℕ} (p : Fin n → ℝ) (τ : Equiv.Perm (Fin (k - 1)))
    (a : Fin (k - 1) → Fin n) :
    mergePivotWeight p (a ∘ τ) = mergePivotWeight p a := by
  simp only [mergePivotWeight_apply, Function.comp_apply]
  exact Equiv.prod_comp τ (fun q ↦ p (a q))

private lemma mergePivotWeight_pos {k n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (a : Fin (k - 1) → Fin n) : 0 < mergePivotWeight p a := by
  rw [mergePivotWeight_apply]
  exact Finset.prod_pos fun q _ ↦ hp (a q)

private lemma mergePivotWeight_nonneg {k n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (a : Fin (k - 1) → Fin n) : 0 ≤ mergePivotWeight p a := by
  rw [mergePivotWeight_apply]
  exact Finset.prod_nonneg fun q _ ↦ hp (a q)

private lemma mergePrior_nonneg {k n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {A : CubicalTensor k n} (hA : IsNonnegTensor A) (j : Fin k → Fin n) :
    0 ≤ mergePrior p A j := by
  rw [mergePrior_def]
  split_ifs
  · exact mul_nonneg (mergePivotWeight_nonneg hp _) (isNonnegTensor_iff.mp hA j)
  · exact le_rfl

private lemma mergePrior_pos {k n : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {A : CubicalTensor k n} {j : Fin k → Fin n} (hAj : 0 < A j) :
    0 < mergePrior p A j := by
  rw [mergePrior_apply_of_le hk, ← mergePivotWeight_apply]
  exact mul_pos (mergePivotWeight_pos hp _) hAj

private lemma sum_mergePrior_rpow_pos {k n : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {A : CubicalTensor k n} (hA : IsNonnegTensor A) {v : Fin n → ℝ} (hv : ∀ r, 0 < v r)
    (a : Fin (k - 1) → Fin n) (hctx : ∃ r : Fin n, 0 < A (snocTuple a r)) :
    0 < ∑ r : Fin n, mergePrior p A (snocTuple a r) * (v r) ^ (mergePivotWeight p a) := by
  obtain ⟨r₀, hr₀⟩ := hctx
  refine Finset.sum_pos' (fun r _ ↦ mul_nonneg (mergePrior_nonneg (fun i ↦ (hp i).le) hA _)
      (Real.rpow_nonneg (hv r).le _))
    ⟨r₀, Finset.mem_univ _, mul_pos (mergePrior_pos hk hp hr₀) (Real.rpow_pos_of_pos (hv r₀) _)⟩

private lemma isSymmetricTensor_of_inv_sum {k n : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ)
    {A : CubicalTensor k n} (hA : IsBackSymmetric A) (v : Fin n → ℝ)
    {U : CubicalTensor (k - 1) n}
    (hU : ∀ a, U a * ∑ r : Fin n, mergePrior p A (snocTuple a r) *
      (v r) ^ (mergePivotWeight p a) = 1) :
    IsSymmetricTensor U := isSymmetricTensor_iff.mpr fun τ a ↦ by
  let S : (Fin (k - 1) → Fin n) → ℝ := fun b ↦
    ∑ r : Fin n, mergePrior p A (snocTuple b r) * (v r) ^ (mergePivotWeight p b)
  have hS_eq : S (a ∘ τ) = S a := Finset.sum_congr rfl fun r _ ↦ by
    simp only [mergePrior_snoc hk, mergePivotWeight_comp_perm, backSymm_snoc hA τ a r]
  have h1 : U (a ∘ τ) * S (a ∘ τ) = 1 := hU (a ∘ τ)
  have h2 : U a * S a = 1 := hU a
  have hS_ne : S a ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at h2; norm_num at h2
  rw [hS_eq] at h1
  exact mul_right_cancel₀ hS_ne (h1.trans h2.symm)

private lemma exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hsum : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hall
  push Not at hall
  have hle : ∑ i ∈ s, f i ≤ 0 := Finset.sum_nonpos fun i hi ↦ hall i hi
  linarith

private lemma tendsto_finset_sum_nhds {ι α : Type*} (s : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sinkhornMergeStep_fst (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ) :
    (sinkhornMergeStep K n lam p A (U, v)).1 = fun k a ↦
      if k ∈ Finset.Icc 2 K then U k a / mergeZeta k n p (A k) (U k) v a else U k a :=
  congrArg Prod.fst (sinkhornMergeStep_def K n lam p A (U, v))

private lemma sinkhornMergeStep_snd (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ)
    (A : LayeredTensor n) (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ)
    (j : Fin n) :
    (sinkhornMergeStep K n lam p A (U, v)).2 j =
      mergePhiInv K n lam p A (sinkhornMergeStep K n lam p A (U, v)).1 j (p j) := by
  have h1 := sinkhornMergeStep_fst K n lam p A U v
  have h2 := congrFun (congrArg Prod.snd (sinkhornMergeStep_def K n lam p A (U, v))) j
  dsimp only at h2
  rwa [← h1] at h2

/-! ### Core `mergePowScale`, `mergeZeta`, and `mergeXi` / `mergePhi` Identities -/

/-- The receiver marginal `ξ({U^{(k)}}, v)_j` coincides with the scalar receiver-scaling
function `Φ_j(v_j)` (`main.tex:969-972`). -/
theorem mergeXi_eq_mergePhi (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (v : Fin n → ℝ) (j : Fin n) :
    mergeXi K n lam p A U v j = mergePhi K n lam p A U j (v j) := by
  rw [mergeXi_apply, mergePhi_apply]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := one_le_of_mem_Icc hk
  congr 1
  rw [mergeStep_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mergePowScale_snoc hk1, ← mergePivotWeight_apply p a]
  ring

/-- Factored form of the pivot marginal `ζ^{(k)}(U, v)_a` (`eq:marginals-merge`,
`main.tex:915-918`). -/
theorem mergeZeta_eq_mul_sum {k n : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ) (A : CubicalTensor k n)
    (U : CubicalTensor (k - 1) n) (v : Fin n → ℝ) (a : Fin (k - 1) → Fin n) :
    mergeZeta k n p A U v a =
      U a * ∑ r : Fin n, mergePrior p A (snocTuple a r) * (v r) ^ (mergePivotWeight p a) := by
  rw [mergeZeta_apply, mergeOutSum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mergePowScale_snoc hk]
  ring

/-- A power-scaled merging tensor with nonnegative inputs, back-symmetric `A`, symmetric `U`, and
unit pivot marginals `ζ = 1` is output-stochastic. -/
theorem isOutputStochasticMerge_powScale {k n : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, 0 ≤ p i) {A : CubicalTensor k n} (hA_nn : IsNonnegTensor A)
    (hA_bs : IsBackSymmetric A) {U : CubicalTensor (k - 1) n} (hU_nn : IsNonnegTensor U)
    (hU_sym : IsSymmetricTensor U) {v : Fin n → ℝ} (hv : ∀ r, 0 ≤ v r)
    (hzeta : ∀ a : Fin (k - 1) → Fin n, mergeZeta k n p A U v a = 1) :
    IsOutputStochasticMerge (mergePowScale (mergePrior p A) p U v) := by
  refine isOutputStochasticMerge_iff.mpr
    ⟨?_, ?_, fun a ↦ (mergeZeta_apply k n p A U v a).symm.trans (hzeta a)⟩
  · refine isNonnegTensor_iff.mpr fun j ↦ ?_
    rw [mergePowScale_apply_of_le hk, ← mergePivotWeight_apply]
    exact mul_nonneg (mul_nonneg (mergePrior_nonneg hp hA_nn j)
      (isNonnegTensor_iff.mp hU_nn _)) (Real.rpow_nonneg (hv _) _)
  · refine isBackSymmetric_iff.mpr fun σ hσ j ↦ ?_
    obtain ⟨τ, hτ⟩ := restrictPerm_of_fix_last hk σ hσ
    have hinit : initTuple hk (j ∘ σ) = (initTuple hk j) ∘ τ := funext fun q ↦ by
      simp only [initTuple_apply, Function.comp_apply, hτ q]
    have hlast : (j ∘ σ) ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ =
        j ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := by
      simp only [Function.comp_apply,
        hσ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ (Nat.sub_add_cancel hk)]
    rw [mergePowScale_apply_of_le hk, mergePowScale_apply_of_le hk,
      mergePrior_apply_of_le hk, mergePrior_apply_of_le hk,
      ← mergePivotWeight_apply, ← mergePivotWeight_apply, hinit, hlast,
      mergePivotWeight_comp_perm, isBackSymmetric_iff.mp hA_bs σ hσ j,
      isSymmetricTensor_iff.mp hU_sym τ (initTuple hk j)]

/-! ### Lemma `lem:Phi-merge`: Well-Posedness of Receiver Scaling -/

/-- Under feasibility of `NonuniformMergeFeasible K n lam p A` and `p ∈ PosProbSimplex n`, every
receiver vertex `j` has at least one positive-weight hyperedge term in `Φ_j`
(`main.tex:991-996`). -/
theorem mergePhi_exists_pos_term {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    (hp : p ∈ PosProbSimplex n) (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k)
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty) :
    ∀ j : Fin n, ∃ k ∈ Finset.Icc 2 K, ∃ a : Fin (k - 1) → Fin n,
      0 < lam k ∧ 0 < A k (snocTuple a j) := by
  intro j
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  rcases hFeas with ⟨M, hM⟩
  rcases mem_nonuniformMergeFeasible_iff.mp hM with ⟨hAdm, hSupp, _⟩
  rcases mem_nonuniformMergeAdmissible_iff.mp hAdm with ⟨hStoch, hStep⟩
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 2 K, lam k * mergeStep (M k) p j := by
    rw [← nonuniformMergeStep_apply, hStep]
    exact hp_pos j
  have hM_nn {k} (hk : k ∈ Finset.Icc 2 K) : IsNonnegTensor (M k) :=
    (isOutputStochasticMerge_iff.mp (hStoch k hk)).1
  have hstep_nn {k} (hk : k ∈ Finset.Icc 2 K) : 0 ≤ mergeStep (M k) p j := by
    rw [mergeStep_apply]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg (Finset.prod_nonneg fun q _ ↦ (hp_pos _).le) (isNonnegTensor_iff.mp (hM_nn hk) _)
  obtain ⟨k, hk, hterm_pos⟩ := exists_pos_of_sum_pos hsum_pos
  have hlam_pos : 0 < lam k := by
    rcases (hlam k hk).eq_or_lt with h0 | hpos
    · simp [← h0] at hterm_pos
    · exact hpos
  have hstep_pos : 0 < mergeStep (M k) p j := by
    have := hstep_nn hk
    nlinarith
  rw [mergeStep_apply] at hstep_pos
  obtain ⟨a, _, ha_pos⟩ := exists_pos_of_sum_pos hstep_pos
  have hM_pos : 0 < M k (snocTuple a j) := by
    have hprod_pos : 0 < ∏ q : Fin (k - 1), p (a q) := Finset.prod_pos fun _ _ ↦ hp_pos _
    have := isNonnegTensor_iff.mp (hM_nn hk) (snocTuple a j)
    nlinarith
  have hA_ne : A k (snocTuple a j) ≠ 0 := fun h0 ↦
    hM_pos.ne' (supportSubset_iff.mp (hSupp k hk) _ h0)
  have hA_pos : 0 < A k (snocTuple a j) :=
    lt_of_le_of_ne (isNonnegTensor_iff.mp (hA k hk) _) hA_ne.symm
  exact ⟨k, hk, a, hlam_pos, hA_pos⟩

/-- Exact derivative formula for `Φ_j` on `(0, ∞)` (`main.tex:996-1010`). -/
theorem mergePhi_hasDerivAt (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (mergePhi K n lam p A U j)
      (∑ k ∈ Finset.Icc 2 K, lam k * ∑ a : Fin (k - 1) → Fin n,
        (mergePivotWeight p a) ^ 2 * mergePrior p (A k) (snocTuple a j) * U k a *
          s ^ (mergePivotWeight p a - 1)) s := by
  have hterm (k : ℕ) (a : Fin (k - 1) → Fin n) :
      HasDerivAt
        (fun x : ℝ ↦ mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
          x ^ (mergePivotWeight p a))
        ((mergePivotWeight p a) ^ 2 * mergePrior p (A k) (snocTuple a j) * U k a *
          s ^ (mergePivotWeight p a - 1)) s := by
    have hr := (Real.hasDerivAt_rpow_const (p := mergePivotWeight p a) (Or.inl hs.ne')).const_mul
      (mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a)
    convert hr using 1
    ring
  have houter : ∀ k ∈ Finset.Icc 2 K,
      HasDerivAt
        (fun x : ℝ ↦ lam k * ∑ a : Fin (k - 1) → Fin n,
          mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
            x ^ (mergePivotWeight p a))
        (lam k * ∑ a : Fin (k - 1) → Fin n,
          (mergePivotWeight p a) ^ 2 * mergePrior p (A k) (snocTuple a j) * U k a *
            s ^ (mergePivotWeight p a - 1)) s := fun k _ ↦ by
    have hsum := HasDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦ hterm k a
    simpa only [Finset.sum_apply] using hsum.const_mul (lam k)
  have hf_eq : mergePhi K n lam p A U j =
      ∑ k ∈ Finset.Icc 2 K, fun x : ℝ ↦
        lam k * ∑ a : Fin (k - 1) → Fin n,
          mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
            x ^ (mergePivotWeight p a) := by
    ext x
    simp only [mergePhi_apply, Finset.sum_apply]
  rw [hf_eq]
  exact HasDerivAt.sum houter

/-- Strict positivity of the derivative `Φ_j'(s) > 0` for `s > 0` (`main.tex:1009-1010`). -/
theorem mergePhi_deriv_pos {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) {s : ℝ} (hs : 0 < s) :
    0 < ∑ k ∈ Finset.Icc 2 K, lam k * ∑ a : Fin (k - 1) → Fin n,
      (mergePivotWeight p a) ^ 2 * mergePrior p (A k) (snocTuple a j) * U k a *
        s ^ (mergePivotWeight p a - 1) := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  obtain ⟨k₀, hk₀, a₀, hlam₀, hA₀⟩ := mergePhi_exists_pos_term hp hlam hA hFeas j
  have hk₀1 : 1 ≤ k₀ := one_le_of_mem_Icc hk₀
  have ht_nn {k} (hk : k ∈ Finset.Icc 2 K) (a : Fin (k - 1) → Fin n) :
      0 ≤ (mergePivotWeight p a) ^ 2 * mergePrior p (A k) (snocTuple a j) * U k a *
        s ^ (mergePivotWeight p a - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (mergePrior_nonneg (fun i ↦ (hp_pos i).le) (hA k hk) _))
      (isPosTensor_iff.mp (hU k hk) a).le) (Real.rpow_nonneg hs.le _)
  refine Finset.sum_pos' (fun k hk ↦ mul_nonneg (hlam k hk) (Finset.sum_nonneg fun a _ ↦
    ht_nn hk a)) ⟨k₀, hk₀, mul_pos hlam₀ (Finset.sum_pos' (fun a _ ↦ ht_nn hk₀ a)
      ⟨a₀, Finset.mem_univ _, mul_pos (mul_pos (mul_pos
        (sq_pos_of_pos (mergePivotWeight_pos hp_pos a₀)) (mergePrior_pos hk₀1 hp_pos hA₀))
        (isPosTensor_iff.mp (hU k₀ hk₀) a₀)) (Real.rpow_pos_of_pos hs _)⟩)⟩

/-- Continuity of `Φ_j` on `(0, ∞)` (`lem:Phi-merge`, `main.tex:975-991`). -/
theorem mergePhi_continuousOn_Ioi (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) :
    ContinuousOn (mergePhi K n lam p A U j) (Set.Ioi 0) := fun _ hs ↦
  (mergePhi_hasDerivAt K n lam p A U j hs).continuousAt.continuousWithinAt

/-- Smoothness (`C^∞`) of `Φ_j` on `(0, ∞)` (`lem:Phi-merge`, `main.tex:978-981`). -/
theorem mergePhi_contDiffOn_Ioi (K n : ℕ) (lam : ℕ → ℝ) (p : Fin n → ℝ) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mergePhi K n lam p A U j) (Set.Ioi 0) := by
  have hf_eq : mergePhi K n lam p A U j = fun s : ℝ ↦
      ∑ k ∈ Finset.Icc 2 K, lam k * ∑ a : Fin (k - 1) → Fin n,
        mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
          s ^ (mergePivotWeight p a) := by
    ext s
    exact mergePhi_apply K n lam p A U j s
  rw [hf_eq]
  refine ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (ContDiffOn.sum fun a _ ↦ ?_)
  exact contDiffOn_const.mul fun s hs ↦
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hs)).contDiffWithinAt

/-- Strict monotonicity of `Φ_j` on `(0, ∞)` (`lem:Phi-merge`, `main.tex:1012`). -/
theorem mergePhi_strictMonoOn_Ioi {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) :
    StrictMonoOn (mergePhi K n lam p A U j) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (mergePhi_continuousOn_Ioi K n lam p A U j)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(mergePhi_hasDerivAt K n lam p A U j hx).deriv]
  exact mergePhi_deriv_pos hp hlam hA hFeas hU j hx

/-- Strict positivity `Φ_j(s) > 0` for `s > 0` (`lem:Phi-merge`, `main.tex:979`). -/
theorem mergePhi_pos_of_pos {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) {s : ℝ} (hs : 0 < s) :
    0 < mergePhi K n lam p A U j s := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  obtain ⟨k₀, hk₀, a₀, hlam₀, hA₀⟩ := mergePhi_exists_pos_term hp hlam hA hFeas j
  have hk₀1 : 1 ≤ k₀ := one_le_of_mem_Icc hk₀
  have ht_nn {k} (hk : k ∈ Finset.Icc 2 K) (a : Fin (k - 1) → Fin n) :
      0 ≤ mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
        s ^ (mergePivotWeight p a) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mergePivotWeight_nonneg (fun i ↦ (hp_pos i).le) a)
      (mergePrior_nonneg (fun i ↦ (hp_pos i).le) (hA k hk) _))
      (isPosTensor_iff.mp (hU k hk) a).le) (Real.rpow_nonneg hs.le _)
  rw [mergePhi_apply]
  refine Finset.sum_pos' (fun k hk ↦ mul_nonneg (hlam k hk)
    (Finset.sum_nonneg fun a _ ↦ ht_nn hk a)) ⟨k₀, hk₀, mul_pos hlam₀
      (Finset.sum_pos' (fun a _ ↦ ht_nn hk₀ a) ⟨a₀, Finset.mem_univ _, mul_pos (mul_pos (mul_pos
        (mergePivotWeight_pos hp_pos a₀) (mergePrior_pos hk₀1 hp_pos hA₀))
        (isPosTensor_iff.mp (hU k₀ hk₀) a₀)) (Real.rpow_pos_of_pos hs _)⟩)⟩

/-- Right-hand limit `lim_{s → 0⁺} Φ_j(s) = 0` (`main.tex:1012`). -/
theorem mergePhi_tendsto_zero (K : ℕ) {n : ℕ} (lam : ℕ → ℝ) {p : Fin n → ℝ}
    (hp : p ∈ PosProbSimplex n) (A : LayeredTensor n)
    (U : (k : ℕ) → CubicalTensor (k - 1) n) (j : Fin n) :
    Filter.Tendsto (mergePhi K n lam p A U j) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have htend_zero : Filter.Tendsto (mergePhi K n lam p A U j) (nhds 0) (nhds 0) := by
    have hterm (k : ℕ) (a : Fin (k - 1) → Fin n) :
        Filter.Tendsto
          (fun s : ℝ ↦ mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
            s ^ (mergePivotWeight p a))
          (nhds 0) (nhds 0) := by
      have hω := mergePivotWeight_pos hp_pos a
      have hr : Filter.Tendsto (fun s : ℝ ↦ s ^ (mergePivotWeight p a)) (nhds 0) (nhds 0) := by
        have ht := ((Real.continuous_rpow_const hω.le).continuousAt (x := 0)).tendsto
        rwa [Real.zero_rpow hω.ne'] at ht
      simpa only [mul_zero] using hr.const_mul
        (mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a)
    have houter : ∀ k ∈ Finset.Icc 2 K,
        Filter.Tendsto
          (fun s : ℝ ↦ lam k * ∑ a : Fin (k - 1) → Fin n,
            mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
              s ^ (mergePivotWeight p a))
          (nhds 0) (nhds 0) := fun k _ ↦ by
      have hs := tendsto_finset_sum_nhds (Finset.univ : Finset (Fin (k - 1) → Fin n))
        fun a _ ↦ hterm k a
      simp only [Finset.sum_const_zero] at hs
      simpa only [mul_zero] using hs.const_mul (lam k)
    have hsum := tendsto_finset_sum_nhds (Finset.Icc 2 K) houter
    simp only [Finset.sum_const_zero] at hsum
    rwa [mergePhi_def]
  exact htend_zero.mono_left nhdsWithin_le_nhds

/-- Upper limit `lim_{s → +∞} Φ_j(s) = +∞` (`main.tex:1012`). -/
theorem mergePhi_tendsto_atTop {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) :
    Filter.Tendsto (mergePhi K n lam p A U j) Filter.atTop Filter.atTop := by
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  obtain ⟨k₀, hk₀, a₀, hlam₀, hA₀⟩ := mergePhi_exists_pos_term hp hlam hA hFeas j
  have hk₀1 : 1 ≤ k₀ := one_le_of_mem_Icc hk₀
  let ω₀ : ℝ := mergePivotWeight p a₀
  let c₀ : ℝ := lam k₀ * (ω₀ * mergePrior p (A k₀) (snocTuple a₀ j) * U k₀ a₀)
  have hω₀ : 0 < ω₀ := mergePivotWeight_pos hp_pos a₀
  have hc₀ : 0 < c₀ := mul_pos hlam₀ (mul_pos (mul_pos hω₀ (mergePrior_pos hk₀1 hp_pos hA₀))
    (isPosTensor_iff.mp (hU k₀ hk₀) a₀))
  have hbound : ∀ᶠ s : ℝ in Filter.atTop, c₀ * s ^ ω₀ ≤ mergePhi K n lam p A U j s := by
    refine Filter.eventually_atTop.mpr ⟨0, fun s hs ↦ ?_⟩
    have ht_nn {k} (hk : k ∈ Finset.Icc 2 K) (a : Fin (k - 1) → Fin n) :
        0 ≤ mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
          s ^ (mergePivotWeight p a) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mergePivotWeight_nonneg (fun i ↦ (hp_pos i).le) a)
        (mergePrior_nonneg (fun i ↦ (hp_pos i).le) (hA k hk) _))
        (isPosTensor_iff.mp (hU k hk) a).le) (Real.rpow_nonneg hs _)
    have hinner : ω₀ * mergePrior p (A k₀) (snocTuple a₀ j) * U k₀ a₀ * s ^ ω₀ ≤
        ∑ a : Fin (k₀ - 1) → Fin n,
          mergePivotWeight p a * mergePrior p (A k₀) (snocTuple a j) * U k₀ a *
            s ^ (mergePivotWeight p a) :=
      Finset.single_le_sum (fun a _ ↦ ht_nn hk₀ a) (Finset.mem_univ a₀)
    have houter : lam k₀ * (ω₀ * mergePrior p (A k₀) (snocTuple a₀ j) * U k₀ a₀ * s ^ ω₀) ≤
        mergePhi K n lam p A U j s := by
      rw [mergePhi_apply]
      refine le_trans (mul_le_mul_of_nonneg_left hinner hlam₀.le) ?_
      exact Finset.single_le_sum
        (f := fun k ↦ lam k * ∑ a : Fin (k - 1) → Fin n,
          mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) * U k a *
            s ^ (mergePivotWeight p a))
        (fun k hk ↦ mul_nonneg (hlam k hk) (Finset.sum_nonneg fun a _ ↦ ht_nn hk a)) hk₀
    simpa only [c₀, mul_assoc] using houter
  exact Filter.tendsto_atTop_mono' Filter.atTop hbound
    ((tendsto_rpow_atTop hω₀).const_mul_atTop hc₀)

/-- `Φ_j` is a bijection from `(0, ∞)` onto `(0, ∞)` (`lem:Phi-merge`, `main.tex:978-981`). -/
theorem mergePhi_bijOn_Ioi {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) :
    Set.BijOn (mergePhi K n lam p A U j) (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun s hs ↦ mergePhi_pos_of_pos hp hlam hA hFeas hU j hs,
    (mergePhi_strictMonoOn_Ioi hp hlam hA hFeas hU j).injOn, fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := hy
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    (((mergePhi_tendsto_zero K lam hp A U j).eventually (gt_mem_nhds hy_pos)).and
      self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hab⟩ :=
    (((mergePhi_tendsto_atTop hp hlam hA hFeas hU j).eventually_gt_atTop y).and
      (Filter.eventually_ge_atTop a)).exists
  have hcont : ContinuousOn (mergePhi K n lam p A U j) (Set.Icc a b) :=
    (mergePhi_continuousOn_Ioi K n lam p A U j).mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_lt.le, hb_gt.le⟩
  exact ⟨s, lt_of_lt_of_le ha_pos hs_mem.1, hs_eq⟩

/-- Unique existence of a positive solution `s > 0` to `Φ_j(s) = y` for every `y > 0`
(`lem:Phi-merge`, `main.tex:981-985`). -/
theorem existsUnique_mergePhi_eq {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) {y : ℝ} (hy : 0 < y) :
    ∃! s : ℝ, 0 < s ∧ mergePhi K n lam p A U j s = y := by
  have hbij := mergePhi_bijOn_Ioi hp hlam hA hFeas hU j
  obtain ⟨s, hs, hseq⟩ := hbij.surjOn hy
  exact ⟨s, ⟨hs, hseq⟩, fun s' ⟨hs', hseq'⟩ ↦ hbij.injOn hs' hs (hseq'.trans hseq.symm)⟩

/-- Strict positivity of `Φ_j⁻¹(y)` for every `y > 0`. -/
theorem mergePhiInv_pos {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) {y : ℝ} (hy : 0 < y) :
    0 < mergePhiInv K n lam p A U j y := by
  classical
  have hex : ∃ s : ℝ, 0 < s ∧ mergePhi K n lam p A U j s = y :=
    (existsUnique_mergePhi_eq hp hlam hA hFeas hU j hy).exists
  rw [mergePhiInv_def]
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1

/-- Right-inverse identity `Φ_j(Φ_j⁻¹(y)) = y` for every `y > 0`. -/
theorem mergePhi_mergePhiInv {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) {y : ℝ} (hy : 0 < y) :
    mergePhi K n lam p A U j (mergePhiInv K n lam p A U j y) = y := by
  classical
  have hex : ∃ s : ℝ, 0 < s ∧ mergePhi K n lam p A U j s = y :=
    (existsUnique_mergePhi_eq hp hlam hA hFeas hU j hy).exists
  rw [mergePhiInv_def]
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).2

/-- Left-inverse identity `Φ_j⁻¹(Φ_j(s)) = s` for every `s > 0`. -/
theorem mergePhiInv_mergePhi {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} (hp : p ∈ PosProbSimplex n)
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (j : Fin n) {s : ℝ} (hs : 0 < s) :
    mergePhiInv K n lam p A U j (mergePhi K n lam p A U j s) = s := by
  have hy := mergePhi_pos_of_pos hp hlam hA hFeas hU j hs
  exact (mergePhi_bijOn_Ioi hp hlam hA hFeas hU j).injOn
    (mergePhiInv_pos hp hlam hA hFeas hU j hy) hs
    (mergePhi_mergePhiInv hp hlam hA hFeas hU j hy)

/-! ### Algorithm 2 One-Step Invariants, Power-Weighted Gauge Symmetry, and Fixed Points -/

private lemma merge_ctx_exists_pos_of_feasible {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A : LayeredTensor n} (hA_nn : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty) :
    ∀ k ∈ Finset.Icc 2 K, ∀ a : Fin (k - 1) → Fin n, ∃ r : Fin n, 0 < A k (snocTuple a r) := by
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
  refine ⟨r, lt_of_le_of_ne (isNonnegTensor_iff.mp (hA_nn k hk) _) fun h0 ↦ ?_⟩
  linarith [supportSubset_iff.mp (hSupp k hk) (snocTuple a r) h0.symm]

/-- One cycle of `sinkhornMergeStep` preserves strict positivity, yields symmetric `U⁺` from
back-symmetric `A`, normalizes `ζ^{(k)}(U⁺, v) = 1`, and achieves exact stationarity
`ξ(U⁺, v⁺) = p` (`alg:sinkhorn-merge-nonuniform`, `main.tex:1137-1190`). -/
theorem sinkhornMergeStep_pos_symm_zeta_xi {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ}
    {A : LayeredTensor n} {U : (k : ℕ) → CubicalTensor (k - 1) n} {v : Fin n → ℝ}
    (hp : p ∈ PosProbSimplex n) (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k)
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (hv : ∀ r : Fin n, 0 < v r) :
    let Uv' := sinkhornMergeStep K n lam p A (U, v)
    (∀ k ∈ Finset.Icc 2 K, IsPosTensor (Uv'.1 k) ∧ IsSymmetricTensor (Uv'.1 k)) ∧
      (∀ r : Fin n, 0 < Uv'.2 r) ∧
      (∀ k ∈ Finset.Icc 2 K, ∀ a : Fin (k - 1) → Fin n,
        mergeZeta k n p (A k) (Uv'.1 k) v a = 1) ∧
      mergeXi K n lam p A Uv'.1 Uv'.2 = p := by
  intro Uv'
  have hctx := merge_ctx_exists_pos_of_feasible (fun k hk ↦ (hA k hk).1) hFeas
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  let S : (k : ℕ) → (Fin (k - 1) → Fin n) → ℝ := fun k a ↦
    ∑ r : Fin n, mergePrior p (A k) (snocTuple a r) * (v r) ^ (mergePivotWeight p a)
  have hS_pos {k} (hk : k ∈ Finset.Icc 2 K) (a : Fin (k - 1) → Fin n) : 0 < S k a :=
    sum_mergePrior_rpow_pos (one_le_of_mem_Icc hk) hp_pos (hA k hk).1 hv a (hctx k hk a)
  have hU'_eq {k} (hk : k ∈ Finset.Icc 2 K) (a : Fin (k - 1) → Fin n) :
      Uv'.1 k a = 1 / S k a := by
    dsimp [Uv']
    rw [sinkhornMergeStep_fst]
    dsimp only
    rw [ite_eq_left_iff.mpr (absurd hk), mergeZeta_eq_mul_sum (one_le_of_mem_Icc hk)]
    have hU_ne := (isPosTensor_iff.mp (hU k hk) a).ne'
    have hS_ne := (hS_pos hk a).ne'
    change U k a / (U k a * S k a) = 1 / S k a
    field_simp [hU_ne, hS_ne]
  have hU'_pos (k : ℕ) (hk : k ∈ Finset.Icc 2 K) : IsPosTensor (Uv'.1 k) :=
    isPosTensor_iff.mpr fun a ↦ by
      rw [hU'_eq hk a]
      exact one_div_pos.mpr (hS_pos hk a)
  have hzeta (k : ℕ) (hk : k ∈ Finset.Icc 2 K) (a : Fin (k - 1) → Fin n) :
      mergeZeta k n p (A k) (Uv'.1 k) v a = 1 := by
    rw [mergeZeta_eq_mul_sum (one_le_of_mem_Icc hk), hU'_eq hk a]
    exact one_div_mul_cancel (hS_pos hk a).ne'
  have hU'_symm (k : ℕ) (hk : k ∈ Finset.Icc 2 K) : IsSymmetricTensor (Uv'.1 k) :=
    isSymmetricTensor_of_inv_sum (one_le_of_mem_Icc hk) p (hA k hk).2 v fun a ↦ by
      rw [← mergeZeta_eq_mul_sum (one_le_of_mem_Icc hk), hzeta k hk a]
  have hA_nn : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) := fun k hk ↦ (hA k hk).1
  refine ⟨fun k hk ↦ ⟨hU'_pos k hk, hU'_symm k hk⟩, fun r ↦ ?_, hzeta, funext fun j ↦ ?_⟩
  · dsimp [Uv']
    rw [sinkhornMergeStep_snd]
    exact mergePhiInv_pos hp hlam hA_nn hFeas hU'_pos r (hp_pos r)
  · rw [mergeXi_eq_mergePhi]
    have hv'_eq : Uv'.2 j = mergePhiInv K n lam p A Uv'.1 j (p j) :=
      sinkhornMergeStep_snd K n lam p A U v j
    rw [hv'_eq]
    exact mergePhi_mergePhiInv hp hlam hA_nn hFeas hU'_pos j (hp_pos j)

/-- Power-weighted gauge invariance of `mergePowScale` under
`(U, v) ↦ (d ^ ω_a * U_a, d⁻¹ • v)` for `d > 0` and `v ≥ 0`. -/
theorem mergePowScale_gauge {k n : ℕ} (K : CubicalTensor k n) (p : Fin n → ℝ)
    (U : CubicalTensor (k - 1) n) {d : ℝ} (hd : 0 < d) (v : Fin n → ℝ) (hv : ∀ r, 0 ≤ v r) :
    mergePowScale K p (fun a ↦ d ^ (mergePivotWeight p a) * U a) (d⁻¹ • v) =
      mergePowScale K p U v := by
  ext j
  by_cases hk : 1 ≤ k
  · simp only [mergePowScale_apply_of_le hk, Pi.smul_apply, smul_eq_mul, ← mergePivotWeight_apply]
    set ω := mergePivotWeight p (initTuple hk j)
    rw [Real.mul_rpow (inv_pos.mpr hd).le (hv _)]
    calc K j * (d ^ ω * U (initTuple hk j)) * ((d⁻¹) ^ ω * v (j ⟨k - 1, by omega⟩) ^ ω)
        = (d ^ ω * (d⁻¹) ^ ω) *
            (K j * U (initTuple hk j) * v (j ⟨k - 1, by omega⟩) ^ ω) := by ring
      _ = (d * d⁻¹) ^ ω * (K j * U (initTuple hk j) * v (j ⟨k - 1, by omega⟩) ^ ω) := by
          rw [← Real.mul_rpow hd.le (inv_pos.mpr hd).le]
      _ = K j * U (initTuple hk j) * v (j ⟨k - 1, by omega⟩) ^ ω := by
          rw [mul_inv_cancel₀ hd.ne', Real.one_rpow, one_mul]
  · simp [mergePowScale_def, hk]

/-- Power-weighted gauge equivariance of `sinkhornMergeStep` under
`(U^{(k)}_a, v_j) ↦ (d ^ ω^{(k)}_a U^{(k)}_a, d⁻¹ v_j)` for `d > 0`. -/
theorem sinkhornMergeStep_gauge {K n : ℕ} {lam : ℕ → ℝ} {p : Fin n → ℝ} {A : LayeredTensor n}
    {U : (k : ℕ) → CubicalTensor (k - 1) n} {v : Fin n → ℝ}
    (hp : p ∈ PosProbSimplex n) (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k)
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (hv : ∀ r : Fin n, 0 < v r)
    {d : ℝ} (hd : 0 < d) :
    let U_sc : (k : ℕ) → CubicalTensor (k - 1) n := fun k a ↦
      if k ∈ Finset.Icc 2 K then d ^ (mergePivotWeight p a) * U k a else U k a
    let Uv' := sinkhornMergeStep K n lam p A (U, v)
    let U'_sc : (k : ℕ) → CubicalTensor (k - 1) n := fun k a ↦
      if k ∈ Finset.Icc 2 K then d ^ (mergePivotWeight p a) * Uv'.1 k a else Uv'.1 k a
    sinkhornMergeStep K n lam p A (U_sc, d⁻¹ • v) = (U'_sc, d⁻¹ • Uv'.2) := by
  intro U_sc Uv' U'_sc
  have hstep := sinkhornMergeStep_pos_symm_zeta_xi hp hlam hA hFeas hU hv
  have hUv'_pos : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (Uv'.1 k) := fun k hk ↦ (hstep.1 k hk).1
  have hv'_pos : ∀ r : Fin n, 0 < Uv'.2 r := hstep.2.1
  have hU'_sc_eq : (sinkhornMergeStep K n lam p A (U_sc, d⁻¹ • v)).1 = U'_sc := by
    ext k a
    simp only [U'_sc, Uv', sinkhornMergeStep_fst]
    by_cases hk : k ∈ Finset.Icc 2 K
    · have hzeta_eq : mergeZeta k n p (A k)
          (fun b ↦ d ^ (mergePivotWeight p b) * U k b) (d⁻¹ • v) a =
          mergeZeta k n p (A k) (U k) v a := by
        rw [mergeZeta_apply, mergeZeta_apply,
          mergePowScale_gauge (mergePrior p (A k)) p (U k) hd v fun r ↦ (hv r).le]
      simp only [U_sc, hk, ↓reduceIte, hzeta_eq, mul_div_assoc]
    · simp only [U_sc, hk, ↓reduceIte]
  refine Prod.ext hU'_sc_eq (funext fun j ↦ ?_)
  have hU'_sc_pos : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U'_sc k) := fun k hk ↦
    isPosTensor_iff.mpr fun a ↦ by
      simp only [U'_sc, hk, ↓reduceIte]
      exact mul_pos (Real.rpow_pos_of_pos hd _) (isPosTensor_iff.mp (hUv'_pos k hk) a)
  have hphi_eq : mergePhi K n lam p A U'_sc j (d⁻¹ * Uv'.2 j) =
      mergePhi K n lam p A Uv'.1 j (Uv'.2 j) := by
    rw [mergePhi_apply, mergePhi_apply]
    refine Finset.sum_congr rfl fun k hk ↦ congr_arg (lam k * ·)
      (Finset.sum_congr rfl fun a _ ↦ ?_)
    simp only [U'_sc, hk, ↓reduceIte]
    set ω := mergePivotWeight p a
    rw [Real.mul_rpow (inv_pos.mpr hd).le (hv'_pos j).le]
    calc mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) *
          (d ^ ω * Uv'.1 k a) * ((d⁻¹) ^ ω * Uv'.2 j ^ ω)
        = (d * d⁻¹) ^ ω * (mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) *
            Uv'.1 k a * Uv'.2 j ^ ω) := by
          rw [Real.mul_rpow hd.le (inv_pos.mpr hd).le]; ring
      _ = mergePivotWeight p a * mergePrior p (A k) (snocTuple a j) *
            Uv'.1 k a * Uv'.2 j ^ ω := by
          rw [mul_inv_cancel₀ hd.ne', Real.one_rpow, one_mul]
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hv'_phi : mergePhi K n lam p A Uv'.1 j (Uv'.2 j) = p j := by
    rw [show Uv'.2 j = mergePhiInv K n lam p A Uv'.1 j (p j) from
      sinkhornMergeStep_snd K n lam p A U v j]
    exact mergePhi_mergePhiInv hp hlam (fun k hk ↦ (hA k hk).1) hFeas hUv'_pos j (hp_pos j)
  have hlhs : (sinkhornMergeStep K n lam p A (U_sc, d⁻¹ • v)).2 j =
      mergePhiInv K n lam p A U'_sc j (p j) := by
    rw [sinkhornMergeStep_snd, hU'_sc_eq]
  rw [hlhs]
  change _ = (d⁻¹ • Uv'.2) j
  rw [Pi.smul_apply, smul_eq_mul, ← hv'_phi, ← hphi_eq]
  exact mergePhiInv_mergePhi hp hlam (fun k hk ↦ (hA k hk).1) hFeas hU'_sc_pos j
    (mul_pos (inv_pos.mpr hd) (hv'_pos j))

/-- A strictly positive pair `(U, v)` is a fixed point of `sinkhornMergeStep` if and only if the
induced power-scaled tensor family `MStar` is feasible in `NonuniformMergeFeasible K n lam p A`. -/
theorem sinkhornMergeStep_fixedPoint_iff {K n : ℕ} {lam : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.Icc 2 K, 0 ≤ lam k) {p : Fin n → ℝ} (hp : p ∈ PosProbSimplex n)
    {A : LayeredTensor n}
    (hA : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) ∧ IsBackSymmetric (A k))
    (hFeas : (NonuniformMergeFeasible K n lam p A).Nonempty)
    {U : (k : ℕ) → CubicalTensor (k - 1) n} {v : Fin n → ℝ}
    (hU : ∀ k ∈ Finset.Icc 2 K, IsPosTensor (U k)) (hv : ∀ r : Fin n, 0 < v r) :
    let MStar : LayeredTensor n := fun k ↦
      if k ∈ Finset.Icc 2 K then mergePowScale (mergePrior p (A k)) p (U k) v else 0
    sinkhornMergeStep K n lam p A (U, v) = (U, v) ↔
      MStar ∈ NonuniformMergeFeasible K n lam p A := by
  intro MStar
  have hp_pos := (mem_posProbSimplex_iff.mp hp).2
  have hA_nn : ∀ k ∈ Finset.Icc 2 K, IsNonnegTensor (A k) := fun k hk ↦ (hA k hk).1
  have hM {k : ℕ} (hk : k ∈ Finset.Icc 2 K) :
      MStar k = mergePowScale (mergePrior p (A k)) p (U k) v :=
    ite_eq_left_iff.mpr (absurd hk)
  have hstep_eq : nonuniformMergeStep K n lam MStar p = mergeXi K n lam p A U v := by
    ext j
    rw [nonuniformMergeStep_apply, mergeXi_apply]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hM hk]
  constructor
  · intro hfix
    have hU' : (sinkhornMergeStep K n lam p A (U, v)).1 = U := congrArg Prod.fst hfix
    have hzeta (k : ℕ) (hk : k ∈ Finset.Icc 2 K) (a : Fin (k - 1) → Fin n) :
        mergeZeta k n p (A k) (U k) v a = 1 := by
      have hdiv : U k a / mergeZeta k n p (A k) (U k) v a = U k a := by
        have h := congrFun (congrFun hU' k) a
        rw [sinkhornMergeStep_fst] at h
        simpa only [hk, ↓reduceIte] using h
      have hz_ne : mergeZeta k n p (A k) (U k) v a ≠ 0 := fun h0 ↦ by
        rw [h0, div_zero] at hdiv
        exact (isPosTensor_iff.mp (hU k hk) a).ne' hdiv.symm
      rw [div_eq_iff hz_ne] at hdiv
      exact mul_left_cancel₀ (isPosTensor_iff.mp (hU k hk) a).ne'
        (by linarith [hdiv])
    have hU_symm (k : ℕ) (hk : k ∈ Finset.Icc 2 K) : IsSymmetricTensor (U k) :=
      isSymmetricTensor_of_inv_sum (one_le_of_mem_Icc hk) p (hA k hk).2 v fun a ↦ by
        rw [← mergeZeta_eq_mul_sum (one_le_of_mem_Icc hk), hzeta k hk a]
    have hv' (j : Fin n) : mergePhiInv K n lam p A U j (p j) = v j := by
      have h := congrFun (congrArg Prod.snd hfix) j
      rw [sinkhornMergeStep_snd, hU'] at h
      exact h
    have hxi : mergeXi K n lam p A U v = p := by
      ext j
      rw [mergeXi_eq_mergePhi, ← hv' j]
      exact mergePhi_mergePhiInv hp hlam hA_nn hFeas hU j (hp_pos j)
    rw [mem_nonuniformMergeFeasible_iff, mem_nonuniformMergeAdmissible_iff]
    refine ⟨⟨fun k hk ↦ hM hk ▸ isOutputStochasticMerge_powScale (one_le_of_mem_Icc hk)
        (fun i ↦ (hp_pos i).le) (hA k hk).1 (hA k hk).2
        (isNonnegTensor_iff.mpr fun a ↦ (isPosTensor_iff.mp (hU k hk) a).le)
        (hU_symm k hk) (fun r ↦ (hv r).le) (hzeta k hk),
      hstep_eq.trans hxi⟩,
      fun k hk ↦ supportSubset_iff.mpr fun j hj ↦ by
        rw [hM hk, mergePowScale_apply_of_le (one_le_of_mem_Icc hk),
          mergePrior_apply_of_le (one_le_of_mem_Icc hk), hj]
        ring,
      fun k hk ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hk)⟩
  · intro hMFeas
    rcases mem_nonuniformMergeAdmissible_iff.mp
        (mem_nonuniformMergeFeasible_iff.mp hMFeas).1 with ⟨hStoch, hStep⟩
    have hU' : (sinkhornMergeStep K n lam p A (U, v)).1 = U := by
      ext k a
      rw [sinkhornMergeStep_fst]
      by_cases hk : k ∈ Finset.Icc 2 K
      · have hz : mergeZeta k n p (A k) (U k) v a = 1 := by
          rw [mergeZeta_apply, ← hM hk]
          exact (isOutputStochasticMerge_iff.mp (hStoch k hk)).2.2 a
        simp only [hk, ↓reduceIte, hz, div_one]
      · simp only [hk, ↓reduceIte]
    refine Prod.ext hU' (funext fun j ↦ ?_)
    rw [sinkhornMergeStep_snd, hU']
    have hphi_eq : mergePhi K n lam p A U j (v j) = p j := by
      rw [← mergeXi_eq_mergePhi, ← hstep_eq, hStep]
    rw [← hphi_eq]
    exact mergePhiInv_mergePhi hp hlam hA_nn hFeas hU j (hv j)

end Papers.arxiv_2603_12098
