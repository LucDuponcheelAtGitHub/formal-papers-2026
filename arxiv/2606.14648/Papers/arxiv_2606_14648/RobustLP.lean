module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Chumpitaz-Flores, My Duong, Juan S.
   Borrero, Kaixun Hua, "Which Directions Matter? Sparse Design for Affine Robust Optimization",
   arXiv:2606.14648 (v1), https://arxiv.org/abs/2606.14648v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_14648.Formulation
public import Mathlib.Data.Fintype.Option
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Lattice

/-!
# Directional Relevance in the Robust Linear Programming Template (`arXiv:2606.14648v1`)

Lean 4 formalization under standard Lean axioms of Appendix D (*Directional relevance in the robust
LP template*) of Pedro Chumpitaz-Flores, My Duong, Juan S. Borrero, and
Kaixun Hua, *Which Directions Matter? Sparse Design for Affine Robust Optimization*
(`arXiv:2606.14648v1`, <https://arxiv.org/abs/2606.14648v1>).

## Main declarations

- **Dictionary and robust LP value**: `Papers.arxiv_2606_14648.augAtomVec`,
  `Papers.arxiv_2606_14648.augIndexFinset`, `Papers.arxiv_2606_14648.atomicVecSet`,
  `Papers.arxiv_2606_14648.robustLPObj`, `Papers.arxiv_2606_14648.robustLPVal`,
  `Papers.arxiv_2606_14648.sSup_dotProduct_atomicVecSet`,
  `Papers.arxiv_2606_14648.robustLPObj_eq_sSup`.
- **Epigraph primal, dual, and strong duality**:
  `Papers.arxiv_2606_14648.IsEpigraphPrimalFeasible`,
  `Papers.arxiv_2606_14648.IsEpigraphPrimalOptimal`,
  `Papers.arxiv_2606_14648.IsRobustDualFeasible`,
  `Papers.arxiv_2606_14648.IsRobustDualOptimal`,
  `Papers.arxiv_2606_14648.epigraphPrimal_weak_duality`,
  `Papers.arxiv_2606_14648.robustLP_strong_duality`.
- **Relevant face and global directional sufficiency**:
  `Papers.arxiv_2606_14648.relevantIndices`, `Papers.arxiv_2606_14648.relevantFace`,
  `Papers.arxiv_2606_14648.worstCasePerturbation`,
  `Papers.arxiv_2606_14648.normalizedRelevantDir`,
  `Papers.arxiv_2606_14648.normalizedRelevantDir_mem_relevantFace`,
  `Papers.arxiv_2606_14648.global_directional_sufficiency`.
- **No-free-lunch counterexample, repair, Section 2 bridge, and witness**:
  `Papers.arxiv_2606_14648.noFreeLunch_without_nullAtom_counterexample`,
  `Papers.arxiv_2606_14648.noFreeLunch_repaired`,
  `Papers.arxiv_2606_14648.lpToAffineRobustProblem`,
  `Papers.arxiv_2606_14648.robustObj_lpToAffineRobustProblem`,
  `Papers.arxiv_2606_14648.optVal_lpToAffineRobustProblem`,
  `Papers.arxiv_2606_14648.exists_robustLP_polyhedron_witness`.

## Source correspondence

`arXiv:2606.14648v1`, Appendix D (`content/0_appendix_theo_2.tex`, lines
1–291): `\label{asp:lp-template}`, `\eqref{eq:US}`, `\eqref{eq:support}` (`augAtomVec`,
`augIndexFinset`, `atomicVecSet`, `sSup_dotProduct_atomicVecSet`, `robustLPObj`, `robustLPVal`,
`lpToAffineRobustProblem`, `robustObj_lpToAffineRobustProblem`, `optVal_lpToAffineRobustProblem`);
`\eqref{eq:full-primal}`, `\eqref{eq:full-dual}`, Proposition `\ref{prop:full-dual}`
(`IsEpigraphPrimalFeasible`, `IsEpigraphPrimalOptimal`, `IsRobustDualFeasible`,
`IsRobustDualOptimal`, `robustLP_strong_duality`); value-relevant indices and relevant face
(`relevantIndices`, `relevantFace`, `worstCasePerturbation`, `normalizedRelevantDir`,
`normalizedRelevantDir_mem_relevantFace`); Theorem `\ref{thm:dir-suff-global}`,
`\eqref{eq:crel-in-S-global}` (`global_directional_sufficiency`,
`exists_robustLP_polyhedron_witness`); and Theorem `\ref{thm:nofreelunch-instance}`
(`noFreeLunch_without_nullAtom_counterexample`, `noFreeLunch_repaired`).

## Formalization Notes

- **Statement discrepancy in `arXiv:2606.14648v1`, Theorem `\ref{thm:nofreelunch-instance}`
  (`content/0_appendix_theo_2.tex`, lines 214–290)**: Assuming strict convex-hull inclusion without
  the null atom $d_0 = 0$, $\mathrm{conv}\{d_i : i \in S\} \subsetneq \mathrm{conv}\{d_i : i \in
  [N]\}$, fails to ensure a positive value gap when both maxima over $[N]$ and $S$ are negative:
  for $p = 1$, $N = 2$, $d_1 = -2$, $d_2 = -1$, and $S = \{1\}$, one has $\mathrm{conv}\{-2\}
  \subsetneq \mathrm{conv}\{-2, -1\}$, yet adjoining $d_0 = 0$ yields $\mathrm{conv}(S_0) =
  [-2, 0] = \mathrm{conv}([2]_0)$ and $z_{[2]}^\star - z_S^\star = 0$ for every nonempty bounded
  polyhedron $X \subset \mathbb{R}^n$ ($n \ge 1$), every $(c_0, M)$, and every $r > 0$
  (`noFreeLunch_without_nullAtom_counterexample`). Adjoining $d_0 = 0$ to the strict convex-hull
  inclusion hypothesis gives the sharp repaired theorem (`noFreeLunch_repaired`).
-/

@[expose] public section
noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_14648

/-! ### 1. Augmented dictionary, atomic sets, and robust LP value -/
section DictionaryAndObjective

/-- Augmented dictionary map adjoining the null atom `0` at `none` to `d : Fin N → (Fin p → ℝ)`. -/
def augAtomVec {p N : ℕ} (d : Fin N → (Fin p → ℝ)) : Option (Fin N) → (Fin p → ℝ)
  | none => 0
  | some i => d i
lemma augAtomVec_def {p N : ℕ} (d : Fin N → (Fin p → ℝ)) :
    augAtomVec d = fun | none => 0 | some i => d i := rfl
@[simp, grind =] lemma augAtomVec_none {p N : ℕ} (d : Fin N → (Fin p → ℝ)) :
    augAtomVec d none = 0 := rfl
@[simp, grind =] lemma augAtomVec_some {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (i : Fin N) :
    augAtomVec d (some i) = d i := rfl

/-- Augmented index finset `S₀ = S ∪ {0}` embedded into `Option (Fin N)` via `insert none`. -/
def augIndexFinset {N : ℕ} (S : Finset (Fin N)) : Finset (Option (Fin N)) :=
  insert none (S.image some)
lemma augIndexFinset_def {N : ℕ} (S : Finset (Fin N)) :
    augIndexFinset S = insert none (S.image some) := rfl
@[simp] lemma none_mem_augIndexFinset {N : ℕ} (S : Finset (Fin N)) :
    none ∈ augIndexFinset S := Finset.mem_insert_self none (S.image some)
@[simp, grind =] lemma some_mem_augIndexFinset {N : ℕ} (S : Finset (Fin N)) (i : Fin N) :
    some i ∈ augIndexFinset S ↔ i ∈ S := by simp [augIndexFinset]
@[simp] lemma augIndexFinset_nonempty {N : ℕ} (S : Finset (Fin N)) :
    (augIndexFinset S).Nonempty := ⟨none, none_mem_augIndexFinset S⟩
@[simp, grind =] lemma augIndexFinset_univ {N : ℕ} :
    augIndexFinset (Finset.univ : Finset (Fin N)) = Finset.univ := by ext x; cases x <;> simp

lemma augIndexFinset_mono {N : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T) :
    augIndexFinset S ⊆ augIndexFinset T := by
  intro x hx; cases x with
  | none => exact none_mem_augIndexFinset T
  | some i => rw [some_mem_augIndexFinset] at hx ⊢; exact hST hx

private lemma image_augAtomVec_augIndexFinset {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (S : Finset (Fin N)) :
    augAtomVec d '' (augIndexFinset S : Set (Option (Fin N))) =
      insert (0 : Fin p → ℝ) (d '' (S : Set (Fin N))) := by
  ext v; simp only [Set.mem_image, Finset.mem_coe, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    cases x with
    | none => exact Or.inl rfl
    | some i => rw [some_mem_augIndexFinset] at hx; exact Or.inr ⟨i, hx, rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    exacts [⟨none, none_mem_augIndexFinset S, rfl⟩,
      ⟨some i, (some_mem_augIndexFinset S i).mpr hi, rfl⟩]

private lemma range_augAtomVec {p N : ℕ} (d : Fin N → (Fin p → ℝ)) :
    Set.range (augAtomVec d) = insert (0 : Fin p → ℝ) (Set.range d) := by
  ext v; simp only [Set.mem_range, Set.mem_insert_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩; cases x with | none => exact Or.inl rfl | some i => exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩); exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]

/-- Atomic uncertainty set `U_S(r) = {∑ i ∈ S, α_i d_i : α_i ≥ 0, ∑ i ∈ S, α_i ≤ r}`. -/
def atomicVecSet {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N)) (r : ℝ) :
    Set (Fin p → ℝ) :=
  {u | ∃ α : Fin N → ℝ, (∀ i ∈ S, 0 ≤ α i) ∧ (∑ i ∈ S, α i ≤ r) ∧ u = ∑ i ∈ S, α i • d i}
lemma atomicVecSet_def {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N)) (r : ℝ) :
    atomicVecSet d S r = {u | ∃ α : Fin N → ℝ,
      (∀ i ∈ S, 0 ≤ α i) ∧ (∑ i ∈ S, α i ≤ r) ∧ u = ∑ i ∈ S, α i • d i} := rfl
@[simp, grind =] lemma mem_atomicVecSet_iff {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (S : Finset (Fin N)) (r : ℝ) (u : Fin p → ℝ) :
    u ∈ atomicVecSet d S r ↔
      ∃ α : Fin N → ℝ, (∀ i ∈ S, 0 ≤ α i) ∧ (∑ i ∈ S, α i ≤ r) ∧ u = ∑ i ∈ S, α i • d i := .rfl

lemma zero_mem_atomicVecSet {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N))
    {r : ℝ} (hr : 0 ≤ r) : (0 : Fin p → ℝ) ∈ atomicVecSet d S r := by
  refine ⟨0, fun _ _ ↦ le_rfl, ?_, ?_⟩ <;> simp [hr]

lemma atomicVecSet_mono {p N : ℕ} (d : Fin N → (Fin p → ℝ)) {S T : Finset (Fin N)}
    (hST : S ⊆ T) (r : ℝ) : atomicVecSet d S r ⊆ atomicVecSet d T r := by
  classical
  rintro u ⟨α, hα_nonneg, hα_sum, rfl⟩
  refine ⟨fun i ↦ if i ∈ S then α i else 0, fun i _ ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs with hi; exacts [hα_nonneg i hi, le_rfl]
  · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hST]
    exact hα_sum
  · simp only [ite_smul, zero_smul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hST]

private lemma dotProduct_le_of_mem_atomicVecSet {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (S : Finset (Fin N)) (r : ℝ) {u : Fin p → ℝ}
    (hu : u ∈ atomicVecSet d S r) (s : Fin p → ℝ) :
    u ⬝ᵥ s ≤
      r * (augIndexFinset S).sup' (augIndexFinset_nonempty S) (fun i ↦ augAtomVec d i ⬝ᵥ s) := by
  obtain ⟨α, hα_nonneg, hα_sum, rfl⟩ := hu
  set M_S := (augIndexFinset S).sup' (augIndexFinset_nonempty S) (fun i ↦ augAtomVec d i ⬝ᵥ s)
  have hM_nonneg : 0 ≤ M_S := by
    simpa using Finset.le_sup' (fun i ↦ augAtomVec d i ⬝ᵥ s) (none_mem_augIndexFinset S)
  have hdot : (∑ i ∈ S, α i • d i) ⬝ᵥ s = ∑ i ∈ S, α i * (d i ⬝ᵥ s) := by
    simp_rw [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  calc
    (∑ i ∈ S, α i • d i) ⬝ᵥ s = ∑ i ∈ S, α i * (d i ⬝ᵥ s) := hdot
    _ ≤ ∑ i ∈ S, α i * M_S := Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ augAtomVec d j ⬝ᵥ s) ((some_mem_augIndexFinset S i).mpr hi))
        (hα_nonneg i hi)
    _ = (∑ i ∈ S, α i) * M_S := (Finset.sum_mul S α M_S).symm
    _ ≤ r * M_S := mul_le_mul_of_nonneg_right hα_sum hM_nonneg

/-- Support function of the atomic set `U_S(r)` for `0 ≤ r`:
`sup_{u ∈ U_S(r)} ⟨u, s⟩ = r * max_{i ∈ S₀} ⟨d_i, s⟩`. -/
theorem sSup_dotProduct_atomicVecSet {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (S : Finset (Fin N)) {r : ℝ} (hr : 0 ≤ r) (s : Fin p → ℝ) :
    sSup ((· ⬝ᵥ s) '' atomicVecSet d S r) =
      r * (augIndexFinset S).sup' (augIndexFinset_nonempty S) (fun i ↦ augAtomVec d i ⬝ᵥ s) := by
  classical
  set M_S := (augIndexFinset S).sup' (augIndexFinset_nonempty S) (fun i ↦ augAtomVec d i ⬝ᵥ s)
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨i₀, hi₀, hM_eq⟩ :=
      Finset.exists_mem_eq_sup' (augIndexFinset_nonempty S) (fun i ↦ augAtomVec d i ⬝ᵥ s)
    cases i₀ with
    | none => refine ⟨0, zero_mem_atomicVecSet d S hr, ?_⟩; simp [M_S, hM_eq]
    | some j =>
      rw [some_mem_augIndexFinset] at hi₀
      refine ⟨r • d j, ⟨fun i ↦ if i = j then r else 0, fun i _ ↦ ?_, by simp [hi₀], by simp [hi₀]⟩,
        by simp [M_S, hM_eq, dotProduct, Finset.mul_sum, mul_assoc]⟩
      dsimp only; split_ifs; exacts [hr, le_rfl]
  · rintro _ ⟨u, hu, rfl⟩; exact dotProduct_le_of_mem_atomicVecSet d S r hu s

/-- Worst-case robust linear objective `c₀ ⬝ᵥ x + r * max_{i ∈ S₀} (d_i ⬝ᵥ (Mᵀ *ᵥ x))`. -/
def robustLPObj {n p N : ℕ} (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (r : ℝ) (S : Finset (Fin N)) (x : Fin n → ℝ) : ℝ :=
  c0 ⬝ᵥ x + r * (augIndexFinset S).sup' (augIndexFinset_nonempty S)
    (fun i ↦ augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x))
lemma robustLPObj_def {n p N : ℕ} (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (r : ℝ) (S : Finset (Fin N)) :
    robustLPObj c0 M d r S = fun x : Fin n → ℝ ↦ c0 ⬝ᵥ x +
      r * (augIndexFinset S).sup' (augIndexFinset_nonempty S)
        (fun i ↦ augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x)) := rfl
@[simp, grind =] lemma robustLPObj_apply {n p N : ℕ} (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (r : ℝ) (S : Finset (Fin N)) (x : Fin n → ℝ) :
    robustLPObj c0 M d r S x = c0 ⬝ᵥ x + r * (augIndexFinset S).sup' (augIndexFinset_nonempty S)
      (fun i ↦ augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x)) := rfl

private lemma mulVec_dotProduct {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    (u : Fin l → ℝ) (x : Fin k → ℝ) : (M *ᵥ u) ⬝ᵥ x = u ⬝ᵥ (Mᵀ *ᵥ x) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
private lemma continuous_dotProduct_const {k : ℕ} (v : Fin k → ℝ) :
    Continuous fun y : Fin k → ℝ ↦ v ⬝ᵥ y := by simp only [dotProduct]; fun_prop
private lemma continuous_mulVec {k l : ℕ} (A : Matrix (Fin k) (Fin l) ℝ) :
    Continuous fun x : Fin l → ℝ ↦ A *ᵥ x := by
  rw [continuous_pi_iff]; intro i; simp only [Matrix.mulVec, dotProduct]; fun_prop

lemma continuous_robustLPObj {n p N : ℕ} (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (r : ℝ) (S : Finset (Fin N)) :
    Continuous (robustLPObj c0 M d r S) := by
  simp only [robustLPObj_def]
  refine (continuous_dotProduct_const c0).add (continuous_const.mul
    (Continuous.finset_sup'_apply (augIndexFinset_nonempty S) fun i _ ↦ ?_))
  exact (continuous_dotProduct_const (augAtomVec d i)).comp (continuous_mulVec Mᵀ)

lemma robustLPObj_mono {n p N : ℕ} (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) {r : ℝ} (hr : 0 ≤ r) {S T : Finset (Fin N)}
    (hST : S ⊆ T) (x : Fin n → ℝ) :
    robustLPObj c0 M d r S x ≤ robustLPObj c0 M d r T x := by
  simp only [robustLPObj_apply, add_le_add_iff_left]
  exact mul_le_mul_of_nonneg_left
    (Finset.sup'_mono _ (augIndexFinset_mono hST) (augIndexFinset_nonempty S)) hr

/-- Equivalence between `robustLPObj` and the supremum of `(c₀ + M *ᵥ u) ⬝ᵥ x` over `U_S(r)`. -/
theorem robustLPObj_eq_sSup {n p N : ℕ} (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) {r : ℝ} (hr : 0 ≤ r) (S : Finset (Fin N)) (x : Fin n → ℝ) :
    robustLPObj c0 M d r S x =
      sSup ((fun u : Fin p → ℝ ↦ (c0 + M *ᵥ u) ⬝ᵥ x) '' atomicVecSet d S r) := by
  classical symm; refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨i₀, hi₀, hM_eq⟩ := Finset.exists_mem_eq_sup' (augIndexFinset_nonempty S)
      (fun i ↦ augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x))
    cases i₀ with
    | none => refine ⟨0, zero_mem_atomicVecSet d S hr, ?_⟩; simp [robustLPObj_apply, hM_eq]
    | some j =>
      rw [some_mem_augIndexFinset] at hi₀
      refine ⟨r • d j, ⟨fun i ↦ if i = j then r else 0, fun i _ ↦ ?_, by simp [hi₀], by simp [hi₀]⟩,
        ?_⟩
      · dsimp only; split_ifs; exacts [hr, le_rfl]
      · dsimp only
        rw [add_dotProduct, mulVec_dotProduct, robustLPObj_apply, hM_eq, augAtomVec_some,
          smul_dotProduct, smul_eq_mul]
  · rintro _ ⟨u, hu, rfl⟩
    dsimp only; rw [add_dotProduct, mulVec_dotProduct, robustLPObj_apply]
    exact add_le_add_right (dotProduct_le_of_mem_atomicVecSet d S r hu (Mᵀ *ᵥ x)) _

/-- Optimal value `z_S^⋆` of the robust linear program over `{x | ∀ k, (A *ᵥ x) k ≤ b k}`. -/
def robustLPVal {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (S : Finset (Fin N)) : ℝ :=
  sInf (robustLPObj c0 M d r S '' {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k})

lemma robustLPVal_def {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (S : Finset (Fin N)) :
    robustLPVal A b c0 M d r S =
      sInf (robustLPObj c0 M d r S '' {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}) := rfl

lemma robustLPVal_mono {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    {r : ℝ} (hr : 0 ≤ r) {S T : Finset (Fin N)} (hST : S ⊆ T)
    (hX_ne : {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty)
    (hbdd_S : BddBelow (robustLPObj c0 M d r S '' {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k})) :
    robustLPVal A b c0 M d r S ≤ robustLPVal A b c0 M d r T := by
  rw [robustLPVal_def, robustLPVal_def]
  refine le_csInf (hX_ne.image _) fun _ ⟨x, hx, h⟩ ↦ ?_
  exact h ▸ (csInf_le hbdd_S ⟨x, hx, rfl⟩).trans (robustLPObj_mono c0 M d hr hST x)

end DictionaryAndObjective

/-! ### 2. Epigraph primal, dual, and strong duality -/

section EpigraphPrimalAndDual

/-- Epigraph primal feasibility for `(P[S])`: `A *ᵥ x ≤ b` and `(M d_i)ᵀ x ≤ t` for `i ∈ S₀`. -/
def IsEpigraphPrimalFeasible {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N))
    (x : Fin n → ℝ) (t : ℝ) : Prop :=
  (∀ k, (A *ᵥ x) k ≤ b k) ∧ ∀ i ∈ augIndexFinset S, augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x) ≤ t
lemma isEpigraphPrimalFeasible_def {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N))
    (x : Fin n → ℝ) (t : ℝ) : IsEpigraphPrimalFeasible A b M d S x t =
      ((∀ k, (A *ᵥ x) k ≤ b k) ∧ ∀ i ∈ augIndexFinset S, augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x) ≤ t) := rfl
@[simp, grind =] lemma isEpigraphPrimalFeasible_iff {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N)) (x : Fin n → ℝ) (t : ℝ) :
    IsEpigraphPrimalFeasible A b M d S x t ↔
      (∀ k, (A *ᵥ x) k ≤ b k) ∧ ∀ i ∈ augIndexFinset S, augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x) ≤ t := .rfl

/-- Epigraph primal optimality for `(P[S])`: `(x, t)` is feasible and minimizes `c₀ ⬝ᵥ x + r * t`.
-/
def IsEpigraphPrimalOptimal {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (S : Finset (Fin N)) (x : Fin n → ℝ) (t : ℝ) : Prop :=
  IsEpigraphPrimalFeasible A b M d S x t ∧
    ∀ x' t', IsEpigraphPrimalFeasible A b M d S x' t' → c0 ⬝ᵥ x + r * t ≤ c0 ⬝ᵥ x' + r * t'
lemma isEpigraphPrimalOptimal_def {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (S : Finset (Fin N)) (x : Fin n → ℝ) (t : ℝ) :
    IsEpigraphPrimalOptimal A b c0 M d r S x t = (IsEpigraphPrimalFeasible A b M d S x t ∧
      ∀ x' t', IsEpigraphPrimalFeasible A b M d S x' t' →
        c0 ⬝ᵥ x + r * t ≤ c0 ⬝ᵥ x' + r * t') := rfl
@[simp, grind =] lemma isEpigraphPrimalOptimal_iff {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c0 : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (S : Finset (Fin N)) (x : Fin n → ℝ) (t : ℝ) :
    IsEpigraphPrimalOptimal A b c0 M d r S x t ↔ IsEpigraphPrimalFeasible A b M d S x t ∧
      ∀ x' t', IsEpigraphPrimalFeasible A b M d S x' t' →
        c0 ⬝ᵥ x + r * t ≤ c0 ⬝ᵥ x' + r * t' := .rfl

/-- Dual feasibility for `(D[S])`: `Aᵀ *ᵥ lam = -c₀ - M *ᵥ (∑ i ∈ S₀, μ_i d_i)`,
`∑ i ∈ S₀, μ_i = r`, `lam ≥ 0`, and `μ_i ≥ 0` for `i ∈ S₀`. -/
def IsRobustDualFeasible {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c0 : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (S : Finset (Fin N)) (lam : Fin m → ℝ) (μ : Option (Fin N) → ℝ) : Prop :=
  Aᵀ *ᵥ lam = -c0 - M *ᵥ (∑ i ∈ augIndexFinset S, μ i • augAtomVec d i) ∧
    (∑ i ∈ augIndexFinset S, μ i = r) ∧ (∀ k, 0 ≤ lam k) ∧ ∀ i ∈ augIndexFinset S, 0 ≤ μ i
lemma isRobustDualFeasible_def {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c0 : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (r : ℝ) (S : Finset (Fin N))
    (lam : Fin m → ℝ) (μ : Option (Fin N) → ℝ) : IsRobustDualFeasible A c0 M d r S lam μ =
      (Aᵀ *ᵥ lam = -c0 - M *ᵥ (∑ i ∈ augIndexFinset S, μ i • augAtomVec d i) ∧
        (∑ i ∈ augIndexFinset S, μ i = r) ∧ (∀ k, 0 ≤ lam k) ∧
        ∀ i ∈ augIndexFinset S, 0 ≤ μ i) := rfl
@[simp, grind =] lemma isRobustDualFeasible_iff {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (r : ℝ) (S : Finset (Fin N))
    (lam : Fin m → ℝ) (μ : Option (Fin N) → ℝ) :
    IsRobustDualFeasible A c0 M d r S lam μ ↔
      Aᵀ *ᵥ lam = -c0 - M *ᵥ (∑ i ∈ augIndexFinset S, μ i • augAtomVec d i) ∧
        (∑ i ∈ augIndexFinset S, μ i = r) ∧ (∀ k, 0 ≤ lam k) ∧
        ∀ i ∈ augIndexFinset S, 0 ≤ μ i := .rfl

/-- Dual optimality for `(D[S])`: `(lam, μ)` is dual feasible and maximizes `-(b ⬝ᵥ lam)`. -/
def IsRobustDualOptimal {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (S : Finset (Fin N)) (lam : Fin m → ℝ) (μ : Option (Fin N) → ℝ) : Prop :=
  IsRobustDualFeasible A c0 M d r S lam μ ∧
    ∀ lam' μ', IsRobustDualFeasible A c0 M d r S lam' μ' → -(b ⬝ᵥ lam') ≤ -(b ⬝ᵥ lam)
lemma isRobustDualOptimal_def {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (r : ℝ)
    (S : Finset (Fin N)) (lam : Fin m → ℝ) (μ : Option (Fin N) → ℝ) :
    IsRobustDualOptimal A b c0 M d r S lam μ = (IsRobustDualFeasible A c0 M d r S lam μ ∧
      ∀ lam' μ', IsRobustDualFeasible A c0 M d r S lam' μ' →
        -(b ⬝ᵥ lam') ≤ -(b ⬝ᵥ lam)) := rfl
@[simp, grind =] lemma isRobustDualOptimal_iff {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c0 : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (S : Finset (Fin N)) (lam : Fin m → ℝ) (μ : Option (Fin N) → ℝ) :
    IsRobustDualOptimal A b c0 M d r S lam μ ↔ IsRobustDualFeasible A c0 M d r S lam μ ∧
      ∀ lam' μ', IsRobustDualFeasible A c0 M d r S lam' μ' →
        -(b ⬝ᵥ lam') ≤ -(b ⬝ᵥ lam) := .rfl

private def epigraphBotMatrix {n p N : ℕ} (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N)) :
    Matrix {i : Option (Fin N) // i ∈ augIndexFinset S} (Fin n ⊕ Unit) ℝ :=
  Matrix.fromCols (Matrix.of fun j col ↦ -(M *ᵥ augAtomVec d j.1) col) (Matrix.of fun _ _ ↦ 1)

private def epigraphMatrix {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N)) :
    Matrix (Fin m ⊕ {i : Option (Fin N) // i ∈ augIndexFinset S}) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromRows (Matrix.fromCols (-A) 0) (epigraphBotMatrix M d S)
private def epigraphRHS {m N : ℕ} (b : Fin m → ℝ) (S : Finset (Fin N)) :
    Fin m ⊕ {i : Option (Fin N) // i ∈ augIndexFinset S} → ℝ := Sum.elim (-b) 0
private def epigraphCost {n : ℕ} (c0 : Fin n → ℝ) (r : ℝ) : Fin n ⊕ Unit → ℝ :=
  Sum.elim c0 (fun _ ↦ r)
private lemma epigraphCost_dotProduct {n : ℕ} (c0 : Fin n → ℝ) (r : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    epigraphCost c0 r ⬝ᵥ Sum.elim x (fun _ ↦ t) = c0 ⬝ᵥ x + r * t := by
  simp [epigraphCost, dotProduct, Fintype.sum_sum_type]
private lemma epigraphRHS_dotProduct {m N : ℕ} (b : Fin m → ℝ) (S : Finset (Fin N))
    (lam : Fin m → ℝ) (μSub : {i : Option (Fin N) // i ∈ augIndexFinset S} → ℝ) :
    epigraphRHS b S ⬝ᵥ Sum.elim lam μSub = -(b ⬝ᵥ lam) := by
  simp [epigraphRHS, dotProduct, Fintype.sum_sum_type]

private lemma isEpigraphPrimalFeasible_iff_unrestricted {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N)) (x : Fin n → ℝ) (t : ℝ) :
    IsEpigraphPrimalFeasible A b M d S x t ↔
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (epigraphMatrix A M d S) (epigraphRHS b S) (Sum.elim x (fun _ ↦ t)) := by
  rw [epigraphMatrix, epigraphRHS, LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, isEpigraphPrimalFeasible_iff,
    Subtype.forall]
  refine and_congr (forall_congr' fun k ↦ ?_) (forall₂_congr fun i hi ↦ ?_)
  · rw [Matrix.fromCols_mulVec_sumElim]; simp [Matrix.neg_mulVec, neg_le_neg_iff]
  · have hL : augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x) =
        ∑ col : Fin n, (∑ j : Fin p, M col j * augAtomVec d i j) * x col := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR : (epigraphBotMatrix M d S *ᵥ Sum.elim x (fun _ ↦ t)) ⟨i, hi⟩ =
        -(∑ col : Fin n, (∑ j : Fin p, M col j * augAtomVec d i j) * x col) + t := by
      rw [epigraphBotMatrix, Matrix.fromCols_mulVec_sumElim]
      simp [Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
    simp only [Pi.zero_apply]; rw [hL, hR]; constructor <;> intro h <;> linarith

private lemma isRobustDualFeasible_iff_unrestricted {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ)
    (d : Fin N → (Fin p → ℝ)) (r : ℝ) (S : Finset (Fin N))
    (lam : Fin m → ℝ) (μ : Option (Fin N) → ℝ) :
    IsRobustDualFeasible A c0 M d r S lam μ ↔
      LinearProgramming.IsUnrestrictedIneqDualFeasible
        (epigraphMatrix A M d S) (epigraphCost c0 r)
        (Sum.elim lam (fun j : {i : Option (Fin N) // i ∈ augIndexFinset S} ↦ μ j.1)) := by
  classical
  rw [epigraphMatrix, epigraphCost, LinearProgramming.isUnrestrictedIneqDualFeasible_fromRows_iff,
    isRobustDualFeasible_iff]
  have h1 :
      ((Matrix.fromCols (-A) (0 : Matrix (Fin m) Unit ℝ))ᵀ *ᵥ lam +
          (epigraphBotMatrix M d S)ᵀ *ᵥ
            (fun j : {i : Option (Fin N) // i ∈ augIndexFinset S} ↦ μ j.1) =
        Sum.elim c0 (fun _ ↦ r)) ↔
      (Aᵀ *ᵥ lam = -c0 - M *ᵥ (∑ i ∈ augIndexFinset S, μ i • augAtomVec d i) ∧
        ∑ i ∈ augIndexFinset S, μ i = r) := by
    rw [funext_iff, Sum.forall]
    refine and_congr ?_ ?_
    · rw [funext_iff]; refine forall_congr' fun col ↦ ?_
      have hL : ((Matrix.fromCols (-A) (0 : Matrix (Fin m) Unit ℝ))ᵀ *ᵥ lam) (Sum.inl col) =
          -(Aᵀ *ᵥ lam) col := by simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
      have hR : ((epigraphBotMatrix M d S)ᵀ *ᵥ
          (fun j : {i : Option (Fin N) // i ∈ augIndexFinset S} ↦ μ j.1)) (Sum.inl col) =
          -(M *ᵥ (∑ i ∈ augIndexFinset S, μ i • augAtomVec d i)) col := by
        simp only [epigraphBotMatrix, Matrix.mulVec, Matrix.transpose_apply,
          Matrix.fromCols_apply_inl, Matrix.of_apply, dotProduct]
        rw [Finset.sum_coe_sort (augIndexFinset S)
          (fun i ↦ -(∑ j : Fin p, M col j * augAtomVec d i j) * μ i)]
        simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [Pi.add_apply, Sum.elim_inl, hL, hR, Pi.sub_apply, Pi.neg_apply]
      constructor <;> intro h <;> linarith
    · simp only [epigraphBotMatrix, forall_const, Pi.add_apply, Matrix.mulVec,
        Matrix.transpose_apply, Matrix.fromCols_apply_inr, Matrix.zero_apply, Matrix.of_apply,
        dotProduct, zero_mul, Finset.sum_const_zero, one_mul, zero_add, Sum.elim_inr]
      rw [Finset.sum_coe_sort (augIndexFinset S) μ]
  rw [h1, Subtype.forall]; tauto

/-- Weak duality between `(P[S])` and `(D[S])`. -/
theorem epigraphPrimal_weak_duality {m n p N : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c0 : Fin n → ℝ} {M : Matrix (Fin n) (Fin p) ℝ}
    {d : Fin N → (Fin p → ℝ)} {r : ℝ} {S : Finset (Fin N)} {x : Fin n → ℝ} {t : ℝ}
    {lam : Fin m → ℝ} {μ : Option (Fin N) → ℝ} (hx : IsEpigraphPrimalFeasible A b M d S x t)
    (hy : IsRobustDualFeasible A c0 M d r S lam μ) : -(b ⬝ᵥ lam) ≤ c0 ⬝ᵥ x + r * t := by
  rw [isEpigraphPrimalFeasible_iff_unrestricted] at hx
  rw [isRobustDualFeasible_iff_unrestricted] at hy
  have hw := LinearProgramming.unrestrictedIneq_weak_duality hx hy
  rwa [epigraphRHS_dotProduct, epigraphCost_dotProduct] at hw

private lemma neg_dotProduct_le_robustLPVal {m n p N : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c0 : Fin n → ℝ} {M : Matrix (Fin n) (Fin p) ℝ}
    {d : Fin N → (Fin p → ℝ)} {r : ℝ} {S : Finset (Fin N)}
    (hX_ne : {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty) {lam : Fin m → ℝ}
    {μ : Option (Fin N) → ℝ} (hy : IsRobustDualFeasible A c0 M d r S lam μ) :
    -(b ⬝ᵥ lam) ≤ robustLPVal A b c0 M d r S := by
  rw [robustLPVal_def]
  refine le_csInf (hX_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact epigraphPrimal_weak_duality
    ⟨hx, fun i hi ↦ Finset.le_sup' (fun j ↦ augAtomVec d j ⬝ᵥ (Mᵀ *ᵥ x)) hi⟩ hy

lemma IsEpigraphPrimalOptimal.obj_eq_robustLPVal {m n p N : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c0 : Fin n → ℝ} {M : Matrix (Fin n) (Fin p) ℝ}
    {d : Fin N → (Fin p → ℝ)} {r : ℝ} (hr : 0 < r) {S : Finset (Fin N)} {xStar : Fin n → ℝ}
    {tStar : ℝ} (hopt : IsEpigraphPrimalOptimal A b c0 M d r S xStar tStar) :
    c0 ⬝ᵥ xStar + r * tStar = robustLPVal A b c0 M d r S := by
  set t0 := (augIndexFinset S).sup' (augIndexFinset_nonempty S)
    (fun i ↦ augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ xStar))
  have ht0_le : t0 ≤ tStar := Finset.sup'_le (augIndexFinset_nonempty S) _ hopt.1.2
  have hfeas0 : IsEpigraphPrimalFeasible A b M d S xStar t0 :=
    ⟨hopt.1.1, fun i hi ↦ Finset.le_sup' (fun j ↦ augAtomVec d j ⬝ᵥ (Mᵀ *ᵥ xStar)) hi⟩
  have htStar_le : tStar ≤ t0 :=
    (mul_le_mul_iff_right₀ hr).mp (by linarith [hopt.2 xStar t0 hfeas0])
  have hobj_eq : c0 ⬝ᵥ xStar + r * tStar = robustLPObj c0 M d r S xStar := by
    rw [le_antisymm htStar_le ht0_le, robustLPObj_apply]
  rw [robustLPVal_def]; symm
  refine IsLeast.csInf_eq ⟨⟨xStar, hopt.1.1, hobj_eq.symm⟩, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact hopt.2 x' _ ⟨hx', fun i hi ↦ Finset.le_sup' (fun j ↦ augAtomVec d j ⬝ᵥ (Mᵀ *ᵥ x')) hi⟩

private lemma isCompact_lpPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | A *ᵥ x ≤ b}) :
    IsCompact {x : Fin n → ℝ | A *ᵥ x ≤ b} := by
  have hX_closed : IsClosed {x : Fin n → ℝ | A *ᵥ x ≤ b} := by
    rw [show {x : Fin n → ℝ | A *ᵥ x ≤ b} = ⋂ k : Fin m, {x : Fin n → ℝ | (A *ᵥ x) k ≤ b k} by
      ext x; simp [Pi.le_def]]
    exact isClosed_iInter fun k ↦
      isClosed_Iic.preimage ((continuous_apply k).comp (continuous_mulVec A))
  exact Metric.isCompact_of_isClosed_isBounded hX_closed hX_bdd

/-- Strong duality for the robust LP `(P[S])`–`(D[S])` over a nonempty bounded polyhedron with
`0 < r`. -/
theorem robustLP_strong_duality {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c0 : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (r : ℝ) (S : Finset (Fin N))
    (hX_ne : {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty)
    (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}) (hr : 0 < r) :
    ∃ (xStar : Fin n → ℝ) (tStar : ℝ) (lamStar : Fin m → ℝ) (muStar : Option (Fin N) → ℝ),
      IsEpigraphPrimalOptimal A b c0 M d r S xStar tStar ∧
      IsRobustDualOptimal A b c0 M d r S lamStar muStar ∧
      c0 ⬝ᵥ xStar + r * tStar = -(b ⬝ᵥ lamStar) ∧
      robustLPVal A b c0 M d r S = -(b ⬝ᵥ lamStar) := by
  classical
  obtain ⟨xMin, hxMin, hMin⟩ := (isCompact_lpPolyhedron A b hX_bdd).exists_isMinOn hX_ne
    (continuous_robustLPObj c0 M d r S).continuousOn
  set tMin := (augIndexFinset S).sup' (augIndexFinset_nonempty S)
    (fun i ↦ augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ xMin))
  have hP_feas : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (epigraphMatrix A M d S) (epigraphRHS b S) (Sum.elim xMin (fun _ ↦ tMin)) := by
    rw [← isEpigraphPrimalFeasible_iff_unrestricted]
    exact ⟨hxMin, fun i hi ↦ Finset.le_sup' (fun j ↦ augAtomVec d j ⬝ᵥ (Mᵀ *ᵥ xMin)) hi⟩
  have hP_bdd : BddBelow ((epigraphCost c0 r ⬝ᵥ ·) ''
      {z | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (epigraphMatrix A M d S) (epigraphRHS b S) z}) := by
    refine ⟨robustLPObj c0 M d r S xMin, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [Set.mem_ofPred_eq] at hz
    have hz_eq : z = Sum.elim (z ∘ Sum.inl) (fun _ ↦ z (Sum.inr ())) := by
      ext v; rcases v with i | ⟨⟩ <;> rfl
    rw [hz_eq] at hz ⊢; rw [← isEpigraphPrimalFeasible_iff_unrestricted] at hz
    dsimp only; rw [epigraphCost_dotProduct]
    have hle_obj : robustLPObj c0 M d r S (z ∘ Sum.inl) ≤
        c0 ⬝ᵥ (z ∘ Sum.inl) + r * z (Sum.inr ()) := by
      rw [robustLPObj_apply]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (Finset.sup'_le (augIndexFinset_nonempty S) _ hz.2) hr.le) _
    exact (hMin hz.1).trans hle_obj
  obtain ⟨zStar, yStar, hzOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      ⟨_, hP_feas⟩ hP_bdd
  set xStar : Fin n → ℝ := zStar ∘ Sum.inl
  set tStar : ℝ := zStar (Sum.inr ())
  set lamStar : Fin m → ℝ := yStar ∘ Sum.inl
  set muStar : Option (Fin N) → ℝ :=
    fun i ↦ if h : i ∈ augIndexFinset S then yStar (Sum.inr ⟨i, h⟩) else 0
  have hzStar_eq : zStar = Sum.elim xStar (fun _ ↦ tStar) := by
    ext v; rcases v with i | ⟨⟩ <;> rfl
  have hyStar_eq : yStar =
      Sum.elim lamStar (fun j : {i : Option (Fin N) // i ∈ augIndexFinset S} ↦ muStar j.1) := by
    ext v; rcases v with k | ⟨i, hi⟩; exacts [rfl, by simp [muStar]]
  have hxOpt_epi : IsEpigraphPrimalOptimal A b c0 M d r S xStar tStar := by
    rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff, hzStar_eq,
      ← isEpigraphPrimalFeasible_iff_unrestricted] at hzOpt
    refine ⟨hzOpt.1, fun x' t' hx' ↦ ?_⟩
    rw [isEpigraphPrimalFeasible_iff_unrestricted] at hx'
    have hle := hzOpt.2 _ hx'; rwa [epigraphCost_dotProduct, epigraphCost_dotProduct] at hle
  have hyOpt_epi : IsRobustDualOptimal A b c0 M d r S lamStar muStar := by
    rw [LinearProgramming.isUnrestrictedIneqDualOptimal_iff, hyStar_eq,
      ← isRobustDualFeasible_iff_unrestricted] at hyOpt
    refine ⟨hyOpt.1, fun lam' μ' hy' ↦ ?_⟩
    rw [isRobustDualFeasible_iff_unrestricted] at hy'
    have hle := hyOpt.2 _ hy'; rwa [epigraphRHS_dotProduct, epigraphRHS_dotProduct] at hle
  have hgap_eq : c0 ⬝ᵥ xStar + r * tStar = -(b ⬝ᵥ lamStar) := by
    rwa [hzStar_eq, hyStar_eq, epigraphCost_dotProduct, epigraphRHS_dotProduct] at hEq
  exact ⟨xStar, tStar, lamStar, muStar, hxOpt_epi, hyOpt_epi, hgap_eq,
    (hxOpt_epi.obj_eq_robustLPVal hr).symm.trans hgap_eq⟩

lemma IsRobustDualOptimal.neg_dotProduct_eq_robustLPVal {m n p N : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c0 : Fin n → ℝ} {M : Matrix (Fin n) (Fin p) ℝ}
    {d : Fin N → (Fin p → ℝ)} {r : ℝ} {S : Finset (Fin N)}
    (hX_ne : {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty)
    (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}) (hr : 0 < r)
    {lamStar : Fin m → ℝ} {muStar : Option (Fin N) → ℝ}
    (hopt : IsRobustDualOptimal A b c0 M d r S lamStar muStar) :
    -(b ⬝ᵥ lamStar) = robustLPVal A b c0 M d r S := by
  obtain ⟨_, _, lam', mu', _, hopt', _, hval'⟩ :=
    robustLP_strong_duality A b c0 M d r S hX_ne hX_bdd hr
  rw [hval']; exact le_antisymm (hopt'.2 lamStar muStar hopt.1) (hopt.2 lam' mu' hopt'.1)

end EpigraphPrimalAndDual

/-! ### 3. Value-relevant indices, relevant face, and directional sufficiency -/

section DirectionalSufficiency

/-- Set of value-relevant dictionary indices `I_rel = {i ∈ [N] : μ_i^⋆ > 0}`. -/
def relevantIndices {N : ℕ} (muStar : Option (Fin N) → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ 0 < muStar (some i)
lemma relevantIndices_def {N : ℕ} (muStar : Option (Fin N) → ℝ) :
    relevantIndices muStar = Finset.univ.filter fun i ↦ 0 < muStar (some i) := rfl
@[simp, grind =] lemma mem_relevantIndices_iff {N : ℕ} (muStar : Option (Fin N) → ℝ) (i : Fin N) :
    i ∈ relevantIndices muStar ↔ 0 < muStar (some i) := by simp [relevantIndices]

/-- Relevant face `C_rel = conv({d_i : i ∈ I_rel} ∪ {0})`. -/
def relevantFace {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (muStar : Option (Fin N) → ℝ) :
    Set (Fin p → ℝ) :=
  convexHull ℝ (insert (0 : Fin p → ℝ) (d '' (relevantIndices muStar : Set (Fin N))))
lemma relevantFace_def {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (muStar : Option (Fin N) → ℝ) :
    relevantFace d muStar =
      convexHull ℝ (insert (0 : Fin p → ℝ) (d '' (relevantIndices muStar : Set (Fin N)))) := rfl
lemma relevantFace_eq_convexHull_image {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (muStar : Option (Fin N) → ℝ) : relevantFace d muStar = convexHull ℝ
      (augAtomVec d '' (augIndexFinset (relevantIndices muStar) : Set (Option (Fin N)))) := by
  rw [relevantFace_def, image_augAtomVec_augIndexFinset]
lemma relevantFace_subset_convexHull_range {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (muStar : Option (Fin N) → ℝ) :
    relevantFace d muStar ⊆ convexHull ℝ (Set.range (augAtomVec d)) := by
  rw [relevantFace_eq_convexHull_image]; exact convexHull_mono (Set.image_subset_range _ _)

/-- Worst-case perturbation `u^⋆ = ∑ i ∈ [N]₀, μ_i^⋆ d_i`. -/
def worstCasePerturbation {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (muStar : Option (Fin N) → ℝ) : Fin p → ℝ :=
  ∑ i : Option (Fin N), muStar i • augAtomVec d i
lemma worstCasePerturbation_def {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (muStar : Option (Fin N) → ℝ) :
    worstCasePerturbation d muStar = ∑ i : Option (Fin N), muStar i • augAtomVec d i := rfl
@[simp, grind =] lemma worstCasePerturbation_apply {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    (muStar : Option (Fin N) → ℝ) :
    worstCasePerturbation d muStar = ∑ i : Option (Fin N), muStar i • augAtomVec d i := rfl

lemma worstCasePerturbation_eq_sum_relevantIndices {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    {muStar : Option (Fin N) → ℝ} (hnonneg : ∀ i : Fin N, 0 ≤ muStar (some i)) :
    worstCasePerturbation d muStar = ∑ i ∈ relevantIndices muStar, muStar (some i) • d i := by
  rw [worstCasePerturbation_apply, Fintype.sum_option]
  simp only [augAtomVec_none, smul_zero, zero_add, augAtomVec_some]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_relevantIndices_iff, not_lt] at hi; rw [le_antisymm hi (hnonneg i), zero_smul]

/-- Normalized relevant direction `v^⋆ = (1 / r) • u^⋆`. -/
def normalizedRelevantDir {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (r : ℝ)
    (muStar : Option (Fin N) → ℝ) : Fin p → ℝ :=
  (1 / r) • worstCasePerturbation d muStar
lemma normalizedRelevantDir_def {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (r : ℝ)
    (muStar : Option (Fin N) → ℝ) :
    normalizedRelevantDir d r muStar = (1 / r) • worstCasePerturbation d muStar := rfl
@[simp, grind =] lemma normalizedRelevantDir_apply {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (r : ℝ)
    (muStar : Option (Fin N) → ℝ) :
    normalizedRelevantDir d r muStar = (1 / r) • worstCasePerturbation d muStar := rfl

lemma normalizedRelevantDir_mem_relevantFace {p N : ℕ} (d : Fin N → (Fin p → ℝ))
    {r : ℝ} (hr : 0 < r) {muStar : Option (Fin N) → ℝ}
    (hnonneg : ∀ i : Option (Fin N), 0 ≤ muStar i)
    (hsum : ∑ i : Option (Fin N), muStar i = r) :
    normalizedRelevantDir d r muStar ∈ relevantFace d muStar := by
  rw [relevantFace_eq_convexHull_image]
  set I_rel := relevantIndices muStar
  set w : Option (Fin N) → ℝ := fun i ↦ muStar i / r
  have hw_nonneg : ∀ i ∈ augIndexFinset I_rel, 0 ≤ w i :=
    fun i _ ↦ div_nonneg (hnonneg i) hr.le
  have hw_sum : ∑ i ∈ augIndexFinset I_rel, w i = 1 := by
    rw [augIndexFinset_def, Finset.sum_insert (by simp),
      Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
    have hsub : ∑ i ∈ I_rel, muStar (some i) = ∑ i : Fin N, muStar (some i) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [mem_relevantIndices_iff, not_lt] at hi; exact le_antisymm hi (hnonneg (some i))
    simp only [w, ← Finset.sum_div, ← add_div, hsub, ← Fintype.sum_option, hsum, div_self hr.ne']
  have hv_eq : ∑ i ∈ augIndexFinset I_rel, w i • augAtomVec d i =
      normalizedRelevantDir d r muStar := by
    rw [augIndexFinset_def, Finset.sum_insert (by simp),
      Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
    simp only [w, augAtomVec_none, smul_zero, zero_add, augAtomVec_some, div_eq_inv_mul,
      mul_smul, ← Finset.smul_sum]
    rw [← worstCasePerturbation_eq_sum_relevantIndices d (fun i ↦ hnonneg (some i)),
      normalizedRelevantDir_apply, one_div]
  rw [← hv_eq, ← Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
  exact (augIndexFinset I_rel).centerMass_mem_convexHull hw_nonneg (hw_sum.symm ▸ zero_lt_one)
    (fun i hi ↦ Set.mem_image_of_mem (augAtomVec d) hi)

/-- **Global directional sufficiency via the dual**: if the relevant face `C_rel` is contained in
the convex hull of `{d_i : i ∈ S₀}`, then the restricted and full robust LP values coincide. -/
theorem global_directional_sufficiency {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c0 : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (r : ℝ)
    (hX_ne : {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty)
    (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k})
    (hr : 0 < r) (lamStar : Fin m → ℝ) (muStar : Option (Fin N) → ℝ)
    (hopt : IsRobustDualOptimal A b c0 M d r Finset.univ lamStar muStar) (S : Finset (Fin N))
    (hsub : relevantFace d muStar ⊆
      convexHull ℝ (augAtomVec d '' (augIndexFinset S : Set (Option (Fin N))))) :
    robustLPVal A b c0 M d r S = robustLPVal A b c0 M d r Finset.univ := by
  classical
  have hfeas_univ := hopt.1
  rw [isRobustDualFeasible_iff, augIndexFinset_univ] at hfeas_univ
  obtain ⟨hA_eq, hsum_r, hlam_nonneg, hmu_nonneg⟩ := hfeas_univ
  have hv_mem : normalizedRelevantDir d r muStar ∈
      convexHull ℝ (augAtomVec d '' (augIndexFinset S : Set (Option (Fin N)))) :=
    hsub (normalizedRelevantDir_mem_relevantFace d hr (fun i ↦ hmu_nonneg i (Finset.mem_univ i))
      hsum_r)
  have himg_range : augAtomVec d '' (augIndexFinset S : Set (Option (Fin N))) =
      Set.range (fun j : augIndexFinset S ↦ augAtomVec d j.1) := by
    ext v; simp [Set.mem_image, Set.mem_range]
  rw [himg_range, convexHull_range_eq_exists_affineCombination] at hv_mem
  obtain ⟨s, w, hw_nonneg, hw_sum, hv_comb⟩ := hv_mem
  rw [Finset.affineCombination_eq_linear_combination s _ w hw_sum] at hv_comb
  set α : Option (Fin N) → ℝ :=
    fun i ↦ if h : i ∈ augIndexFinset S then (if ⟨i, h⟩ ∈ s then w ⟨i, h⟩ else 0) else 0
  have hα_nonneg : ∀ i ∈ augIndexFinset S, 0 ≤ α i := by
    intro i hi; simp only [α, dite_eq_left hi]
    split_ifs with his; exacts [hw_nonneg ⟨i, hi⟩ his, le_rfl]
  have hα_sum : ∑ i ∈ augIndexFinset S, α i = 1 := by
    rw [← Finset.sum_coe_sort (augIndexFinset S)]
    have hfun : (fun x : augIndexFinset S ↦ α x.1) = fun x ↦ if x ∈ s then w x else 0 := by
      ext x; exact dite_eq_left x.2
    rw [hfun, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; exact hw_sum
  have hα_comb :
      ∑ i ∈ augIndexFinset S, α i • augAtomVec d i = normalizedRelevantDir d r muStar := by
    rw [← Finset.sum_coe_sort (augIndexFinset S)]
    have hfun : (fun x : augIndexFinset S ↦ α x.1 • augAtomVec d x.1) =
        fun x ↦ if x ∈ s then w x • augAtomVec d x.1 else 0 := by
      ext x; by_cases hx : x ∈ s <;> simp [α, x.2, hx]
    rw [hfun, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; exact hv_comb
  set muTilde : Option (Fin N) → ℝ := fun i ↦ r * α i
  have hfeas_S : IsRobustDualFeasible A c0 M d r S lamStar muTilde := by
    refine ⟨?_, ?_, hlam_nonneg, fun i hi ↦ mul_nonneg hr.le (hα_nonneg i hi)⟩
    · have hu_eq : ∑ i ∈ augIndexFinset S, muTilde i • augAtomVec d i =
          worstCasePerturbation d muStar := by
        simp only [muTilde, mul_smul, ← Finset.smul_sum, hα_comb, normalizedRelevantDir_apply,
          one_div, smul_inv_smul₀ hr.ne']
      rw [hu_eq, hA_eq, worstCasePerturbation_apply]
    · simp only [muTilde, ← Finset.mul_sum, hα_sum, mul_one]
  have hle_S : robustLPVal A b c0 M d r Finset.univ ≤ robustLPVal A b c0 M d r S := by
    rw [← hopt.neg_dotProduct_eq_robustLPVal hX_ne hX_bdd hr]
    exact neg_dotProduct_le_robustLPVal hX_ne hfeas_S
  have hbdd_S : BddBelow (robustLPObj c0 M d r S '' {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}) := by
    refine ⟨-(b ⬝ᵥ lamStar), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact epigraphPrimal_weak_duality
      ⟨hx, fun i hi ↦ Finset.le_sup' (fun j ↦ augAtomVec d j ⬝ᵥ (Mᵀ *ᵥ x)) hi⟩ hfeas_S
  exact le_antisymm (robustLPVal_mono A b c0 M d hr.le (Finset.subset_univ S) hX_ne hbdd_S) hle_S

end DirectionalSufficiency

/-! ### 4. Instance-wise no-free-lunch counterexample and repaired theorem -/

section NoFreeLunch

/-- Counterexample showing that without adjoining the null atom `d₀ = 0`, strict inclusion
`conv{d_i : i ∈ S} ⊂ conv{d_i : i ∈ [N]}` does not imply a positive worst-case value gap:
for `p = 1`, `N = 2`, `d 0 = -2`, `d 1 = -1`, `S = {0}`, we have `S.Nonempty` and
`conv{d_i : i ∈ S} ⊂ conv{d_i : i ∈ [2]}`, yet `z_{[2]}^⋆ - z_S^⋆ = 0 < 1` for every
`n ≥ 1`, every nonempty bounded polyhedron `X`, every `(c₀, M)`, and every `r > 0`. -/
theorem noFreeLunch_without_nullAtom_counterexample :
    ∃ (d : Fin 2 → (Fin 1 → ℝ)) (S : Finset (Fin 2)) (K : ℝ),
      d 0 = (fun _ ↦ -2) ∧ d 1 = (fun _ ↦ -1) ∧ S = {0} ∧ S.Nonempty ∧
      convexHull ℝ (Set.range (fun i : S ↦ d i.1)) ⊂ convexHull ℝ (Set.range d) ∧
      0 < K ∧ K = 1 ∧
      ∀ (m n : ℕ), 1 ≤ n →
        ∀ (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ),
          {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty →
          Bornology.IsBounded {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} →
          ∀ (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin 1) ℝ) (r : ℝ), 0 < r →
            robustLPVal A b c0 M d r Finset.univ - robustLPVal A b c0 M d r S = 0 ∧
            robustLPVal A b c0 M d r Finset.univ - robustLPVal A b c0 M d r S < K := by
  refine ⟨fun i _ ↦ if i = 0 then -2 else -1, {0}, 1,
    by ext j; simp, by ext j; simp, rfl, ⟨0, by simp⟩, ?_, zero_lt_one, rfl, ?_⟩
  · refine ⟨convexHull_mono (Set.range_comp_subset_range
      (Subtype.val : ({0} : Finset (Fin 2)) → Fin 2)
      (fun i : Fin 2 ↦ (fun _ : Fin 1 ↦ if i = 0 then (-2 : ℝ) else -1))), fun hsup ↦ ?_⟩
    have hd1 : (fun _ : Fin 1 ↦ (-1 : ℝ)) ∈
        convexHull ℝ (Set.range (fun i : ({0} : Finset (Fin 2)) ↦
          (fun _ : Fin 1 ↦ if i.1 = 0 then (-2 : ℝ) else -1))) :=
      hsup (subset_convexHull ℝ _ ⟨1, by ext j; simp⟩)
    have hrange_sub : Set.range (fun i : ({0} : Finset (Fin 2)) ↦
        (fun _ : Fin 1 ↦ if i.1 = 0 then (-2 : ℝ) else -1)) ⊆ {(fun _ : Fin 1 ↦ (-2 : ℝ))} := by
      rintro _ ⟨⟨i, hi⟩, rfl⟩; rw [Finset.mem_singleton] at hi; simp [hi]
    have hval := congrFun (Set.mem_singleton_iff.mp
      ((convexHull_mono hrange_sub).trans_eq (convexHull_singleton _) hd1)) 0
    norm_num at hval
  · intro m n _ A b hX_ne hX_bdd c0 M r hr
    set d : Fin 2 → (Fin 1 → ℝ) := fun i _ ↦ if i = 0 then -2 else -1
    set S : Finset (Fin 2) := {0}
    obtain ⟨_, _, lamStar, muStar, _, hopt, _, _⟩ :=
      robustLP_strong_duality A b c0 M d r Finset.univ hX_ne hX_bdd hr
    have hsub : relevantFace d muStar ⊆
        convexHull ℝ (augAtomVec d '' (augIndexFinset S : Set (Option (Fin 2)))) := by
      refine (relevantFace_subset_convexHull_range d muStar).trans
        (convexHull_min ?_ (convex_convexHull _ _))
      rintro _ ⟨i, rfl⟩; cases i with
      | none => exact subset_convexHull ℝ _ ⟨none, none_mem_augIndexFinset S, rfl⟩
      | some j =>
        fin_cases j
        · exact subset_convexHull ℝ _ ⟨some 0, by simp [S], rfl⟩
        · have h0_mem : (0 : Fin 1 → ℝ) ∈
              convexHull ℝ (augAtomVec d '' (augIndexFinset S : Set (Option (Fin 2)))) :=
            subset_convexHull ℝ _ ⟨none, none_mem_augIndexFinset S, rfl⟩
          have hd0_mem : (fun _ : Fin 1 ↦ (-2 : ℝ)) ∈
              convexHull ℝ (augAtomVec d '' (augIndexFinset S : Set (Option (Fin 2)))) :=
            subset_convexHull ℝ _ ⟨some 0, by simp [S], by ext; simp [d]⟩
          have hmid := (convex_convexHull ℝ _) h0_mem hd0_mem (a := 1 / 2) (b := 1 / 2)
            (by norm_num) (by norm_num) (by norm_num)
          have hmid_eq : (1 / 2 : ℝ) • (0 : Fin 1 → ℝ) +
              (1 / 2 : ℝ) • (fun _ : Fin 1 ↦ (-2 : ℝ)) = d 1 := by ext k; simp [d]
          simp only [augAtomVec_some]; change d 1 ∈ _; rwa [← hmid_eq]
    rw [global_directional_sufficiency A b c0 M d r hX_ne hX_bdd hr lamStar muStar hopt S hsub,
      sub_self]
    exact ⟨rfl, zero_lt_one⟩

/-- **Repaired instance-wise no-free-lunch theorem**: if adjoining the null atom `d₀ = 0` yields
a strict inclusion `conv(augAtomVec d '' S₀) ⊂ conv(range (augAtomVec d))`, then there exists a
nonempty bounded polyhedron `X = {x : Fin 1 → ℝ | x 0 ≤ 1 ∧ -x 0 ≤ -1}` in dimension `1` such
that for every `K > 0` there exist `(c₀, M, r)` with `0 < r` and
`robustLPVal A b c₀ M d r Finset.univ - robustLPVal A b c₀ M d r S ≥ K`. -/
theorem noFreeLunch_repaired {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (S : Finset (Fin N))
    (hss : convexHull ℝ (augAtomVec d '' (augIndexFinset S : Set (Option (Fin N)))) ⊂
      convexHull ℝ (Set.range (augAtomVec d))) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin 1) ℝ) (b : Fin m → ℝ),
      {x : Fin 1 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} = {x : Fin 1 → ℝ | x 0 ≤ 1 ∧ -x 0 ≤ -1} ∧
      {x : Fin 1 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty ∧
      Bornology.IsBounded {x : Fin 1 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} ∧
      ∀ K : ℝ, 0 < K →
        ∃ (c0 : Fin 1 → ℝ) (M : Matrix (Fin 1) (Fin p) ℝ) (r : ℝ), 0 < r ∧
          robustLPVal A b c0 M d r Finset.univ - robustLPVal A b c0 M d r S ≥ K := by
  classical
  obtain ⟨y, hy_in, hy_not⟩ := Set.not_subset.mp hss.not_subset
  set C_S := convexHull ℝ (augAtomVec d '' (augIndexFinset S : Set (Option (Fin N))))
  have hC_S_closed : IsClosed C_S :=
    ((Finset.finite_toSet (augIndexFinset S)).image (augAtomVec d)).isClosed_convexHull ℝ
  obtain ⟨f, u, hC_S_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hC_S_closed hy_not
  set q : Fin p → ℝ := fun j ↦ f (Pi.single j 1)
  have hf_eq : ∀ v : Fin p → ℝ, f v = v ⬝ᵥ q := fun v ↦ by
    conv_lhs => rw [show v = ∑ j : Fin p, v j • Pi.single j (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, smul_eq_mul, dotProduct, q]
  set M_S := (augIndexFinset S).sup' (augIndexFinset_nonempty S) (fun j ↦ augAtomVec d j ⬝ᵥ q)
  set M_N := (Finset.univ : Finset (Option (Fin N))).sup' Finset.univ_nonempty
    (fun i ↦ augAtomVec d i ⬝ᵥ q)
  have hM_S_lt : M_S < u := by
    rw [Finset.sup'_lt_iff]; intro j hj; rw [← hf_eq]
    exact hC_S_lt _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
  have hu_le_M_N : u < M_N := by
    have hhalf_sub : convexHull ℝ (Set.range (augAtomVec d)) ⊆ {z : Fin p → ℝ | z ⬝ᵥ q ≤ M_N} := by
      refine convexHull_min
        (fun _ ⟨i, h⟩ ↦ h ▸ Finset.le_sup' (fun k ↦ augAtomVec d k ⬝ᵥ q) (Finset.mem_univ i))
        fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
      simp only [Set.mem_ofPred_eq, add_dotProduct, smul_dotProduct, smul_eq_mul] at hz₁ hz₂ ⊢
      linarith [mul_le_mul_of_nonneg_left hz₁ ha, mul_le_mul_of_nonneg_left hz₂ hb,
        show a * M_N + b * M_N = M_N by rw [← add_mul, hab, one_mul]]
    rw [hf_eq] at hu_lt; exact hu_lt.trans_le (hhalf_sub hy_in)
  set Δ := M_N - M_S
  have hΔ_pos : 0 < Δ := sub_pos.mpr (hM_S_lt.trans hu_le_M_N)
  set A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  set b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hX_eq : {x : Fin 1 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} =
      {x : Fin 1 → ℝ | x 0 ≤ 1 ∧ -x 0 ≤ -1} := by
    ext x; simp [Fin.forall_fin_two, Matrix.mulVec, dotProduct, A, b]
  have hX_sing : {x : Fin 1 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} = {(fun _ : Fin 1 ↦ (1 : ℝ))} := by
    rw [hX_eq]; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]
    exact ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; norm_num⟩
  refine ⟨2, A, b, hX_eq, hX_sing ▸ Set.singleton_nonempty _,
    hX_sing ▸ Bornology.isBounded_singleton, fun K hK ↦ ?_⟩
  set M : Matrix (Fin 1) (Fin p) ℝ := Matrix.of fun _ j ↦ q j
  have hM_mulVec : Mᵀ *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = q := by
    ext j; simp [Matrix.mulVec, dotProduct, M]
  have hval_T : ∀ T : Finset (Fin N), robustLPVal A b 0 M d (K / Δ) T =
      (K / Δ) * (augIndexFinset T).sup' (augIndexFinset_nonempty T)
        (fun i ↦ augAtomVec d i ⬝ᵥ q) := by
    intro T; rw [robustLPVal_def, hX_sing, Set.image_singleton, csInf_singleton, robustLPObj_apply,
      hM_mulVec]; simp
  refine ⟨0, M, K / Δ, div_pos hK hΔ_pos, ?_⟩
  rw [hval_T Finset.univ, hval_T S, show (augIndexFinset (Finset.univ : Finset (Fin N))).sup'
    (augIndexFinset_nonempty _) (fun i ↦ augAtomVec d i ⬝ᵥ q) = M_N by simp [M_N]]
  exact (by rw [← mul_sub, show M_N - M_S = Δ from rfl, div_mul_cancel₀ K hΔ_pos.ne'] :
    (K / Δ) * M_N - (K / Δ) * M_S = K).ge

end NoFreeLunch

/-! ### 5. Bridge to `AffineRobustProblem` and Concrete Polyhedron Witness -/

section BridgeAndWitness

private lemma isCompact_euclideanPolyhedron {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | A *ᵥ x ≤ b}) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b} := by
  have himg : {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b} =
      (WithLp.toLp 2) '' {x : Fin n → ℝ | A *ᵥ x ≤ b} := by
    ext x; exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
  rw [himg]; exact (isCompact_lpPolyhedron A b hX_bdd).image (PiLp.continuous_toLp 2 _)

/-- Canonical embedding of the Appendix D robust LP template over a nonempty bounded polyhedron
`{x : Fin n → ℝ | A *ᵥ x ≤ b}` with `0 < r` into Section 2's `AffineRobustProblem n p N` on
`EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin p)`. -/
def lpToAffineRobustProblem {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (r : ℝ)
    (hX_ne : {x : Fin n → ℝ | A *ᵥ x ≤ b}.Nonempty)
    (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | A *ᵥ x ≤ b}) (hr : 0 < r) :
    AffineRobustProblem n p N where
  X := {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b}
  nonempty_X := let ⟨x₀, hx₀⟩ := hX_ne; ⟨WithLp.toLp 2 x₀, hx₀⟩
  isCompact_X := by exact isCompact_euclideanPolyhedron A b hX_bdd
  b := fun x ↦ c0 ⬝ᵥ x.ofLp
  continuousOn_b := by
    exact ((continuous_dotProduct_const c0).comp (PiLp.continuous_ofLp 2 _)).continuousOn
  q := fun x ↦ WithLp.toLp 2 (Mᵀ *ᵥ x.ofLp)
  continuousOn_q := by exact ((PiLp.continuous_toLp 2 _).comp
    ((continuous_mulVec Mᵀ).comp (PiLp.continuous_ofLp 2 _))).continuousOn
  d := fun i ↦ WithLp.toLp 2 (d i)
  r := r
  r_pos := hr

@[simp] lemma lpToAffineRobustProblem_X {m n p N : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (c0 : Fin n → ℝ) (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ))
    (r : ℝ) (hX_ne : {x : Fin n → ℝ | A *ᵥ x ≤ b}.Nonempty)
    (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | A *ᵥ x ≤ b}) (hr : 0 < r) :
    (lpToAffineRobustProblem A b c0 M d r hX_ne hX_bdd hr).X =
      {x : EuclideanSpace ℝ (Fin n) | A *ᵥ x.ofLp ≤ b} := rfl

private lemma inner_toLp_eq_dotProduct {k : ℕ} (u v : Fin k → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma augAtom_toLp {p N : ℕ} (d : Fin N → (Fin p → ℝ)) (k : Option (Fin N)) :
    augAtom (fun i ↦ WithLp.toLp 2 (d i)) k = WithLp.toLp 2 (augAtomVec d k) := by
  cases k <;> rfl

/-- Pointwise objective agreement between `lpToAffineRobustProblem` and `robustLPObj`. -/
@[simp] theorem robustObj_lpToAffineRobustProblem {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c0 : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (r : ℝ)
    (hX_ne : {x : Fin n → ℝ | A *ᵥ x ≤ b}.Nonempty)
    (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | A *ᵥ x ≤ b}) (hr : 0 < r)
    (S : Finset (Fin N)) (x : Fin n → ℝ) :
    robustObj (lpToAffineRobustProblem A b c0 M d r hX_ne hX_bdd hr) S (WithLp.toLp 2 x) =
      robustLPObj c0 M d r S x := by
  rw [robustObj_def, dirSupport_def, robustLPObj_apply]
  dsimp only [lpToAffineRobustProblem, WithLp.ofLp_toLp]
  congr 2
  refine Finset.sup'_congr (augSet_nonempty S) rfl fun k _ ↦ ?_
  rw [augAtom_toLp, inner_toLp_eq_dotProduct]

/-- Equality of optimal values between `lpToAffineRobustProblem` and `robustLPVal`. -/
theorem optVal_lpToAffineRobustProblem {m n p N : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c0 : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin p) ℝ) (d : Fin N → (Fin p → ℝ)) (r : ℝ)
    (hX_ne : {x : Fin n → ℝ | A *ᵥ x ≤ b}.Nonempty)
    (hX_bdd : Bornology.IsBounded {x : Fin n → ℝ | A *ᵥ x ≤ b}) (hr : 0 < r)
    (S : Finset (Fin N)) :
    sInf (robustObj (lpToAffineRobustProblem A b c0 M d r hX_ne hX_bdd hr) S ''
        (lpToAffineRobustProblem A b c0 M d r hX_ne hX_bdd hr).X) =
      robustLPVal A b c0 M d r S := by
  have hX_img : (lpToAffineRobustProblem A b c0 M d r hX_ne hX_bdd hr).X =
      (WithLp.toLp 2) '' {x : Fin n → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} := by
    ext x; exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
  rw [hX_img, ← Set.image_comp, robustLPVal_def]
  congr 1; ext z; simp

/-- Concrete non-vacuity witness on the unit square `[0, 1]^2 ⊆ ℝ^2` (`m = 4`, `n = 2`, `p = 2`,
`N = 2`, `r = 1`) jointly verifying all hypotheses and conclusions of `robustLP_strong_duality`
and `global_directional_sufficiency`, where `relevantFace` strictly selects the proper subset
`S = {0} ⊂ Finset.univ` with `robustLPVal A b c0 M d 1 S = robustLPVal A b c0 M d 1 Finset.univ`,
while omitting index `0` (`{1}`) strictly lowers the robust LP value from `0` to `-1`. -/
theorem exists_robustLP_polyhedron_witness :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (b : Fin 4 → ℝ) (c0 : Fin 2 → ℝ)
      (M : Matrix (Fin 2) (Fin 2) ℝ) (d : Fin 2 → (Fin 2 → ℝ))
      (xStar : Fin 2 → ℝ) (tStar : ℝ) (lamStar : Fin 4 → ℝ) (muStar : Option (Fin 2) → ℝ)
      (S : Finset (Fin 2)),
      {x : Fin 2 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} =
        {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} ∧
      {x : Fin 2 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty ∧
      Bornology.IsBounded {x : Fin 2 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} ∧
      IsEpigraphPrimalOptimal A b c0 M d 1 Finset.univ xStar tStar ∧
      IsRobustDualOptimal A b c0 M d 1 Finset.univ lamStar muStar ∧
      c0 ⬝ᵥ xStar + 1 * tStar = -(b ⬝ᵥ lamStar) ∧
      S = {0} ∧ S ⊂ Finset.univ ∧ relevantIndices muStar = S ∧
      relevantFace d muStar ⊂ convexHull ℝ (Set.range (augAtomVec d)) ∧
      relevantFace d muStar ⊆
        convexHull ℝ (augAtomVec d '' (augIndexFinset S : Set (Option (Fin 2)))) ∧
      robustLPVal A b c0 M d 1 S = robustLPVal A b c0 M d 1 Finset.univ ∧
      robustLPVal A b c0 M d 1 Finset.univ = 0 ∧
      robustLPVal A b c0 M d 1 {1} = -1 := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun k j ↦
    if k = 0 then (if j = 0 then 1 else 0)
    else if k = 1 then (if j = 0 then -1 else 0)
    else if k = 2 then (if j = 0 then 0 else 1)
    else (if j = 0 then 0 else -1)
  let b : Fin 4 → ℝ := fun k ↦ if k = 0 ∨ k = 2 then 1 else 0
  let c0 : Fin 2 → ℝ := ![-1, 1]
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let d : Fin 2 → (Fin 2 → ℝ) := ![![2, 0], ![0, 2]]
  let xStar : Fin 2 → ℝ := ![0, 0]
  let lamStar : Fin 4 → ℝ := fun k ↦ if k = 3 then 1 else 0
  let muStar : Option (Fin 2) → ℝ
    | none => 1 / 2
    | some i => if i = 0 then 1 / 2 else 0
  have hX_eq : {x : Fin 2 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} =
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
    ext x; simp only [Set.mem_ofPred_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine ⟨fun h ↦ ?_, fun ⟨hx0, hx1, hy0, hy1⟩ k ↦ ?_⟩
    · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
      norm_num [A, b] at h0 h1 h2 h3
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · fin_cases k <;> norm_num [A, b] <;> linarith
  have hX_ne : {x : Fin 2 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k}.Nonempty := ⟨0, by rw [hX_eq]; norm_num⟩
  have hX_bdd : Bornology.IsBounded {x : Fin 2 → ℝ | ∀ k, (A *ᵥ x) k ≤ b k} := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun x hx ↦ ?_
    rw [hX_eq] at hx; rcases hx with ⟨hx0, hx1, hy0, hy1⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]
    simp only [Real.norm_eq_abs, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hp_feas : IsEpigraphPrimalFeasible A b M d Finset.univ xStar 0 := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [A, b, xStar, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two], fun i _ ↦ ?_⟩
    cases i with
    | none => simp [xStar]
    | some j => fin_cases j <;> simp [M, d, xStar, dotProduct, Fin.sum_univ_two]
  have hd_feas : IsRobustDualFeasible A c0 M d 1 Finset.univ lamStar muStar := by
    rw [isRobustDualFeasible_iff, augIndexFinset_univ]
    refine ⟨?_, by norm_num [muStar, Fintype.sum_option, Fin.sum_univ_two],
      fun k ↦ by fin_cases k <;> norm_num [lamStar], fun i _ ↦ ?_⟩
    · ext j; fin_cases j <;>
        norm_num [A, c0, M, d, lamStar, muStar, augAtomVec, Fintype.sum_option,
          Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    · cases i with
      | none => norm_num [muStar]
      | some j => fin_cases j <;> norm_num [muStar]
  have hdual_val : -(b ⬝ᵥ lamStar) = 0 := by norm_num [b, lamStar, dotProduct, Fin.sum_univ_four]
  have hp_val : c0 ⬝ᵥ xStar + 1 * (0 : ℝ) = 0 := by
    norm_num [c0, xStar, dotProduct, Fin.sum_univ_two]
  have hp_opt : IsEpigraphPrimalOptimal A b c0 M d 1 Finset.univ xStar 0 :=
    ⟨hp_feas, fun _ _ hx' ↦ by linarith [epigraphPrimal_weak_duality hx' hd_feas]⟩
  have hd_opt : IsRobustDualOptimal A b c0 M d 1 Finset.univ lamStar muStar :=
    ⟨hd_feas, fun _ _ hy' ↦ by linarith [epigraphPrimal_weak_duality hp_feas hy']⟩
  have hrel : relevantIndices muStar = {0} := by ext j; fin_cases j <;> simp [muStar]
  have hface_sub : relevantFace d muStar ⊆
      convexHull ℝ (augAtomVec d '' (augIndexFinset ({0} : Finset (Fin 2)) :
        Set (Option (Fin 2)))) := by rw [relevantFace_eq_convexHull_image, hrel]
  have hface_ssub : relevantFace d muStar ⊂ convexHull ℝ (Set.range (augAtomVec d)) := by
    refine ⟨relevantFace_subset_convexHull_range d muStar, fun hsup ↦ ?_⟩
    have hd1 : d 1 ∈ relevantFace d muStar := hsup (subset_convexHull ℝ _ ⟨some 1, rfl⟩)
    have hcoord0 : relevantFace d muStar ⊆ {v : Fin 2 → ℝ | v 1 ≤ 0} := by
      rw [relevantFace_def, hrel]; refine convexHull_min ?_ ?_
      · rintro v (rfl | ⟨i, hi, rfl⟩)
        · simp
        · rw [Finset.mem_coe, Finset.mem_singleton] at hi; subst hi; simp [d]
      · intro u hu w hw a₁ a₂ ha₁ a₂_nn _
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hw ⊢
        nlinarith
    have hbad := hcoord0 hd1; simp only [Set.mem_ofPred_eq, d] at hbad; norm_num at hbad
  have hval_S : robustLPVal A b c0 M d 1 {0} = robustLPVal A b c0 M d 1 Finset.univ :=
    global_directional_sufficiency A b c0 M d 1 hX_ne hX_bdd zero_lt_one lamStar muStar hd_opt
      {0} hface_sub
  have hval_univ : robustLPVal A b c0 M d 1 Finset.univ = 0 := by
    rw [← hd_opt.neg_dotProduct_eq_robustLPVal hX_ne hX_bdd zero_lt_one, hdual_val]
  have hval_S1 : robustLPVal A b c0 M d 1 {1} = -1 := by
    rw [robustLPVal_def]
    refine IsLeast.csInf_eq ⟨⟨![1, 0], by rw [hX_eq]; norm_num, ?_⟩, ?_⟩
    · have hsup0 : (augIndexFinset ({1} : Finset (Fin 2))).sup' (augIndexFinset_nonempty _)
          (fun i ↦ augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ ![1, 0])) = 0 := by
        refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i hi ↦ ?_) ?_
        · rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp
          · rcases Finset.mem_image.mp hi' with ⟨j, hj, rfl⟩
            rw [Finset.mem_singleton] at hj; subst hj; simp [d, M, dotProduct, Fin.sum_univ_two]
        · rw [Finset.le_sup'_iff]; exact ⟨none, none_mem_augIndexFinset _, by simp⟩
      rw [robustLPObj_apply, hsup0]; norm_num [c0, dotProduct, Fin.sum_univ_two]
    · rintro _ ⟨x, hx, rfl⟩; rw [hX_eq] at hx
      have hsup_nn : 0 ≤ (augIndexFinset ({1} : Finset (Fin 2))).sup' (augIndexFinset_nonempty _)
          (fun i ↦ augAtomVec d i ⬝ᵥ (Mᵀ *ᵥ x)) := by
        rw [Finset.le_sup'_iff]; exact ⟨none, none_mem_augIndexFinset _, by simp⟩
      rw [robustLPObj_apply]
      have hc0 : c0 ⬝ᵥ x = -x 0 + x 1 := by simp [c0, dotProduct, Fin.sum_univ_two]
      linarith [hx.2.1, hx.2.2.1]
  exact ⟨A, b, c0, M, d, xStar, 0, lamStar, muStar, {0}, hX_eq, hX_ne, hX_bdd, hp_opt, hd_opt,
    hp_val.trans hdual_val.symm, rfl, by decide, hrel, hface_ssub, hface_sub, hval_S, hval_univ,
    hval_S1⟩

end BridgeAndWitness

end Papers.arxiv_2606_14648
