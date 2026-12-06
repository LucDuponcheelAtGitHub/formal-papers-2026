module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Constructions.SumProd

import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.Cofinite

/-!
# Erdős Cubes and Infinite Sumsets in Topological Group Systems

This module formalizes the cube face conventions, Erdős cubes, and the Erdős-cube sumset extraction
lemma from Subsection 2.3 and Subsection 2.4 (`sections/thmK.tex`) of
Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), proved unconditionally under standard Lean axioms.

Given an additive abelian group $\Gamma$ acting continuously on a topological space $X$:
* `cubeLowerFace i y` and `cubeUpperFace i y` define the lower and upper $i$-th codimension-$1$
  faces $L_i(y), U_i(y) \in X^{[m]}$ of a cube $y \in X^{[m+1]}$ obtained by inserting `false` (`0`)
  or `true` (`1`) at coordinate $i$.
* `IsErdosCube y` states that $y \in X^{[k]}$ is a $k$-dimensional Erdős cube: for every direction
  $i \in \mathrm{Fin}\,k$, there exists an injective sequence $\beta : \mathbb{N} \to \Gamma$ such
  that $\beta_n +_v y_\varepsilon \to y_{\varepsilon + e_i}$ for every vertex $\varepsilon$ with
  $\varepsilon_i = \mathrm{false}$ (equivalently, $\beta_n +_v L_i(y) \to U_i(y)$ in the product
  topology when $k = m + 1$).
* `lem_cube_sumset` (and `lem_cube_sumset_pairwiseDisjoint`) proves that if $y \in X^{[k]}$ is an
  Erdős cube whose top vertex $y_{\vec 1}$ lies in an open set $E \subseteq X$, then there exist
  (pairwise disjoint) infinite sets $B_0, \dots, B_{k-1} \subseteq \Gamma$ such that
  $(\sum_{i < k} b_i) +_v y_{\vec 0} \in E$ for all choices $b_i \in B_i$.

## Main declarations

* `Papers.arxiv_2610_39637.cubeLowerFace`, `Papers.arxiv_2610_39637.cubeUpperFace`:
  codimension-$1$ lower and upper cube faces $L_i, U_i : X^{[m+1]} \to X^{[m]}$.
* `Papers.arxiv_2610_39637.IsErdosCube`,
  `Papers.arxiv_2610_39637.isErdosCube_succ_iff_tendsto_faces`:
  $k$-dimensional Erdős cubes and equivalence with face convergence $T^{\beta_n} L_i(y) \to U_i(y)$.
* `Papers.arxiv_2610_39637.lem_cube_sumset_pairwiseDisjoint`,
  `Papers.arxiv_2610_39637.lem_cube_sumset`:
  extraction of infinite summand sets $B_1, \dots, B_k \subseteq \Gamma$ sending $y_{\vec 0}$ into
  an open neighborhood $E$ of $y_{\vec 1}$.

## Source correspondence

* `sections/thmK.tex`:
  * Cube faces (`\label{K:ssec:prelim}`, lines 256–270): `cubeLowerFace`, `cubeUpperFace`,
    `continuous_cubeLowerFace`, `continuous_cubeUpperFace`, `cubeLowerFace_vadd`,
    `cubeUpperFace_vadd`.
  * Definition `\label{K:def:cube}` (lines 454–459): `IsErdosCube`, `isErdosCube_def`,
    `isErdosCube_iff`, `isErdosCube_succ_iff_tendsto_faces`.
  * Lemma `\label{K:lem:cube-sumset}` (lines 465–513): `lem_cube_sumset_pairwiseDisjoint`,
    `lem_cube_sumset`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2610_39637

/-! ### Codimension-1 cube faces and Erdős cubes -/

section FacesAndDefs

/-- The lower $i$-th face $L_i(y) \in X^{[m]}$ of a cube $y \in X^{[m+1]}$, obtained by inserting
`false` at position $i$. -/
def cubeLowerFace {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (y : (Fin (m + 1) → Bool) → X) : (Fin m → Bool) → X :=
  fun η ↦ y (i.insertNth false η)

/-- Definitional unfolding of `cubeLowerFace`. -/
theorem cubeLowerFace_def {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (y : (Fin (m + 1) → Bool) → X) :
    cubeLowerFace i y = fun η ↦ y (i.insertNth false η) :=
  rfl

/-- Coordinate evaluation of `cubeLowerFace`. -/
@[simp, grind =]
theorem cubeLowerFace_apply {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (y : (Fin (m + 1) → Bool) → X) (η : Fin m → Bool) :
    cubeLowerFace i y η = y (i.insertNth false η) :=
  rfl

/-- The upper $i$-th face $U_i(y) \in X^{[m]}$ of a cube $y \in X^{[m+1]}$, obtained by inserting
`true` at position $i$. -/
def cubeUpperFace {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (y : (Fin (m + 1) → Bool) → X) : (Fin m → Bool) → X :=
  fun η ↦ y (i.insertNth true η)

/-- Definitional unfolding of `cubeUpperFace`. -/
theorem cubeUpperFace_def {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (y : (Fin (m + 1) → Bool) → X) :
    cubeUpperFace i y = fun η ↦ y (i.insertNth true η) :=
  rfl

/-- Coordinate evaluation of `cubeUpperFace`. -/
@[simp, grind =]
theorem cubeUpperFace_apply {X : Type*} {m : ℕ} (i : Fin (m + 1))
    (y : (Fin (m + 1) → Bool) → X) (η : Fin m → Bool) :
    cubeUpperFace i y η = y (i.insertNth true η) :=
  rfl

/-- Continuity of the lower $i$-th face projection `cubeLowerFace i`. -/
theorem continuous_cubeLowerFace {X : Type*} [TopologicalSpace X] {m : ℕ} (i : Fin (m + 1)) :
    Continuous (cubeLowerFace (X := X) i) :=
  continuous_pi fun η ↦ continuous_apply (i.insertNth (α := fun _ ↦ Bool) false η)

/-- Continuity of the upper $i$-th face projection `cubeUpperFace i`. -/
theorem continuous_cubeUpperFace {X : Type*} [TopologicalSpace X] {m : ℕ} (i : Fin (m + 1)) :
    Continuous (cubeUpperFace (X := X) i) :=
  continuous_pi fun η ↦ continuous_apply (i.insertNth (α := fun _ ↦ Bool) true η)

/-- Equivariance of `cubeLowerFace i` with respect to the diagonal $\Gamma$-action. -/
theorem cubeLowerFace_vadd {Γ X : Type*} [VAdd Γ X] {m : ℕ} (i : Fin (m + 1)) (γ : Γ)
    (y : (Fin (m + 1) → Bool) → X) :
    cubeLowerFace i (γ +ᵥ y) = γ +ᵥ cubeLowerFace i y :=
  rfl

/-- Equivariance of `cubeUpperFace i` with respect to the diagonal $\Gamma$-action. -/
theorem cubeUpperFace_vadd {Γ X : Type*} [VAdd Γ X] {m : ℕ} (i : Fin (m + 1)) (γ : Γ)
    (y : (Fin (m + 1) → Bool) → X) :
    cubeUpperFace i (γ +ᵥ y) = γ +ᵥ cubeUpperFace i y :=
  rfl

/-- A point $y \in X^{[k]}$ is a $k$-dimensional Erdős cube for the action of $\Gamma$ on $X$ if for
each coordinate direction $i \in \mathrm{Fin}\,k$, there exists an injective sequence
$\beta : \mathbb{N} \to \Gamma$ such that $\beta_n +_v y_\varepsilon \to y_{\varepsilon + e_i}$ for
every vertex $\varepsilon$ with $\varepsilon_i = \mathrm{false}$. -/
def IsErdosCube {Γ X : Type*} [TopologicalSpace X] [VAdd Γ X] {k : ℕ}
    (y : (Fin k → Bool) → X) : Prop :=
  ∀ i : Fin k, ∃ β : ℕ → Γ, Function.Injective β ∧
    ∀ ε : Fin k → Bool, ε i = false →
      Tendsto (fun n ↦ β n +ᵥ y ε) atTop (𝓝 (y (Function.update ε i true)))

/-- Definitional unfolding of `IsErdosCube`. -/
theorem isErdosCube_def {Γ X : Type*} [TopologicalSpace X] [VAdd Γ X] {k : ℕ}
    (y : (Fin k → Bool) → X) :
    IsErdosCube (Γ := Γ) y =
      ∀ i : Fin k, ∃ β : ℕ → Γ, Function.Injective β ∧
        ∀ ε : Fin k → Bool, ε i = false →
          Tendsto (fun n ↦ β n +ᵥ y ε) atTop (𝓝 (y (Function.update ε i true))) :=
  rfl

/-- Logical characterization of `IsErdosCube`. -/
@[simp, grind =]
theorem isErdosCube_iff {Γ X : Type*} [TopologicalSpace X] [VAdd Γ X] {k : ℕ}
    {y : (Fin k → Bool) → X} :
    IsErdosCube (Γ := Γ) y ↔
      ∀ i : Fin k, ∃ β : ℕ → Γ, Function.Injective β ∧
        ∀ ε : Fin k → Bool, ε i = false →
          Tendsto (fun n ↦ β n +ᵥ y ε) atTop (𝓝 (y (Function.update ε i true))) :=
  Iff.rfl

/-- For positive dimension $k = m + 1$, `IsErdosCube` is equivalent to convergence
$\beta_n +_v L_i(y) \to U_i(y)$ in $X^{[m]}$ along an injective sequence $\beta$ in $\Gamma$ for
every direction $i \in \mathrm{Fin}\,(m + 1)$. -/
theorem isErdosCube_succ_iff_tendsto_faces {Γ X : Type*} [TopologicalSpace X] [VAdd Γ X] {m : ℕ}
    {y : (Fin (m + 1) → Bool) → X} :
    IsErdosCube (Γ := Γ) y ↔
      ∀ i : Fin (m + 1), ∃ β : ℕ → Γ, Function.Injective β ∧
        Tendsto (fun n ↦ β n +ᵥ cubeLowerFace i y) atTop (𝓝 (cubeUpperFace i y)) := by
  refine forall_congr' fun i ↦ exists_congr fun β ↦ and_congr_right fun _ ↦ ?_
  rw [tendsto_pi_nhds]
  constructor
  · intro h η
    let ε : Fin (m + 1) → Bool := i.insertNth false η
    have hself : ε i = false := by simp [ε]
    have hupd : Function.update ε i true = i.insertNth true η := by
      simp [ε, i.update_insertNth]
    simpa [cubeLowerFace, cubeUpperFace, Pi.vadd_apply, ε, hupd] using h ε hself
  · intro h ε hε
    let η : Fin m → Bool := i.removeNth ε
    have hε_eq : i.insertNth (α := fun _ ↦ Bool) false η = ε := by
      rw [← hε]
      exact i.insertNth_self_removeNth ε
    have hupd_eq : i.insertNth (α := fun _ ↦ Bool) true η = Function.update ε i true := by
      rw [← hε_eq]
      simp [i.update_insertNth]
    simpa [cubeLowerFace, cubeUpperFace, Pi.vadd_apply, hε_eq, hupd_eq] using h η

end FacesAndDefs

/-! ### Acceptable finite tuples and sumset extraction -/

section SumsetExtraction

private def cubeChoices {Γ : Type*} [Zero Γ] {k : ℕ} (B : Fin k → Finset Γ) (ε : Fin k → Bool) :
    Finset (Fin k → Γ) :=
  Fintype.piFinset fun j ↦ if ε j = false then B j else {0}

private def IsAcceptableTuple {Γ X : Type*} [AddCommMonoid Γ] [VAdd Γ X] {k : ℕ}
    (y : (Fin k → Bool) → X) (E : Set X) (B : Fin k → Finset Γ) : Prop :=
  ∀ ε : Fin k → Bool, ∀ b ∈ cubeChoices B ε, (∑ j, b j) +ᵥ y ε ∈ E

private lemma mem_cubeChoices {Γ : Type*} [Zero Γ] {k : ℕ} {B : Fin k → Finset Γ}
    {ε : Fin k → Bool} {b : Fin k → Γ} :
    b ∈ cubeChoices B ε ↔ ∀ j, (ε j = false → b j ∈ B j) ∧ (ε j = true → b j = 0) := by
  classical
  rw [cubeChoices, Fintype.mem_piFinset]
  refine forall_congr' fun j ↦ ?_
  cases ε j <;> simp

private lemma isAcceptableTuple_empty {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] {k : ℕ}
    (y : (Fin k → Bool) → X) {E : Set X} (hE : y (fun _ ↦ true) ∈ E) :
    IsAcceptableTuple y E (fun _ ↦ (∅ : Finset Γ)) := by
  intro ε b hb
  rw [mem_cubeChoices] at hb
  have hε : ε = fun _ ↦ true := by
    funext j
    by_contra h
    simpa using (hb j).1 (by simpa using h)
  have hb0 : b = 0 := by
    funext j
    exact (hb j).2 (by simp [hε])
  subst hε hb0
  simpa using hE

private lemma exists_extend_acceptable {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    [AddAction Γ X] [ContinuousConstVAdd Γ X] {k : ℕ} [DecidableEq Γ]
    {y : (Fin k → Bool) → X} {E : Set X} (hEo : IsOpen E) (hy : IsErdosCube (Γ := Γ) y)
    {B : Fin k → Finset Γ} (hB : IsAcceptableTuple y E B) (i : Fin k) (F : Finset Γ) :
    ∃ b' : Γ, b' ∉ F ∧ IsAcceptableTuple y E (Function.update B i (insert b' (B i))) := by
  obtain ⟨β, hβinj, hβ⟩ := hy i
  let S : (Fin k → Bool) → Finset Γ := fun ε ↦
    (cubeChoices B (Function.update ε i true)).image fun b ↦ ∑ j, b j
  let H : (Fin k → Bool) → Set X := fun ε ↦ ⋂ s ∈ S ε, (s +ᵥ ·) ⁻¹' E
  have hHo : ∀ ε, IsOpen (H ε) := fun ε ↦
    isOpen_biInter_finset fun s _ ↦ hEo.preimage (continuous_const_vadd s)
  have hyH : ∀ ε, y (Function.update ε i true) ∈ H ε := by
    intro ε
    simp only [H, S, Set.mem_iInter, Finset.mem_image]
    rintro s ⟨b, hb, rfl⟩
    exact hB _ b hb
  have hev :
      ∀ᶠ n in atTop, (∀ ε : Fin k → Bool, ε i = false → β n +ᵥ y ε ∈ H ε) ∧ β n ∉ F := by
    refine Eventually.and ?_ ?_
    · rw [eventually_all]
      intro ε
      by_cases hεi : ε i = false
      · filter_upwards [(hβ ε hεi).eventually ((hHo ε).mem_nhds (hyH ε))] with n hn _ using hn
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hεi
    · have h1 : Tendsto β atTop cofinite := by
        rw [← Nat.cofinite_eq_atTop]
        exact hβinj.tendsto_cofinite
      exact (h1.eventually F.finite_toSet.compl_mem_cofinite).mono fun _ hn ↦ hn
  obtain ⟨n, hn, hnF⟩ := hev.exists
  refine ⟨β n, hnF, ?_⟩
  intro ε b hb
  rw [mem_cubeChoices] at hb
  by_cases hεi : ε i = false
  · have hbi := (hb i).1 hεi
    simp only [Function.update_self, Finset.mem_insert] at hbi
    rcases hbi with hbi | hbi
    · have hsplit : (∑ j, b j) = (∑ j, Function.update b i 0 j) + β n := by
        have h1 := (Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)).symm
        have h2 := (Finset.add_sum_erase Finset.univ (Function.update b i 0)
          (Finset.mem_univ i)).symm
        have herase :
            ∑ j ∈ Finset.univ.erase i, Function.update b i 0 j =
              ∑ j ∈ Finset.univ.erase i, b j :=
          Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
        rw [Function.update_self, zero_add, herase] at h2
        rw [h1, h2, hbi, add_comm]
      have hmem : (∑ j, Function.update b i 0 j) ∈ S ε := by
        simp only [S, Finset.mem_image]
        refine ⟨Function.update b i 0, ?_, rfl⟩
        rw [mem_cubeChoices]
        intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp only [Function.update_of_ne hj]
          refine ⟨fun h ↦ ?_, fun h ↦ (hb j).2 h⟩
          have hbj := (hb j).1 h
          simpa [Function.update_of_ne hj] using hbj
      have hnH := hn ε hεi
      simp only [H, Set.mem_iInter] at hnH
      have h2 := hnH _ hmem
      simp only [Set.mem_preimage] at h2
      rw [hsplit, add_vadd]
      exact h2
    · apply hB ε b
      rw [mem_cubeChoices]
      intro j
      by_cases hj : j = i
      · subst hj
        exact ⟨fun _ ↦ hbi, fun h ↦ absurd h (by simp [hεi])⟩
      · simpa [Function.update_of_ne hj] using hb j
  · apply hB ε b
    rw [mem_cubeChoices]
    intro j
    by_cases hj : j = i
    · subst hj
      exact ⟨fun h ↦ absurd h hεi, (hb j).2⟩
    · simpa [Function.update_of_ne hj] using hb j

/-- If $y \in X^{[k]}$ is an Erdős cube and $E \subseteq X$ is an open neighborhood of the top
vertex $y_{\vec 1}$, then there exist pairwise disjoint infinite sets
$B_0, \dots, B_{k-1} \subseteq \Gamma$ such that $(\sum_i b_i) +_v y_{\vec 0} \in E$ for all
$b_i \in B_i$. -/
theorem lem_cube_sumset_pairwiseDisjoint {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X]
    [AddAction Γ X] [ContinuousConstVAdd Γ X] {k : ℕ} {y : (Fin k → Bool) → X}
    (hy : IsErdosCube (Γ := Γ) y) {E : Set X} (hEo : IsOpen E)
    (hE : y (fun _ ↦ true) ∈ E) :
    ∃ B : Fin k → Set Γ, (∀ i, (B i).Infinite) ∧ Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      ∀ b : Fin k → Γ, (∀ i, b i ∈ B i) → (∑ i, b i) +ᵥ y (fun _ ↦ false) ∈ E := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ _ ↦ ?_⟩
    have h01 : (fun _ : Fin 0 ↦ false) = fun _ ↦ true := funext fun i ↦ i.elim0
    simpa [h01] using hE
  let dir : ℕ → Fin k := fun n ↦ ⟨n % k, Nat.mod_lt _ hk⟩
  have step : ∀ (B : {B : Fin k → Finset Γ // IsAcceptableTuple y E B}) (n : ℕ),
      ∃ b' : Γ, b' ∉ Finset.univ.biUnion B.1 ∧
        IsAcceptableTuple y E (Function.update B.1 (dir n) (insert b' (B.1 (dir n)))) :=
    fun B n ↦ exists_extend_acceptable hEo hy B.2 (dir n) _
  choose bstar hbstar hacc using step
  let seq : ℕ → {B : Fin k → Finset Γ // IsAcceptableTuple y E B} := fun n ↦
    Nat.rec ⟨fun _ ↦ ∅, isAcceptableTuple_empty y hE⟩
      (fun n B ↦ ⟨Function.update B.1 (dir n) (insert (bstar B n) (B.1 (dir n))), hacc B n⟩) n
  have seq_succ : ∀ n, (seq (n + 1)).1 =
      Function.update (seq n).1 (dir n) (insert (bstar (seq n) n) ((seq n).1 (dir n))) :=
    fun _ ↦ rfl
  have mono1 : ∀ n j, (seq n).1 j ⊆ (seq (n + 1)).1 j := by
    intro n j
    rw [seq_succ]
    by_cases hj : j = dir n
    · subst hj
      simp [Finset.subset_insert]
    · simp [Function.update_of_ne hj]
  have mono : ∀ n m, n ≤ m → ∀ j, (seq n).1 j ⊆ (seq m).1 j := by
    intro n m hnm j
    induction m, hnm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (mono1 m j)
  let b' : ℕ → Γ := fun n ↦ bstar (seq n) n
  have hb'mem : ∀ n, b' n ∈ (seq (n + 1)).1 (dir n) := by
    intro n
    rw [seq_succ]
    simp [b']
  have hb'new : ∀ n j, b' n ∉ (seq n).1 j := by
    intro n j h
    exact hbstar (seq n) n (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, h⟩)
  have hb'inj : Function.Injective b' := by
    intro n m hnm
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hb'new m (dir n) (hnm ▸ mono (n + 1) m h _ (hb'mem n))
    · exact hb'new n (dir m) (hnm ▸ mono (m + 1) n h _ (hb'mem m))
  have hdisj_stage :
      ∀ n, Pairwise fun i j : Fin k ↦ Disjoint ((seq n).1 i : Set Γ) ((seq n).1 j : Set Γ) := by
    intro n
    induction n with
    | zero =>
      intro i j _
      simp [seq]
    | succ n ih =>
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      rw [Finset.mem_coe, seq_succ] at hxi hxj
      by_cases hi : i = dir n
      · subst hi
        have hj : j ≠ dir n := hij.symm
        rw [Function.update_self, Finset.mem_insert] at hxi
        rw [Function.update_of_ne hj] at hxj
        rcases hxi with rfl | hxi
        · exact hb'new n j hxj
        · exact Set.disjoint_left.mp (ih hij) hxi hxj
      · rw [Function.update_of_ne hi] at hxi
        by_cases hj : j = dir n
        · subst hj
          rw [Function.update_self, Finset.mem_insert] at hxj
          rcases hxj with rfl | hxj
          · exact hb'new n i hxi
          · exact Set.disjoint_left.mp (ih hij) hxi hxj
        · rw [Function.update_of_ne hj] at hxj
          exact Set.disjoint_left.mp (ih hij) hxi hxj
  refine ⟨fun i ↦ ⋃ n, ((seq n).1 i : Set Γ), fun i ↦ ?_, fun i j hij ↦ ?_, fun b hb ↦ ?_⟩
  · have hinj : Function.Injective fun t : ℕ ↦ b' (i.1 + k * t) := by
      intro s t hst
      have heq := hb'inj hst
      simpa [Nat.mul_left_cancel_iff hk] using heq
    refine Set.infinite_of_injective_forall_mem hinj fun t ↦ ?_
    refine Set.mem_iUnion.2 ⟨i.1 + k * t + 1, ?_⟩
    have hdir : dir (i.1 + k * t) = i := by
      ext
      simp [dir, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
    have hm := hb'mem (i.1 + k * t)
    rwa [hdir] at hm
  · dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.1 hxi
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.1 hxj
    let N := max n₁ n₂
    exact Set.disjoint_left.mp (hdisj_stage N hij)
      (mono n₁ N (le_max_left _ _) i hn₁) (mono n₂ N (le_max_right _ _) j hn₂)
  · have hex : ∀ i, ∃ n, b i ∈ (seq n).1 i := fun i ↦ by
      simpa using hb i
    choose n hn using hex
    let N := Finset.univ.sup n
    have hN : ∀ i, b i ∈ (seq N).1 i := fun i ↦
      mono (n i) N (Finset.le_sup (Finset.mem_univ i)) i (hn i)
    apply (seq N).2 (fun _ ↦ false) b
    rw [mem_cubeChoices]
    intro j
    exact ⟨fun _ ↦ hN j, fun h ↦ absurd h (by simp)⟩

/-- If $y \in X^{[k]}$ is an Erdős cube and $E \subseteq X$ is an open neighborhood of the top
vertex $y_{\vec 1}$, then there exist infinite sets $B_0, \dots, B_{k-1} \subseteq \Gamma$ such that
$(\sum_i b_i) +_v y_{\vec 0} \in E$ for all $b_i \in B_i$. -/
theorem lem_cube_sumset {Γ X : Type*} [AddCommGroup Γ] [TopologicalSpace X] [AddAction Γ X]
    [ContinuousConstVAdd Γ X] {k : ℕ} {y : (Fin k → Bool) → X}
    (hy : IsErdosCube (Γ := Γ) y) {E : Set X} (hEo : IsOpen E)
    (hE : y (fun _ ↦ true) ∈ E) :
    ∃ B : Fin k → Set Γ, (∀ i, (B i).Infinite) ∧
      ∀ b : Fin k → Γ, (∀ i, b i ∈ B i) → (∑ i, b i) +ᵥ y (fun _ ↦ false) ∈ E := by
  obtain ⟨B, hBinf, -, hBsum⟩ := lem_cube_sumset_pairwiseDisjoint hy hEo hE
  exact ⟨B, hBinf, hBsum⟩

end SumsetExtraction

end Papers.arxiv_2610_39637
