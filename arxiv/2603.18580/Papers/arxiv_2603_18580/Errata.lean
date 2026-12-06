module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh,
   "Furtherness in finite topological spaces", arXiv:2603.18580,
   https://arxiv.org/abs/2603.18580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18580.PreorderAndProduct
public import Papers.arxiv_2603_18580.InducedTopologyAndMatrix
public import Papers.arxiv_2603_18580.CenterAndRadius

/-!
# Source Discrepancies and Counterexamples

This module collects explicit Lean 4 counterexamples and cross-references to repaired
formalizations for the compiled-source discrepancies and boundary guards in Akhilesh Badra and
Hemant Kumar Singh, *"Furtherness in finite topological spaces"*, `arXiv:2603.18580`
(`Paper_2.2.tex`).

## Main declarations

- `Papers.arxiv_2603_18580.remark39_sierpinski_counterexample`,
  `Papers.arxiv_2603_18580.remark39_bool_counterexample`,
  `Papers.arxiv_2603_18580.remark224_nonT0_counterexample`: counterexamples to the unguarded
  beat-point characterization of Remark 2.24 (omitting `z ≠ x ∧ z ≠ y`, `y ≠ x`, and `T0Space X`),
  paired with the repaired characterizations `isDownBeatPoint_iff_furtherness` and
  `isUpBeatPoint_iff_furtherness`.
- `Papers.arxiv_2603_18580.symmTopology_indiscrete_counterexample`: two-point indiscrete
  counterexample showing that the symmetrized topology can remain connected for $|X| > 1$, paired
  with the repaired `not_connectedSpace_symm_of_not_indiscrete`.
- `Papers.arxiv_2603_18580.subspaceCounterexampleTopology`,
  `Papers.arxiv_2603_18580.t0Space_subspaceCounterexample`,
  `Papers.arxiv_2603_18580.subspaceCounterexample_subset`,
  `Papers.arxiv_2603_18580.radius_subspaceCounterexample_singleton`,
  `Papers.arxiv_2603_18580.radius_subtype_subspaceCounterexample_singleton`,
  `Papers.arxiv_2603_18580.not_radius_le_radius_subtype_counterexample`: finite $T_0$
  three-point counterexample where $\mathrm{rad}_X(A) = 2 > 1 = \mathrm{rad}_Y(A)$ for a
  non-open subspace $Y$, paired with the repaired `radius_le_radius_subtype_of_isOpen`.
- `Papers.arxiv_2603_18580.quasiExampleListedFamily`,
  `Papers.arxiv_2603_18580.not_closed_union_quasiExampleListedFamily`,
  `Papers.arxiv_2603_18580.quasiExampleTopology`,
  `Papers.arxiv_2603_18580.quasiExampleTopology_eq_generateFrom`,
  `Papers.arxiv_2603_18580.quasiExample_t0Space`,
  `Papers.arxiv_2603_18580.isClopen_quasiExample_pair`,
  `Papers.arxiv_2603_18580.quasiExample_quasiCenter_eq`,
  `Papers.arxiv_2603_18580.quasiExample_quasiRadius_eq`: counterexample showing that the family
  listed in Example 4.17 (Subsection 4.3) omits $\{0, 2\}$ and is not closed under binary unions,
  and that in the generated topology the quasi-center and quasi-radius of $\{0, 1\}$ are
  $\{0, 1\}$ and $1$ rather than $\{0\}$ and $2$.
- `Papers.arxiv_2603_18580.not_exists_thm226_ii_witness`: theorem proving that no finite
  topological space admits separated subsets satisfying the equal-radius shadow-covering
  hypotheses of Theorem 4.13(ii) (Subsection 4.2), paired with `centerShadow_eq_empty_of_radius_le`
  and the unconditional equal-radius union theorems `radius_union_eq_of_radius_eq'` and
  `center_union_eq_union_of_radius_eq`.
- `Papers.arxiv_2603_18580.largest_forwardBall_zero_counterexample`: counterexample on `Sierpinski`
  showing why the converse direction of Theorem 4.18 (`largest_forwardBall_subset_iff`) requires
  the positivity guard `0 < quasiRadius A`.

## Source correspondence

- `Paper_2.2.tex` (`arXiv:2603.18580`):
  - Section 2.1, Remark 2.24 (lines 484–489): `remark39_sierpinski_counterexample`,
    `remark39_bool_counterexample`, `remark224_nonT0_counterexample`; repaired in
    `isDownBeatPoint_iff_furtherness` and `isUpBeatPoint_iff_furtherness`.
  - Section 3.1, remark following Remark 3.3 (lines 623–624):
    `symmTopology_indiscrete_counterexample`; repaired in
    `not_connectedSpace_symm_of_not_indiscrete`.
  - Section 4.1, subspace radius claim (line 917): `subspaceCounterexampleTopology`,
    `t0Space_subspaceCounterexample`, `subspaceCounterexample_subset`,
    `radius_subspaceCounterexample_singleton`, `radius_subtype_subspaceCounterexample_singleton`,
    `not_radius_le_radius_subtype_counterexample`; repaired in `radius_le_radius_subtype_of_isOpen`.
  - Section 4.2, Theorem 4.12(ii) and Theorem 4.13(ii) (lines 974 and 1000):
    `not_exists_thm226_ii_witness`; unconditional equal-radius union theorems in
    `radius_union_eq_of_radius_eq'` and `center_union_eq_union_of_radius_eq`.
  - Section 4.3, Example 4.17 (lines 1060–1063): `quasiExampleListedFamily`,
    `not_closed_union_quasiExampleListedFamily`, `quasiExampleTopology`,
    `quasiExampleTopology_eq_generateFrom`, `quasiExample_t0Space`,
    `isClopen_quasiExample_pair`, `quasiExample_quasiCenter_eq`, `quasiExample_quasiRadius_eq`.
  - Section 4.3, Theorem 4.18 (lines 1084–1086): `largest_forwardBall_zero_counterexample`;
    guarded in `largest_forwardBall_subset_iff`.

## Formalization Notes

1. **Remark 2.24 (lines 484–489)**: omitting $y \neq x$, $z \notin \{x, y\}$, and $T_0$ separation
   causes both directions of the furtherness beat-point characterization to fail (`Sierpinski`,
   discrete `Bool`, `example1Topology`, and `nonT0ConverseTop`). Repaired in
   `isDownBeatPoint_iff_furtherness` and `isUpBeatPoint_iff_furtherness` (in
   `PreorderAndProduct.lean`).
2. **Subsection 3.1 remark (lines 623–624)**: claims $(X, \overline{\mathcal{T}})$ is always
   disconnected when $|X| > 1$; fails for nontrivial finite indiscrete spaces, witnessed by
   `symmTopology_indiscrete_counterexample`. Repaired in
   `not_connectedSpace_symm_of_not_indiscrete` (in `InducedTopologyAndMatrix.lean`).
3. **Subsection 4.1 subspace claim (line 917)**: claims $\mathrm{rad}_X(A) \le \mathrm{rad}_Y(A)$
   for arbitrary $A \subseteq Y \subseteq X$; fails on the finite $T_0$ space
   `subspaceCounterexampleTopology` with $Y = \{0, 1\}$ and $A = \{0\}$, where
   $\mathrm{rad}_X(\{0\}) = 2 > 1 = \mathrm{rad}_Y(\{0\})$. Repaired for open $Y$ in
   `radius_le_radius_subtype_of_isOpen` (in `CenterAndRadius.lean`).
4. **Subsection 4.3, Example 4.17 (lines 1060–1063)**: the listed family $\mathcal{T}$ omits
   $\{0, 2\}$ ($= \{0\} \cup \{2\}$) and is therefore not a topology; moreover, in the topology
   generated by that family, $\mathrm{QCent}_X(\{0, 1\}) = \{0, 1\}$ and
   $\mathrm{Qrad}_X(\{0, 1\}) = 1$ rather than $\{0\}$ and $2$.
5. **Subsection 4.2, Theorem 4.12(ii) and Theorem 4.13(ii) (lines 974 and 1000)**: for separated
   subsets $A, B$ of a finite space with $\mathrm{rad}_X(A) \le \mathrm{rad}_X(B)$,
   `centerShadow_eq_empty_of_radius_le` shows $\tilde{A} = \emptyset$. Thus when
   $\mathrm{rad}_X(A) = \mathrm{rad}_X(B)$, both shadows vanish, making Theorem 4.12(ii) hold
   unconditionally (`radius_union_eq_of_radius_eq'`, `center_union_eq_union_of_radius_eq`) and
   making the hypotheses of Theorem 4.13(ii) mutually inconsistent (`not_exists_thm226_ii_witness`).
6. **Subsection 4.3, Theorem 4.18 (lines 1084–1086)**: in the paper, forward open balls are
   indexed by positive integers ($0 < n$). When $\mathrm{Qrad}_X(A) = 0$ (e.g. for $A = \{1\}$ in
   `Sierpinski`), the degenerate ball of radius `0` is empty and lies vacuously in $A$ for every
   center $x \in X$ (even $x \notin A$), so the converse characterization in
   `largest_forwardBall_subset_iff` requires `0 < quasiRadius A`
   (`largest_forwardBall_zero_counterexample`).
-/

public section

open Set Filter Topology

namespace Papers.arxiv_2603_18580

/-! ### Discrepancy 1: Beat-Point Characterization Without Distinctness Constraints -/

section BeatPointCounterexamples

/-- On `Sierpinski`, `1` is a genuine down beat point, yet the unguarded furtherness condition
(without `z ≠ x ∧ z ≠ y`) fails at every point because `z = x` is always a witness, and `const 1`
is a non-identity continuous self-map with `furtherness (f x) x = 0` for all `x`. See
`isDownBeatPoint_iff_furtherness` and `isUpBeatPoint_iff_furtherness` for the repaired
characterizations requiring `y ≠ x` and `z ∉ {x, y}`. -/
theorem remark39_sierpinski_counterexample :
    IsDownBeatPoint (1 : Sierpinski) ∧
      (∀ x : Sierpinski,
        ¬ ∃ y : Sierpinski, furtherness x y = 0 ∧
          ¬ ∃ z : Sierpinski, furtherness x z = 0 ∧ furtherness z y = 0) ∧
      (∃ f : C(Sierpinski, Sierpinski),
        (∀ x : Sierpinski, furtherness (f x) x = 0) ∧ f ≠ ContinuousMap.id Sierpinski) :=
  ⟨Sierpinski.isDownBeatPoint_one, not_exists_literal_downBeat_sierpinski⟩

/-- On discrete `Bool` (a minimal finite space with no beat points), `(true : Bool)` is not a
down beat point, yet without `y ≠ x` it uniquely satisfies the condition with `y = true` even when
`z ≠ x ∧ z ≠ y` is imposed. See `isDownBeatPoint_iff_furtherness` and
`isUpBeatPoint_iff_furtherness` for the repaired characterizations. -/
theorem remark39_bool_counterexample :
    ¬ IsDownBeatPoint (true : Bool) ∧
      (∃! y : Bool, furtherness (true : Bool) y = 0 ∧
        ¬ ∃ z : Bool, z ≠ true ∧ z ≠ y ∧
          furtherness (true : Bool) z = 0 ∧ furtherness z y = 0) :=
  ⟨isMinimalFiniteSpace_bool.not_isDownBeatPoint true, existsUnique_literal_downBeat_bool true⟩

@[instance_reducible]
private def nonT0ConverseTop : TopologicalSpace (Fin 4) where
  IsOpen s := ((1 : Fin 4) ∈ s ↔ (2 : Fin 4) ∈ s) ∧ ((0 : Fin 4) ∈ s → 1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s)
  isOpen_univ := ⟨by simp, by simp⟩
  isOpen_inter _ _ hs ht :=
    ⟨⟨fun ⟨h1s, h1t⟩ ↦ ⟨hs.1.mp h1s, ht.1.mp h1t⟩,
      fun ⟨h2s, h2t⟩ ↦ ⟨hs.1.mpr h2s, ht.1.mpr h2t⟩⟩,
     fun ⟨h0s, h0t⟩ ↦ ⟨⟨(hs.2 h0s).1, (ht.2 h0t).1⟩, ⟨(hs.2 h0s).2.1, (ht.2 h0t).2.1⟩,
       ⟨(hs.2 h0s).2.2, (ht.2 h0t).2.2⟩⟩⟩
  isOpen_sUnion _ hS :=
    ⟨⟨fun ⟨s, hs, h1s⟩ ↦ ⟨s, hs, (hS s hs).1.mp h1s⟩,
      fun ⟨s, hs, h2s⟩ ↦ ⟨s, hs, (hS s hs).1.mpr h2s⟩⟩,
     fun ⟨s, hs, h0s⟩ ↦ ⟨⟨s, hs, ((hS s hs).2 h0s).1⟩, ⟨s, hs, ((hS s hs).2 h0s).2.1⟩,
       ⟨s, hs, ((hS s hs).2 h0s).2.2⟩⟩⟩

/-- Without `[T0Space X]`, both directions of `isDownBeatPoint_iff_furtherness` fail even with
`y ≠ x` and `z ∉ {x, y}` restored: in `example1Topology`, `2` is a down beat point yet no `y ≠ 2`
satisfies the furtherness condition; in `nonT0ConverseTop` on `Fin 4`, `0` is not a down beat
point yet `y = 3` uniquely satisfies the condition. -/
theorem remark224_nonT0_counterexample :
    (@IsDownBeatPoint (Fin 3) Example1.example1Topology 2 ∧
      ¬ @ExistsUnique (Fin 3) fun y ↦ y ≠ 2 ∧
        @furtherness (Fin 3) Example1.example1Topology 2 y = 0 ∧
        ¬ ∃ z : Fin 3, z ≠ 2 ∧ z ≠ y ∧
          @furtherness (Fin 3) Example1.example1Topology 2 z = 0 ∧
          @furtherness (Fin 3) Example1.example1Topology z y = 0) ∧
    (∃ t : TopologicalSpace (Fin 4),
      ¬ @IsDownBeatPoint (Fin 4) t 0 ∧
      @ExistsUnique (Fin 4) fun y ↦ y ≠ 0 ∧
        @furtherness (Fin 4) t 0 y = 0 ∧
        ¬ ∃ z : Fin 4, z ≠ 0 ∧ z ≠ y ∧
          @furtherness (Fin 4) t 0 z = 0 ∧
          @furtherness (Fin 4) t z y = 0) := by
  constructor
  · let _ : TopologicalSpace (Fin 3) := Example1.example1Topology
    constructor
    · refine ⟨0, ⟨by decide, ?_⟩, ?_⟩
      · rw [specializes_iff_furthernessNat_eq_zero]
        exact Example1.furthernessNat_two_eq_zero 0
      · intro y hy _
        rw [specializes_iff_furthernessNat_eq_zero]
        fin_cases y
        · exact furthernessNat_self 0
        · exact Example1.furthernessNat_zero_one
        · exact absurd rfl hy
    · rintro ⟨y, ⟨hy2, _, hno⟩, _⟩
      fin_cases y
      · apply hno
        refine ⟨1, by decide, by decide, ?_, ?_⟩
        · rw [furtherness_eq_zero_iff]; exact Example1.furthernessNat_two_eq_zero 1
        · rw [furtherness_eq_zero_iff, ← furthernessMatrix_apply, Example1.furthernessMatrix_eq]
          simp
      · apply hno
        refine ⟨0, by decide, by decide, ?_, ?_⟩
        · rw [furtherness_eq_zero_iff]; exact Example1.furthernessNat_two_eq_zero 0
        · rw [furtherness_eq_zero_iff]; exact Example1.furthernessNat_zero_one
      · exact hy2 rfl
  · refine ⟨nonT0ConverseTop, ?_⟩
    let _ : TopologicalSpace (Fin 4) := nonT0ConverseTop
    have hopen12 : IsOpen ({1, 2} : Set (Fin 4)) := by
      change (1 ∈ ({1, 2} : Set (Fin 4)) ↔ 2 ∈ ({1, 2} : Set (Fin 4))) ∧ _
      exact ⟨by simp, fun h0 ↦ by simp at h0⟩
    have hopen3 : IsOpen ({3} : Set (Fin 4)) := by
      change (1 ∈ ({3} : Set (Fin 4)) ↔ 2 ∈ ({3} : Set (Fin 4))) ∧ _
      exact ⟨by simp, fun h0 ↦ by simp at h0⟩
    have h0all : ∀ y : Fin 4, furtherness (0 : Fin 4) y = 0 := by
      intro y
      rw [← mem_nhdsKer_singleton_iff_furtherness_eq_zero, mem_nhdsKer]
      intro U hU h0U
      have h0U' : (0 : Fin 4) ∈ U := h0U rfl
      fin_cases y
      · exact h0U'
      · exact (hU.2 h0U').1
      · exact (hU.2 h0U').2.1
      · exact (hU.2 h0U').2.2
    have h12 : furtherness (1 : Fin 4) 2 = 0 := by
      rw [← mem_nhdsKer_singleton_iff_furtherness_eq_zero, mem_nhdsKer]
      intro U hU h1U; exact hU.1.mp (h1U rfl)
    have h21 : furtherness (2 : Fin 4) 1 = 0 := by
      rw [← mem_nhdsKer_singleton_iff_furtherness_eq_zero, mem_nhdsKer]
      intro U hU h2U; exact hU.1.mpr (h2U rfl)
    have h13 : furtherness (1 : Fin 4) 3 ≠ 0 := by
      intro h
      rw [← mem_nhdsKer_singleton_iff_furtherness_eq_zero, mem_nhdsKer] at h
      have hmem := h {1, 2} hopen12 (by simp)
      simp at hmem
    have h23 : furtherness (2 : Fin 4) 3 ≠ 0 := by
      intro h
      rw [← mem_nhdsKer_singleton_iff_furtherness_eq_zero, mem_nhdsKer] at h
      have hmem := h {1, 2} hopen12 (by simp)
      simp at hmem
    have h31 : furtherness (3 : Fin 4) 1 ≠ 0 := by
      intro h
      rw [← mem_nhdsKer_singleton_iff_furtherness_eq_zero, mem_nhdsKer] at h
      have hmem := h {3} hopen3 (by simp)
      simp at hmem
    constructor
    · rintro ⟨m, ⟨hm0, _⟩, hmax⟩
      fin_cases m
      · exact hm0 rfl
      · exact h13 (specializes_iff_furtherness_eq_zero.mp
          (hmax 3 (by decide) (specializes_iff_furtherness_eq_zero.mpr (h0all 3))))
      · exact h23 (specializes_iff_furtherness_eq_zero.mp
          (hmax 3 (by decide) (specializes_iff_furtherness_eq_zero.mpr (h0all 3))))
      · exact h31 (specializes_iff_furtherness_eq_zero.mp
          (hmax 1 (by decide) (specializes_iff_furtherness_eq_zero.mpr (h0all 1))))
    · refine ⟨3, ⟨by decide, h0all 3, ?_⟩, ?_⟩
      · rintro ⟨z, hz0, hz3, _, hz3'⟩
        fin_cases z
        · exact hz0 rfl
        · exact h13 hz3'
        · exact h23 hz3'
        · exact hz3 rfl
      · rintro y ⟨hy0, _, hno⟩
        fin_cases y
        · exact absurd rfl hy0
        · exfalso; exact hno ⟨2, by decide, by decide, h0all 2, h21⟩
        · exfalso; exact hno ⟨1, by decide, by decide, h0all 1, h12⟩
        · rfl

end BeatPointCounterexamples

/-! ### Discrepancy 2: Connected Symmetrized Topology on Nontrivial Indiscrete Spaces -/

section SymmTopologyCounterexample

/-- On `Fin 2` equipped with the indiscrete topology `⊤`, the space is nontrivial (`|Fin 2| = 2`),
yet its symmetrized topology `⊤ ⊓ oppositeTopology (Fin 2)` remains indiscrete and connected. See
`not_connectedSpace_symm_of_not_indiscrete` for the repaired statement requiring that the space
not be indiscrete. -/
theorem symmTopology_indiscrete_counterexample :
    Nontrivial (Fin 2) ∧
      @ConnectedSpace (Fin 2)
        ((⊤ : TopologicalSpace (Fin 2)) ⊓
          @oppositeTopology (Fin 2) ⊤ (@Finite.toAlexandrovDiscrete (Fin 2) ⊤ inferInstance)) :=
  ⟨inferInstance,
    (@connectedSpace_symm_iff_indiscrete (Fin 2) ⊤ inferInstance inferInstance).mpr
      (@IndiscreteTopology.mk (Fin 2) ⊤ rfl)⟩

end SymmTopologyCounterexample

/-! ### Discrepancy 3: Failure of Subspace Radius Monotonicity for Non-Open Subspaces -/

section SubspaceRadiusCounterexample

/-- Finite three-point topology on `Fin 3` whose open sets are
`∅`, `{0}`, `{2}`, `{0, 2}`, and `Set.univ`, characterized by
`IsOpen s ↔ (1 ∈ s → 0 ∈ s ∧ 2 ∈ s)`. -/
@[expose, instance_reducible]
def subspaceCounterexampleTopology : TopologicalSpace (Fin 3) where
  IsOpen s := (1 : Fin 3) ∈ s → (0 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s
  isOpen_univ _ := ⟨trivial, trivial⟩
  isOpen_inter _ _ hs ht := fun ⟨h1s, h1t⟩ ↦ ⟨⟨(hs h1s).1, (ht h1t).1⟩, ⟨(hs h1s).2, (ht h1t).2⟩⟩
  isOpen_sUnion _ hS := fun ⟨s, hs, h1s⟩ ↦ ⟨⟨s, hs, (hS s hs h1s).1⟩, ⟨s, hs, (hS s hs h1s).2⟩⟩

/-- Definitional unfolding of `subspaceCounterexampleTopology`. -/
lemma subspaceCounterexampleTopology_def :
    subspaceCounterexampleTopology =
      { IsOpen := fun s : Set (Fin 3) ↦ (1 : Fin 3) ∈ s → (0 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s
        isOpen_univ := fun _ ↦ ⟨trivial, trivial⟩
        isOpen_inter := fun _ _ hs ht ⟨h1s, h1t⟩ ↦
          ⟨⟨(hs h1s).1, (ht h1t).1⟩, ⟨(hs h1s).2, (ht h1t).2⟩⟩
        isOpen_sUnion := fun _ hS ⟨s, hs, h1s⟩ ↦
          ⟨⟨s, hs, (hS s hs h1s).1⟩, ⟨s, hs, (hS s hs h1s).2⟩⟩ } :=
  rfl

/-- Characterization of open sets in `subspaceCounterexampleTopology`. -/
@[simp, grind =]
lemma isOpen_subspaceCounterexample_iff {s : Set (Fin 3)} :
    @IsOpen (Fin 3) subspaceCounterexampleTopology s ↔
      ((1 : Fin 3) ∈ s → (0 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s) :=
  Iff.rfl

/-- Explicit enumeration of open sets in `subspaceCounterexampleTopology`. -/
theorem isOpen_subspaceCounterexample_mem_iff {s : Set (Fin 3)} :
    @IsOpen (Fin 3) subspaceCounterexampleTopology s ↔
      s = ∅ ∨ s = {0} ∨ s = {2} ∨ s = {0, 2} ∨ s = Set.univ := by
  rw [isOpen_subspaceCounterexample_iff]
  refine ⟨fun h1 ↦ ?_, ?_⟩
  · by_cases h1s : (1 : Fin 3) ∈ s
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_))))
      have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hx with rfl | rfl | rfl
      · exact (h1 h1s).1
      · exact h1s
      · exact (h1 h1s).2
    · by_cases h0s : (0 : Fin 3) ∈ s <;> by_cases h2s : (2 : Fin 3) ∈ s
      · refine Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_))))
        have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases hx with rfl | rfl | rfl <;> simp [h0s, h1s, h2s]
      · refine Or.inr (Or.inl (Set.ext fun x ↦ ?_))
        have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases hx with rfl | rfl | rfl <;> simp [h0s, h1s, h2s]
      · refine Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_)))
        have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases hx with rfl | rfl | rfl <;> simp [h0s, h1s, h2s]
      · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ↦ ?_)
        have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases hx with rfl | rfl | rfl <;> assumption
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

/-- `subspaceCounterexampleTopology` is $T_0$. -/
theorem t0Space_subspaceCounterexample :
    @T0Space (Fin 3) subspaceCounterexampleTopology := by
  let _ : TopologicalSpace (Fin 3) := subspaceCounterexampleTopology
  refine (t0Space_iff_exists_isOpen_xor_mem (Fin 3)).mpr fun x y hxy ↦ ?_
  have h0 : IsOpen ({0} : Set (Fin 3)) := isOpen_subspaceCounterexample_iff.mpr (by decide)
  have h2 : IsOpen ({2} : Set (Fin 3)) := isOpen_subspaceCounterexample_iff.mpr (by decide)
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  have hy : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨{0}, h0, Or.inl (by simp)⟩
  · exact ⟨{0}, h0, Or.inl (by simp)⟩
  · exact ⟨{0}, h0, Or.inr (by simp)⟩
  · exact absurd rfl hxy
  · exact ⟨{2}, h2, Or.inr (by simp)⟩
  · exact ⟨{2}, h2, Or.inl (by simp)⟩
  · exact ⟨{2}, h2, Or.inl (by simp)⟩
  · exact absurd rfl hxy

/-- The subset `{0}` is contained in `{0, 1}` in `Fin 3`. -/
theorem subspaceCounterexample_subset : ({0} : Set (Fin 3)) ⊆ ({0, 1} : Set (Fin 3)) :=
  Set.singleton_subset_iff.mpr (by simp)

/-- The subspace `{0, 1}` is not open in `subspaceCounterexampleTopology`. -/
theorem not_isOpen_subspaceCounterexample_pair :
    ¬ @IsOpen (Fin 3) subspaceCounterexampleTopology {0, 1} := by
  rw [isOpen_subspaceCounterexample_iff]
  intro h
  have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := (h (by simp)).2
  revert h2
  decide

private lemma nhdsKer_subspaceCounterexample_zero :
    @nhdsKer (Fin 3) subspaceCounterexampleTopology {0} = {0} := by
  let _ : TopologicalSpace (Fin 3) := subspaceCounterexampleTopology
  exact (isOpen_subspaceCounterexample_iff.mpr (by decide) :
    IsOpen ({0} : Set (Fin 3))).nhdsKer_eq

private lemma nhdsKer_subspaceCounterexample_one :
    @nhdsKer (Fin 3) subspaceCounterexampleTopology {1} = Set.univ := by
  let _ : TopologicalSpace (Fin 3) := subspaceCounterexampleTopology
  refine Subset.antisymm (subset_univ _) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h1U⟩ ↦ ?_
  obtain ⟨h0, h2⟩ := isOpen_subspaceCounterexample_iff.mp hUo (h1U (mem_singleton 1))
  have h1 : (1 : Fin 3) ∈ U := h1U (mem_singleton 1)
  intro x _
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx with rfl | rfl | rfl <;> assumption

private lemma frontier_subspaceCounterexample_singleton :
    @frontier (Fin 3) subspaceCounterexampleTopology {0} = {1} := by
  let _ : TopologicalSpace (Fin 3) := subspaceCounterexampleTopology
  have hInt : interior ({0} : Set (Fin 3)) = {0} :=
    (isOpen_subspaceCounterexample_iff.mpr (by decide) :
      IsOpen ({0} : Set (Fin 3))).interior_eq
  have hCl : closure ({0} : Set (Fin 3)) = {0, 1} := by
    have hclosed : IsClosed ({0, 1} : Set (Fin 3)) := by
      rw [← isOpen_compl_iff]
      have hcompl : ({0, 1} : Set (Fin 3))ᶜ = {2} := by
        ext x
        have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
        rcases hx with rfl | rfl | rfl <;> simp
      rw [hcompl, isOpen_subspaceCounterexample_iff]
      decide
    refine Subset.antisymm (closure_minimal subspaceCounterexample_subset hclosed) ?_
    rintro x (rfl | rfl)
    · exact subset_closure (mem_singleton 0)
    · rw [mem_closure_iff]
      intro U hU h1U
      exact ⟨0, (isOpen_subspaceCounterexample_iff.mp hU h1U).1, mem_singleton 0⟩
  rw [frontier, hCl, hInt]
  ext x
  have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx with rfl | rfl | rfl <;> simp

/-- In `subspaceCounterexampleTopology`, the ambient radius of `{0}` is `2`. -/
theorem radius_subspaceCounterexample_singleton :
    @radius (Fin 3) subspaceCounterexampleTopology {0} = 2 := by
  let _ : TopologicalSpace (Fin 3) := subspaceCounterexampleTopology
  have _ : T0Space (Fin 3) := t0Space_subspaceCounterexample
  have hcent : center ({0} : Set (Fin 3)) = {0} := by
    ext x
    simp only [mem_center_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ hx,
      fun hx ↦ by subst hx; exact ⟨rfl, fun _ hb ↦ by subst hb; exact le_rfl⟩⟩
  have h0 : (0 : Fin 3) ∈ center ({0} : Set (Fin 3)) := by rw [hcent]; rfl
  rw [radius_eq_furthernessPointSet h0, frontier_subspaceCounterexample_singleton,
    furthernessPointSet_singleton, furthernessNat_eq_ncard_sdiff_of_t0,
    nhdsKer_subspaceCounterexample_one, nhdsKer_subspaceCounterexample_zero]
  have hcard := Set.ncard_sdiff_singleton_of_mem (a := (0 : Fin 3)) (s := Set.univ) trivial
  rw [hcard, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

/-- In the non-open subspace `Y := ({0, 1} : Set (Fin 3))` with the subspace topology inherited from
`subspaceCounterexampleTopology`, the subspace radius of `A ∩ Y = {0}` is `1`. -/
theorem radius_subtype_subspaceCounterexample_singleton :
    @radius ({0, 1} : Set (Fin 3))
        (@instTopologicalSpaceSubtype (Fin 3) _ subspaceCounterexampleTopology)
        ((Subtype.val : ({0, 1} : Set (Fin 3)) → Fin 3) ⁻¹' {0}) = 1 := by
  let _ : TopologicalSpace (Fin 3) := subspaceCounterexampleTopology
  have _ : T0Space (Fin 3) := t0Space_subspaceCounterexample
  let Y : Set (Fin 3) := {0, 1}
  let x₀ : Y := ⟨0, by simp [Y]⟩
  let x₁ : Y := ⟨1, by simp [Y]⟩
  have hx01 : x₀ ≠ x₁ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have hY_eq : ∀ y : Y, y = x₀ ∨ y = x₁ := fun ⟨y, hy⟩ ↦ by
    rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hpre : (Subtype.val : Y → Fin 3) ⁻¹' ({0} : Set (Fin 3)) = {x₀} := by
    ext ⟨y, hy⟩
    simp [x₀, Subtype.ext_iff]
  have hx0_open : IsOpen ({x₀} : Set Y) := by
    rw [← hpre]
    exact (isOpen_subspaceCounterexample_iff.mpr (by decide) :
      IsOpen ({0} : Set (Fin 3))).preimage continuous_subtype_val
  have hx1_mem_cl : x₁ ∈ closure ({x₀} : Set Y) := by
    rw [mem_closure_iff]
    intro U hUo hx1U
    rw [isOpen_induced_iff] at hUo
    obtain ⟨V, hVo, rfl⟩ := hUo
    exact ⟨x₀, (isOpen_subspaceCounterexample_iff.mp hVo hx1U).1, rfl⟩
  have hfr : frontier ({x₀} : Set Y) = {x₁} := by
    rw [frontier, hx0_open.interior_eq]
    ext y
    rcases hY_eq y with rfl | rfl
    · simp [hx01]
    · simp [hx1_mem_cl, hx01.symm]
  have hnhds0 : nhdsKer ({x₀} : Set Y) = {x₀} := hx0_open.nhdsKer_eq
  have hnhds1 : nhdsKer ({x₁} : Set Y) = Set.univ := by
    refine Subset.antisymm (subset_univ _) ?_
    rw [nhdsKer_def]
    refine Set.subset_sInter fun U ⟨hUo, hx1U⟩ ↦ ?_
    rw [isOpen_induced_iff] at hUo
    obtain ⟨V, hVo, rfl⟩ := hUo
    have hx1V : (1 : Fin 3) ∈ V := hx1U (mem_singleton x₁)
    have hx0V : (0 : Fin 3) ∈ V := (isOpen_subspaceCounterexample_iff.mp hVo hx1V).1
    intro y _
    rcases hY_eq y with rfl | rfl
    · exact hx0V
    · exact hx1V
  have hcent : center ({x₀} : Set Y) = {x₀} := by
    ext y
    simp only [mem_center_iff, mem_singleton_iff]
    exact ⟨fun ⟨hy, _⟩ ↦ hy,
      fun hy ↦ by subst hy; exact ⟨rfl, fun _ hb ↦ by subst hb; exact le_rfl⟩⟩
  have hx0_cent : x₀ ∈ center ({x₀} : Set Y) := by rw [hcent]; rfl
  rw [hpre, radius_eq_furthernessPointSet hx0_cent, hfr, furthernessPointSet_singleton,
    furthernessNat_eq_ncard_sdiff_of_t0, hnhds1, hnhds0]
  have hsdiff : (Set.univ \ ({x₀} : Set Y)) = {x₁} := by
    ext y
    rcases hY_eq y with rfl | rfl <;> simp [hx01, hx01.symm]
  rw [hsdiff, Set.ncard_singleton]
  norm_num

/-- Counterexample showing that `radius A ≤ radius ((Subtype.val : Y → X) ⁻¹' A)` fails when
`Y` is not open: in `subspaceCounterexampleTopology`, `{0} ⊆ {0, 1}`, yet
`radius {0} = 2 > 1 = radius_Y {0}`. See `radius_le_radius_subtype_of_isOpen` for the repaired
statement assuming `IsOpen Y`. -/
theorem not_radius_le_radius_subtype_counterexample :
    ¬ (@radius (Fin 3) subspaceCounterexampleTopology {0} ≤
        @radius ({0, 1} : Set (Fin 3))
          (@instTopologicalSpaceSubtype (Fin 3) _ subspaceCounterexampleTopology)
          ((Subtype.val : ({0, 1} : Set (Fin 3)) → Fin 3) ⁻¹' {0})) := by
  rw [radius_subspaceCounterexample_singleton, radius_subtype_subspaceCounterexample_singleton]
  decide

end SubspaceRadiusCounterexample

/-! ### Discrepancy 4: Listed Quasi-Center Example Family and Its Generated Topology -/

section QuasiExampleCounterexample

/-- The eight-set family on `Fin 4` (with `0, 1, 2, 3` corresponding to `a, b, c, d`) listed in
the quasi-center example: `{∅, Set.univ, {0}, {2}, {0, 1}, {2, 3}, {0, 1, 2}, {0, 2, 3}}`. -/
@[expose] def quasiExampleListedFamily : Set (Set (Fin 4)) :=
  {∅, Set.univ, {0}, {2}, {0, 1}, {2, 3}, {0, 1, 2}, {0, 2, 3}}

/-- Definitional unfolding of `quasiExampleListedFamily`. -/
lemma quasiExampleListedFamily_def :
    quasiExampleListedFamily =
      {∅, Set.univ, {0}, {2}, {0, 1}, {2, 3}, {0, 1, 2}, {0, 2, 3}} := rfl

/-- Membership characterization for `quasiExampleListedFamily`. -/
@[simp, grind =]
lemma mem_quasiExampleListedFamily_iff {s : Set (Fin 4)} :
    s ∈ quasiExampleListedFamily ↔
      s = ∅ ∨ s = Set.univ ∨ s = {0} ∨ s = {2} ∨
        s = {0, 1} ∨ s = {2, 3} ∨ s = {0, 1, 2} ∨ s = {0, 2, 3} := by
  simp [quasiExampleListedFamily_def]

/-- `quasiExampleListedFamily` is not closed under binary unions, because `{0}` and `{2}` belong
to it while `{0} ∪ {2}` does not. -/
theorem not_closed_union_quasiExampleListedFamily :
    ¬ (({0} : Set (Fin 4)) ∪ {2} ∈ quasiExampleListedFamily) := by
  intro hmem
  rw [mem_quasiExampleListedFamily_iff] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · have h0 : (0 : Fin 4) ∈ (∅ : Set (Fin 4)) := h ▸ Or.inl rfl
    exact h0
  · have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) ∪ {2} := h.symm ▸ trivial
    rcases h1 with h1 | h1 <;> revert h1 <;> decide
  · have h2 : (2 : Fin 4) ∈ ({0} : Set (Fin 4)) := h ▸ Or.inr rfl
    revert h2; decide
  · have h0 : (0 : Fin 4) ∈ ({2} : Set (Fin 4)) := h ▸ Or.inl rfl
    revert h0; decide
  · have h2 : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h ▸ Or.inr rfl
    revert h2; decide
  · have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ Or.inl rfl
    revert h0; decide
  · have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) ∪ {2} := h.symm ▸ Or.inr (Or.inl rfl)
    rcases h1 with h1 | h1 <;> revert h1 <;> decide
  · have h3 : (3 : Fin 4) ∈ ({0} : Set (Fin 4)) ∪ {2} := h.symm ▸ Or.inr (Or.inr rfl)
    rcases h3 with h3 | h3 <;> revert h3 <;> decide

/-- `quasiExampleListedFamily` is not the open-set family of any topology on `Fin 4`. -/
theorem not_isTopology_quasiExampleListedFamily :
    ¬ ∃ t : TopologicalSpace (Fin 4),
      {s : Set (Fin 4) | @IsOpen (Fin 4) t s} = quasiExampleListedFamily := by
  rintro ⟨t, ht⟩
  have h0_open : @IsOpen (Fin 4) t {0} := by
    change ({0} : Set (Fin 4)) ∈ {s : Set (Fin 4) | @IsOpen (Fin 4) t s}
    rw [ht, mem_quasiExampleListedFamily_iff]
    exact Or.inr (Or.inr (Or.inl rfl))
  have h2_open : @IsOpen (Fin 4) t {2} := by
    change ({2} : Set (Fin 4)) ∈ {s : Set (Fin 4) | @IsOpen (Fin 4) t s}
    rw [ht, mem_quasiExampleListedFamily_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have h02_open : @IsOpen (Fin 4) t (({0} : Set (Fin 4)) ∪ {2}) := by
    let _ := t
    exact h0_open.union h2_open
  have h02_mem : ({0} : Set (Fin 4)) ∪ {2} ∈ quasiExampleListedFamily := by
    rw [← ht]
    exact h02_open
  exact not_closed_union_quasiExampleListedFamily h02_mem

/-- The topology on `Fin 4` generated by `quasiExampleListedFamily`, characterized explicitly by
`IsOpen s ↔ (1 ∈ s → 0 ∈ s) ∧ (3 ∈ s → 2 ∈ s)`. -/
@[expose, instance_reducible]
def quasiExampleTopology : TopologicalSpace (Fin 4) where
  IsOpen s := ((1 : Fin 4) ∈ s → (0 : Fin 4) ∈ s) ∧ ((3 : Fin 4) ∈ s → (2 : Fin 4) ∈ s)
  isOpen_univ := ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun ⟨h1s, h1t⟩ ↦ ⟨hs.1 h1s, ht.1 h1t⟩, fun ⟨h3s, h3t⟩ ↦ ⟨hs.2 h3s, ht.2 h3t⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨s, hs, h1s⟩ ↦ ⟨s, hs, (hS s hs).1 h1s⟩,
      fun ⟨s, hs, h3s⟩ ↦ ⟨s, hs, (hS s hs).2 h3s⟩⟩

/-- Definitional unfolding of `quasiExampleTopology`. -/
lemma quasiExampleTopology_def :
    quasiExampleTopology =
      { IsOpen := fun s : Set (Fin 4) ↦
          ((1 : Fin 4) ∈ s → (0 : Fin 4) ∈ s) ∧ ((3 : Fin 4) ∈ s → (2 : Fin 4) ∈ s)
        isOpen_univ := ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
        isOpen_inter := fun _ _ hs ht ↦
          ⟨fun ⟨h1s, h1t⟩ ↦ ⟨hs.1 h1s, ht.1 h1t⟩, fun ⟨h3s, h3t⟩ ↦ ⟨hs.2 h3s, ht.2 h3t⟩⟩
        isOpen_sUnion := fun _ hS ↦
          ⟨fun ⟨s, hs, h1s⟩ ↦ ⟨s, hs, (hS s hs).1 h1s⟩,
            fun ⟨s, hs, h3s⟩ ↦ ⟨s, hs, (hS s hs).2 h3s⟩⟩ } :=
  rfl

/-- Characterization of open sets in `quasiExampleTopology`. -/
@[simp, grind =]
lemma isOpen_quasiExample_iff {s : Set (Fin 4)} :
    @IsOpen (Fin 4) quasiExampleTopology s ↔
      ((1 : Fin 4) ∈ s → (0 : Fin 4) ∈ s) ∧ ((3 : Fin 4) ∈ s → (2 : Fin 4) ∈ s) :=
  Iff.rfl

/-- `quasiExampleTopology` coincides with the topology generated by `quasiExampleListedFamily`. -/
theorem quasiExampleTopology_eq_generateFrom :
    quasiExampleTopology = TopologicalSpace.generateFrom quasiExampleListedFamily := by
  refine le_antisymm ?_ ?_
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    intro s hs
    rw [mem_quasiExampleListedFamily_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [isOpen_quasiExample_iff]
  · intro s hs
    rw [isOpen_quasiExample_iff] at hs
    let _ : TopologicalSpace (Fin 4) := TopologicalSpace.generateFrom quasiExampleListedFamily
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hx4 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx4 with rfl | rfl | rfl | rfl
    · refine ⟨{0}, singleton_subset_iff.mpr hx,
        TopologicalSpace.isOpen_generateFrom_of_mem ?_, mem_singleton 0⟩
      simp
    · refine ⟨{0, 1}, ?_, TopologicalSpace.isOpen_generateFrom_of_mem ?_, Or.inr rfl⟩
      · rintro y (rfl | rfl)
        · exact hs.1 hx
        · exact hx
      · simp
    · refine ⟨{2}, singleton_subset_iff.mpr hx,
        TopologicalSpace.isOpen_generateFrom_of_mem ?_, mem_singleton 2⟩
      simp
    · refine ⟨{2, 3}, ?_, TopologicalSpace.isOpen_generateFrom_of_mem ?_, Or.inr rfl⟩
      · rintro y (rfl | rfl)
        · exact hs.2 hx
        · exact hx
      · simp

/-- `quasiExampleTopology` is $T_0$. -/
theorem quasiExample_t0Space : @T0Space (Fin 4) quasiExampleTopology := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  refine (t0Space_iff_exists_isOpen_xor_mem (Fin 4)).mpr fun x y hxy ↦ ?_
  have h0 : IsOpen ({0} : Set (Fin 4)) := isOpen_quasiExample_iff.mpr (by decide)
  have h01 : IsOpen ({0, 1} : Set (Fin 4)) :=
    isOpen_quasiExample_iff.mpr ⟨fun _ ↦ Or.inl rfl, by decide⟩
  have h2 : IsOpen ({2} : Set (Fin 4)) := isOpen_quasiExample_iff.mpr (by decide)
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨{0}, h0, Or.inl (by simp)⟩
  · exact ⟨{0}, h0, Or.inl (by simp)⟩
  · exact ⟨{0}, h0, Or.inl (by simp)⟩
  · exact ⟨{0}, h0, Or.inr (by simp)⟩
  · exact absurd rfl hxy
  · exact ⟨{0, 1}, h01, Or.inl (by simp)⟩
  · exact ⟨{0, 1}, h01, Or.inl (by simp)⟩
  · exact ⟨{2}, h2, Or.inl (by simp)⟩
  · exact ⟨{2}, h2, Or.inl (by simp)⟩
  · exact absurd rfl hxy
  · exact ⟨{2}, h2, Or.inl (by simp)⟩
  · exact ⟨{0}, h0, Or.inr (by simp)⟩
  · exact ⟨{0, 1}, h01, Or.inr (by simp)⟩
  · exact ⟨{2}, h2, Or.inr (by simp)⟩
  · exact absurd rfl hxy

private lemma quasiExample_pair_compl :
    ({0, 1} : Set (Fin 4))ᶜ = {2, 3} := by
  ext x
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl <;> simp

/-- `{0, 1}` is clopen in `quasiExampleTopology`. -/
theorem isClopen_quasiExample_pair :
    @IsClopen (Fin 4) quasiExampleTopology {0, 1} := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  refine ⟨?_, isOpen_quasiExample_iff.mpr ⟨fun _ ↦ Or.inl rfl, by decide⟩⟩
  rw [← isOpen_compl_iff, quasiExample_pair_compl, isOpen_quasiExample_iff]
  exact ⟨by decide, fun _ ↦ Or.inl rfl⟩

private lemma nhdsKer_quasiExample_zero :
    @nhdsKer (Fin 4) quasiExampleTopology {0} = {0} := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  exact (isOpen_quasiExample_iff.mpr (by decide) : IsOpen ({0} : Set (Fin 4))).nhdsKer_eq

private lemma nhdsKer_quasiExample_one :
    @nhdsKer (Fin 4) quasiExampleTopology {1} = {0, 1} := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  refine Subset.antisymm
    (nhdsKer_minimal (by simp) (isOpen_quasiExample_iff.mpr ⟨fun _ ↦ Or.inl rfl, by decide⟩)) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h1U⟩ ↦ ?_
  have h1 : (1 : Fin 4) ∈ U := h1U (mem_singleton 1)
  have h0 : (0 : Fin 4) ∈ U := (isOpen_quasiExample_iff.mp hUo).1 h1
  rintro x (rfl | rfl) <;> assumption

private lemma nhdsKer_quasiExample_two :
    @nhdsKer (Fin 4) quasiExampleTopology {2} = {2} := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  exact (isOpen_quasiExample_iff.mpr (by decide) : IsOpen ({2} : Set (Fin 4))).nhdsKer_eq

private lemma nhdsKer_quasiExample_three :
    @nhdsKer (Fin 4) quasiExampleTopology {3} = {2, 3} := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  refine Subset.antisymm
    (nhdsKer_minimal (by simp) (isOpen_quasiExample_iff.mpr ⟨by decide, fun _ ↦ Or.inl rfl⟩)) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h3U⟩ ↦ ?_
  have h3 : (3 : Fin 4) ∈ U := h3U (mem_singleton 3)
  have h2 : (2 : Fin 4) ∈ U := (isOpen_quasiExample_iff.mp hUo).2 h3
  rintro x (rfl | rfl) <;> assumption

private lemma quasiExample_furthernessPointSet_zero :
    @furthernessPointSet (Fin 4) quasiExampleTopology 0 ({0, 1} : Set (Fin 4))ᶜ = 1 := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  have _ : T0Space (Fin 4) := quasiExample_t0Space
  have h02 : furthernessNat (0 : Fin 4) 2 = 1 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_quasiExample_two, nhdsKer_quasiExample_zero,
      Set.sdiff_singleton_eq_self (by decide : (0 : Fin 4) ∉ ({2} : Set (Fin 4))),
      Set.ncard_singleton]
  have h03 : furthernessNat (0 : Fin 4) 3 = 2 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_quasiExample_three, nhdsKer_quasiExample_zero,
      Set.sdiff_singleton_eq_self (by decide : (0 : Fin 4) ∉ ({2, 3} : Set (Fin 4))),
      Set.ncard_insert_of_notMem (by decide : (2 : Fin 4) ∉ ({3} : Set (Fin 4)))
        (Set.finite_singleton 3), Set.ncard_singleton]
  have h23 : ({2, 3} : Set (Fin 4)) = {2} ∪ {3} := rfl
  rw [quasiExample_pair_compl, h23, furthernessPointSet_union, furthernessPointSet_singleton,
    furthernessPointSet_singleton, h02, h03]
  decide

private lemma quasiExample_furthernessPointSet_one :
    @furthernessPointSet (Fin 4) quasiExampleTopology 1 ({0, 1} : Set (Fin 4))ᶜ = 1 := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  have _ : T0Space (Fin 4) := quasiExample_t0Space
  have h12 : furthernessNat (1 : Fin 4) 2 = 1 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_quasiExample_two, nhdsKer_quasiExample_one]
    have hsdiff : ({2} \ ({0, 1} : Set (Fin 4))) = {2} := by
      ext x
      have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    rw [hsdiff, Set.ncard_singleton]
  have h13 : furthernessNat (1 : Fin 4) 3 = 2 := by
    rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_quasiExample_three, nhdsKer_quasiExample_one]
    have hsdiff : ({2, 3} \ ({0, 1} : Set (Fin 4))) = {2, 3} := by
      ext x
      have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    rw [hsdiff, Set.ncard_insert_of_notMem (by decide : (2 : Fin 4) ∉ ({3} : Set (Fin 4)))
      (Set.finite_singleton 3), Set.ncard_singleton]
  have h23 : ({2, 3} : Set (Fin 4)) = {2} ∪ {3} := rfl
  rw [quasiExample_pair_compl, h23, furthernessPointSet_union, furthernessPointSet_singleton,
    furthernessPointSet_singleton, h12, h13]
  decide

/-- In `quasiExampleTopology`, the quasi-center of `{0, 1}` is `{0, 1}` (not `{0}`). -/
theorem quasiExample_quasiCenter_eq :
    @quasiCenter (Fin 4) quasiExampleTopology {0, 1} = {0, 1} := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  ext x
  simp only [mem_quasiCenter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, _⟩; exact hx
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, ?_⟩
      rintro b (rfl | rfl)
      · exact le_rfl
      · rw [quasiExample_furthernessPointSet_zero, quasiExample_furthernessPointSet_one]
    · refine ⟨Or.inr rfl, ?_⟩
      rintro b (rfl | rfl)
      · rw [quasiExample_furthernessPointSet_zero, quasiExample_furthernessPointSet_one]
      · exact le_rfl

/-- In `quasiExampleTopology`, the quasi-radius of `{0, 1}` is `1` (not `2`). -/
theorem quasiExample_quasiRadius_eq :
    @quasiRadius (Fin 4) quasiExampleTopology {0, 1} = 1 := by
  let _ : TopologicalSpace (Fin 4) := quasiExampleTopology
  have h0 : (0 : Fin 4) ∈ quasiCenter ({0, 1} : Set (Fin 4)) := by
    rw [quasiExample_quasiCenter_eq]; simp
  rw [quasiRadius_eq_furthernessPointSet h0, quasiExample_furthernessPointSet_zero]

/-- In `quasiExampleTopology`, `quasiCenter {0, 1}` is distinct from `{0}`. -/
theorem quasiExample_quasiCenter_ne_singleton :
    @quasiCenter (Fin 4) quasiExampleTopology {0, 1} ≠ {0} := by
  rw [quasiExample_quasiCenter_eq]
  intro hEq
  have h1 : (1 : Fin 4) ∈ ({0} : Set (Fin 4)) := hEq ▸ Or.inr rfl
  revert h1
  decide

/-- In `quasiExampleTopology`, `quasiRadius {0, 1}` is distinct from `2`. -/
theorem quasiExample_quasiRadius_ne_two :
    @quasiRadius (Fin 4) quasiExampleTopology {0, 1} ≠ 2 := by
  rw [quasiExample_quasiRadius_eq]
  decide

end QuasiExampleCounterexample

/-! ### Discrepancy 5: Unsatisfiability of the Equal-Radius Strict-Decrease Hypotheses -/

section EqualRadiusShadowEmpty

/-- On every finite topological space `X`, there do not exist separated subsets `A, B : Set X`
satisfying `¬ IsClopen A`, `radius A = radius B`, and
`(center A \ centerShadow A B) ∪ (center B \ centerShadow B A) = ∅`. Because
`centerShadow_eq_empty_of_radius_le` forces `centerShadow A B = ∅` while `center A` is nonempty,
these hypotheses are mutually inconsistent, so `radius_union_lt_of_radius_eq` holds vacuously
and the equal-radius union theorems (`radius_union_eq_of_radius_eq'`,
`center_union_eq_union_of_radius_eq`) hold without a shadow-complement nonemptiness assumption. -/
theorem not_exists_thm226_ii_witness (X : Type*) [TopologicalSpace X] [Finite X] :
    ¬ ∃ A B : Set X,
      ¬ IsClopen A ∧ IsSeparatedSets A B ∧ radius A = radius B ∧
        (center A \ centerShadow A B) ∪ (center B \ centerShadow B A) = ∅ := by
  rintro ⟨A, B, hA, hsep, heq, he⟩
  have hsh : centerShadow A B = ∅ := centerShadow_eq_empty_of_radius_le hsep heq.le
  obtain ⟨a, ha⟩ := center_nonempty (nonempty_of_not_isClopen hA)
  have ha_mem : a ∈ (center A \ centerShadow A B) ∪ (center B \ centerShadow B A) :=
    Or.inl ⟨ha, by simp [hsh]⟩
  rw [he] at ha_mem
  exact ha_mem

end EqualRadiusShadowEmpty

/-! ### Discrepancy 6: Necessity of `0 < quasiRadius A` in Theorem 4.18 -/

section QuasiRadiusZeroCounterexample

/-- On `Sierpinski`, the nonempty proper subset `A = {1}` has `quasiRadius A = 0` and
`0 ∉ quasiCenter A`, yet `{y | (furthernessNat 0 y : ℕ∞) < quasiRadius A} = ∅ ⊆ A`. Hence the
positivity guard `0 < quasiRadius A` is necessary for the converse direction of
`largest_forwardBall_subset_iff` when radius-`0` balls are admitted. -/
theorem largest_forwardBall_zero_counterexample :
    let A : Set Sierpinski := {1}
    A.Nonempty ∧ Aᶜ.Nonempty ∧
      quasiRadius A = 0 ∧
      (0 : Sierpinski) ∉ quasiCenter A ∧
      {y : Sierpinski | (furthernessNat (0 : Sierpinski) y : ℕ∞) < quasiRadius A} ⊆ A := by
  intro A
  have hAne : A.Nonempty := ⟨1, rfl⟩
  have hAc : Aᶜ.Nonempty := ⟨0, by simp [A, Sierpinski.zero_ne_one]⟩
  have h0_compl : (0 : Sierpinski) ∈ Aᶜ := by simp [A, Sierpinski.zero_ne_one]
  have h1_fps : furthernessPointSet (1 : Sierpinski) Aᶜ = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      furthernessPointSet (1 : Sierpinski) Aᶜ
          ≤ (furthernessNat (1 : Sierpinski) 0 : ℕ∞) := furthernessPointSet_le_of_mem h0_compl
      _ = 0 := by simp [Sierpinski.furthernessNat_one_zero]
  have hqrad : quasiRadius A = 0 := by
    obtain ⟨a, ha⟩ := quasiCenter_nonempty hAne
    have ha1 : a = 1 := by simpa [A] using quasiCenter_subset A ha
    rw [quasiRadius_eq_furthernessPointSet ha, ha1, h1_fps]
  refine ⟨hAne, hAc, hqrad, fun h0 ↦ ?_, ?_⟩
  · have h0_eq : (0 : Sierpinski) = 1 := by simpa [A] using quasiCenter_subset A h0
    exact Sierpinski.zero_ne_one h0_eq
  · intro y hy
    simp [hqrad] at hy

end QuasiRadiusZeroCounterexample

end Papers.arxiv_2603_18580
