module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Siejwa, "Closure operators on
   semilattice-ordered semigroups and spectrality of induced operations", arXiv:2607.25674 (v2),
   https://arxiv.org/abs/2607.25674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2607_25674.JoinBiIdeals

/-!
# Applications: Spectral Inclusions, WQO Criteria, and the Counterexample Semigroup

This module formalizes Section 6 (`\label{applications}`, `main.tex:706-746`) of Damian Siejwa,
*Closure operators on semilattice-ordered semigroups and spectrality of induced operations*
(`arXiv:2607.25674v2`):

1. Spectral spaces `DjClosedSpace S` (`X_dj`), `JoinRadicalClosedSpace S` (`X_{√[∨]}`), and
   `JoinBiIdealClosedSpace S` (`X_ℬ`), inclusions `X_ℬ ⊆ X_dj ⊆ X_{√[∨]}`, and spectrality of
   both canonical inclusion maps (`closedSubspaceSet_joinBiIdeal_subset_dj_subset_joinRadical`,
   `isSpectralMap_joinBiIdealToDjInclusion`, `isSpectralMap_djToJoinRadicalInclusion`).
2. Joint spectrality of `⋆_dj` and `⋆_ℬ` whenever `(S, ≤)` is well-quasi-ordered
   (`isSpectralMap_dj_and_joinBiIdeal_of_wellQuasiOrderedLE`).
3. Construction and principal-ideal structure of the counterexample semilattice-ordered semigroup
   `CounterexampleS = CounterexampleZ ⊕ CounterexampleE`
   (`djClosedSpace_counterexampleS_eq_empty_or_principal`, `inducedOp_principalDj`). The
   translation spectrality and joint non-spectrality proofs are completed in
   `Papers.«arxiv-2607.25674».TranslationCounterexample`.

## Main declarations

- `Papers.«arxiv-2607.25674».DjClosedSpace`
- `Papers.«arxiv-2607.25674».JoinRadicalClosedSpace`
- `Papers.«arxiv-2607.25674».JoinBiIdealClosedSpace`
- `Papers.«arxiv-2607.25674».joinBiIdealToDjInclusion`
- `Papers.«arxiv-2607.25674».djToJoinRadicalInclusion`
- `Papers.«arxiv-2607.25674».closedSubspaceSet_joinBiIdeal_subset_dj_subset_joinRadical`
- `Papers.«arxiv-2607.25674».isSpectralMap_joinBiIdealToDjInclusion`
- `Papers.«arxiv-2607.25674».isSpectralMap_djToJoinRadicalInclusion`
- `Papers.«arxiv-2607.25674».isSpectralMap_dj_and_joinBiIdeal_of_wellQuasiOrderedLE`
- `Papers.«arxiv-2607.25674».CounterexampleE`
- `Papers.«arxiv-2607.25674».CounterexampleZ`
- `Papers.«arxiv-2607.25674».CounterexampleS`
- `Papers.«arxiv-2607.25674».djClosedSpace_counterexampleS_eq_empty_or_principal`
- `Papers.«arxiv-2607.25674».inducedOp_principalDj`

## Source correspondence

- `main.tex` (`arXiv:2607.25674v2`), Section 6
  (`\label{applications}`, `main.tex:706-746`):
  - Spaces `X_dj`, `X_{√[∨]}`, `X_ℬ` (`main.tex:707`): `DjClosedSpace`, `JoinRadicalClosedSpace`,
    `JoinBiIdealClosedSpace`.
  - Proposition 6.1 (`main.tex:708-713`):
    `closedSubspaceSet_joinBiIdeal_subset_dj_subset_joinRadical`,
    `joinBiIdealToDjInclusion`, `djToJoinRadicalInclusion`,
    `isSpectralMap_joinBiIdealToDjInclusion`, `isSpectralMap_djToJoinRadicalInclusion`.
  - Proposition 6.2 (`main.tex:715-720`):
    `isSpectralMap_dj_and_joinBiIdeal_of_wellQuasiOrderedLE`.
  - Example 6.3, carrier & `X_dj` structure (`\label{definition_of_multiplication}`,
    `\label{property_of_multiplication_on_X}`, `main.tex:722-746`):
    `CounterexampleE`, `CounterexampleZ`, `CounterexampleS`,
    `djClosedSpace_counterexampleS_eq_empty_or_principal`, `inducedOp_principalDj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25674

open Set Topology TopologicalSpace
open scoped Pointwise

/-! ### Comparison of `X_ℬ`, `X_dj`, and `X_{√[∨]}`, and WQO sufficient condition -/

/-- Spectral space `X_dj = {A ∈ P(S) | A^dj = A}` of downward-join-closed subsets of `S`. -/
abbrev DjClosedSpace (S : Type*) [SemilatticeSup S] : Type _ :=
  ClosedSpace (downwardJoinClosure : ClosureOperator (Set S))

/-- Spectral space `X_{√[∨]} = {A ∈ P(S) | √[∨] A = A}` of join-radical-closed subsets of `S`. -/
abbrev JoinRadicalClosedSpace (S : Type*) [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] : Type _ :=
  ClosedSpace (joinRadicalClosure : ClosureOperator (Set S))

/-- Spectral space `X_ℬ = {A ∈ P(S) | ℬ(A) = A}` of join-bi-ideal-closed subsets of `S`. -/
abbrev JoinBiIdealClosedSpace (S : Type*) [Semigroup S] [SemilatticeSup S] : Type _ :=
  ClosedSpace (joinBiIdealClosure : ClosureOperator (Set S))

/-- If `c₂ A ⊆ c₁ A` for every subset `A ⊆ S`, then every `c₁`-closed subset is `c₂`-closed. -/
theorem closedSubspaceSet_subset_of_closure_le {S : Type*}
    {c₁ c₂ : ClosureOperator (Set S)} (h : ∀ A : Set S, c₂ A ⊆ c₁ A) :
    closedSubspaceSet c₁ ⊆ closedSubspaceSet c₂ := by
  intro A hA
  rw [mem_closedSubspaceSet_iff, c₂.isClosed_iff_closure_le]
  exact (h A.toSet).trans hA.closure_eq.le

private lemma isSpectralMap_inclusion_of_closure_le {S : Type*}
    {c₁ c₂ : ClosureOperator (Set S)} (hc₁ : IsAlgebraicClosure c₁)
    (h : ∀ A : Set S, c₂ A ⊆ c₁ A) :
    IsSpectralMap (fun A : ClosedSpace c₁ ↦
      (⟨A.1, closedSubspaceSet_subset_of_closure_le h A.2⟩ : ClosedSpace c₂)) := by
  have _ : SpectralSpace (ClosedSpace c₁) := hc₁.spectralSpace
  exact isSpectralMap_to_closedSpace_of_forall_finset fun F ↦
    ⟨isOpen_subbasicOpen c₁ (F : Set S), quasi_compactness_of_subbasic_opens hc₁ F⟩

/-- Canonical inclusion `X_ℬ ↪ X_dj` for a semilattice-ordered semigroup `S`. -/
def joinBiIdealToDjInclusion (S : Type*) [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (A : JoinBiIdealClosedSpace S) : DjClosedSpace S :=
  ⟨A.1, closedSubspaceSet_subset_of_closure_le
    (fun B ↦ (join_radical_is_contained_in_bi_ideal B).2) A.2⟩

/-- Canonical inclusion `X_dj ↪ X_{√[∨]}` for a semilattice-ordered semigroup `S`. -/
def djToJoinRadicalInclusion (S : Type*) [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] (A : DjClosedSpace S) : JoinRadicalClosedSpace S :=
  ⟨A.1, closedSubspaceSet_subset_of_closure_le
    (fun B ↦ (join_radical_is_contained_in_bi_ideal B).1) A.2⟩

/-- For every semilattice-ordered semigroup `S`, `X_ℬ ⊆ X_dj ⊆ X_{√[∨]}` inside `HullKernel S`. -/
theorem closedSubspaceSet_joinBiIdeal_subset_dj_subset_joinRadical (S : Type*)
    [Semigroup S] [SemilatticeSup S] [IsSemilatticeOrderedSemigroup S] :
    closedSubspaceSet (joinBiIdealClosure : ClosureOperator (Set S)) ⊆
        closedSubspaceSet downwardJoinClosure ∧
      closedSubspaceSet (downwardJoinClosure : ClosureOperator (Set S)) ⊆
        closedSubspaceSet joinRadicalClosure :=
  ⟨closedSubspaceSet_subset_of_closure_le fun B ↦ (join_radical_is_contained_in_bi_ideal B).2,
   closedSubspaceSet_subset_of_closure_le fun B ↦ (join_radical_is_contained_in_bi_ideal B).1⟩

/-- The canonical inclusion `X_ℬ ↪ X_dj` is a spectral map. -/
theorem isSpectralMap_joinBiIdealToDjInclusion (S : Type*) [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] :
    IsSpectralMap (joinBiIdealToDjInclusion S) :=
  isSpectralMap_inclusion_of_closure_le (join_bi_ideal_closure_is_algebraic S)
    fun B ↦ (join_radical_is_contained_in_bi_ideal B).2

/-- The canonical inclusion `X_dj ↪ X_{√[∨]}` is a spectral map. -/
theorem isSpectralMap_djToJoinRadicalInclusion (S : Type*) [Semigroup S] [SemilatticeSup S]
    [IsSemilatticeOrderedSemigroup S] :
    IsSpectralMap (djToJoinRadicalInclusion S) :=
  isSpectralMap_inclusion_of_closure_le (downward_join_closure_is_algebraic S).1
    fun B ↦ (join_radical_is_contained_in_bi_ideal B).1

/-- In a well-quasi-ordered semilattice-ordered semigroup `S`, both induced binary operations
`⋆_dj : X_dj × X_dj → X_dj` and `⋆_ℬ : X_ℬ × X_ℬ → X_ℬ` are spectral. -/
theorem isSpectralMap_dj_and_joinBiIdeal_of_wellQuasiOrderedLE (S : Type*)
    [Semigroup S] [SemilatticeSup S] [IsSemilatticeOrderedSemigroup S] [WellQuasiOrderedLE S] :
    IsSpectralMap (inducedMap (downwardJoinClosure : ClosureOperator (Set S))) ∧
      IsSpectralMap (inducedMap (joinBiIdealClosure : ClosureOperator (Set S))) := by
  have hoc_dj : IsOrderCompatibleClosure (downwardJoinClosure : ClosureOperator (Set S)) :=
    (order_compatibility_is_equivalent_to_all_closed_subsets_being_down_sets _).2
      fun _ hA ↦ (downwardJoinClosure_isClosed_iff.1 hA).1
  have hoc_bi : IsOrderCompatibleClosure (joinBiIdealClosure : ClosureOperator (Set S)) :=
    (order_compatibility_is_equivalent_to_all_closed_subsets_being_down_sets _).2
      fun _ hB ↦ (joinBiIdealClosure_isClosed_iff.1 hB).isLowerSet
  exact ⟨isSpectralMap_inducedMap_of_orderCompatible_wellQuasiOrdered
      (downward_join_closure_is_algebraic S).1 hoc_dj,
    isSpectralMap_inducedMap_of_orderCompatible_wellQuasiOrdered
      (join_bi_ideal_closure_is_algebraic S) hoc_bi⟩

/-! ### Construction of `CounterexampleE`, `CounterexampleZ`, and `CounterexampleS` -/

/-- Join-semilattice `E = {d, ∞} ∪ {e_n | n ∈ ℕ}` with `d < e_n < ∞` and `e_n` pairwise
incomparable. -/
inductive CounterexampleE : Type
  /-- Bottom element `d` of `E`. -/
  | d : CounterexampleE
  /-- Countable antichain elements `e_n` (`n ∈ ℕ`). -/
  | e : ℕ → CounterexampleE
  /-- Top element `∞` of `E`. -/
  | infty : CounterexampleE
  deriving DecidableEq

namespace CounterexampleE

/-- Partial order on `CounterexampleE`: `d < e_n < ∞` for all `n ∈ ℕ`. -/
def le : CounterexampleE → CounterexampleE → Prop
  | .d, _ => True
  | .e _, .d => False
  | .e n, .e m => n = m
  | .e _, .infty => True
  | .infty, .infty => True
  | .infty, .d => False
  | .infty, .e _ => False

/-- Binary join on `CounterexampleE`. -/
def sup : CounterexampleE → CounterexampleE → CounterexampleE
  | .d, y => y
  | .e n, .d => .e n
  | .infty, .d => .infty
  | .e n, .e m => if n = m then .e n else .infty
  | .e _, .infty => .infty
  | .infty, .e _ => .infty
  | .infty, .infty => .infty

instance instSemilatticeSup : SemilatticeSup CounterexampleE where
  sup := sup
  le := le
  le_refl x := by cases x <;> simp [le]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [le] at hxy hyz ⊢
    exact hxy.trans hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [le] at hxy hyx ⊢
    exact congrArg CounterexampleE.e hxy
  le_sup_left x y := by
    cases x <;> cases y <;> simp only [le, sup]
    split_ifs with h <;> simp [h]
  le_sup_right x y := by
    cases x <;> cases y <;> simp only [le, sup]
    split_ifs with h <;> simp [h]
  sup_le x y z hxz hyz := by
    cases x <;> cases y <;> cases z <;> simp only [le, sup] at hxz hyz ⊢
    · exact hyz
    · exact hxz
    · subst hxz; subst hyz; simp
    · split_ifs <;> trivial

@[simp]
theorem d_le (x : CounterexampleE) : .d ≤ x :=
  trivial

@[simp]
theorem le_infty (x : CounterexampleE) : x ≤ .infty := by
  cases x <;> trivial

@[simp]
theorem e_le_e {n m : ℕ} : (CounterexampleE.e n ≤ .e m) ↔ n = m :=
  Iff.rfl

@[simp]
theorem e_le_d {n : ℕ} : (CounterexampleE.e n ≤ .d) ↔ False :=
  Iff.rfl

@[simp]
theorem infty_le_d : (CounterexampleE.infty ≤ .d) ↔ False :=
  Iff.rfl

@[simp]
theorem infty_le_e {n : ℕ} : (CounterexampleE.infty ≤ .e n) ↔ False :=
  Iff.rfl

theorem d_sup (x : CounterexampleE) : .d ⊔ x = x :=
  rfl

theorem sup_d (x : CounterexampleE) : x ⊔ .d = x := by
  cases x <;> rfl

theorem infty_sup (x : CounterexampleE) : .infty ⊔ x = .infty := by
  cases x <;> rfl

theorem sup_infty (x : CounterexampleE) : x ⊔ .infty = .infty := by
  cases x <;> rfl

theorem e_sup_e (n m : ℕ) :
    CounterexampleE.e n ⊔ .e m = if n = m then .e n else .infty :=
  rfl

end CounterexampleE

/-- Join-semilattice `Z = {0, 1} ∪ {r_n, s_n | n ∈ ℕ} ∪ {t_{nm} | n ≠ m}` ordered by
`0 < r_n < t_{nm} < 1` and `0 < s_m < t_{nm} < 1` for all `n ≠ m`. -/
inductive CounterexampleZ : Type
  /-- Bottom element `0` of `Z`. -/
  | zero : CounterexampleZ
  /-- Left-indexed atoms `r_n` (`n ∈ ℕ`). -/
  | r : ℕ → CounterexampleZ
  /-- Right-indexed atoms `s_m` (`m ∈ ℕ`). -/
  | s : ℕ → CounterexampleZ
  /-- Coatoms `t_{nm}` (`n, m ∈ ℕ`, `n ≠ m`). -/
  | t : (n m : ℕ) → n ≠ m → CounterexampleZ
  /-- Top element `1` of `Z`. -/
  | one : CounterexampleZ
  deriving DecidableEq

namespace CounterexampleZ

/-- Off-diagonal index pairs `{(n, m) ∈ ℕ × ℕ | n ≠ m}` parameterizing the coatoms `t_{nm}`. -/
abbrev OffDiag : Type := {p : ℕ × ℕ // p.1 ≠ p.2}

/-- Order-embedding representation `φ : Z → Set OffDiag` sending `z` to `{p | z ≰ t_p}`, under
which joins in `Z` coincide with set unions. -/
def toOffDiagSet : CounterexampleZ → Set OffDiag
  | .zero => ∅
  | .r n => {p : OffDiag | p.1.1 ≠ n}
  | .s m => {p : OffDiag | p.1.2 ≠ m}
  | .t n m h => ({⟨(n, m), h⟩} : Set OffDiag)ᶜ
  | .one => Set.univ

private lemma toOffDiagSet_eq_empty_iff {z : CounterexampleZ} :
    toOffDiagSet z = ∅ ↔ z = .zero := by
  constructor
  · intro hz
    have hmem := fun p : OffDiag ↦ Set.ext_iff.1 hz p
    cases z with
    | zero => rfl
    | r n =>
      let p : OffDiag := ⟨(n + 1, n + 2), by omega⟩
      have hp : p ∈ toOffDiagSet (.r n) := by simp [toOffDiagSet, p]
      exact absurd ((hmem p).1 hp) (by simp)
    | s m =>
      let p : OffDiag := ⟨(m + 2, m + 1), by omega⟩
      have hp : p ∈ toOffDiagSet (.s m) := by simp [toOffDiagSet, p]
      exact absurd ((hmem p).1 hp) (by simp)
    | t n m hnm =>
      let p : OffDiag := ⟨(m, n), hnm.symm⟩
      have hp : p ∈ toOffDiagSet (.t n m hnm) := by
        simp only [toOffDiagSet, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff,
          Prod.ext_iff, p]
        omega
      exact absurd ((hmem p).1 hp) (by simp)
    | one =>
      let p : OffDiag := ⟨(0, 1), by decide⟩
      exact absurd ((hmem p).1 trivial) (by simp)
  · rintro rfl; rfl

private lemma toOffDiagSet_eq_univ_iff {z : CounterexampleZ} :
    toOffDiagSet z = Set.univ ↔ z = .one := by
  constructor
  · intro hz
    have hmem := fun p : OffDiag ↦ Set.ext_iff.1 hz p
    cases z with
    | zero =>
      let p : OffDiag := ⟨(0, 1), by decide⟩
      exact absurd ((hmem p).2 trivial) (by simp [toOffDiagSet])
    | r n =>
      let p : OffDiag := ⟨(n, n + 1), by omega⟩
      exact absurd ((hmem p).2 trivial) (by simp [toOffDiagSet, p])
    | s m =>
      let p : OffDiag := ⟨(m + 1, m), by omega⟩
      exact absurd ((hmem p).2 trivial) (by simp [toOffDiagSet, p])
    | t n m hnm =>
      let p : OffDiag := ⟨(n, m), hnm⟩
      exact absurd ((hmem p).2 trivial) (by simp [toOffDiagSet, p])
    | one => rfl
  · rintro rfl; rfl

private lemma not_toOffDiagSet_r_eq_t (n a b : ℕ) (hab : a ≠ b) :
    toOffDiagSet (.r n) ≠ toOffDiagSet (.t a b hab) := by
  intro hxy
  have hmem := fun p : OffDiag ↦ Set.ext_iff.1 hxy p
  let p₁ : OffDiag := ⟨(n, n + 1), by omega⟩
  let p₂ : OffDiag := ⟨(n, n + 2), by omega⟩
  have hp1_eq : p₁ = ⟨(a, b), hab⟩ := by
    by_contra h1
    exact (by simp [toOffDiagSet, p₁] : p₁ ∉ toOffDiagSet (.r n))
      ((hmem p₁).2 (by simp [toOffDiagSet, h1]))
  have hp2_eq : p₂ = ⟨(a, b), hab⟩ := by
    by_contra h2
    exact (by simp [toOffDiagSet, p₂] : p₂ ∉ toOffDiagSet (.r n))
      ((hmem p₂).2 (by simp [toOffDiagSet, h2]))
  have : n + 1 = n + 2 := congrArg (fun q : OffDiag ↦ q.1.2) (hp1_eq.trans hp2_eq.symm)
  omega

private lemma not_toOffDiagSet_s_eq_t (m a b : ℕ) (hab : a ≠ b) :
    toOffDiagSet (.s m) ≠ toOffDiagSet (.t a b hab) := by
  intro hxy
  have hmem := fun p : OffDiag ↦ Set.ext_iff.1 hxy p
  let p₁ : OffDiag := ⟨(m + 1, m), by omega⟩
  let p₂ : OffDiag := ⟨(m + 2, m), by omega⟩
  have hp1_eq : p₁ = ⟨(a, b), hab⟩ := by
    by_contra h1
    exact (by simp [toOffDiagSet, p₁] : p₁ ∉ toOffDiagSet (.s m))
      ((hmem p₁).2 (by simp [toOffDiagSet, h1]))
  have hp2_eq : p₂ = ⟨(a, b), hab⟩ := by
    by_contra h2
    exact (by simp [toOffDiagSet, p₂] : p₂ ∉ toOffDiagSet (.s m))
      ((hmem p₂).2 (by simp [toOffDiagSet, h2]))
  have : m + 1 = m + 2 := congrArg (fun q : OffDiag ↦ q.1.1) (hp1_eq.trans hp2_eq.symm)
  omega

/-- The set representation `toOffDiagSet : Z → Set OffDiag` is injective. -/
theorem toOffDiagSet_injective : Function.Injective toOffDiagSet := by
  intro x y hxy
  cases x with
  | zero => exact (toOffDiagSet_eq_empty_iff.1 hxy.symm).symm
  | one => exact (toOffDiagSet_eq_univ_iff.1 hxy.symm).symm
  | r n =>
    cases y with
    | zero => exact toOffDiagSet_eq_empty_iff.1 hxy
    | one => exact toOffDiagSet_eq_univ_iff.1 hxy
    | r k =>
      by_contra hne
      have hnk : n ≠ k := fun h ↦ hne (congrArg CounterexampleZ.r h)
      let p : OffDiag := ⟨(k, n), hnk.symm⟩
      have hp := Set.ext_iff.1 hxy p
      exact (by simp [toOffDiagSet, p] : p ∉ toOffDiagSet (.r k))
        (hp.1 (by simp [toOffDiagSet, p, hnk.symm]))
    | s m =>
      exfalso
      let p : OffDiag := ⟨(n, n + m + 1), by omega⟩
      have hp := Set.ext_iff.1 hxy p
      exact (by simp [toOffDiagSet, p] : p ∉ toOffDiagSet (.r n))
        (hp.2 (by simp [toOffDiagSet, p]; omega))
    | t a b hab => exact False.elim (not_toOffDiagSet_r_eq_t n a b hab hxy)
  | s m =>
    cases y with
    | zero => exact toOffDiagSet_eq_empty_iff.1 hxy
    | one => exact toOffDiagSet_eq_univ_iff.1 hxy
    | r n =>
      exfalso
      let p : OffDiag := ⟨(n, n + m + 1), by omega⟩
      have hp := Set.ext_iff.1 hxy p
      exact (by simp [toOffDiagSet, p] : p ∉ toOffDiagSet (.r n))
        (hp.1 (by simp [toOffDiagSet, p]; omega))
    | s k =>
      by_contra hne
      have hmk : m ≠ k := fun h ↦ hne (congrArg CounterexampleZ.s h)
      let p : OffDiag := ⟨(m, k), hmk⟩
      have hp := Set.ext_iff.1 hxy p
      exact (by simp [toOffDiagSet, p] : p ∉ toOffDiagSet (.s k))
        (hp.1 (by simp [toOffDiagSet, p, hmk.symm]))
    | t a b hab => exact False.elim (not_toOffDiagSet_s_eq_t m a b hab hxy)
  | t n₁ m₁ h₁ =>
    cases y with
    | zero => exact toOffDiagSet_eq_empty_iff.1 hxy
    | one => exact toOffDiagSet_eq_univ_iff.1 hxy
    | r n => exact False.elim (not_toOffDiagSet_r_eq_t n n₁ m₁ h₁ hxy.symm)
    | s m => exact False.elim (not_toOffDiagSet_s_eq_t m n₁ m₁ h₁ hxy.symm)
    | t n₂ m₂ h₂ =>
      by_contra hne
      let p₁ : OffDiag := ⟨(n₁, m₁), h₁⟩
      let p₂ : OffDiag := ⟨(n₂, m₂), h₂⟩
      have hp12 : p₁ ≠ p₂ := by
        intro heq
        have hn : n₁ = n₂ := congrArg (fun q : OffDiag ↦ q.1.1) heq
        have hm : m₁ = m₂ := congrArg (fun q : OffDiag ↦ q.1.2) heq
        subst hn; subst hm
        exact hne rfl
      have hp := Set.ext_iff.1 hxy p₁
      exact (by simp [toOffDiagSet, p₁] : p₁ ∉ toOffDiagSet (.t n₁ m₁ h₁))
        (hp.2 (by simp [toOffDiagSet, p₁, p₂, hp12]))

/-- Binary join on `CounterexampleZ`. -/
def sup : CounterexampleZ → CounterexampleZ → CounterexampleZ
  | .zero, y => y
  | .r n, .zero => .r n
  | .s m, .zero => .s m
  | .t n m h, .zero => .t n m h
  | .one, .zero => .one
  | .one, _ => .one
  | _, .one => .one
  | .r n, .r k => if n = k then .r n else .one
  | .s m, .s k => if m = k then .s m else .one
  | .r n, .s m => if h : n = m then .one else .t n m h
  | .s m, .r n => if h : n = m then .one else .t n m h
  | .r k, .t n m h => if k = n then .t n m h else .one
  | .t n m h, .r k => if k = n then .t n m h else .one
  | .s k, .t n m h => if k = m then .t n m h else .one
  | .t n m h, .s k => if k = m then .t n m h else .one
  | .t n₁ m₁ h₁, .t n₂ m₂ _ => if n₁ = n₂ ∧ m₁ = m₂ then .t n₁ m₁ h₁ else .one

/-- `toOffDiagSet` maps binary joins in `CounterexampleZ` to set unions. -/
theorem toOffDiagSet_sup (x y : CounterexampleZ) :
    toOffDiagSet (sup x y) = toOffDiagSet x ∪ toOffDiagSet y := by
  cases x <;> cases y
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · rename_i n k
    by_cases h : n = k
    · subst h; simp [sup, toOffDiagSet]
    · simp only [sup, h, ↓reduceIte, toOffDiagSet]
      ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, ne_eq, true_iff]; omega
  · rename_i n m
    by_cases h : n = m
    · subst h; simp only [sup, ↓reduceDIte, toOffDiagSet]
      ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, ne_eq, true_iff]
      have hp := p.2; omega
    · simp only [sup, h, ↓reduceDIte, toOffDiagSet]
      ext p
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff, Prod.ext_iff,
        Set.mem_union, Set.mem_ofPred, ne_eq]
      tauto
  · rename_i k n m hnm
    by_cases h : k = n
    · subst h; simp only [sup, ↓reduceIte, toOffDiagSet]
      ext p; simp [Subtype.ext_iff, Prod.ext_iff]
    · simp only [sup, h, ↓reduceIte, toOffDiagSet]
      ext p
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, Set.mem_compl_iff,
        Set.mem_singleton_iff, Subtype.ext_iff, Prod.ext_iff, ne_eq, true_iff]
      omega
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · rename_i m n
    by_cases h : n = m
    · subst h; simp only [sup, ↓reduceDIte, toOffDiagSet]
      ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, ne_eq, true_iff]
      have hp := p.2; omega
    · simp only [sup, h, ↓reduceDIte, toOffDiagSet]
      ext p
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.ext_iff, Prod.ext_iff,
        Set.mem_union, Set.mem_ofPred, ne_eq]
      tauto
  · rename_i m k
    by_cases h : m = k
    · subst h; simp [sup, toOffDiagSet]
    · simp only [sup, h, ↓reduceIte, toOffDiagSet]
      ext p; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, ne_eq, true_iff]; omega
  · rename_i k n m hnm
    by_cases h : k = m
    · subst h; simp only [sup, ↓reduceIte, toOffDiagSet]
      ext p; simp [Subtype.ext_iff, Prod.ext_iff]
    · simp only [sup, h, ↓reduceIte, toOffDiagSet]
      ext p
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred, Set.mem_compl_iff,
        Set.mem_singleton_iff, Subtype.ext_iff, Prod.ext_iff, ne_eq, true_iff]
      omega
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · rename_i n m hnm k
    by_cases h : k = n
    · subst h; simp only [sup, ↓reduceIte, toOffDiagSet]
      ext p; simp [Subtype.ext_iff, Prod.ext_iff]
    · simp only [sup, h, ↓reduceIte, toOffDiagSet]
      ext p
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
        Subtype.ext_iff, Prod.ext_iff, Set.mem_ofPred, ne_eq, true_iff]
      omega
  · rename_i n m hnm k
    by_cases h : k = m
    · subst h; simp only [sup, ↓reduceIte, toOffDiagSet]
      ext p; simp [Subtype.ext_iff, Prod.ext_iff]
    · simp only [sup, h, ↓reduceIte, toOffDiagSet]
      ext p
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
        Subtype.ext_iff, Prod.ext_iff, Set.mem_ofPred, ne_eq, true_iff]
      omega
  · rename_i n₁ m₁ h₁ n₂ m₂ h₂
    by_cases h : n₁ = n₂ ∧ m₁ = m₂
    · rcases h with ⟨rfl, rfl⟩; simp [sup, toOffDiagSet]
    · simp only [sup, h, ↓reduceIte, toOffDiagSet]
      ext p
      simp only [Set.mem_univ, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
        Subtype.ext_iff, Prod.ext_iff, true_iff]
      by_contra hnot
      push Not at hnot
      exact h ⟨hnot.1.1.symm.trans hnot.2.1, hnot.1.2.symm.trans hnot.2.2⟩
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]
  · simp [sup, toOffDiagSet]

instance instSemilatticeSup : SemilatticeSup CounterexampleZ where
  sup := sup
  le x y := toOffDiagSet x ⊆ toOffDiagSet y
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := toOffDiagSet_injective (Set.Subset.antisymm h1 h2)
  le_sup_left _ _ := by rw [toOffDiagSet_sup]; exact Set.subset_union_left
  le_sup_right _ _ := by rw [toOffDiagSet_sup]; exact Set.subset_union_right
  sup_le _ _ _ h1 h2 := by rw [toOffDiagSet_sup]; exact Set.union_subset h1 h2

@[simp]
theorem zero_le (z : CounterexampleZ) : .zero ≤ z :=
  Set.empty_subset _

@[simp]
theorem le_one (z : CounterexampleZ) : z ≤ .one :=
  Set.subset_univ _

theorem zero_sup (z : CounterexampleZ) : .zero ⊔ z = z := by
  cases z <;> rfl

theorem sup_zero (z : CounterexampleZ) : z ⊔ .zero = z := by
  cases z <;> rfl

theorem one_sup (z : CounterexampleZ) : .one ⊔ z = .one := by
  cases z <;> rfl

theorem sup_one (z : CounterexampleZ) : z ⊔ .one = .one := by
  cases z <;> rfl

theorem r_sup_r (n k : ℕ) :
    CounterexampleZ.r n ⊔ .r k = if n = k then .r n else .one :=
  rfl

theorem s_sup_s (n k : ℕ) :
    CounterexampleZ.s n ⊔ .s k = if n = k then .s n else .one :=
  rfl

theorem r_sup_s (n m : ℕ) :
    CounterexampleZ.r n ⊔ .s m = if h : n = m then .one else .t n m h :=
  rfl

/-- Explicit defining order chains `0 < r_n < t_{nm} < 1` and `0 < s_m < t_{nm} < 1` for `n ≠ m`. -/
theorem order_chains {n m : ℕ} (h : n ≠ m) :
    (.zero < CounterexampleZ.r n ∧ CounterexampleZ.r n < .t n m h ∧
      CounterexampleZ.t n m h < .one) ∧
    (.zero < CounterexampleZ.s m ∧ CounterexampleZ.s m < .t n m h ∧
      CounterexampleZ.t n m h < .one) := by
  have hr_le_t : CounterexampleZ.r n ≤ .t n m h := by
    intro p hp
    simp only [toOffDiagSet, Set.mem_ofPred, Set.mem_compl_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, Prod.ext_iff] at hp ⊢
    rintro ⟨hpn, _⟩
    exact hp hpn
  have hs_le_t : CounterexampleZ.s m ≤ .t n m h := by
    intro p hp
    simp only [toOffDiagSet, Set.mem_ofPred, Set.mem_compl_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, Prod.ext_iff] at hp ⊢
    rintro ⟨_, hpm⟩
    exact hp hpm
  refine ⟨⟨⟨zero_le _, fun hle ↦ CounterexampleZ.noConfusion
      (toOffDiagSet_injective (Set.Subset.antisymm hle (zero_le _)))⟩,
    ⟨hr_le_t, fun hle ↦ CounterexampleZ.noConfusion
      (toOffDiagSet_injective (Set.Subset.antisymm hr_le_t hle))⟩,
    ⟨le_one _, fun hle ↦ CounterexampleZ.noConfusion
      (toOffDiagSet_injective (Set.Subset.antisymm (le_one _) hle))⟩⟩,
    ⟨⟨zero_le _, fun hle ↦ CounterexampleZ.noConfusion
      (toOffDiagSet_injective (Set.Subset.antisymm hle (zero_le _)))⟩,
    ⟨hs_le_t, fun hle ↦ CounterexampleZ.noConfusion
      (toOffDiagSet_injective (Set.Subset.antisymm hs_le_t hle))⟩,
    ⟨le_one _, fun hle ↦ CounterexampleZ.noConfusion
      (toOffDiagSet_injective (Set.Subset.antisymm (le_one _) hle))⟩⟩⟩

/-- Order-automorphism involution `swapZ : Z → Z` exchanging `r_n ↔ s_n` and `t_{nm} ↔ t_{mn}`. -/
def swap : CounterexampleZ → CounterexampleZ
  | .zero => .zero
  | .r n => .s n
  | .s m => .r m
  | .t n m h => .t m n h.symm
  | .one => .one

@[simp]
theorem swap_swap (z : CounterexampleZ) : swap (swap z) = z := by
  cases z <;> rfl

@[simp]
theorem swap_zero : swap .zero = .zero :=
  rfl

private def swapOffDiag (p : OffDiag) : OffDiag :=
  ⟨(p.1.2, p.1.1), p.2.symm⟩

private lemma toOffDiagSet_swap (z : CounterexampleZ) :
    toOffDiagSet (swap z) = swapOffDiag ⁻¹' toOffDiagSet z := by
  cases z
  · rfl
  · rfl
  · rfl
  · rename_i n m h
    ext p
    simp [swap, toOffDiagSet, swapOffDiag, Subtype.ext_iff, Prod.ext_iff, and_comm]
  · rfl

theorem swap_le_swap_iff {z₁ z₂ : CounterexampleZ} : swap z₁ ≤ swap z₂ ↔ z₁ ≤ z₂ := by
  constructor
  · intro h p hp
    have hsw : swapOffDiag (swapOffDiag p) = p := Subtype.ext (Prod.ext rfl rfl)
    have hmem : swapOffDiag p ∈ toOffDiagSet (swap z₁) := by
      rw [toOffDiagSet_swap]; simpa [hsw] using hp
    have hmem2 := h hmem
    rw [toOffDiagSet_swap] at hmem2
    simpa [hsw] using hmem2
  · intro h p hp
    rw [toOffDiagSet_swap] at hp ⊢
    exact h hp

theorem swap_sup (z₁ z₂ : CounterexampleZ) : swap (z₁ ⊔ z₂) = swap z₁ ⊔ swap z₂ := by
  apply toOffDiagSet_injective
  change toOffDiagSet (swap (sup z₁ z₂)) = toOffDiagSet (sup (swap z₁) (swap z₂))
  rw [toOffDiagSet_swap, toOffDiagSet_sup, toOffDiagSet_sup, Set.preimage_union,
    toOffDiagSet_swap, toOffDiagSet_swap]

end CounterexampleZ

/-- Join-homomorphism `ρ : E → Z` sending `d ↦ 0`, `e_n ↦ r_n`, `∞ ↦ 1`. -/
def rhoE : CounterexampleE → CounterexampleZ
  | .d => .zero
  | .e n => .r n
  | .infty => .one

/-- Join-homomorphism `σ : E → Z` sending `d ↦ 0`, `e_n ↦ s_n`, `∞ ↦ 1`. -/
def sigmaE : CounterexampleE → CounterexampleZ
  | .d => .zero
  | .e n => .s n
  | .infty => .one

private lemma rhoE_sup (x y : CounterexampleE) : rhoE (x ⊔ y) = rhoE x ⊔ rhoE y := by
  cases x <;> cases y <;> simp only [CounterexampleE.d_sup, CounterexampleE.sup_d,
    CounterexampleE.infty_sup, CounterexampleE.sup_infty, CounterexampleE.e_sup_e,
    CounterexampleZ.zero_sup, CounterexampleZ.sup_zero, CounterexampleZ.one_sup,
    CounterexampleZ.sup_one, CounterexampleZ.r_sup_r, rhoE]
  split_ifs <;> rfl

private lemma sigmaE_sup (x y : CounterexampleE) : sigmaE (x ⊔ y) = sigmaE x ⊔ sigmaE y := by
  cases x <;> cases y <;> simp only [CounterexampleE.d_sup, CounterexampleE.sup_d,
    CounterexampleE.infty_sup, CounterexampleE.sup_infty, CounterexampleE.e_sup_e,
    CounterexampleZ.zero_sup, CounterexampleZ.sup_zero, CounterexampleZ.one_sup,
    CounterexampleZ.sup_one, CounterexampleZ.s_sup_s, sigmaE]
  split_ifs <;> rfl

/-- Bilinear join-preserving map `μ : E × E → Z` given by `μ(x, y) := ρ(y) ⊔ σ(x)`. -/
def muE (x y : CounterexampleE) : CounterexampleZ :=
  rhoE y ⊔ sigmaE x

private lemma muE_sup_left (x₁ x₂ y : CounterexampleE) :
    muE (x₁ ⊔ x₂) y = muE x₁ y ⊔ muE x₂ y := by
  unfold muE
  rw [sigmaE_sup]
  calc
    rhoE y ⊔ (sigmaE x₁ ⊔ sigmaE x₂) = (rhoE y ⊔ rhoE y) ⊔ (sigmaE x₁ ⊔ sigmaE x₂) := by
      rw [sup_idem]
    _ = (rhoE y ⊔ sigmaE x₁) ⊔ (rhoE y ⊔ sigmaE x₂) := by ac_rfl

private lemma muE_sup_right (x y₁ y₂ : CounterexampleE) :
    muE x (y₁ ⊔ y₂) = muE x y₁ ⊔ muE x y₂ := by
  unfold muE
  rw [rhoE_sup]
  calc
    (rhoE y₁ ⊔ rhoE y₂) ⊔ sigmaE x = (rhoE y₁ ⊔ rhoE y₂) ⊔ (sigmaE x ⊔ sigmaE x) := by
      rw [sup_idem]
    _ = (rhoE y₁ ⊔ sigmaE x) ⊔ (rhoE y₂ ⊔ sigmaE x) := by ac_rfl

private lemma swap_muE (x y : CounterexampleE) :
    CounterexampleZ.swap (muE x y) = muE y x := by
  unfold muE
  rw [CounterexampleZ.swap_sup]
  have h1 : CounterexampleZ.swap (rhoE y) = sigmaE y := by cases y <;> rfl
  have h2 : CounterexampleZ.swap (sigmaE x) = rhoE x := by cases x <;> rfl
  rw [h1, h2, sup_comm]

/-- Disjoint-union semilattice-ordered semigroup `S := Z ⊕ E`, with every element of `Z` strictly
below every element of `E` and multiplication `x * y = μ(x, y)` on `E × E` and `0` otherwise. -/
inductive CounterexampleS : Type
  /-- Element of the lower ideal component `Z`. -/
  | inl : CounterexampleZ → CounterexampleS
  /-- Element of the upper component `E`. -/
  | inr : CounterexampleE → CounterexampleS
  deriving DecidableEq

namespace CounterexampleS

/-- Multiplication on `CounterexampleS`: `μ(x, y)` on `E × E`, and `0 ∈ Z` otherwise. -/
def mul : CounterexampleS → CounterexampleS → CounterexampleS
  | .inr x, .inr y => .inl (muE x y)
  | _, _ => .inl .zero

/-- Partial order on `CounterexampleS = Z ⊕ E` placing all of `Z` below all of `E`. -/
def le : CounterexampleS → CounterexampleS → Prop
  | .inl z₁, .inl z₂ => z₁ ≤ z₂
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr e₁, .inr e₂ => e₁ ≤ e₂

/-- Binary join on `CounterexampleS = Z ⊕ E`. -/
def sup : CounterexampleS → CounterexampleS → CounterexampleS
  | .inl z₁, .inl z₂ => .inl (z₁ ⊔ z₂)
  | .inl _, .inr e => .inr e
  | .inr e, .inl _ => .inr e
  | .inr e₁, .inr e₂ => .inr (e₁ ⊔ e₂)

instance instSemigroup : Semigroup CounterexampleS where
  mul := mul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

instance instSemilatticeSup : SemilatticeSup CounterexampleS where
  sup := sup
  le := le
  le_refl a := by
    cases a with
    | inl _ => exact le_rfl
    | inr _ => exact le_rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp only [le] at hab hbc ⊢ <;>
      exact hab.trans hbc
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp only [le] at hab hba <;>
      first
      | exact congrArg CounterexampleS.inl (le_antisymm hab hba)
      | exact congrArg CounterexampleS.inr (le_antisymm hab hba)
  le_sup_left a b := by
    cases a <;> cases b <;> simp only [le, sup] <;>
      first | exact le_sup_left | exact le_rfl
  le_sup_right a b := by
    cases a <;> cases b <;> simp only [le, sup] <;>
      first | exact le_sup_right | exact le_rfl
  sup_le a b c hac hbc := by
    cases a <;> cases b <;> cases c <;> simp only [le, sup] at hac hbc ⊢ <;>
      first | exact sup_le hac hbc | exact hac | exact hbc

@[simp]
theorem inl_le_inl {z₁ z₂ : CounterexampleZ} :
    (CounterexampleS.inl z₁ ≤ .inl z₂) ↔ z₁ ≤ z₂ :=
  Iff.rfl

@[simp]
theorem inl_le_inr {z : CounterexampleZ} {e : CounterexampleE} :
    (CounterexampleS.inl z ≤ .inr e) ↔ True :=
  Iff.rfl

@[simp]
theorem inr_le_inl {e : CounterexampleE} {z : CounterexampleZ} :
    (CounterexampleS.inr e ≤ .inl z) ↔ False :=
  Iff.rfl

@[simp]
theorem inr_le_inr {e₁ e₂ : CounterexampleE} :
    (CounterexampleS.inr e₁ ≤ .inr e₂) ↔ e₁ ≤ e₂ :=
  Iff.rfl

@[simp]
theorem inl_sup_inl (z₁ z₂ : CounterexampleZ) :
    CounterexampleS.inl z₁ ⊔ .inl z₂ = .inl (z₁ ⊔ z₂) :=
  rfl

@[simp]
theorem inl_sup_inr (z : CounterexampleZ) (e : CounterexampleE) :
    CounterexampleS.inl z ⊔ .inr e = .inr e :=
  rfl

@[simp]
theorem inr_sup_inl (e : CounterexampleE) (z : CounterexampleZ) :
    CounterexampleS.inr e ⊔ .inl z = .inr e :=
  rfl

@[simp]
theorem inr_sup_inr (e₁ e₂ : CounterexampleE) :
    CounterexampleS.inr e₁ ⊔ .inr e₂ = .inr (e₁ ⊔ e₂) :=
  rfl

@[simp]
theorem inr_mul_inr (x y : CounterexampleE) :
    CounterexampleS.inr x * .inr y = .inl (muE x y) :=
  rfl

@[simp]
theorem inl_mul (z : CounterexampleZ) (b : CounterexampleS) :
    CounterexampleS.inl z * b = .inl .zero := by
  cases b <;> rfl

@[simp]
theorem mul_inl (a : CounterexampleS) (z : CounterexampleZ) :
    a * CounterexampleS.inl z = .inl .zero := by
  cases a <;> rfl

instance instIsSemilatticeOrderedSemigroup : IsSemilatticeOrderedSemigroup CounterexampleS where
  nonempty := ⟨.inl .zero⟩
  mul_sup a b c := by
    cases a <;> cases b <;> cases c <;> simp [muE_sup_right]
  sup_mul a b c := by
    cases a <;> cases b <;> cases c <;> simp [muE_sup_left]

@[simp]
theorem zero_le (a : CounterexampleS) : CounterexampleS.inl .zero ≤ a := by
  cases a <;> simp

/-- Order-automorphism anti-involution `swapS : S → S` acting as `swapZ` on `Z` and `id` on `E`,
satisfying `swapS (a * b) = swapS b * swapS a`. -/
def swap : CounterexampleS → CounterexampleS
  | .inl z => .inl (CounterexampleZ.swap z)
  | .inr e => .inr e

@[simp]
theorem swap_swap (a : CounterexampleS) : swap (swap a) = a := by
  cases a with
  | inl z => exact congrArg CounterexampleS.inl (CounterexampleZ.swap_swap z)
  | inr _ => rfl

theorem swap_le_swap_iff {a b : CounterexampleS} : swap a ≤ swap b ↔ a ≤ b := by
  cases a <;> cases b <;> simp [swap, CounterexampleZ.swap_le_swap_iff]

theorem swap_sup (a b : CounterexampleS) : swap (a ⊔ b) = swap a ⊔ swap b := by
  cases a <;> cases b <;> simp [swap, CounterexampleZ.swap_sup]

theorem swap_mul (a b : CounterexampleS) : swap (a * b) = swap b * swap a := by
  cases a <;> cases b <;> simp [swap, swap_muE]

end CounterexampleS

/-! ### Principal-ideal structure of `DjClosedSpace CounterexampleS` -/

/-- Empty downward-join-closed subset `∅ ∈ X_dj`. -/
def emptyDj : DjClosedSpace CounterexampleS :=
  ⟨⟨∅⟩, downwardJoinClosure_isClosed_iff.2 ⟨isLowerSet_empty, supClosed_empty⟩⟩

/-- Principal downset `↓a = {x ∈ S | x ≤ a}` as an element of `DjClosedSpace CounterexampleS`. -/
def principalDj (a : CounterexampleS) : DjClosedSpace CounterexampleS :=
  ⟨⟨{x : CounterexampleS | x ≤ a}⟩, downwardJoinClosure_isClosed_iff.2
    ⟨fun _ _ hxy hy ↦ Set.mem_ofPred.2 (le_trans hxy (Set.mem_ofPred.1 hy)),
      fun _ hx _ hy ↦ Set.mem_ofPred.2 (sup_le (Set.mem_ofPred.1 hx) (Set.mem_ofPred.1 hy))⟩⟩

@[simp]
theorem carrier_emptyDj : emptyDj.carrier = ∅ :=
  rfl

@[simp]
theorem carrier_principalDj (a : CounterexampleS) :
    (principalDj a).carrier = {x : CounterexampleS | x ≤ a} :=
  rfl

private lemma ideal_counterexampleE_principal {I : Set CounterexampleE}
    (hne : I.Nonempty) (hlow : IsLowerSet I) (hsup : SupClosed I) :
    ∃ e₀ : CounterexampleE, I = {x : CounterexampleE | x ≤ e₀} := by
  by_cases hinf : CounterexampleE.infty ∈ I
  · refine ⟨.infty, Set.Subset.antisymm (fun x _ ↦ CounterexampleE.le_infty x) ?_⟩
    intro x _
    exact hlow (CounterexampleE.le_infty x) hinf
  · by_cases hex : ∃ n : ℕ, CounterexampleE.e n ∈ I
    · obtain ⟨n, hn⟩ := hex
      refine ⟨.e n, Set.Subset.antisymm (fun x hx ↦ ?_) (fun _ hx ↦ hlow hx hn)⟩
      rw [Set.mem_ofPred]
      cases x with
      | d => exact CounterexampleE.d_le (.e n)
      | infty => exact False.elim (hinf hx)
      | e m =>
        by_cases hnm : m = n
        · subst hnm; exact le_rfl
        · exfalso
          have hjoin : CounterexampleE.e m ⊔ CounterexampleE.e n = .infty := by
            simp [CounterexampleE.e_sup_e, hnm]
          exact hinf (hjoin ▸ hsup hx hn)
    · push Not at hex
      refine ⟨.d, Set.Subset.antisymm (fun x hx ↦ ?_) (fun _ hx ↦ ?_)⟩
      · rw [Set.mem_ofPred]
        cases x with
        | d => exact le_rfl
        | e n => exact False.elim (hex n hx)
        | infty => exact False.elim (hinf hx)
      · obtain ⟨y, hy⟩ := hne
        exact hlow (hx.trans (CounterexampleE.d_le y)) hy

private lemma ideal_counterexampleZ_principal {J : Set CounterexampleZ}
    (hne : J.Nonempty) (hlow : IsLowerSet J) (hsup : SupClosed J) :
    ∃ z₀ : CounterexampleZ, J = {z : CounterexampleZ | z ≤ z₀} := by
  by_cases hone : CounterexampleZ.one ∈ J
  · refine ⟨.one, Set.Subset.antisymm (fun z _ ↦ CounterexampleZ.le_one z) ?_⟩
    intro z _
    exact hlow (CounterexampleZ.le_one z) hone
  · by_cases hext : ∃ (n m : ℕ) (h : n ≠ m), CounterexampleZ.t n m h ∈ J
    · obtain ⟨n, m, hnm, htJ⟩ := hext
      refine ⟨.t n m hnm, Set.Subset.antisymm (fun z hz ↦ ?_) (fun _ hz ↦ hlow hz htJ)⟩
      rw [Set.mem_ofPred]
      by_contra hnotle
      let p₀ : CounterexampleZ.OffDiag := ⟨(n, m), hnm⟩
      have hp₀_in : p₀ ∈ CounterexampleZ.toOffDiagSet z := by
        by_contra hp₀_not
        apply hnotle
        intro p hp
        by_cases hpeq : p = p₀
        · subst hpeq; exact False.elim (hp₀_not hp)
        · simp [CounterexampleZ.toOffDiagSet, p₀, hpeq]
      have hjoin_one : z ⊔ CounterexampleZ.t n m hnm = .one := by
        apply CounterexampleZ.toOffDiagSet_injective
        change CounterexampleZ.toOffDiagSet (CounterexampleZ.sup z (.t n m hnm)) = Set.univ
        rw [CounterexampleZ.toOffDiagSet_sup]
        ext p
        simp only [Set.mem_union, CounterexampleZ.toOffDiagSet, Set.mem_compl_iff,
          Set.mem_singleton_iff, Set.mem_univ, iff_true]
        by_cases hpeq : p = p₀
        · subst hpeq; exact Or.inl hp₀_in
        · exact Or.inr hpeq
      exact hone (hjoin_one ▸ hsup hz htJ)
    · push Not at hext
      by_cases hexr : ∃ n : ℕ, CounterexampleZ.r n ∈ J
      · obtain ⟨n, hrn⟩ := hexr
        refine ⟨.r n, Set.Subset.antisymm (fun z hz ↦ ?_) (fun _ hz ↦ hlow hz hrn)⟩
        rw [Set.mem_ofPred]
        cases z with
        | zero => exact CounterexampleZ.zero_le _
        | one => exact False.elim (hone hz)
        | t a b hab => exact False.elim (hext a b hab hz)
        | r k =>
          by_cases hkn : k = n
          · subst hkn; exact le_rfl
          · exfalso
            have hj : CounterexampleZ.r k ⊔ CounterexampleZ.r n = .one := by
              simp [CounterexampleZ.r_sup_r, hkn]
            exact hone (hj ▸ hsup hz hrn)
        | s m =>
          exfalso
          by_cases hnm : n = m
          · subst hnm
            have hj : CounterexampleZ.r n ⊔ CounterexampleZ.s n = .one := by
              simp [CounterexampleZ.r_sup_s]
            exact hone (hj ▸ hsup hrn hz)
          · have hj : CounterexampleZ.r n ⊔ CounterexampleZ.s m = .t n m hnm := by
              simp [CounterexampleZ.r_sup_s, hnm]
            exact hext n m hnm (hj ▸ hsup hrn hz)
      · push Not at hexr
        by_cases hexs : ∃ m : ℕ, CounterexampleZ.s m ∈ J
        · obtain ⟨m, hsm⟩ := hexs
          refine ⟨.s m, Set.Subset.antisymm (fun z hz ↦ ?_) (fun _ hz ↦ hlow hz hsm)⟩
          rw [Set.mem_ofPred]
          cases z with
          | zero => exact CounterexampleZ.zero_le _
          | one => exact False.elim (hone hz)
          | t a b hab => exact False.elim (hext a b hab hz)
          | r n => exact False.elim (hexr n hz)
          | s k =>
            by_cases hkm : k = m
            · subst hkm; exact le_rfl
            · exfalso
              have hj : CounterexampleZ.s k ⊔ CounterexampleZ.s m = .one := by
                simp [CounterexampleZ.s_sup_s, hkm]
              exact hone (hj ▸ hsup hz hsm)
        · push Not at hexs
          refine ⟨.zero, Set.Subset.antisymm (fun z hz ↦ ?_) (fun _ hx ↦ ?_)⟩
          · rw [Set.mem_ofPred]
            cases z with
            | zero => exact le_rfl
            | r n => exact False.elim (hexr n hz)
            | s m => exact False.elim (hexs m hz)
            | t a b hab => exact False.elim (hext a b hab hz)
            | one => exact False.elim (hone hz)
          · obtain ⟨w, hw⟩ := hne
            exact hlow (hx.trans (CounterexampleZ.zero_le w)) hw

/-- Every element of `DjClosedSpace CounterexampleS` is either `emptyDj` or `principalDj a` for
some `a ∈ CounterexampleS`. -/
theorem djClosedSpace_counterexampleS_eq_empty_or_principal
    (I : DjClosedSpace CounterexampleS) :
    I = emptyDj ∨ ∃ a : CounterexampleS, I = principalDj a := by
  obtain ⟨hlow, hsup⟩ := downwardJoinClosure_isClosed_iff.1 I.2
  by_cases hne : I.carrier.Nonempty
  · right
    by_cases hE : (CounterexampleS.inr ⁻¹' I.carrier : Set CounterexampleE).Nonempty
    · obtain ⟨e₀, he₀⟩ := ideal_counterexampleE_principal hE
        (fun x y hxy hy ↦ hlow (CounterexampleS.inr_le_inr.2 hxy) hy)
        (fun _ hx _ hy ↦ hsup hx hy)
      refine ⟨.inr e₀, ClosedSpace.ext (Set.Subset.antisymm (fun a ha ↦ ?_) (fun _ ha ↦ ?_))⟩
      · rw [carrier_principalDj, Set.mem_ofPred]
        cases a with
        | inl _ => trivial
        | inr e =>
          have he : e ∈ CounterexampleS.inr ⁻¹' I.carrier := ha
          rw [he₀, Set.mem_ofPred] at he
          exact he
      · rw [carrier_principalDj, Set.mem_ofPred] at ha
        have he₀I : CounterexampleS.inr e₀ ∈ I.carrier := by
          have : e₀ ∈ ({x : CounterexampleE | x ≤ e₀} : Set CounterexampleE) :=
            Set.mem_ofPred.2 le_rfl
          rwa [← he₀] at this
        exact hlow ha he₀I
    · have hZ : (CounterexampleS.inl ⁻¹' I.carrier : Set CounterexampleZ).Nonempty := by
        obtain ⟨a, ha⟩ := hne
        cases a with
        | inl z => exact ⟨z, ha⟩
        | inr e => exact False.elim (hE ⟨e, ha⟩)
      obtain ⟨z₀, hz₀⟩ := ideal_counterexampleZ_principal hZ
        (fun x y hxy hy ↦ hlow (CounterexampleS.inl_le_inl.2 hxy) hy)
        (fun _ hx _ hy ↦ hsup hx hy)
      refine ⟨.inl z₀, ClosedSpace.ext (Set.Subset.antisymm (fun a ha ↦ ?_) (fun _ ha ↦ ?_))⟩
      · rw [carrier_principalDj, Set.mem_ofPred]
        cases a with
        | inl z =>
          have hz : z ∈ CounterexampleS.inl ⁻¹' I.carrier := ha
          rw [hz₀, Set.mem_ofPred] at hz
          exact hz
        | inr e => exact False.elim (hE ⟨e, ha⟩)
      · rw [carrier_principalDj, Set.mem_ofPred] at ha
        have hz₀I : CounterexampleS.inl z₀ ∈ I.carrier := by
          have : z₀ ∈ ({z : CounterexampleZ | z ≤ z₀} : Set CounterexampleZ) :=
            Set.mem_ofPred.2 le_rfl
          rwa [← hz₀] at this
        exact hlow ha hz₀I
  · left
    exact ClosedSpace.ext (Set.not_nonempty_iff_eq_empty.1 hne)

/-- Product formula `(↓a) ⋆ (↓b) = ↓(a * b)` in `DjClosedSpace CounterexampleS`. -/
theorem inducedOp_principalDj (a b : CounterexampleS) :
    inducedOp downwardJoinClosure (principalDj a) (principalDj b) = principalDj (a * b) := by
  apply ClosedSpace.ext
  rw [carrier_inducedOp]
  apply Set.Subset.antisymm
  · refine downwardJoinClosure.closure_min ?_ (principalDj (a * b)).2
    rintro _ ⟨u, hu, v, hv, rfl⟩
    rw [carrier_principalDj, Set.mem_ofPred] at hu hv ⊢
    exact mul_le_mul_of_le hu hv
  · intro x hx
    rw [carrier_principalDj, Set.mem_ofPred] at hx
    have hab : a * b ∈ downwardJoinClosure ((principalDj a).carrier * (principalDj b).carrier) :=
      downwardJoinClosure.le_closure _
        ⟨a, Set.mem_ofPred.2 le_rfl, b, Set.mem_ofPred.2 le_rfl, rfl⟩
    have hlow : IsLowerSet
        (downwardJoinClosure ((principalDj a).carrier * (principalDj b).carrier)) :=
      (downwardJoinClosure_isClosed_iff.1 (downwardJoinClosure.isClosed_closure _)).1
    exact hlow hx hab

@[simp]
theorem inducedOp_emptyDj_left (J : DjClosedSpace CounterexampleS) :
    inducedOp downwardJoinClosure emptyDj J = emptyDj := by
  apply ClosedSpace.ext
  rw [carrier_inducedOp, carrier_emptyDj, Set.empty_mul]
  exact emptyDj.2.closure_eq

@[simp]
theorem inducedOp_emptyDj_right (I : DjClosedSpace CounterexampleS) :
    inducedOp downwardJoinClosure I emptyDj = emptyDj := by
  apply ClosedSpace.ext
  rw [carrier_inducedOp, carrier_emptyDj, Set.mul_empty]
  exact emptyDj.2.closure_eq

end Papers.arxiv_2607_25674
