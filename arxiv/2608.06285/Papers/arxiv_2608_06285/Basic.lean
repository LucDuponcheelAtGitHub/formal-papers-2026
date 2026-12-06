module

public import Mathlib.CategoryTheory.Category.Basic
public import PaperLib.Order.CompleteLattice.CoframeHom
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Basic Zero-Dimensional Spaces and Basic Continuous Maps

This module formalizes Proposition 2.6.1, Definitions 3.1–3.3, and Propositions 3.2 and 3.4 of
*Basic zero-dimensional spaces: a unifying framework for continuity and openness*
(`arXiv:2608.06285`, by João Areias and Jorge Picado, CC0 1.0).

## Main declarations

- `finSupSet`, `sInfFinSupClosureSet`, `instInfSetSInfFinSupClosureSet`,
  `instCompleteLatticeSInfFinSupClosureSet`, `sInfFinSupSubcoframe`, `coe_sup_sInf_eq_biInf`,
  `coe_sup_iInf_eq_biInf`: Erné's general coframe construction `T = Λ ℧^𝔣 M` and binary join
  formula (2.6.1) for a set `M` of complemented elements in any distributive complete lattice.
- `B0Space`: a basic zero-dimensional space `(X, 𝒞, Bd)` consisting of a carrier type `X`, a
  closure system `Bd` on `X` that is a distributive lattice, and a family `𝒞 ⊆ Bd` of closed
  domains whose members admit complements in `Bd` and whose pairwise joins `C ⊔ ¬D` generate `Bd`
  via finite joins and arbitrary meets (`B0Space.Bd`, `B0Space.zeroDom`, `B0Space.closedElem`,
  `B0Space.openOfClosed`, `B0Space.opens`, `B0Space.openElem`, `B0Space.basisElem`,
  `B0Space.basis`, `B0Space.basis_generates'`).
- `B0Space.isCompl_unique_of_inf_sup`, `B0Space.isCompl_residuation_distrib`,
  `B0Space.isCompl_iSup_basisElem`: complement uniqueness, residuation equivalence, and
  complements of finite joins of basic elements.
- `B0Space.instCoframe`: the lattice `S.Bd` of basic domains of any b0-space `S` is an
  `Order.Coframe`.
- `BasicContinuousMap`, `IsBasicContinuous`, `BasicContinuousMap.id`, `BasicContinuousMap.comp`,
  `BasicContinuousMap.comp_closedPreimage`, `B0Space.instCategory`, `B0ds`: basic continuous maps
  satisfying (BC1)–(BC4), uniqueness of the closed preimage map `closedPreimage`, composition, and
  the category `B0ds` of b0-spaces.

## Source correspondence

- `Basic_Zero_Spaces.tex`:
  - Section 2.6:
    - Proposition 2.6.1: `finSupSet`, `sInfFinSupClosureSet`, `sInfFinSupSubcoframe`.
    - Equation (2.6.1): `coe_sup_sInf_eq_biInf`, `coe_sup_iInf_eq_biInf`.
  - Section 3:
    - Definition 3.1: `B0Space`, `B0Space.Bd`, `B0Space.zeroDom`,
      `B0Space.closedElem`, `B0Space.openOfClosed`, `B0Space.isCompl_openOfClosed`,
      `B0Space.opens`, `B0Space.openElem`, `B0Space.basisElem`, `B0Space.basis`,
      `B0Space.basis_generates'`.
    - Proposition 3.2: `B0Space.instCoframe`.
    - Definition 3.3: `BasicContinuousMap`, `IsBasicContinuous`,
      `BasicContinuousMap.closedPreimage_eq_sSup`, `BasicContinuousMap.ext`.
    - Proposition 3.4: `BasicContinuousMap.id`, `BasicContinuousMap.comp`,
      `BasicContinuousMap.comp_closedPreimage`, `B0Space.instCategory`, `B0ds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_06285

universe u v w

open Set CategoryTheory Order

/-! ### Section 2.6: Coframes inside distributive complete lattices (Proposition 2.6.1) -/

section ErneCoframe

/-- `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)` implies `(x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)`. -/
private lemma le_sup_inf_of_inf_sup {L : Type*} [Lattice L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) (x y z : L) :
    (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z) := by
  calc
    (x ⊔ y) ⊓ (x ⊔ z) = ((x ⊔ y) ⊓ x) ⊔ ((x ⊔ y) ⊓ z) := hinf_sup (x ⊔ y) x z
    _ = x ⊔ ((x ⊔ y) ⊓ z) := by rw [inf_comm (x ⊔ y) x, inf_sup_self]
    _ = x ⊔ ((z ⊓ x) ⊔ (z ⊓ y)) := by rw [inf_comm (x ⊔ y) z, hinf_sup z x y]
    _ = (x ⊔ (x ⊓ z)) ⊔ (y ⊓ z) := by rw [inf_comm z x, inf_comm z y, sup_assoc]
    _ ≤ x ⊔ (y ⊓ z) := by rw [sup_inf_self]

private lemma isCompl_residuation_of_inf_sup {L : Type*} [Lattice L] [BoundedOrder L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {a a' : L} (ha : IsCompl a a') (y z : L) : a ⊓ y ≤ z ↔ y ≤ a' ⊔ z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      y = (a ⊔ a') ⊓ y := by rw [ha.sup_eq_top, top_inf_eq]
      _ = (a ⊓ y) ⊔ (a' ⊓ y) := by rw [inf_comm, hinf_sup, inf_comm y a, inf_comm y a']
      _ ≤ z ⊔ a' := sup_le_sup h inf_le_left
      _ = a' ⊔ z := sup_comm (a := z) (b := a')
  · calc
      a ⊓ y ≤ a ⊓ (a' ⊔ z) := inf_le_inf_left a h
      _ = (a ⊓ a') ⊔ (a ⊓ z) := hinf_sup a a' z
      _ = a ⊓ z := by rw [ha.inf_eq_bot, bot_sup_eq]
      _ ≤ z := inf_le_right

private lemma isCompl_sup_inf_distrib {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a a' b b' : L} (ha : IsCompl a a') (hb : IsCompl b b') :
    IsCompl (a ⊔ b) (a' ⊓ b') := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨?_, ?_⟩
  · calc
      (a ⊔ b) ⊓ (a' ⊓ b') = (a ⊓ (a' ⊓ b')) ⊔ (b ⊓ (a' ⊓ b')) := inf_sup_right a b (a' ⊓ b')
      _ = ((a ⊓ a') ⊓ b') ⊔ ((b ⊓ b') ⊓ a') := by
        rw [inf_assoc a a' b', inf_left_comm b a' b', inf_comm a' (b ⊓ b')]
      _ = ⊥ := by rw [ha.inf_eq_bot, hb.inf_eq_bot, bot_inf_eq, bot_inf_eq, bot_sup_eq]
  · calc
      (a ⊔ b) ⊔ (a' ⊓ b') = ((a ⊔ b) ⊔ a') ⊓ ((a ⊔ b) ⊔ b') := sup_inf_left (a ⊔ b) a' b'
      _ = ((a ⊔ a') ⊔ b) ⊓ (a ⊔ (b ⊔ b')) := by rw [sup_right_comm a b a', sup_assoc a b b']
      _ = ⊤ := by rw [ha.sup_eq_top, hb.sup_eq_top, top_sup_eq, sup_top_eq, top_inf_eq]

private lemma sup_sInf_eq_iInf_of_isCompl {L : Type*} [CompleteLattice L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {w w' : L} (hw : IsCompl w w') (U : Set L) : w ⊔ sInf U = ⨅ u ∈ U, w ⊔ u := by
  refine le_antisymm (le_iInf₂ fun u hu ↦ sup_le_sup_left (sInf_le hu) w) ?_
  rw [← isCompl_residuation_of_inf_sup hinf_sup hw.symm]
  refine le_sInf fun u hu ↦ ?_
  rw [isCompl_residuation_of_inf_sup hinf_sup hw.symm]
  exact iInf₂_le u hu

/-- The set `℧^𝔣 M = {sSup F | F ⊆ M, F.Finite}` of finite suprema of elements from `M : Set L`.
-/
@[expose]
def finSupSet {L : Type*} [CompleteLattice L] (M : Set L) : Set L :=
  {a : L | ∃ F ⊆ M, F.Finite ∧ sSup F = a}

/-- The set `Λ ℧^𝔣 M = {sInf K | K ⊆ finSupSet M}` of arbitrary infima of finite suprema from
`M : Set L`. -/
@[expose]
def sInfFinSupClosureSet {L : Type*} [CompleteLattice L] (M : Set L) : Set L :=
  {sInf K | K ⊆ finSupSet M}

@[simp]
theorem mem_finSupSet_iff {L : Type*} [CompleteLattice L] {M : Set L} {a : L} :
    a ∈ finSupSet M ↔ ∃ F ⊆ M, F.Finite ∧ sSup F = a := Iff.rfl

@[simp]
theorem mem_sInfFinSupClosureSet_iff {L : Type*} [CompleteLattice L] {M : Set L} {x : L} :
    x ∈ sInfFinSupClosureSet M ↔ ∃ K ⊆ finSupSet M, sInf K = x := Iff.rfl

/-- The bottom element `⊥` belongs to `finSupSet M` as `sSup ∅`. -/
theorem bot_mem_finSupSet {L : Type*} [CompleteLattice L] (M : Set L) :
    (⊥ : L) ∈ finSupSet M :=
  ⟨∅, Set.empty_subset M, Set.finite_empty, sSup_empty⟩

/-- Every generator `m ∈ M` belongs to `finSupSet M`. -/
theorem mem_finSupSet_of_mem {L : Type*} [CompleteLattice L] {M : Set L} {m : L} (hm : m ∈ M) :
    m ∈ finSupSet M :=
  ⟨{m}, Set.singleton_subset_iff.mpr hm, Set.finite_singleton m, sSup_singleton⟩

/-- `finSupSet M` is closed under binary joins `a ⊔ b`. -/
theorem sup_mem_finSupSet {L : Type*} [CompleteLattice L] {M : Set L} {a b : L}
    (ha : a ∈ finSupSet M) (hb : b ∈ finSupSet M) :
    a ⊔ b ∈ finSupSet M := by
  rcases ha with ⟨F₁, hF₁, hfin₁, rfl⟩
  rcases hb with ⟨F₂, hF₂, hfin₂, rfl⟩
  exact ⟨F₁ ∪ F₂, Set.union_subset hF₁ hF₂, hfin₁.union hfin₂, sSup_union⟩

/-- The top element `⊤` belongs to `sInfFinSupClosureSet M` as `sInf ∅`. -/
theorem top_mem_sInfFinSupClosureSet {L : Type*} [CompleteLattice L] (M : Set L) :
    (⊤ : L) ∈ sInfFinSupClosureSet M :=
  ⟨∅, Set.empty_subset _, sInf_empty⟩

/-- Every `a ∈ finSupSet M` belongs to `sInfFinSupClosureSet M`. -/
theorem mem_sInfFinSupClosureSet_of_mem_finSupSet {L : Type*} [CompleteLattice L] {M : Set L}
    {a : L} (ha : a ∈ finSupSet M) : a ∈ sInfFinSupClosureSet M :=
  ⟨{a}, Set.singleton_subset_iff.mpr ha, sInf_singleton⟩

/-- The bottom element `⊥` belongs to `sInfFinSupClosureSet M`. -/
theorem bot_mem_sInfFinSupClosureSet {L : Type*} [CompleteLattice L] (M : Set L) :
    (⊥ : L) ∈ sInfFinSupClosureSet M :=
  mem_sInfFinSupClosureSet_of_mem_finSupSet (bot_mem_finSupSet M)

/-- `sInfFinSupClosureSet M` is closed under arbitrary meets `sInf S`. -/
theorem sInf_mem_sInfFinSupClosureSet {L : Type*} [CompleteLattice L] {M : Set L} {S : Set L}
    (hS : S ⊆ sInfFinSupClosureSet M) : sInf S ∈ sInfFinSupClosureSet M := by
  classical
  let K : S → Set L := fun s ↦ (hS s.2).choose
  have hK : ∀ s : S, K s ⊆ finSupSet M := fun s ↦ (hS s.2).choose_spec.1
  have hK_eq : ∀ s : S, sInf (K s) = s.1 := fun s ↦ (hS s.2).choose_spec.2
  refine ⟨⋃ s : S, K s, Set.iUnion_subset hK, ?_⟩
  refine le_antisymm (le_sInf fun s hs ↦ ?_) (le_sInf fun x hx ↦ ?_)
  · have hseq : s = sInf (K ⟨s, hs⟩) := (hK_eq ⟨s, hs⟩).symm
    rw [hseq]
    exact sInf_le_sInf (Set.subset_iUnion K ⟨s, hs⟩)
  · rcases Set.mem_iUnion.mp hx with ⟨s, hxs⟩
    exact (sInf_le s.2).trans ((hK_eq s) ▸ sInf_le hxs)

/-- `sInfFinSupClosureSet M` is closed under binary meets `x ⊓ y`. -/
theorem inf_mem_sInfFinSupClosureSet {L : Type*} [CompleteLattice L] {M : Set L} {x y : L}
    (hx : x ∈ sInfFinSupClosureSet M) (hy : y ∈ sInfFinSupClosureSet M) :
    x ⊓ y ∈ sInfFinSupClosureSet M := by
  rw [← sInf_pair]
  exact sInf_mem_sInfFinSupClosureSet (Set.pair_subset hx hy)

instance instInfSetSInfFinSupClosureSet {L : Type*} [CompleteLattice L] (M : Set L) :
    InfSet {x : L // x ∈ sInfFinSupClosureSet M} where
  sInf S :=
    ⟨sInf (Subtype.val '' S), sInf_mem_sInfFinSupClosureSet fun _ ⟨x, _, hEq⟩ ↦ hEq ▸ x.2⟩

/-- In any complete lattice `L`, the subtype `T := {x : L // x ∈ sInfFinSupClosureSet M}` forms a
`CompleteLattice` whose meets (`sInf`, `⊓`, `⊤`) and `⊥` agree definitionally with `L`. -/
instance instCompleteLatticeSInfFinSupClosureSet {L : Type*} [CompleteLattice L] (M : Set L) :
    CompleteLattice {x : L // x ∈ sInfFinSupClosureSet M} :=
  { completeLatticeOfInf {x : L // x ∈ sInfFinSupClosureSet M}
      (fun _ ↦ ⟨fun _ hx ↦ sInf_le (Set.mem_image_of_mem Subtype.val hx),
        fun _ hy ↦ le_sInf fun _ ⟨_, hx, hEq⟩ ↦ hEq ▸ hy hx⟩) with
    top := ⟨⊤, top_mem_sInfFinSupClosureSet M⟩
    le_top := fun _ ↦ le_top
    bot := ⟨⊥, bot_mem_sInfFinSupClosureSet M⟩
    bot_le := fun _ ↦ bot_le
    inf := fun x y ↦ ⟨x.1 ⊓ y.1, inf_mem_sInfFinSupClosureSet x.2 y.2⟩
    inf_le_left := fun _ _ ↦ inf_le_left
    inf_le_right := fun _ _ ↦ inf_le_right
    le_inf := fun _ _ _ h₁ h₂ ↦ le_inf h₁ h₂ }

@[simp] theorem coe_sInf_sInfFinSup {L : Type*} [CompleteLattice L] (M : Set L)
    (S : Set {x : L // x ∈ sInfFinSupClosureSet M}) :
    ((sInf S : {x : L // x ∈ sInfFinSupClosureSet M}) : L) = sInf (Subtype.val '' S) := rfl

@[simp] theorem coe_top_sInfFinSup {L : Type*} [CompleteLattice L] (M : Set L) :
    ((⊤ : {x : L // x ∈ sInfFinSupClosureSet M}) : L) = ⊤ := rfl

@[simp] theorem coe_bot_sInfFinSup {L : Type*} [CompleteLattice L] (M : Set L) :
    ((⊥ : {x : L // x ∈ sInfFinSupClosureSet M}) : L) = ⊥ := rfl

@[simp] theorem coe_inf_sInfFinSup {L : Type*} [CompleteLattice L] (M : Set L)
    (x y : {x : L // x ∈ sInfFinSupClosureSet M}) :
    ((x ⊓ y : {x : L // x ∈ sInfFinSupClosureSet M}) : L) = (x : L) ⊓ (y : L) := rfl

/-- In a distributive complete lattice `L`, finite suprema of complemented elements are
complemented. -/
theorem isComplemented_of_mem_finSupSet {L : Type*} [CompleteLattice L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {M : Set L} (hM : ∀ m ∈ M, IsComplemented m) {a : L} (ha : a ∈ finSupSet M) :
    IsComplemented a := by
  classical
  let _ : DistribLattice L :=
    { ‹CompleteLattice L›.toLattice with
      le_sup_inf := le_sup_inf_of_inf_sup hinf_sup }
  rcases ha with ⟨F, hFM, hFfin, rfl⟩
  rw [← hFfin.coe_toFinset, ← Finset.sup_id_eq_sSup]
  have hs : (hFfin.toFinset : Set L) ⊆ M := by
    intro x hx
    exact hFM (hFfin.mem_toFinset.mp (Finset.mem_coe.mp hx))
  revert hs
  induction hFfin.toFinset using Finset.induction_on with
  | empty => intro _; simp only [Finset.sup_empty]; exact ⟨⊤, isCompl_bot_top⟩
  | @insert m s _ ih =>
    intro hms
    rw [Finset.sup_insert]
    have hm_mem : m ∈ M := hms (Finset.mem_coe.mpr (Finset.mem_insert_self m s))
    have hs_sub : (s : Set L) ⊆ M := fun x hx ↦
      hms (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    rcases hM m hm_mem with ⟨m', hm'⟩
    rcases ih hs_sub with ⟨s', hs'⟩
    exact ⟨m' ⊓ s', isCompl_sup_inf_distrib hm' hs'⟩

/-- **Proposition 2.6.1, eq. (2.6.1)**: In a distributive complete lattice `L`, if every element of
`M : Set L` is complemented, then binary joins in `T = Λ ℧^𝔣 M` satisfy
`(sInf K₁) ⊔_T (sInf K₂) = ⨅ a ∈ K₁, ⨅ b ∈ K₂, a ⊔ b` for `K₁, K₂ ⊆ finSupSet M`. -/
theorem coe_sup_sInf_eq_biInf {L : Type*} [CompleteLattice L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {M : Set L} (hM : ∀ m ∈ M, IsComplemented m)
    {K₁ K₂ : Set L} (hK₁ : K₁ ⊆ finSupSet M) (hK₂ : K₂ ⊆ finSupSet M) :
    ((⟨sInf K₁, ⟨K₁, hK₁, rfl⟩⟩ ⊔ ⟨sInf K₂, ⟨K₂, hK₂, rfl⟩⟩ :
      {x : L // x ∈ sInfFinSupClosureSet M}) : L) =
      ⨅ a ∈ K₁, ⨅ b ∈ K₂, a ⊔ b := by
  let K₁₂ : Set L := {c : L | ∃ a ∈ K₁, ∃ b ∈ K₂, a ⊔ b = c}
  have hK₁₂ : K₁₂ ⊆ finSupSet M := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact sup_mem_finSupSet (hK₁ ha) (hK₂ hb)
  have hsInf_K₁₂ : sInf K₁₂ = ⨅ a ∈ K₁, ⨅ b ∈ K₂, a ⊔ b :=
    le_antisymm
      (le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦ sInf_le ⟨a, ha, b, hb, rfl⟩)
      (le_sInf fun _ ⟨a, ha, b, hb, hEq⟩ ↦ hEq ▸ iInf₂_le_of_le a ha (iInf₂_le b hb))
  let s₀ : {x : L // x ∈ sInfFinSupClosureSet M} := ⟨sInf K₁₂, ⟨K₁₂, hK₁₂, rfl⟩⟩
  let z : {x : L // x ∈ sInfFinSupClosureSet M} :=
    ⟨sInf K₁, ⟨K₁, hK₁, rfl⟩⟩ ⊔ ⟨sInf K₂, ⟨K₂, hK₂, rfl⟩⟩
  have hle : z ≤ s₀ := by
    refine sup_le ?_ ?_
    · change sInf K₁ ≤ sInf K₁₂
      refine le_sInf ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (sInf_le ha).trans le_sup_left
    · change sInf K₂ ≤ sInf K₁₂
      refine le_sInf ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact (sInf_le hb).trans le_sup_right
  have hge : s₀ ≤ z := by
    rcases z.2 with ⟨K₃, hK₃, hz⟩
    change sInf K₁₂ ≤ z.1
    rw [← hz]
    refine le_sInf fun m hmK₃ ↦ ?_
    rcases isComplemented_of_mem_finSupSet hinf_sup hM (hK₃ hmK₃) with ⟨m', hm'⟩
    have hz₁ : (⟨sInf K₁, ⟨K₁, hK₁, rfl⟩⟩ : {x : L // x ∈ sInfFinSupClosureSet M}) ≤ z :=
      le_sup_left
    have hz₂ : (⟨sInf K₂, ⟨K₂, hK₂, rfl⟩⟩ : {x : L // x ∈ sInfFinSupClosureSet M}) ≤ z :=
      le_sup_right
    have hzm : z.1 ≤ m := hz ▸ sInf_le hmK₃
    have hm₁ : sInf K₁ ≤ m := le_trans hz₁ hzm
    have hm₂ : sInf K₂ ≤ m := le_trans hz₂ hzm
    have h1 : m = ⨅ a ∈ K₁, m ⊔ a := by
      calc
        m = m ⊔ sInf K₁ := (sup_of_le_left hm₁).symm
        _ = ⨅ a ∈ K₁, m ⊔ a := sup_sInf_eq_iInf_of_isCompl hinf_sup hm' K₁
    have h2 : m = ⨅ b ∈ K₂, b ⊔ m := by
      calc
        m = m ⊔ sInf K₂ := (sup_of_le_left hm₂).symm
        _ = ⨅ b ∈ K₂, m ⊔ b := sup_sInf_eq_iInf_of_isCompl hinf_sup hm' K₂
        _ = ⨅ b ∈ K₂, b ⊔ m := iInf_congr fun b ↦ iInf_congr fun _ ↦ sup_comm m b
    calc
      sInf K₁₂ = ⨅ a ∈ K₁, ⨅ b ∈ K₂, a ⊔ b := hsInf_K₁₂
      _ ≤ ⨅ b ∈ K₂, ⨅ a ∈ K₁, b ⊔ (m ⊔ a) := by
          refine le_iInf₂ fun b hb ↦ le_iInf₂ fun a ha ↦ ?_
          exact (iInf₂_le_of_le a ha (iInf₂_le b hb)).trans
            (by rw [sup_comm a b]; exact sup_le_sup_left le_sup_right b)
      _ = ⨅ b ∈ K₂, (b ⊔ ⨅ a ∈ K₁, m ⊔ a) := by
          refine iInf_congr fun b ↦ iInf_congr fun hb ↦ ?_
          rcases isComplemented_of_mem_finSupSet hinf_sup hM (hK₂ hb) with ⟨b', hb'⟩
          have hsupU := (sup_sInf_eq_iInf_of_isCompl hinf_sup hb' ((fun a ↦ m ⊔ a) '' K₁)).symm
          rwa [sInf_image, iInf_image] at hsupU
      _ = m := by rw [← h1, ← h2]
  exact (congrArg Subtype.val (le_antisymm hle hge)).trans hsInf_K₁₂

/-- **Proposition 2.6.1, eq. (2.6.1) (indexed form)**: Binary joins in `T = Λ ℧^𝔣 M` satisfy
`(⨅ i, a i) ⊔_T (⨅ j, b j) = ⨅ i, ⨅ j, a i ⊔ b j` for `a i, b j ∈ finSupSet M`. -/
theorem coe_sup_iInf_eq_biInf {L : Type*} [CompleteLattice L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {M : Set L} (hM : ∀ m ∈ M, IsComplemented m)
    {ι κ : Sort*} {a : ι → L} {b : κ → L}
    (ha : ∀ i, a i ∈ finSupSet M) (hb : ∀ j, b j ∈ finSupSet M) :
    ((⟨⨅ i, a i, ⟨Set.range a, Set.range_subset_iff.mpr ha, sInf_range⟩⟩ ⊔
      ⟨⨅ j, b j, ⟨Set.range b, Set.range_subset_iff.mpr hb, sInf_range⟩⟩ :
      {x : L // x ∈ sInfFinSupClosureSet M}) : L) =
      ⨅ i, ⨅ j, a i ⊔ b j := by
  have hset := coe_sup_sInf_eq_biInf hinf_sup hM
    (Set.range_subset_iff.mpr ha) (Set.range_subset_iff.mpr hb)
  have hL :
      ((⟨sInf (Set.range a), ⟨Set.range a, Set.range_subset_iff.mpr ha, rfl⟩⟩ ⊔
        ⟨sInf (Set.range b), ⟨Set.range b, Set.range_subset_iff.mpr hb, rfl⟩⟩ :
        {x : L // x ∈ sInfFinSupClosureSet M}) : L) =
      ((⟨⨅ i, a i, ⟨Set.range a, Set.range_subset_iff.mpr ha, sInf_range⟩⟩ ⊔
        ⟨⨅ j, b j, ⟨Set.range b, Set.range_subset_iff.mpr hb, sInf_range⟩⟩ :
        {x : L // x ∈ sInfFinSupClosureSet M}) : L) := by
    simp only [sInf_range]
  rw [← hL, hset]
  simp only [iInf_range]

/-- **Proposition 2.6.1 (Erné)**: For any distributive complete lattice `L` (satisfying
`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`) and any set `M : Set L` of complemented elements,
`T = Λ ℧^𝔣 M` is an `Order.Coframe`. -/
@[instance_reducible, expose]
def sInfFinSupSubcoframe {L : Type*} [CompleteLattice L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {M : Set L} (hM : ∀ m ∈ M, IsComplemented m) :
    Order.Coframe {x : L // x ∈ sInfFinSupClosureSet M} :=
  Order.Coframe.ofMinimalAxioms
    { iInf_sup_le_sup_sInf := fun a S ↦ by
        rcases a.2 with ⟨K₁, hK₁, haK₁⟩
        let Y : Set L := {m ∈ finSupSet M | ∃ b ∈ S, b.1 ≤ m}
        have hY : Y ⊆ finSupSet M := fun _ hm ↦ hm.1
        have hSY : sInf (Subtype.val '' S) = sInf Y := by
          refine le_antisymm
            (le_sInf fun _ ⟨_, b, hbS, hbm⟩ ↦
              (sInf_le (Set.mem_image_of_mem Subtype.val hbS)).trans hbm)
            (le_sInf fun _ ⟨b, hbS, hEq⟩ ↦ ?_)
          rcases b.2 with ⟨Kb, hKb, hbKb⟩
          rw [← hEq, ← hbKb]
          exact le_sInf fun m hmKb ↦ sInf_le ⟨hKb hmKb, b, hbS, hbKb ▸ sInf_le hmKb⟩
        have hjoin :
            ((a ⊔ sInf S : {x : L // x ∈ sInfFinSupClosureSet M}) : L) =
              ⨅ x ∈ K₁, ⨅ m ∈ Y, x ⊔ m := by
          have ha_eq : a = ⟨sInf K₁, ⟨K₁, hK₁, rfl⟩⟩ := Subtype.ext haK₁.symm
          have hsInf_eq : sInf S = ⟨sInf Y, ⟨Y, hY, rfl⟩⟩ := Subtype.ext hSY
          rw [ha_eq, hsInf_eq]
          exact coe_sup_sInf_eq_biInf hinf_sup hM hK₁ hY
        rw [← Subtype.coe_le_coe, hjoin]
        refine le_iInf₂ fun x hxK₁ ↦ le_iInf₂ fun m ⟨hmM, b, hbS, hbm⟩ ↦ ?_
        let xm : {x : L // x ∈ sInfFinSupClosureSet M} :=
          ⟨x ⊔ m, mem_sInfFinSupClosureSet_of_mem_finSupSet (sup_mem_finSupSet (hK₁ hxK₁) hmM)⟩
        have haxm : a ≤ xm := (haK₁ ▸ sInf_le hxK₁).trans le_sup_left
        have hbxm : b ≤ xm := hbm.trans le_sup_right
        exact (iInf₂_le_of_le b hbS (sup_le haxm hbxm) :
          (⨅ b ∈ S, a ⊔ b : {x : L // x ∈ sInfFinSupClosureSet M}) ≤ xm) }

end ErneCoframe

/-! ### Section 3: Basic zero-dimensional spaces -/

/-- A *basic zero-dimensional space* (b0-space) `(X, 𝒞, Bd)` consists of a carrier type `X`, a
closure system `Bd` on `X` that is a distributive lattice, and a family `𝒞 ⊆ Bd` of closed domains
whose members admit complements in `Bd` and whose pairwise joins `C ⊔ ¬D` generate `Bd` under
finite joins and arbitrary intersections. -/
structure B0Space where
  /-- The underlying carrier type of the b0-space. -/
  Carrier : Type u
  /-- The family of closed domains of the b0-space. -/
  closeds : Set (Set Carrier)
  /-- The closure system of basic domains of the b0-space. -/
  basicDomains : Order.ClosureSystem Carrier
  /-- Every closed domain is a basic domain. -/
  closeds_subset : closeds ⊆ basicDomains
  /-- The lattice of basic domains is distributive (`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`). -/
  inf_sup_left : ∀ a b c : basicDomains, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)
  /-- Every closed domain admits a complement in the lattice of basic domains. -/
  exists_isCompl_closed :
    ∀ C : closeds, ∃ O : basicDomains, IsCompl (⟨C.1, closeds_subset C.2⟩ : basicDomains) O
  /-- Every basic domain is an intersection of finite joins of basic elements `C ⊔ ¬D`. -/
  basis_generates :
    ∀ M : basicDomains, M.1 ∈ Order.ClosureSystem.sInfClosure
      {W : Set Carrier | ∃ (n : ℕ) (C D : Fin n → closeds),
        W = ((⨆ i : Fin n, ((⟨C i, closeds_subset (C i).2⟩ : basicDomains) ⊔
          (exists_isCompl_closed (D i)).choose)) : basicDomains).1}

namespace B0Space

instance : CoeSort B0Space.{u} (Type u) where
  coe S := S.Carrier

/-- The closure system `Bd(S)` of basic domains of a b0-space `S`. -/
abbrev Bd (S : B0Space.{u}) : Order.ClosureSystem S.Carrier :=
  S.basicDomains

instance instDistribLatticeBd (S : B0Space.{u}) : DistribLattice S.Bd :=
  { S.Bd.instCompleteLatticeSubtype.toLattice with
    le_sup_inf := fun x y z ↦ by
      calc
        (x ⊔ y) ⊓ (x ⊔ z) = ((x ⊔ y) ⊓ x) ⊔ ((x ⊔ y) ⊓ z) := S.inf_sup_left (x ⊔ y) x z
        _ = x ⊔ ((x ⊔ y) ⊓ z) := by rw [inf_comm (x ⊔ y) x, inf_sup_self]
        _ = x ⊔ ((z ⊓ x) ⊔ (z ⊓ y)) := by rw [inf_comm (x ⊔ y) z, S.inf_sup_left z x y]
        _ = (x ⊔ (x ⊓ z)) ⊔ (y ⊓ z) := by rw [inf_comm z x, inf_comm z y, sup_assoc]
        _ ≤ x ⊔ (y ⊓ z) := by rw [sup_inf_self] }

/-- The bottom basic domain `O = ⊥` in `S.Bd`. -/
@[expose] def zeroDom (S : B0Space.{u}) : S.Bd := ⊥

/-- Unfolding formula for `zeroDom`. -/
theorem zeroDom_def (S : B0Space.{u}) : S.zeroDom = ⊥ := rfl

@[simp]
theorem zeroDom_eq_bot (S : B0Space.{u}) : S.zeroDom = ⊥ := rfl

/-- View a closed domain `C : S.closeds` as an element of `S.Bd`. -/
@[expose] def closedElem {S : B0Space.{u}} (C : S.closeds) : S.Bd :=
  ⟨C.1, S.closeds_subset C.2⟩

/-- Unfolding formula for `closedElem`. -/
theorem closedElem_def {S : B0Space.{u}} (C : S.closeds) :
    S.closedElem C = ⟨C.1, S.closeds_subset C.2⟩ := rfl

@[simp, grind =]
theorem coe_closedElem {S : B0Space.{u}} (C : S.closeds) :
    (S.closedElem C : Set S) = C.1 := rfl

/-- The open domain `¬C` in `S.Bd` complementary to a closed domain `C : S.closeds`. -/
@[expose] noncomputable def openOfClosed {S : B0Space.{u}} (C : S.closeds) : S.Bd :=
  (S.exists_isCompl_closed C).choose

/-- `S.openOfClosed C` is a complement of `S.closedElem C` in `S.Bd`. -/
theorem isCompl_openOfClosed {S : B0Space.{u}} (C : S.closeds) :
    IsCompl (S.closedElem C) (S.openOfClosed C) :=
  (S.exists_isCompl_closed C).choose_spec

/-- Uniqueness of the complement `S.openOfClosed C` in the distributive lattice `S.Bd`. -/
theorem openOfClosed_eq_of_isCompl {S : B0Space.{u}} {C : S.closeds} {O : S.Bd}
    (h : IsCompl (S.closedElem C) O) : S.openOfClosed C = O :=
  (S.isCompl_openOfClosed C).right_unique h

/-- Characterization of `S.openOfClosed C` via `IsCompl`. -/
theorem isCompl_closedElem_iff {S : B0Space.{u}} {C : S.closeds} {O : S.Bd} :
    IsCompl (S.closedElem C) O ↔ O = S.openOfClosed C :=
  ⟨fun h ↦ (S.openOfClosed_eq_of_isCompl h).symm, fun h ↦ h ▸ S.isCompl_openOfClosed C⟩

/-- The family `𝒪(S) = {¬C | C ∈ 𝒞(S)}` of open domains of a b0-space `S`. -/
@[expose] noncomputable def opens (S : B0Space.{u}) : Set (Set S) :=
  Set.range (fun C : S.closeds ↦ (S.openOfClosed C : Set S))

/-- Unfolding formula for `opens`. -/
theorem opens_def (S : B0Space.{u}) :
    S.opens = Set.range (fun C : S.closeds ↦ (S.openOfClosed C : Set S)) := rfl

@[simp, grind =]
theorem mem_opens_iff {S : B0Space.{u}} {U : Set S} :
    U ∈ S.opens ↔ ∃ C : S.closeds, (S.openOfClosed C : Set S) = U := Iff.rfl

/-- Every open domain belongs to `S.Bd`. -/
theorem opens_subset (S : B0Space.{u}) : S.opens ⊆ S.Bd := by
  rintro _ ⟨C, rfl⟩
  exact (S.openOfClosed C).2

/-- View an open domain `U : S.opens` as an element of `S.Bd`. -/
@[expose] def openElem {S : B0Space.{u}} (U : S.opens) : S.Bd :=
  ⟨U.1, S.opens_subset U.2⟩

/-- Unfolding formula for `openElem`. -/
theorem openElem_def {S : B0Space.{u}} (U : S.opens) :
    S.openElem U = ⟨U.1, S.opens_subset U.2⟩ := rfl

@[simp, grind =]
theorem coe_openElem {S : B0Space.{u}} (U : S.opens) :
    (S.openElem U : Set S) = U.1 := rfl

/-- The basic element `C ⊔ ¬D` in `S.Bd` formed from closed domains `C, D : S.closeds`. -/
@[expose] noncomputable def basisElem {S : B0Space.{u}} (C D : S.closeds) : S.Bd :=
  S.closedElem C ⊔ S.openOfClosed D

/-- Unfolding formula for `basisElem`. -/
theorem basisElem_def {S : B0Space.{u}} (C D : S.closeds) :
    S.basisElem C D = S.closedElem C ⊔ S.openOfClosed D := rfl

/-- The basis `ℬ(S) = {C ⊔ ¬D | C, D ∈ 𝒞(S)}` of `S.Bd`. -/
@[expose] def basis (S : B0Space.{u}) : Set S.Bd :=
  {M : S.Bd | ∃ C D : S.closeds, M = S.basisElem C D}

/-- Unfolding formula for `basis`. -/
theorem basis_def (S : B0Space.{u}) :
    S.basis = {M : S.Bd | ∃ C D : S.closeds, M = S.basisElem C D} := rfl

@[simp, grind =]
theorem mem_basis_iff {S : B0Space.{u}} {M : S.Bd} :
    M ∈ S.basis ↔ ∃ C D : S.closeds, M = S.basisElem C D := Iff.rfl

/-- Every basic domain `M : S.Bd` admits an indexed representation as an infimum of finite
joins of basic elements `S.basisElem (C i j) (D i j)`. -/
theorem basis_generates' (S : B0Space.{u}) (M : S.Bd) :
    ∃ (ι : Type u) (n : ι → ℕ) (C D : ∀ i : ι, Fin (n i) → S.closeds),
      M = ⨅ i : ι, ⨆ j : Fin (n i), S.basisElem (C i j) (D i j) := by
  classical
  rcases S.basis_generates M with ⟨𝒴, h𝒴, hInter⟩
  let ι := {W : Set S // W ∈ 𝒴}
  have hrep : ∀ i : ι, ∃ (n : ℕ) (C D : Fin n → S.closeds),
      i.1 = ((⨆ j : Fin n, S.basisElem (C j) (D j)) : S.Bd).1 := fun i ↦ h𝒴 i.2
  refine ⟨ι, fun i ↦ (hrep i).choose, fun i ↦ (hrep i).choose_spec.choose,
    fun i ↦ (hrep i).choose_spec.choose_spec.choose, ?_⟩
  apply Subtype.ext
  rw [← hInter, ← sInf_range, Order.ClosureSystem.coe_sInf]
  ext x
  rw [Set.mem_sInter]
  refine ⟨fun hx t ht ↦ ?_, fun hx W hW ↦ ?_⟩
  · rcases ht with ⟨_, ⟨i, rfl⟩, rfl⟩
    have hW' := (hrep i).choose_spec.choose_spec.choose_spec
    rw [← hW']; exact hx i.1 i.2
  · have hW' := (hrep ⟨W, hW⟩).choose_spec.choose_spec.choose_spec
    change x ∈ (⟨W, hW⟩ : ι).1
    rw [hW']; exact hx _ ⟨_, ⟨⟨W, hW⟩, rfl⟩, rfl⟩

/-- Uniqueness of complements in any bounded lattice satisfying
`a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem isCompl_unique_of_inf_sup {L : Type*} [Lattice L] [BoundedOrder L]
    (hinf_sup : ∀ a b c : L, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c))
    {a b c : L} (hb : IsCompl a b) (hc : IsCompl a c) : b = c :=
  le_antisymm
    (by simpa using (isCompl_residuation_of_inf_sup hinf_sup hc b ⊥).mp hb.inf_eq_bot.le)
    (by simpa using (isCompl_residuation_of_inf_sup hinf_sup hb c ⊥).mp hc.inf_eq_bot.le)

/-- Residuation equivalence `a ⊓ y ≤ z ↔ y ≤ a' ⊔ z` for complemented elements in a bounded
distributive lattice. -/
theorem isCompl_residuation_distrib {L : Type*} [DistribLattice L] [BoundedOrder L]
    {a a' : L} (ha : IsCompl a a') (y z : L) : a ⊓ y ≤ z ↔ y ≤ a' ⊔ z := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      y = (a ⊓ y) ⊔ (a' ⊓ y) := by rw [← inf_sup_right, ha.sup_eq_top, top_inf_eq]
      _ ≤ z ⊔ a' := sup_le_sup h inf_le_left
      _ = a' ⊔ z := sup_comm (a := z) (b := a')
  · calc
      a ⊓ y ≤ a ⊓ (a' ⊔ z) := inf_le_inf_left a h
      _ = (a ⊓ a') ⊔ (a ⊓ z) := _root_.inf_sup_left a a' z
      _ = a ⊓ z := by rw [ha.inf_eq_bot, bot_sup_eq]
      _ ≤ z := inf_le_right

/-- The complement of any finite join `⨆ i, (C i ⊔ ¬D i)` of basic elements in `S.Bd` is
`⨅ i, (¬C i ⊓ D i)`. -/
theorem isCompl_iSup_basisElem {S : B0Space.{u}} (n : ℕ) (C D : Fin n → S.closeds) :
    IsCompl (⨆ i : Fin n, S.basisElem (C i) (D i))
      (⨅ i : Fin n, (S.openOfClosed (C i) ⊓ S.closedElem (D i))) := by
  classical
  have hsup : (⨆ i : Fin n, S.basisElem (C i) (D i)) =
      Finset.univ.sup (fun i : Fin n ↦ S.basisElem (C i) (D i)) := by
    rw [Finset.sup_eq_iSup]; simp
  have hinf : (⨅ i : Fin n, (S.openOfClosed (C i) ⊓ S.closedElem (D i))) =
      Finset.univ.inf (fun i : Fin n ↦ S.openOfClosed (C i) ⊓ S.closedElem (D i)) := by
    rw [Finset.inf_eq_iInf]; simp
  rw [hsup, hinf]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, Finset.inf_empty]; exact isCompl_bot_top
  | @insert k s _ ih =>
    rw [Finset.sup_insert, Finset.inf_insert]
    exact isCompl_sup_inf_distrib
      (isCompl_sup_inf_distrib (S.isCompl_openOfClosed (C k))
        (S.isCompl_openOfClosed (D k)).symm) ih

private lemma isComplemented_basis {S : B0Space.{u}} {m : S.Bd} (hm : m ∈ S.basis) :
    IsComplemented m := by
  rcases hm with ⟨C, D, rfl⟩
  exact ⟨_, isCompl_sup_inf_distrib (S.isCompl_openOfClosed C) (S.isCompl_openOfClosed D).symm⟩

private lemma mem_sInfFinSupClosureSet_basis (S : B0Space.{u}) (x : S.Bd) :
    x ∈ sInfFinSupClosureSet S.basis := by
  classical
  rcases S.basis_generates' x with ⟨ι, n, C, D, rfl⟩
  refine ⟨Set.range (fun i : ι ↦ ⨆ j : Fin (n i), S.basisElem (C i j) (D i j)), ?_, sInf_range⟩
  rintro _ ⟨i, rfl⟩
  refine ⟨↑(Finset.univ.image (fun j : Fin (n i) ↦ S.basisElem (C i j) (D i j))), ?_,
    Finset.finite_toSet _, ?_⟩
  · rintro _ hmem
    rw [Finset.mem_coe, Finset.mem_image] at hmem
    rcases hmem with ⟨j, _, rfl⟩
    exact ⟨C i j, D i j, rfl⟩
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, sSup_range]

/-- **Proposition 3.2**: For every b0-space `S`, the lattice `S.Bd` of basic domains is an
`Order.Coframe` (via Proposition 2.6.1 `sInfFinSupSubcoframe`). -/
instance instCoframe (S : B0Space.{u}) : Order.Coframe S.Bd :=
  Order.Coframe.ofMinimalAxioms
    { iInf_sup_le_sup_sInf := fun a T ↦ by
        let _ : Order.Coframe {x : S.Bd // x ∈ sInfFinSupClosureSet S.basis} :=
          sInfFinSupSubcoframe S.inf_sup_left (fun _ hm ↦ isComplemented_basis hm)
        let e : S.Bd ≃o {x : S.Bd // x ∈ sInfFinSupClosureSet S.basis} :=
          { toFun := fun x ↦ ⟨x, mem_sInfFinSupClosureSet_basis S x⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        have h : (⨅ y ∈ e '' T, e a ⊔ y) ≤ e a ⊔ sInf (e '' T) := by
          rw [← sup_sInf_eq]
        rw [← e.map_rel_iff]
        calc
          e (⨅ b ∈ T, a ⊔ b) = ⨅ b ∈ T, e (a ⊔ b) := by simp only [map_iInf]
          _ = ⨅ b ∈ T, e a ⊔ e b := by simp only [map_sup]
          _ = ⨅ y ∈ e '' T, e a ⊔ y := iInf_image.symm
          _ ≤ e a ⊔ sInf (e '' T) := h
          _ = e (a ⊔ sInf T) := by rw [← map_sInf e, ← map_sup] }

end B0Space

/-! ### Definition 3.3 and Proposition 3.4: Basic continuous maps and the category `B0ds` -/

/-- A *basic continuous map* `f : BasicContinuousMap S T` between b0-spaces `S` and `T` is a
function `toFun : S → T` equipped with a closed-domain preimage map
`closedPreimage : T.closeds → S.closeds` satisfying (BC1)–(BC4). -/
@[ext]
structure BasicContinuousMap (S : B0Space.{u}) (T : B0Space.{v}) where
  /-- The underlying map between carrier types. -/
  toFun : S → T
  /-- The closed-domain preimage map `f_←^𝔠 : 𝒞(T) → 𝒞(S)`. -/
  closedPreimage : T.closeds → S.closeds
  /-- (BC1): The preimage of the bottom basic domain `O` of `T` is `O` of `S`. -/
  preimage_zeroDom' : toFun ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S)
  /-- (BC2): Image-preimage adjunction on closed domains. -/
  image_subset_iff_subset_closedPreimage' :
    ∀ (B : S.closeds) (C : T.closeds), toFun '' B.1 ⊆ C.1 ↔ B.1 ⊆ (closedPreimage C).1
  /-- (BC3): Complement compatibility on closed domains. -/
  openOfClosed_closedPreimage_le_preimage' :
    ∀ C : T.closeds,
      (S.openOfClosed (closedPreimage C) : Set S) ⊆ toFun ⁻¹' (T.openOfClosed C : Set T)
  /-- (BC4): Finite join preservation inequality on basic elements. -/
  iSup_basisElem_closedPreimage_le_preimage' :
    ∀ (n : ℕ) (C D : Fin n → T.closeds),
      ((⨆ i : Fin n, S.basisElem (closedPreimage (C i)) (closedPreimage (D i)) : S.Bd) : Set S) ⊆
        toFun ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T)

namespace BasicContinuousMap

section Basic

variable {S : B0Space.{u}} {T : B0Space.{v}}

instance : FunLike (BasicContinuousMap S T) S T where
  coe f := f.toFun
  coe_injective f g h := by
    have hfun : f.toFun = g.toFun := h
    have hcl : f.closedPreimage = g.closedPreimage := by
      funext C
      apply Subtype.ext
      apply Set.Subset.antisymm
      · have h1 : f.toFun '' (f.closedPreimage C).1 ⊆ C.1 :=
          (f.image_subset_iff_subset_closedPreimage' (f.closedPreimage C) C).mpr Subset.rfl
        rw [hfun] at h1
        exact (g.image_subset_iff_subset_closedPreimage' (f.closedPreimage C) C).mp h1
      · have h2 : g.toFun '' (g.closedPreimage C).1 ⊆ C.1 :=
          (g.image_subset_iff_subset_closedPreimage' (g.closedPreimage C) C).mpr Subset.rfl
        rw [← hfun] at h2
        exact (f.image_subset_iff_subset_closedPreimage' (g.closedPreimage C) C).mp h2
    cases f
    cases g
    subst hfun
    subst hcl
    rfl

@[simp]
theorem toFun_eq_coe (f : BasicContinuousMap S T) : f.toFun = f := rfl

/-- (BC1) for a `BasicContinuousMap`. -/
theorem preimage_zeroDom (f : BasicContinuousMap S T) :
    f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) :=
  f.preimage_zeroDom'

/-- (BC1) in bottom-element normal form. -/
@[simp]
theorem preimage_bot (f : BasicContinuousMap S T) :
    f ⁻¹' ((⊥ : T.Bd) : Set T) = ((⊥ : S.Bd) : Set S) :=
  f.preimage_zeroDom'

/-- (BC2) for a `BasicContinuousMap`. -/
theorem image_subset_iff_subset_closedPreimage (f : BasicContinuousMap S T)
    (B : S.closeds) (C : T.closeds) :
    f '' B.1 ⊆ C.1 ↔ B.1 ⊆ (f.closedPreimage C).1 :=
  f.image_subset_iff_subset_closedPreimage' B C

/-- (BC3) for a `BasicContinuousMap`. -/
theorem openOfClosed_closedPreimage_le_preimage (f : BasicContinuousMap S T) (C : T.closeds) :
    (S.openOfClosed (f.closedPreimage C) : Set S) ⊆ f ⁻¹' (T.openOfClosed C : Set T) :=
  f.openOfClosed_closedPreimage_le_preimage' C

/-- (BC4) for a `BasicContinuousMap`. -/
theorem iSup_basisElem_closedPreimage_le_preimage (f : BasicContinuousMap S T)
    (n : ℕ) (C D : Fin n → T.closeds) :
    ((⨆ i : Fin n, S.basisElem (f.closedPreimage (C i)) (f.closedPreimage (D i)) : S.Bd) : Set S) ⊆
      f ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T) :=
  f.iSup_basisElem_closedPreimage_le_preimage' n C D

/-- Every closed preimage `f.closedPreimage C` is contained in `f ⁻¹' C`. -/
theorem closedPreimage_subset_preimage (f : BasicContinuousMap S T) (C : T.closeds) :
    (f.closedPreimage C).1 ⊆ f ⁻¹' C.1 :=
  Set.image_subset_iff.mp
    ((f.image_subset_iff_subset_closedPreimage (f.closedPreimage C) C).mpr Subset.rfl)

/-- Uniqueness formula: `S.closedElem (f.closedPreimage C)` is the supremum in `S.Bd` of all
closed domains contained in `f ⁻¹' C`. -/
theorem closedPreimage_eq_sSup (f : BasicContinuousMap S T) (C : T.closeds) :
    S.closedElem (f.closedPreimage C) =
      sSup {M : S.Bd | ∃ B : S.closeds, M = S.closedElem B ∧ B.1 ⊆ f ⁻¹' C.1} := by
  refine le_antisymm (le_sSup ⟨f.closedPreimage C, rfl, f.closedPreimage_subset_preimage C⟩) ?_
  refine sSup_le ?_
  rintro _ ⟨B, rfl, hB⟩
  exact (f.image_subset_iff_subset_closedPreimage B C).mp (Set.image_subset_iff.mpr hB)

end Basic

end BasicContinuousMap

/-- Predicate stating that a function `f : S → T` between b0-spaces is *basic continuous*, i.e.,
satisfies (BC1) and admits a closed-domain preimage map satisfying (BC2)–(BC4). -/
@[expose] def IsBasicContinuous {S : B0Space.{u}} {T : B0Space.{v}} (f : S → T) : Prop :=
  f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) ∧
    ∃ fCl : T.closeds → S.closeds,
      (∀ (B : S.closeds) (C : T.closeds), f '' B.1 ⊆ C.1 ↔ B.1 ⊆ (fCl C).1) ∧
      (∀ C : T.closeds,
        (S.openOfClosed (fCl C) : Set S) ⊆ f ⁻¹' (T.openOfClosed C : Set T)) ∧
      (∀ (n : ℕ) (C D : Fin n → T.closeds),
        ((⨆ i : Fin n, S.basisElem (fCl (C i)) (fCl (D i)) : S.Bd) : Set S) ⊆
          f ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T))

/-- Unfolding formula for `IsBasicContinuous`. -/
theorem isBasicContinuous_def {S : B0Space.{u}} {T : B0Space.{v}} (f : S → T) :
    IsBasicContinuous f =
      (f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) ∧
        ∃ fCl : T.closeds → S.closeds,
          (∀ (B : S.closeds) (C : T.closeds), f '' B.1 ⊆ C.1 ↔ B.1 ⊆ (fCl C).1) ∧
          (∀ C : T.closeds,
            (S.openOfClosed (fCl C) : Set S) ⊆ f ⁻¹' (T.openOfClosed C : Set T)) ∧
          (∀ (n : ℕ) (C D : Fin n → T.closeds),
            ((⨆ i : Fin n, S.basisElem (fCl (C i)) (fCl (D i)) : S.Bd) : Set S) ⊆
              f ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T))) := rfl

@[simp, grind =]
theorem isBasicContinuous_iff {S : B0Space.{u}} {T : B0Space.{v}} (f : S → T) :
    IsBasicContinuous f ↔
      (f ⁻¹' (T.zeroDom : Set T) = (S.zeroDom : Set S) ∧
        ∃ fCl : T.closeds → S.closeds,
          (∀ (B : S.closeds) (C : T.closeds), f '' B.1 ⊆ C.1 ↔ B.1 ⊆ (fCl C).1) ∧
          (∀ C : T.closeds,
            (S.openOfClosed (fCl C) : Set S) ⊆ f ⁻¹' (T.openOfClosed C : Set T)) ∧
          (∀ (n : ℕ) (C D : Fin n → T.closeds),
            ((⨆ i : Fin n, S.basisElem (fCl (C i)) (fCl (D i)) : S.Bd) : Set S) ⊆
              f ⁻¹' ((⨆ i : Fin n, T.basisElem (C i) (D i) : T.Bd) : Set T))) := Iff.rfl

/-- Every `BasicContinuousMap` satisfies `IsBasicContinuous`. -/
theorem BasicContinuousMap.isBasicContinuous {S : B0Space.{u}} {T : B0Space.{v}}
    (f : BasicContinuousMap S T) : IsBasicContinuous f :=
  ⟨f.preimage_zeroDom, f.closedPreimage, f.image_subset_iff_subset_closedPreimage,
    f.openOfClosed_closedPreimage_le_preimage, f.iSup_basisElem_closedPreimage_le_preimage⟩

/-- Package a function satisfying `IsBasicContinuous` as a `BasicContinuousMap`. -/
@[expose] noncomputable def IsBasicContinuous.toBasicContinuousMap
    {S : B0Space.{u}} {T : B0Space.{v}}
    {f : S → T} (hf : IsBasicContinuous f) : BasicContinuousMap S T where
  toFun := f
  closedPreimage := hf.2.choose
  preimage_zeroDom' := hf.1
  image_subset_iff_subset_closedPreimage' := hf.2.choose_spec.1
  openOfClosed_closedPreimage_le_preimage' := hf.2.choose_spec.2.1
  iSup_basisElem_closedPreimage_le_preimage' := hf.2.choose_spec.2.2

@[simp]
theorem IsBasicContinuous.coe_toBasicContinuousMap {S : B0Space.{u}} {T : B0Space.{v}}
    {f : S → T} (hf : IsBasicContinuous f) : ⇑hf.toBasicContinuousMap = f := rfl

namespace BasicContinuousMap

/-- The identity basic continuous map on a b0-space `S`. -/
@[expose] def id (S : B0Space.{u}) : BasicContinuousMap S S where
  toFun := _root_.id
  closedPreimage := _root_.id
  preimage_zeroDom' := rfl
  image_subset_iff_subset_closedPreimage' B C := by simp
  openOfClosed_closedPreimage_le_preimage' _ := Subset.rfl
  iSup_basisElem_closedPreimage_le_preimage' _ _ _ := Subset.rfl

@[simp]
theorem coe_id (S : B0Space.{u}) : ⇑(id S) = _root_.id := rfl

@[simp]
theorem id_apply (S : B0Space.{u}) (x : S) : id S x = x := rfl

@[simp]
theorem id_closedPreimage (S : B0Space.{u}) : (id S).closedPreimage = _root_.id := rfl

/-- **Proposition 3.4**: Composition of two basic continuous maps is a basic continuous map, with
`(g.comp f).closedPreimage = f.closedPreimage ∘ g.closedPreimage`. -/
@[expose] def comp {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) : BasicContinuousMap S₁ S₃ where
  toFun := g ∘ f
  closedPreimage := f.closedPreimage ∘ g.closedPreimage
  preimage_zeroDom' := by
    rw [Set.preimage_comp, g.preimage_zeroDom, f.preimage_zeroDom]
  image_subset_iff_subset_closedPreimage' B D := by
    refine ⟨fun hBD ↦ ?_, fun hBD ↦ ?_⟩
    · have hB1 : B.1 ⊆ f ⁻¹' (g ⁻¹' D.1) := by
        rw [← Set.preimage_comp]
        exact Set.image_subset_iff.mp hBD
      have hopen : (S₁.openOfClosed (f.closedPreimage (g.closedPreimage D)) : Set S₁) ⊆
          f ⁻¹' (g ⁻¹' (S₃.openOfClosed D : Set S₃)) :=
        (f.openOfClosed_closedPreimage_le_preimage (g.closedPreimage D)).trans
          (Set.preimage_mono (g.openOfClosed_closedPreimage_le_preimage D))
      have hdisj : ((S₁.closedElem B ⊓
          S₁.openOfClosed (f.closedPreimage (g.closedPreimage D)) : S₁.Bd) : Set S₁) ⊆
            (S₁.zeroDom : Set S₁) := by
        rw [Order.ClosureSystem.coe_inf, B0Space.coe_closedElem, ← f.preimage_zeroDom,
          ← g.preimage_zeroDom, ← Set.preimage_comp]
        intro x ⟨hxB, hxO⟩
        have h1 : g (f x) ∈ (S₃.closedElem D : Set S₃) := hB1 hxB
        have h2 : g (f x) ∈ (S₃.openOfClosed D : Set S₃) := hopen hxO
        have h3 : g (f x) ∈ ((S₃.closedElem D ⊓ S₃.openOfClosed D : S₃.Bd) : Set S₃) := ⟨h1, h2⟩
        rwa [(S₃.isCompl_openOfClosed D).inf_eq_bot] at h3
      have hbot : S₁.closedElem B ⊓
          S₁.openOfClosed (f.closedPreimage (g.closedPreimage D)) ≤ ⊥ := hdisj
      have hle : S₁.closedElem B ≤ S₁.closedElem (f.closedPreimage (g.closedPreimage D)) := by
        have hres := (B0Space.isCompl_residuation_distrib
          (S₁.isCompl_openOfClosed (f.closedPreimage (g.closedPreimage D))).symm
          (S₁.closedElem B) ⊥).mp (by rwa [inf_comm])
        simpa using hres
      exact hle
    · have hsub : B.1 ⊆ f ⁻¹' (g ⁻¹' D.1) :=
        hBD.trans ((f.closedPreimage_subset_preimage (g.closedPreimage D)).trans
          (Set.preimage_mono (g.closedPreimage_subset_preimage D)))
      rw [← Set.preimage_comp] at hsub
      exact Set.image_subset_iff.mpr hsub
  openOfClosed_closedPreimage_le_preimage' D := by
    rw [Function.comp_apply, Set.preimage_comp]
    exact (f.openOfClosed_closedPreimage_le_preimage (g.closedPreimage D)).trans
      (Set.preimage_mono (g.openOfClosed_closedPreimage_le_preimage D))
  iSup_basisElem_closedPreimage_le_preimage' n C D := by
    rw [Set.preimage_comp]
    exact (f.iSup_basisElem_closedPreimage_le_preimage n (g.closedPreimage ∘ C)
      (g.closedPreimage ∘ D)).trans
        (Set.preimage_mono (g.iSup_basisElem_closedPreimage_le_preimage n C D))

@[simp]
theorem coe_comp {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp]
theorem comp_apply {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) (x : S₁) :
    (g.comp f) x = g (f x) := rfl

@[simp]
theorem comp_closedPreimage {S₁ : B0Space.{u}} {S₂ : B0Space.{v}} {S₃ : B0Space.{w}}
    (g : BasicContinuousMap S₂ S₃) (f : BasicContinuousMap S₁ S₂) :
    (g.comp f).closedPreimage = f.closedPreimage ∘ g.closedPreimage := rfl

end BasicContinuousMap

/-- The category `B0ds` of basic zero-dimensional spaces and basic continuous maps. -/
instance B0Space.instCategory : CategoryTheory.Category B0Space.{u} where
  Hom S T := BasicContinuousMap S T
  id S := BasicContinuousMap.id S
  comp f g := g.comp f
  id_comp _ := BasicContinuousMap.ext rfl rfl
  comp_id _ := BasicContinuousMap.ext rfl rfl
  assoc _ _ _ := BasicContinuousMap.ext rfl rfl

/-- Alias `B0ds` for the category of basic zero-dimensional spaces. -/
abbrev B0ds := B0Space


end Papers.arxiv_2608_06285
