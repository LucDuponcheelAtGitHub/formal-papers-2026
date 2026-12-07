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

public import «Papers».arxiv_2607_25674.SpectralClosure
public import Mathlib.Order.WellQuasiOrder

import PaperLib.Topology.Algebra.CompactSemilattice
import Mathlib.Data.List.TFAE
import TauCeti.Topology.Spectral.SpectralMap

/-!
# Spectrality of Induced Operations: General Case

This module formalizes Section 4.1
(`\label{topological_semigroups_whose_underlying_space_is_spectral}`, Subsection *General case*,
`main.tex:248-426`) of Damian Siejwa, *Closure operators on semilattice-ordered semigroups and
spectrality of induced operations* (`arXiv:2607.25674v2`):

1. Preimage structure and associativity (`the_form_of_the_inverse_image_of_closed_subbasic_set`,
   `the_inverse_image_of_subbasic_closed_set_open_in_patch_topology`,
   `semigroupClosedSpaceOfMultiplicative`): explicit finite-set union description and patch
   openness of `⋆⁻¹(V_X(F))` for algebraic closures, and associativity of `⋆` on `ClosedSpace c`
   for multiplicative closures.
2. Joint spectrality criterion (`criterion_for_joint_spectrality`) and counterexample on `ℤ`
   (`IntAddMax`, `not_isSpectralMap_inducedMap_intAddMax`).
3. Separate spectrality criteria (`criterion_for_separate_spectrality`,
   `criterion_for_left_translation_spectrality`) and deduction from joint spectrality
   (`spectrality_of_star_implies_spectrality_of_all_translations`).
4. Finitely generated closed subsets (`spectrality_of_star_in_terms_of_finitely_generated_subsets`)
   and four-way equivalence (`equivalent_conditions_on_spectrality`) including patch continuity of
   `⋆ : X^cons × X^cons → X^cons`.
5. Well-quasi-order criteria (`wellQuasiOrderedLE_iff_exists_lt_le`,
   `well_quasi_order_implies_spectrality`, `hoarePreorder`, `wellQuasiOrdered_hoarePreorder`,
   `wellQuasiOrderedLE_finitelyGeneratedClosed`,
   `isSpectralMap_inducedMap_of_orderCompatible_wellQuasiOrdered`).
6. Equivalence of separate and joint spectrality when `(X, ⋆)` is a semilattice
   (`separate_spectrality_implies_joint_for_semilattices`), via Lawson's theorem on compact
   Hausdorff semitopological semilattices.

## Main declarations

- `Papers.«arxiv-2607.25674».the_form_of_the_inverse_image_of_closed_subbasic_set`
- `Papers.«arxiv-2607.25674».the_inverse_image_of_subbasic_closed_set_open_in_patch_topology`
- `Papers.«arxiv-2607.25674».semigroupClosedSpaceOfMultiplicative`
- `Papers.«arxiv-2607.25674».criterion_for_joint_spectrality`
- `Papers.«arxiv-2607.25674».not_isSpectralMap_inducedMap_intAddMax`
- `Papers.«arxiv-2607.25674».criterion_for_separate_spectrality`
- `Papers.«arxiv-2607.25674».spectrality_of_star_implies_spectrality_of_all_translations`
- `Papers.«arxiv-2607.25674».spectrality_of_star_in_terms_of_finitely_generated_subsets`
- `Papers.«arxiv-2607.25674».equivalent_conditions_on_spectrality`
- `Papers.«arxiv-2607.25674».well_quasi_order_implies_spectrality`
- `Papers.«arxiv-2607.25674».wellQuasiOrderedLE_finitelyGeneratedClosed`
- `Papers.«arxiv-2607.25674».isSpectralMap_inducedMap_of_orderCompatible_wellQuasiOrdered`
- `Papers.«arxiv-2607.25674».separate_spectrality_implies_joint_for_semilattices`

## Source correspondence

- `main.tex` (`arXiv:2607.25674v2`), Section 4.1
  (`main.tex:254-426`):
  - Proposition 4.2 (`\label{the_inverse_image_of_subbasic_closed_set_open_in_patch_topology}`,
    `\label{the_form_of_the_inverse_image_of_closed_subbasic_set}`, `main.tex:259-282`):
    `the_form_of_the_inverse_image_of_closed_subbasic_set`,
    `the_inverse_image_of_subbasic_closed_set_open_in_patch_topology`,
    `inducedOp_assoc_of_isMultiplicativeClosure`, `semigroupClosedSpaceOfMultiplicative`.
  - Proposition 4.3 (`\label{criterion_for_joint_spectrality}`, `main.tex:284-298`):
    `criterion_for_joint_spectrality`.
  - Example 4.4 (`main.tex:301-314`): `IntAddMax`, `not_isSpectralMap_inducedMap_intAddMax`.
  - Proposition 4.5 (`\label{criterion_for_separate_spectrality}`, `main.tex:318-325`):
    `criterion_for_separate_spectrality`, `criterion_for_left_translation_spectrality`.
  - Corollary 4.6 (`\label{spectrality_of_star_implies_spectrality_of_all_translations}`,
    `main.tex:328-333`): `spectrality_of_star_implies_spectrality_of_all_translations`.
  - Proposition 4.8 (`\label{spectrality_of_star_in_terms_of_finitely_generated_subsets}`,
    `\label{criterion_for_fin}`, `main.tex:342-358`):
    `spectrality_of_star_in_terms_of_finitely_generated_subsets`.
  - Corollary 4.9 (`\label{equivalent_conditions_on_spectrality}`, `main.tex:360-381`):
    `equivalent_conditions_on_spectrality`.
  - Definition 4.10 & Proposition 4.11 (`\label{well_quasi_order_implies_spectrality}`,
    `main.tex:382-400`): `wellQuasiOrderedLE_iff_exists_lt_le`,
    `well_quasi_order_implies_spectrality`.
  - Proposition 4.13 (`main.tex:404-409`): `hoarePreorder`, `wellQuasiOrdered_hoarePreorder`,
    `wellQuasiOrderedLE_finitelyGeneratedClosed`.
  - Corollary 4.14 (`main.tex:410-412`):
    `isSpectralMap_inducedMap_of_orderCompatible_wellQuasiOrdered`.
  - Proposition 4.15 (`\label{separate_spectrality_implies_joint_for_semilattices}`,
    `main.tex:414-426`): `separate_spectrality_implies_joint_for_semilattices`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25674

open Set Filter Topology TopologicalSpace
open scoped Pointwise

/-! ### Preimage of `V_X(F)` and associativity under multiplicativity -/

private lemma exists_finset_factors_of_subset_mul {S : Type*} [Mul S] {A B : Set S}
    {K : Finset S} (hK : (K : Set S) ⊆ A * B) :
    ∃ G H : Finset S, (G : Set S) ⊆ A ∧ (H : Set S) ⊆ B ∧
      (K : Set S) ⊆ (G : Set S) * (H : Set S) := by
  classical
  have hmem : ∀ k : K, ∃ a ∈ A, ∃ b ∈ B, a * b = k.1 := fun k ↦ Set.mem_mul.1 (hK k.2)
  choose a haA b hbB hab using hmem
  refine ⟨K.attach.image a, K.attach.image b, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact haA k
  · intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    exact hbB k
  · intro z hz
    refine Set.mem_mul.2 ⟨a ⟨z, hz⟩, ?_, b ⟨z, hz⟩, ?_, hab ⟨z, hz⟩⟩
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_attach _ _))
    · exact Finset.mem_coe.2 (Finset.mem_image_of_mem b (Finset.mem_attach _ _))

/-- For an algebraic closure operator `c` and any finite `F ⊆ S`, `⋆⁻¹(V_X(F))` is the union of
`V_X(G) × V_X(H)` over all finite `G, H ⊆ S` with `F ⊆ c(G * H)`. -/
theorem the_form_of_the_inverse_image_of_closed_subbasic_set {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c) (F : Finset S) :
    inducedMap c ⁻¹' subbasicClosed c (F : Set S) =
      ⋃ (G : Finset S) (H : Finset S) (_ : (F : Set S) ⊆ c ((G : Set S) * (H : Set S))),
        subbasicClosed c (G : Set S) ×ˢ subbasicClosed c (H : Set S) := by
  ext ⟨A, B⟩
  simp only [Set.mem_preimage, inducedMap_apply, mem_subbasicClosed_iff, carrier_inducedOp,
    Set.mem_iUnion, Set.mem_prod]
  constructor
  · intro hFAB
    obtain ⟨K, hKAB, hFK⟩ := hc.finset_subset_closure_iff.1 hFAB
    obtain ⟨G, H, hGA, hHB, hKGH⟩ := exists_finset_factors_of_subset_mul hKAB
    exact ⟨G, H, hFK.trans (c.monotone hKGH), hGA, hHB⟩
  · rintro ⟨G, H, hFGH, hGA, hHB⟩
    exact hFGH.trans (c.monotone (Set.mul_subset_mul hGA hHB))

private lemma isOpen_constructibleTopology_subbasicClosed {S : Type*}
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c) (G : Finset S) :
    IsOpen[constructibleTopology (ClosedSpace c)] (subbasicClosed c (G : Set S)) := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  have hopen : IsOpen
      (WithTopology.ofTopology ⁻¹' subbasicClosed c (G : Set S) :
        Set (WithConstructibleTopology (ClosedSpace c))) := by
    rw [← compl_subbasicOpen, Set.preimage_compl]
    exact ((quasi_compactness_of_subbasic_opens hc G).isClopen_preimage_ofTopology_of_isOpen
      (isOpen_subbasicOpen c (G : Set S))).compl.isOpen
  exact WithConstructibleTopology.isOpen_iff.1 hopen

/-- For an algebraic closure operator `c` and any finite `F ⊆ S`, `⋆⁻¹(V_X(F))` is open in the
patch topology on `ClosedSpace c × ClosedSpace c`. -/
theorem the_inverse_image_of_subbasic_closed_set_open_in_patch_topology {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c) (F : Finset S) :
    IsOpen[constructibleTopology (ClosedSpace c × ClosedSpace c)]
      (inducedMap c ⁻¹' subbasicClosed c (F : Set S)) := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  rw [constructibleTopology_prod, the_form_of_the_inverse_image_of_closed_subbasic_set hc F]
  let tProd : TopologicalSpace (ClosedSpace c × ClosedSpace c) :=
    @instTopologicalSpaceProd (ClosedSpace c) (ClosedSpace c)
      (constructibleTopology (ClosedSpace c)) (constructibleTopology (ClosedSpace c))
  refine @isOpen_iUnion _ _ tProd _ fun G ↦ @isOpen_iUnion _ _ tProd _ fun H ↦
    @isOpen_iUnion _ _ tProd _ fun _ ↦ ?_
  exact @IsOpen.prod _ _ (constructibleTopology (ClosedSpace c))
    (constructibleTopology (ClosedSpace c)) _ _
    (isOpen_constructibleTopology_subbasicClosed hc G)
    (isOpen_constructibleTopology_subbasicClosed hc H)

/-- If `c` is a multiplicative closure operator on a semigroup `S`, then `inducedOp c` is
associative on `ClosedSpace c`. -/
theorem inducedOp_assoc_of_isMultiplicativeClosure {S : Type*} [Semigroup S]
    {c : ClosureOperator (Set S)} (hmul : IsMultiplicativeClosure c)
    (A B C : ClosedSpace c) :
    inducedOp c (inducedOp c A B) C = inducedOp c A (inducedOp c B C) := by
  apply ClosedSpace.ext
  calc
    c (c (A.carrier * B.carrier) * C.carrier)
      = c (c (A.carrier * B.carrier) * c C.carrier) := by rw [C.closure_carrier]
    _ = c ((A.carrier * B.carrier) * C.carrier) := (hmul _ _).symm
    _ = c (A.carrier * (B.carrier * C.carrier)) := by rw [mul_assoc]
    _ = c (c A.carrier * c (B.carrier * C.carrier)) := hmul _ _
    _ = c (A.carrier * c (B.carrier * C.carrier)) := by rw [A.closure_carrier]

/-- Semigroup structure `(ClosedSpace c, ⋆)` when `c` is multiplicative. -/
@[instance_reducible]
def semigroupClosedSpaceOfMultiplicative {S : Type*} [Semigroup S]
    {c : ClosureOperator (Set S)} (hmul : IsMultiplicativeClosure c) :
    Semigroup (ClosedSpace c) where
  mul := inducedOp c
  mul_assoc := inducedOp_assoc_of_isMultiplicativeClosure hmul

/-! ### Joint spectrality criterion and counterexample on `ℤ` -/

private lemma isCompact_biInter_finset_of_isOpen {Y α : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (s : Finset α) (U : α → Set Y)
    (hopen : ∀ a ∈ s, IsOpen (U a)) (hcomp : ∀ a ∈ s, IsCompact (U a)) :
    IsCompact (⋂ a ∈ s, U a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isCompact_univ : IsCompact (Set.univ : Set Y))
  | insert q Q _ ih =>
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
    have hq_open : IsOpen (U q) := hopen q (Finset.mem_insert_self q Q)
    have hq_comp : IsCompact (U q) := hcomp q (Finset.mem_insert_self q Q)
    have hQ_open : IsOpen (⋂ a ∈ Q, U a) :=
      isOpen_biInter_finset fun a ha ↦ hopen a (Finset.mem_insert_of_mem ha)
    have hQ_comp : IsCompact (⋂ a ∈ Q, U a) :=
      ih (fun a ha ↦ hopen a (Finset.mem_insert_of_mem ha))
        (fun a ha ↦ hcomp a (Finset.mem_insert_of_mem ha))
    exact QuasiSeparatedSpace.inter_isCompact _ _ hq_open hq_comp hQ_open hQ_comp

/-- Sufficient condition for a map into `ClosedSpace c` to be spectral: preimages of all subbasic
opens `D_X(F)` (`F` finite) are open and quasi-compact. -/
theorem isSpectralMap_to_closedSpace_of_forall_finset {Y S : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [QuasiSeparatedSpace Y] {c : ClosureOperator (Set S)}
    {g : Y → ClosedSpace c}
    (hF : ∀ F : Finset S,
      IsOpen (g ⁻¹' subbasicOpen c (F : Set S)) ∧
        IsCompact (g ⁻¹' subbasicOpen c (F : Set S))) :
    IsSpectralMap g := by
  have hb := isTopologicalBasis_of_subbasis (eq_generateFrom_subbasicOpen c)
  have hcont : Continuous g := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨U, hUB, hyU, hUW⟩ := hb.isOpen_iff.1 hW (g y) hy
    refine ⟨g ⁻¹' U, Set.preimage_mono hUW, ?_, hyU⟩
    obtain ⟨f, ⟨hffin, hfsub⟩, rfl⟩ := hUB
    rw [Set.preimage_sInter]
    exact hffin.isOpen_biInter fun V hVf ↦ by
      obtain ⟨F, rfl⟩ := hfsub hVf
      exact (hF F).1
  refine TauCeti.isSpectralMap_of_isTopologicalBasis hb hcont ?_
  rintro _ ⟨f, ⟨hffin, hfsub⟩, rfl⟩
  let f₀ := hffin.toFinset
  have heq : g ⁻¹' ⋂₀ f = ⋂ V ∈ f₀, g ⁻¹' V := by
    ext y
    simp [f₀]
  rw [heq]
  exact isCompact_biInter_finset_of_isOpen f₀ (fun V ↦ g ⁻¹' V)
    (fun V hV ↦ by
      obtain ⟨F, rfl⟩ := hfsub (hffin.mem_toFinset.1 hV)
      exact (hF F).1)
    (fun V hV ↦ by
      obtain ⟨F, rfl⟩ := hfsub (hffin.mem_toFinset.1 hV)
      exact (hF F).2)

private lemma isSpectralMap_to_closedSpace_iff {Y S : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [QuasiSeparatedSpace Y] {c : ClosureOperator (Set S)}
    (hc : IsAlgebraicClosure c) {g : Y → ClosedSpace c} :
    IsSpectralMap g ↔ ∀ F : Finset S,
      IsOpen (g ⁻¹' subbasicOpen c (F : Set S)) ∧
        IsCompact (g ⁻¹' subbasicOpen c (F : Set S)) := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  exact ⟨fun hg F ↦ ⟨(isOpen_subbasicOpen c (F : Set S)).preimage hg.continuous,
    (quasi_compactness_of_subbasic_opens hc F).preimage_of_isOpen hg
      (isOpen_subbasicOpen c (F : Set S))⟩,
    isSpectralMap_to_closedSpace_of_forall_finset⟩

private lemma isCompact_preimage_subbasicClosed_withConstructible {Y S : Type*}
    [TopologicalSpace Y] [SpectralSpace Y] {c : ClosureOperator (Set S)}
    {g : Y → ClosedSpace c} {F : Finset S}
    (hUo : IsOpen (g ⁻¹' subbasicOpen c (F : Set S)))
    (hUc : IsCompact (g ⁻¹' subbasicOpen c (F : Set S))) :
    IsCompact
      (WithTopology.ofTopology ⁻¹' (g ⁻¹' subbasicClosed c (F : Set S)) :
        Set (WithConstructibleTopology Y)) := by
  have hcl : IsClosed
      (WithTopology.ofTopology ⁻¹' (g ⁻¹' subbasicClosed c (F : Set S)) :
        Set (WithConstructibleTopology Y)) := by
    rw [← compl_subbasicOpen, Set.preimage_compl, Set.preimage_compl]
    exact (hUc.isClopen_preimage_ofTopology_of_isOpen hUo).compl.isClosed
  exact hcl.isCompact

/-- For an algebraic closure operator `c`, `⋆ : X × X → X` is spectral if and only if for every
finite `F ⊆ S` there exists a finite family `P` of pairs `(G_i, H_i)` of finite subsets of `S`
such that `F ⊆ A ⋆ B ↔ ∃ (G_i, H_i) ∈ P, G_i ⊆ A ∧ H_i ⊆ B` for all `A, B ∈ X`. -/
theorem criterion_for_joint_spectrality {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c) :
    IsSpectralMap (inducedMap c) ↔
      ∀ F : Finset S, ∃ P : Finset (Finset S × Finset S), ∀ A B : ClosedSpace c,
        (F : Set S) ⊆ (inducedOp c A B).carrier ↔
          ∃ p ∈ P, (p.1 : Set S) ⊆ A.carrier ∧ (p.2 : Set S) ⊆ B.carrier := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  have _ : SpectralSpace (ClosedSpace c × ClosedSpace c) := spectralSpace_prod _ _
  rw [isSpectralMap_to_closedSpace_iff hc]
  constructor
  · intro hF F
    obtain ⟨hUo, hUc⟩ := hF F
    let Vcons : Set (WithConstructibleTopology (ClosedSpace c × ClosedSpace c)) :=
      WithTopology.ofTopology ⁻¹' (inducedMap c ⁻¹' subbasicClosed c (F : Set S))
    have hVcomp : IsCompact Vcons := isCompact_preimage_subbasicClosed_withConstructible hUo hUc
    let Idx := {p : Finset S × Finset S //
      (F : Set S) ⊆ c ((p.1 : Set S) * (p.2 : Set S))}
    have heq : inducedMap c ⁻¹' subbasicClosed c (F : Set S) =
        ⋃ i : Idx, subbasicClosed c (i.1.1 : Set S) ×ˢ subbasicClosed c (i.1.2 : Set S) := by
      rw [the_form_of_the_inverse_image_of_closed_subbasic_set hc F]
      ext q
      simp [Idx]
    have hopen_i : ∀ i : Idx,
        IsOpen (WithTopology.ofTopology ⁻¹'
          (subbasicClosed c (i.1.1 : Set S) ×ˢ subbasicClosed c (i.1.2 : Set S)) :
          Set (WithConstructibleTopology (ClosedSpace c × ClosedSpace c))) := by
      intro i
      rw [WithConstructibleTopology.isOpen_iff]
      change IsOpen[constructibleTopology (ClosedSpace c × ClosedSpace c)]
        (subbasicClosed c (i.1.1 : Set S) ×ˢ subbasicClosed c (i.1.2 : Set S))
      rw [constructibleTopology_prod]
      exact @IsOpen.prod _ _ (constructibleTopology (ClosedSpace c))
        (constructibleTopology (ClosedSpace c)) _ _
        (isOpen_constructibleTopology_subbasicClosed hc i.1.1)
        (isOpen_constructibleTopology_subbasicClosed hc i.1.2)
    obtain ⟨J, hJ⟩ := hVcomp.elim_finite_subcover
      (fun i : Idx ↦ WithTopology.ofTopology ⁻¹'
        (subbasicClosed c (i.1.1 : Set S) ×ˢ subbasicClosed c (i.1.2 : Set S)))
      hopen_i (by rw [← Set.preimage_iUnion, ← heq])
    classical
    refine ⟨J.image Subtype.val, fun A B ↦ ?_⟩
    constructor
    · intro hFAB
      have hmem : WithTopology.toTopology (constructibleTopology _) (A, B) ∈ Vcons := hFAB
      obtain ⟨i, hiJ, hiAB⟩ := Set.mem_iUnion₂.1 (hJ hmem)
      exact ⟨i.1, Finset.mem_image_of_mem Subtype.val hiJ, hiAB.1, hiAB.2⟩
    · rintro ⟨p, hpP, hpA, hpB⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hpP
      exact i.2.trans (c.monotone (Set.mul_subset_mul hpA hpB))
  · intro hcrit F
    obtain ⟨P, hP⟩ := hcrit F
    have heq : inducedMap c ⁻¹' subbasicOpen c (F : Set S) =
        ⋂ p ∈ P, ((subbasicOpen c (p.1 : Set S) ×ˢ Set.univ) ∪
          (Set.univ ×ˢ subbasicOpen c (p.2 : Set S))) := by
      ext ⟨A, B⟩
      simp only [Set.mem_preimage, inducedMap_apply, mem_subbasicOpen_iff, hP A B,
        Set.mem_iInter, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and]
      constructor
      · intro h p hp
        by_cases h1 : (p.1 : Set S) ⊆ A.carrier
        · exact Or.inr fun h2 ↦ h ⟨p, hp, h1, h2⟩
        · exact Or.inl h1
      · rintro h ⟨p, hp, h1, h2⟩
        exact (h p hp).elim (fun hn1 ↦ hn1 h1) (fun hn2 ↦ hn2 h2)
    rw [heq]
    have hterm : ∀ p : Finset S × Finset S,
        IsOpen ((subbasicOpen c (p.1 : Set S) ×ˢ (Set.univ : Set (ClosedSpace c))) ∪
          (Set.univ ×ˢ subbasicOpen c (p.2 : Set S))) ∧
        IsCompact ((subbasicOpen c (p.1 : Set S) ×ˢ (Set.univ : Set (ClosedSpace c))) ∪
          (Set.univ ×ˢ subbasicOpen c (p.2 : Set S))) := by
      intro p
      refine ⟨((isOpen_subbasicOpen c _).prod isOpen_univ).union
        (isOpen_univ.prod (isOpen_subbasicOpen c _)),
        ((quasi_compactness_of_subbasic_opens hc p.1).prod isCompact_univ).union
        (isCompact_univ.prod (quasi_compactness_of_subbasic_opens hc p.2))⟩
    exact ⟨isOpen_biInter_finset fun p _ ↦ (hterm p).1,
      isCompact_biInter_finset_of_isOpen P _ (fun p _ ↦ (hterm p).1) (fun p _ ↦ (hterm p).2)⟩

/-- The identity closure operator on `Set S` is algebraic. -/
theorem isAlgebraicClosure_id (S : Type*) :
    IsAlgebraicClosure (ClosureOperator.id (Set S)) := by
  intro A
  ext x
  simp only [ClosureOperator.id_apply, Set.mem_iUnion, Finset.mem_coe]
  exact ⟨fun hx ↦ ⟨{x}, by simpa using hx, Finset.mem_singleton_self x⟩,
    by rintro ⟨F, hFA, hxF⟩; exact hFA hxF⟩

/-- The integers `ℤ` equipped with `x * y := x + y` and `x ⊔ y := max(x, y)`. -/
@[ext]
structure IntAddMax where
  /-- Underlying integer value. -/
  val : ℤ
  deriving DecidableEq

namespace IntAddMax

instance instSemigroup : Semigroup IntAddMax where
  mul x y := ⟨x.val + y.val⟩
  mul_assoc x y z := IntAddMax.ext (add_assoc x.val y.val z.val)

instance instSemilatticeSup : SemilatticeSup IntAddMax where
  sup x y := ⟨max x.val y.val⟩
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := IntAddMax.ext (le_antisymm h1 h2)
  le_sup_left x y := le_max_left x.val y.val
  le_sup_right x y := le_max_right x.val y.val
  sup_le _ _ _ := max_le

instance instIsSemilatticeOrderedSemigroup : IsSemilatticeOrderedSemigroup IntAddMax where
  nonempty := ⟨⟨0⟩⟩
  mul_sup x y z := IntAddMax.ext (add_max x.val y.val z.val)
  sup_mul x y z := IntAddMax.ext (max_add x.val y.val z.val)

end IntAddMax

/-- On `IntAddMax` (`ℤ` with `+` and `max`) equipped with the identity closure operator, the
induced operation `⋆ : P(ℤ) × P(ℤ) → P(ℤ)` is not spectral. -/
theorem not_isSpectralMap_inducedMap_intAddMax :
    ¬ IsSpectralMap (inducedMap (ClosureOperator.id (Set IntAddMax))) := by
  rw [criterion_for_joint_spectrality (isAlgebraicClosure_id IntAddMax)]
  intro hall
  obtain ⟨P, hP⟩ := hall ({⟨0⟩} : Finset IntAddMax)
  let negImg : Finset IntAddMax → Finset IntAddMax := fun H ↦ H.image fun h ↦ ⟨-h.val⟩
  let K : Finset IntAddMax := P.biUnion fun p ↦ p.1 ∪ negImg p.2
  let mVal : ℤ := if hK : K.Nonempty then
      (K.image IntAddMax.val).sup' (hK.image IntAddMax.val) id + 1
    else 0
  let m : IntAddMax := ⟨mVal⟩
  have hm_not_K : m ∉ K := by
    by_cases hK : K.Nonempty
    · intro hmK
      have hle := Finset.le_sup' (f := id)
        (Finset.mem_image_of_mem IntAddMax.val hmK)
      change mVal ≤ (K.image IntAddMax.val).sup' (hK.image IntAddMax.val) id at hle
      simp only [mVal, hK, ↓reduceDIte] at hle
      omega
    · intro hmK
      exact hK ⟨m, hmK⟩
  let A : ClosedSpace (ClosureOperator.id (Set IntAddMax)) := ⟨⟨{m}⟩, trivial⟩
  let B : ClosedSpace (ClosureOperator.id (Set IntAddMax)) := ⟨⟨{⟨-mVal⟩}⟩, trivial⟩
  have h0AB : (({⟨0⟩} : Finset IntAddMax) : Set IntAddMax) ⊆
      (inducedOp (ClosureOperator.id (Set IntAddMax)) A B).carrier := by
    rw [Finset.coe_singleton, Set.singleton_subset_iff]
    exact Set.mem_mul.2 ⟨m, Set.mem_singleton m, ⟨-mVal⟩, Set.mem_singleton _,
      IntAddMax.ext (add_neg_cancel mVal)⟩
  obtain ⟨p, hpP, hpA, hpB⟩ := (hP A B).1 h0AB
  by_cases hp1 : p.1.Nonempty
  · obtain ⟨x, hx⟩ := hp1
    have hxm : x = m := Set.mem_singleton_iff.1 (hpA hx)
    subst hxm
    exact hm_not_K (Finset.mem_biUnion.2 ⟨p, hpP, Finset.mem_union_left _ hx⟩)
  · by_cases hp2 : p.2.Nonempty
    · obtain ⟨y, hy⟩ := hp2
      have hym : y = ⟨-mVal⟩ := Set.mem_singleton_iff.1 (hpB hy)
      have hm_in : m ∈ negImg p.2 := by
        refine Finset.mem_image.2 ⟨y, hy, ?_⟩
        rw [hym]
        exact IntAddMax.ext (neg_neg mVal)
      exact hm_not_K (Finset.mem_biUnion.2 ⟨p, hpP, Finset.mem_union_right _ hm_in⟩)
    · have hp1e : (p.1 : Set IntAddMax) = ∅ := by
        simpa using Finset.not_nonempty_iff_eq_empty.1 hp1
      have hp2e : (p.2 : Set IntAddMax) = ∅ := by
        simpa using Finset.not_nonempty_iff_eq_empty.1 hp2
      let E0 : ClosedSpace (ClosureOperator.id (Set IntAddMax)) := ⟨⟨∅⟩, trivial⟩
      have hfalse := (hP E0 E0).2 ⟨p, hpP, by simp [hp1e, E0], by simp [hp2e, E0]⟩
      have h0mem : (⟨0⟩ : IntAddMax) ∈ (∅ : Set IntAddMax) * ∅ :=
        hfalse (Finset.mem_coe.2 (Finset.mem_singleton_self (⟨0⟩ : IntAddMax)))
      simp at h0mem

/-! ### Separate spectrality of translations -/

/-- For an algebraic closure operator `c` and `B ∈ X`, `R_B : X → X` is spectral if and only if
for every finite `F ⊆ S` there exists a finite family `𝒢` of finite subsets of `S` such that
`F ⊆ A ⋆ B ↔ ∃ G ∈ 𝒢, G ⊆ A` for all `A ∈ X`. -/
theorem criterion_for_separate_spectrality {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c) (B : ClosedSpace c) :
    IsSpectralMap (rightTrans c B) ↔
      ∀ F : Finset S, ∃ 𝒢 : Finset (Finset S), ∀ A : ClosedSpace c,
        (F : Set S) ⊆ (inducedOp c A B).carrier ↔
          ∃ G ∈ 𝒢, (G : Set S) ⊆ A.carrier := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  rw [isSpectralMap_to_closedSpace_iff hc]
  constructor
  · intro hF F
    obtain ⟨hUo, hUc⟩ := hF F
    let Vcons : Set (WithConstructibleTopology (ClosedSpace c)) :=
      WithTopology.ofTopology ⁻¹' (rightTrans c B ⁻¹' subbasicClosed c (F : Set S))
    have hVcomp : IsCompact Vcons := isCompact_preimage_subbasicClosed_withConstructible hUo hUc
    let Idx := {G : Finset S // (F : Set S) ⊆ c ((G : Set S) * B.carrier)}
    have heq : rightTrans c B ⁻¹' subbasicClosed c (F : Set S) =
        ⋃ i : Idx, subbasicClosed c (i.1 : Set S) := by
      ext A
      simp only [Set.mem_preimage, rightTrans_apply, mem_subbasicClosed_iff, carrier_inducedOp,
        Set.mem_iUnion, Idx, Subtype.exists]
      constructor
      · intro hFAB
        obtain ⟨K, hKAB, hFK⟩ := hc.finset_subset_closure_iff.1 hFAB
        obtain ⟨G, H, hGA, hHB, hKGH⟩ := exists_finset_factors_of_subset_mul hKAB
        refine ⟨G, hFK.trans (c.monotone (hKGH.trans
          (Set.mul_subset_mul Set.Subset.rfl hHB))), hGA⟩
      · rintro ⟨G, hFG, hGA⟩
        exact hFG.trans (c.monotone (Set.mul_subset_mul hGA Set.Subset.rfl))
    have hopen_i : ∀ i : Idx,
        IsOpen (WithTopology.ofTopology ⁻¹' subbasicClosed c (i.1 : Set S) :
          Set (WithConstructibleTopology (ClosedSpace c))) := fun i ↦ by
      rw [← compl_subbasicOpen, Set.preimage_compl]
      exact ((quasi_compactness_of_subbasic_opens hc i.1).isClopen_preimage_ofTopology_of_isOpen
        (isOpen_subbasicOpen c _)).compl.isOpen
    obtain ⟨J, hJ⟩ := hVcomp.elim_finite_subcover
      (fun i : Idx ↦ WithTopology.ofTopology ⁻¹' subbasicClosed c (i.1 : Set S))
      hopen_i (by rw [← Set.preimage_iUnion, ← heq])
    classical
    refine ⟨J.image Subtype.val, fun A ↦ ?_⟩
    constructor
    · intro hFAB
      have hmem : WithTopology.toTopology (constructibleTopology _) A ∈ Vcons := hFAB
      obtain ⟨i, hiJ, hiA⟩ := Set.mem_iUnion₂.1 (hJ hmem)
      exact ⟨i.1, Finset.mem_image_of_mem Subtype.val hiJ, hiA⟩
    · rintro ⟨G, hG, hGA⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hG
      exact i.2.trans (c.monotone (Set.mul_subset_mul hGA Set.Subset.rfl))
  · intro hcrit F
    obtain ⟨𝒢, h𝒢⟩ := hcrit F
    have heq : rightTrans c B ⁻¹' subbasicOpen c (F : Set S) =
        ⋂ G ∈ 𝒢, subbasicOpen c (G : Set S) := by
      ext A
      simp only [Set.mem_preimage, rightTrans_apply, mem_subbasicOpen_iff, h𝒢 A,
        Set.mem_iInter]
      push Not
      rfl
    rw [heq]
    exact ⟨isOpen_biInter_finset fun G _ ↦ isOpen_subbasicOpen c (G : Set S),
      isCompact_biInter_finset_of_isOpen 𝒢 _ (fun G _ ↦ isOpen_subbasicOpen c _)
        (fun G _ ↦ quasi_compactness_of_subbasic_opens hc G)⟩

/-- Finite-subset criterion for spectrality of a left translation `L_A : X → X`. -/
theorem criterion_for_left_translation_spectrality {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c) (A : ClosedSpace c) :
    IsSpectralMap (leftTrans c A) ↔
      ∀ F : Finset S, ∃ ℋ : Finset (Finset S), ∀ B : ClosedSpace c,
        (F : Set S) ⊆ (inducedOp c A B).carrier ↔
          ∃ H ∈ ℋ, (H : Set S) ⊆ B.carrier := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  rw [isSpectralMap_to_closedSpace_iff hc]
  constructor
  · intro hF F
    obtain ⟨hUo, hUc⟩ := hF F
    let Vcons : Set (WithConstructibleTopology (ClosedSpace c)) :=
      WithTopology.ofTopology ⁻¹' (leftTrans c A ⁻¹' subbasicClosed c (F : Set S))
    have hVcomp : IsCompact Vcons := isCompact_preimage_subbasicClosed_withConstructible hUo hUc
    let Idx := {H : Finset S // (F : Set S) ⊆ c (A.carrier * (H : Set S))}
    have heq : leftTrans c A ⁻¹' subbasicClosed c (F : Set S) =
        ⋃ i : Idx, subbasicClosed c (i.1 : Set S) := by
      ext B
      simp only [Set.mem_preimage, leftTrans_apply, mem_subbasicClosed_iff, carrier_inducedOp,
        Set.mem_iUnion, Idx, Subtype.exists]
      constructor
      · intro hFAB
        obtain ⟨K, hKAB, hFK⟩ := hc.finset_subset_closure_iff.1 hFAB
        obtain ⟨G, H, hGA, hHB, hKGH⟩ := exists_finset_factors_of_subset_mul hKAB
        refine ⟨H, hFK.trans (c.monotone (hKGH.trans
          (Set.mul_subset_mul hGA Set.Subset.rfl))), hHB⟩
      · rintro ⟨H, hFH, hHB⟩
        exact hFH.trans (c.monotone (Set.mul_subset_mul Set.Subset.rfl hHB))
    have hopen_i : ∀ i : Idx,
        IsOpen (WithTopology.ofTopology ⁻¹' subbasicClosed c (i.1 : Set S) :
          Set (WithConstructibleTopology (ClosedSpace c))) := fun i ↦ by
      rw [← compl_subbasicOpen, Set.preimage_compl]
      exact ((quasi_compactness_of_subbasic_opens hc i.1).isClopen_preimage_ofTopology_of_isOpen
        (isOpen_subbasicOpen c _)).compl.isOpen
    obtain ⟨J, hJ⟩ := hVcomp.elim_finite_subcover
      (fun i : Idx ↦ WithTopology.ofTopology ⁻¹' subbasicClosed c (i.1 : Set S))
      hopen_i (by rw [← Set.preimage_iUnion, ← heq])
    classical
    refine ⟨J.image Subtype.val, fun B ↦ ?_⟩
    constructor
    · intro hFAB
      have hmem : WithTopology.toTopology (constructibleTopology _) B ∈ Vcons := hFAB
      obtain ⟨i, hiJ, hiB⟩ := Set.mem_iUnion₂.1 (hJ hmem)
      exact ⟨i.1, Finset.mem_image_of_mem Subtype.val hiJ, hiB⟩
    · rintro ⟨H, hH, hHB⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hH
      exact i.2.trans (c.monotone (Set.mul_subset_mul Set.Subset.rfl hHB))
  · intro hcrit F
    obtain ⟨ℋ, hℋ⟩ := hcrit F
    have heq : leftTrans c A ⁻¹' subbasicOpen c (F : Set S) =
        ⋂ H ∈ ℋ, subbasicOpen c (H : Set S) := by
      ext B
      simp only [Set.mem_preimage, leftTrans_apply, mem_subbasicOpen_iff, hℋ B,
        Set.mem_iInter]
      push Not
      rfl
    rw [heq]
    exact ⟨isOpen_biInter_finset fun H _ ↦ isOpen_subbasicOpen c (H : Set S),
      isCompact_biInter_finset_of_isOpen ℋ _ (fun H _ ↦ isOpen_subbasicOpen c _)
        (fun H _ ↦ quasi_compactness_of_subbasic_opens hc H)⟩

/-- If `⋆ : X × X → X` is spectral, then all left translations `L_A` and right translations `R_B`
are spectral. -/
theorem spectrality_of_star_implies_spectrality_of_all_translations {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c)
    (hstar : IsSpectralMap (inducedMap c)) :
    (∀ A : ClosedSpace c, IsSpectralMap (leftTrans c A)) ∧
      (∀ B : ClosedSpace c, IsSpectralMap (rightTrans c B)) := by
  classical
  have hcrit := (criterion_for_joint_spectrality hc).1 hstar
  refine ⟨fun A ↦ ?_, fun B ↦ ?_⟩
  · rw [criterion_for_left_translation_spectrality hc A]
    intro F
    obtain ⟨P, hP⟩ := hcrit F
    refine ⟨(P.filter fun p ↦ (p.1 : Set S) ⊆ A.carrier).image Prod.snd, fun B ↦ ?_⟩
    rw [hP A B]
    constructor
    · rintro ⟨p, hpP, hpA, hpB⟩
      exact ⟨p.2, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpP, hpA⟩, rfl⟩, hpB⟩
    · rintro ⟨H, hH, hHB⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hpP, hpA⟩ := Finset.mem_filter.1 hp
      exact ⟨p, hpP, hpA, hHB⟩
  · rw [criterion_for_separate_spectrality hc B]
    intro F
    obtain ⟨P, hP⟩ := hcrit F
    refine ⟨(P.filter fun p ↦ (p.2 : Set S) ⊆ B.carrier).image Prod.fst, fun A ↦ ?_⟩
    rw [hP A B]
    constructor
    · rintro ⟨p, hpP, hpA, hpB⟩
      exact ⟨p.1, Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨hpP, hpB⟩, rfl⟩, hpA⟩
    · rintro ⟨G, hG, hGA⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hG
      obtain ⟨hpP, hpB⟩ := Finset.mem_filter.1 hp
      exact ⟨p, hpP, hGA, hpB⟩

/-! ### Finitely generated closed sets criterion and four-way equivalence -/

/-- For an algebraic closure operator `c`, `⋆ : X × X → X` is spectral if and only if for every
finite `F ⊆ S` there exists a finite family of pairs `(G_i, H_i) ∈ X_fin × X_fin` such that
`F ⊆ A ⋆ B ↔ ∃ i, G_i ≤ A ∧ H_i ≤ B` for all `A, B ∈ X_fin`. -/
theorem spectrality_of_star_in_terms_of_finitely_generated_subsets {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c) :
    IsSpectralMap (inducedMap c) ↔
      ∀ F : Finset S,
        ∃ P : Finset (FinitelyGeneratedClosed c × FinitelyGeneratedClosed c),
          ∀ A B : FinitelyGeneratedClosed c,
            (F : Set S) ⊆ (inducedOp c A.1 B.1).carrier ↔
              ∃ p ∈ P, p.1 ≤ A ∧ p.2 ≤ B := by
  classical
  rw [criterion_for_joint_spectrality hc]
  constructor
  · intro hcrit F
    obtain ⟨P, hP⟩ := hcrit F
    refine ⟨P.image fun p ↦ (FinitelyGeneratedClosed.ofFinset c p.1,
      FinitelyGeneratedClosed.ofFinset c p.2), fun A B ↦ ?_⟩
    rw [hP A.1 B.1]
    constructor
    · rintro ⟨p, hpP, hpA, hpB⟩
      refine ⟨(FinitelyGeneratedClosed.ofFinset c p.1, FinitelyGeneratedClosed.ofFinset c p.2),
        Finset.mem_image_of_mem _ hpP, ?_, ?_⟩
      · exact (c.monotone hpA).trans A.1.closure_carrier.le
      · exact (c.monotone hpB).trans B.1.closure_carrier.le
    · rintro ⟨q, hqP, hqA, hqB⟩
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.1 hqP
      exact ⟨p, hpP, (c.le_closure _).trans hqA, (c.le_closure _).trans hqB⟩
  · intro hfin F
    obtain ⟨P, hP⟩ := hfin F
    have hex_gen : ∀ p : P, ∃ E K : Finset S,
        p.1.1.1.carrier = c (E : Set S) ∧ p.1.2.1.carrier = c (K : Set S) := by
      intro p
      obtain ⟨E, hE⟩ := p.1.1.2
      obtain ⟨K, hK⟩ := p.1.2.2
      exact ⟨E, K, hE, hK⟩
    choose E K hE hK using hex_gen
    refine ⟨P.attach.image fun p ↦ (E p, K p), fun A B ↦ ?_⟩
    constructor
    · intro hFAB
      obtain ⟨K₀, hK₀AB, hFK₀⟩ := hc.finset_subset_closure_iff.1 hFAB
      obtain ⟨C, D, hCA, hDB, hK₀CD⟩ := exists_finset_factors_of_subset_mul hK₀AB
      let A' : FinitelyGeneratedClosed c := FinitelyGeneratedClosed.ofFinset c C
      let B' : FinitelyGeneratedClosed c := FinitelyGeneratedClosed.ofFinset c D
      have hFA'B' : (F : Set S) ⊆ (inducedOp c A'.1 B'.1).carrier :=
        hFK₀.trans ((c.monotone hK₀CD).trans (c.monotone
          (Set.mul_subset_mul (c.le_closure _) (c.le_closure _))))
      obtain ⟨q, hqP, hqA', hqB'⟩ := (hP A' B').1 hFA'B'
      refine ⟨(E ⟨q, hqP⟩, K ⟨q, hqP⟩),
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_, ?_⟩
      · have hEA' : (E ⟨q, hqP⟩ : Set S) ⊆ A'.1.carrier :=
          (c.le_closure _).trans ((hE ⟨q, hqP⟩).symm ▸ hqA')
        exact hEA'.trans ((c.monotone hCA).trans A.closure_carrier.le)
      · have hKB' : (K ⟨q, hqP⟩ : Set S) ⊆ B'.1.carrier :=
          (c.le_closure _).trans ((hK ⟨q, hqP⟩).symm ▸ hqB')
        exact hKB'.trans ((c.monotone hDB).trans B.closure_carrier.le)
    · rintro ⟨r, hr, hrA, hrB⟩
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hr
      have hpA : p.1.1.1 ≤ A := by
        change p.1.1.1.carrier ⊆ A.carrier
        rw [hE p]
        exact (c.monotone hrA).trans A.closure_carrier.le
      have hpB : p.1.2.1 ≤ B := by
        change p.1.2.1.carrier ⊆ B.carrier
        rw [hK p]
        exact (c.monotone hrB).trans B.closure_carrier.le
      have hFp : (F : Set S) ⊆ (inducedOp c p.1.1.1 p.1.2.1).carrier :=
        (hP p.1.1 p.1.2).2 ⟨p.1, p.2, le_rfl, le_rfl⟩
      exact hFp.trans (inducedOp_mono c hpA hpB)

/-- Patch-topology map `⋆^cons : X^cons × X^cons → X^cons` induced by `inducedOp c`. -/
def inducedPatchMap {S : Type*} [Mul S] (c : ClosureOperator (Set S)) :
    WithConstructibleTopology (ClosedSpace c) × WithConstructibleTopology (ClosedSpace c) →
      WithConstructibleTopology (ClosedSpace c) :=
  fun q ↦ WithTopology.toTopology (constructibleTopology (ClosedSpace c))
    (inducedOp c (WithTopology.ofTopology q.1) (WithTopology.ofTopology q.2))

private lemma specializes_prod_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : X × Y} : (p ⤳ q) ↔ (p.1 ⤳ q.1) ∧ (p.2 ⤳ q.2) := by
  constructor
  · intro hpq
    refine ⟨specializes_iff_forall_open.2 fun U hUo hqU ↦ ?_,
      specializes_iff_forall_open.2 fun V hVo hqV ↦ ?_⟩
    · exact (specializes_iff_forall_open.1 hpq (U ×ˢ Set.univ) (hUo.prod isOpen_univ)
        ⟨hqU, Set.mem_univ _⟩).1
    · exact (specializes_iff_forall_open.1 hpq (Set.univ ×ˢ V) (isOpen_univ.prod hVo)
        ⟨Set.mem_univ _, hqV⟩).2
  · rintro ⟨h1, h2⟩
    rw [specializes_iff_forall_open]
    intro W hWo hqW
    obtain ⟨U, V, hUo, hVo, hqU, hqV, hUVW⟩ := isOpen_prod_iff.1 hWo q.1 q.2 hqW
    exact hUVW ⟨specializes_iff_forall_open.1 h1 U hUo hqU,
      specializes_iff_forall_open.1 h2 V hVo hqV⟩

/-- For an algebraic closure operator `c`, the following four conditions are equivalent:
(1) `⋆ : X × X → X` is spectral;
(2) `⋆ : X^cons × X^cons → X^cons` is continuous;
(3) finite-subset characterization on `X`;
(4) finitely-generated-closed-subset characterization on `X_fin`. -/
theorem equivalent_conditions_on_spectrality {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c) :
    List.TFAE
      [IsSpectralMap (inducedMap c),
       Continuous (inducedPatchMap c),
       ∀ F : Finset S, ∃ P : Finset (Finset S × Finset S), ∀ A B : ClosedSpace c,
         (F : Set S) ⊆ (inducedOp c A B).carrier ↔
           ∃ p ∈ P, (p.1 : Set S) ⊆ A.carrier ∧ (p.2 : Set S) ⊆ B.carrier,
       ∀ F : Finset S,
         ∃ P : Finset (FinitelyGeneratedClosed c × FinitelyGeneratedClosed c),
           ∀ A B : FinitelyGeneratedClosed c,
             (F : Set S) ⊆ (inducedOp c A.1 B.1).carrier ↔
               ∃ p ∈ P, p.1 ≤ A ∧ p.2 ≤ B] := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  have _ : SpectralSpace (ClosedSpace c × ClosedSpace c) := spectralSpace_prod _ _
  tfae_have 1 ↔ 3 := criterion_for_joint_spectrality hc
  tfae_have 1 ↔ 4 := spectrality_of_star_in_terms_of_finitely_generated_subsets hc
  tfae_have 1 → 2 := by
    intro hspec
    have hcomp_map : inducedPatchMap c =
        (WithTopology.toTopology (constructibleTopology (ClosedSpace c)) ∘
          inducedMap c ∘ WithTopology.ofTopology) ∘
        (withConstructibleTopologyProdHomeomorph (ClosedSpace c) (ClosedSpace c)).symm :=
      funext fun ⟨_, _⟩ ↦ rfl
    rw [hcomp_map]
    exact hspec.continuous_withConstructibleTopology.comp
      (withConstructibleTopologyProdHomeomorph _ _).symm.continuous
  tfae_have 2 → 1 := by
    intro hcont
    rw [isSpectralMap_to_closedSpace_iff hc]
    intro F
    have h1 : Continuous (WithTopology.toTopology (constructibleTopology (ClosedSpace c)) ∘
        inducedMap c ∘ WithTopology.ofTopology :
        WithConstructibleTopology (ClosedSpace c × ClosedSpace c) →
          WithConstructibleTopology (ClosedSpace c)) := by
      have heq_fn : (WithTopology.toTopology (constructibleTopology (ClosedSpace c)) ∘
          inducedMap c ∘ WithTopology.ofTopology :
          WithConstructibleTopology (ClosedSpace c × ClosedSpace c) →
            WithConstructibleTopology (ClosedSpace c)) =
          inducedPatchMap c ∘
            (withConstructibleTopologyProdHomeomorph (ClosedSpace c) (ClosedSpace c)) :=
        funext fun _ ↦ rfl
      rw [heq_fn]
      exact hcont.comp (withConstructibleTopologyProdHomeomorph _ _).continuous
    have hDF_clopen : IsClopen
        (WithTopology.ofTopology ⁻¹' subbasicOpen c (F : Set S) :
          Set (WithConstructibleTopology (ClosedSpace c))) :=
      (quasi_compactness_of_subbasic_opens hc F).isClopen_preimage_ofTopology_of_isOpen
        (isOpen_subbasicOpen c (F : Set S))
    have hpre_clopen : IsClopen
        (WithTopology.ofTopology ⁻¹' (inducedMap c ⁻¹' subbasicOpen c (F : Set S)) :
          Set (WithConstructibleTopology (ClosedSpace c × ClosedSpace c))) :=
      hDF_clopen.preimage h1
    have hpre_comp_cons : IsCompact
        (WithTopology.ofTopology ⁻¹' (inducedMap c ⁻¹' subbasicOpen c (F : Set S)) :
          Set (WithConstructibleTopology (ClosedSpace c × ClosedSpace c))) :=
      hpre_clopen.isClosed.isCompact
    have hpre_comp : IsCompact (inducedMap c ⁻¹' subbasicOpen c (F : Set S)) := by
      have himg := hpre_comp_cons.image
        (TauCeti.continuous_ofTopology_withConstructibleTopology
          (X := ClosedSpace c × ClosedSpace c))
      rwa [WithTopology.image_ofTopology] at himg
    have hV_closed_cons : IsClosed[constructibleTopology (ClosedSpace c × ClosedSpace c)]
        (inducedMap c ⁻¹' subbasicClosed c (F : Set S)) := by
      have hcl : IsClosed
          (WithTopology.ofTopology ⁻¹' (inducedMap c ⁻¹' subbasicClosed c (F : Set S)) :
            Set (WithConstructibleTopology (ClosedSpace c × ClosedSpace c))) := by
        rw [← compl_subbasicOpen, Set.preimage_compl, Set.preimage_compl]
        exact hpre_clopen.compl.isClosed
      exact WithConstructibleTopology.isClosed_iff.1 hcl
    have hV_spec : StableUnderSpecialization
        (inducedMap c ⁻¹' subbasicClosed c (F : Set S)) := by
      rintro ⟨A, B⟩ ⟨A', B'⟩ hsp hFAB
      rw [specializes_prod_iff, specializes_closedSpace_iff, specializes_closedSpace_iff] at hsp
      change (F : Set S) ⊆ (inducedOp c A B).carrier at hFAB
      change (F : Set S) ⊆ (inducedOp c A' B').carrier
      exact hFAB.trans (inducedOp_mono c hsp.1 hsp.2)
    have hV_closed : IsClosed (inducedMap c ⁻¹' subbasicClosed c (F : Set S)) :=
      closed_in_patch_and_stable_under_specialization_is_closed hV_closed_cons hV_spec
    have hpre_open : IsOpen (inducedMap c ⁻¹' subbasicOpen c (F : Set S)) := by
      rw [← compl_subbasicClosed, Set.preimage_compl]
      exact hV_closed.isOpen_compl
    exact ⟨hpre_open, hpre_comp⟩
  tfae_finish

/-! ### Well-quasi-orders and sufficient conditions for spectrality -/

/-- Equivalence between `WellQuasiOrderedLE P` and existence of `m < n` with `f m ≤ f n` along
every infinite sequence `f : ℕ → P`. -/
theorem wellQuasiOrderedLE_iff_exists_lt_le (P : Type*) [Preorder P] :
    WellQuasiOrderedLE P ↔ ∀ f : ℕ → P, ∃ m n : ℕ, m < n ∧ f m ≤ f n :=
  ⟨fun h ↦ h.wqo, fun h ↦ ⟨h⟩⟩

private lemma exists_finset_upper_basis_of_wellQuasiOrderedLE {P : Type*} [Preorder P]
    [WellQuasiOrderedLE P] {U : Set P} (hU : IsUpperSet U) :
    ∃ M : Finset P, (M : Set P) ⊆ U ∧ ∀ x : P, x ∈ U ↔ ∃ m ∈ M, m ≤ x := by
  classical
  let ltRel : P → P → Prop := fun a b ↦ a ≤ b ∧ ¬ b ≤ a
  have hwf : WellFounded ltRel := WellQuasiOrdered.wellFounded (wellQuasiOrdered_le (α := P))
  let MinSet : Set P := {x ∈ U | ∀ y ∈ U, ¬ ltRel y x}
  have hex_min : ∀ x ∈ U, ∃ y ∈ MinSet, y ≤ x := by
    intro x hxU
    let Sx : Set P := {y ∈ U | y ≤ x}
    obtain ⟨y, ⟨hyU, hyx⟩, hymin⟩ := hwf.has_min Sx ⟨x, hxU, le_rfl⟩
    refine ⟨y, ⟨hyU, fun z hzU hzy ↦ hymin z ⟨hzU, hzy.1.trans hyx⟩ hzy⟩, hyx⟩
  let eqv : Setoid MinSet :=
    { r := fun a b ↦ a.1 ≤ b.1 ∧ b.1 ≤ a.1
      iseqv := ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun h ↦ ⟨h.2, h.1⟩,
        fun h1 h2 ↦ ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩⟩ }
  let rep : Quotient eqv → MinSet := fun q ↦ Classical.choose (Quotient.exists_rep q)
  have hrep : ∀ q, Quotient.mk eqv (rep q) = q :=
    fun q ↦ Classical.choose_spec (Quotient.exists_rep q)
  let Mset : Set P := Set.range fun q ↦ (rep q).1
  have hManti : IsAntichain (· ≤ ·) Mset := by
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne hle
    have hnot_lt : ¬ ltRel (rep q₁).1 (rep q₂).1 := (rep q₂).2.2 (rep q₁).1 (rep q₁).2.1
    have hge : (rep q₂).1 ≤ (rep q₁).1 := by
      by_contra hng
      exact hnot_lt ⟨hle, hng⟩
    have hqeq : q₁ = q₂ := by
      rw [← hrep q₁, ← hrep q₂]
      exact Quotient.sound ⟨hle, hge⟩
    exact hne (congr_arg (fun q ↦ (rep q).1) hqeq)
  have hMfin : Mset.Finite := WellQuasiOrderedLE.finite_of_isAntichain hManti
  refine ⟨hMfin.toFinset, ?_, ?_⟩
  · intro m hm
    obtain ⟨q, rfl⟩ := hMfin.mem_toFinset.1 hm
    exact (rep q).2.1
  · intro x
    constructor
    · intro hxU
      obtain ⟨y, hyMin, hyx⟩ := hex_min x hxU
      let q : Quotient eqv := Quotient.mk eqv ⟨y, hyMin⟩
      have hrel : eqv.r (rep q) ⟨y, hyMin⟩ := Quotient.exact (hrep q)
      exact ⟨(rep q).1, hMfin.mem_toFinset.2 ⟨q, rfl⟩, hrel.1.trans hyx⟩
    · rintro ⟨m, hm, hmx⟩
      obtain ⟨q, rfl⟩ := hMfin.mem_toFinset.1 hm
      exact hU hmx (rep q).2.1

/-- If `(X_fin, ⊆)` is well-quasi-ordered and `c` is algebraic, then `⋆ : X × X → X` is
spectral. -/
theorem well_quasi_order_implies_spectrality {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c)
    [WellQuasiOrderedLE (FinitelyGeneratedClosed c)] :
    IsSpectralMap (inducedMap c) := by
  rw [spectrality_of_star_in_terms_of_finitely_generated_subsets hc]
  intro F
  let UF : Set (FinitelyGeneratedClosed c × FinitelyGeneratedClosed c) :=
    {p | (F : Set S) ⊆ (inducedOp c p.1.1 p.2.1).carrier}
  have hUF_upper : IsUpperSet UF := by
    rintro ⟨G₁, H₁⟩ ⟨G₂, H₂⟩ ⟨hG, hH⟩ hF1
    change (F : Set S) ⊆ (inducedOp c G₁.1 H₁.1).carrier at hF1
    exact hF1.trans (inducedOp_mono c hG hH)
  obtain ⟨M, _, hM⟩ := exists_finset_upper_basis_of_wellQuasiOrderedLE hUF_upper
  exact ⟨M, fun A B ↦ hM (A, B)⟩

/-- The Hoare preorder `F ⊑_H G` on `Finset S` defined by `∀ x ∈ F, ∃ y ∈ G, x ≤ y`. -/
def hoarePreorder {S : Type*} [LE S] (F G : Finset S) : Prop :=
  ∀ x ∈ F, ∃ y ∈ G, x ≤ y

@[simp]
theorem hoarePreorder_iff {S : Type*} [LE S] {F G : Finset S} :
    hoarePreorder F G ↔ ∀ x ∈ F, ∃ y ∈ G, x ≤ y :=
  Iff.rfl

private def isBadHoareSeq {S : Type*} [LE S] (f : ℕ → Finset S) : Prop :=
  ∀ m n : ℕ, m < n → ¬ hoarePreorder (f m) (f n)

private def extendsBadHoare {S : Type*} [LE S] (n : ℕ) (f : ℕ → Finset S) : Prop :=
  ∃ g : ℕ → Finset S, isBadHoareSeq g ∧ ∀ i < n, g i = f i

private def setAtNat {α : Type*} (f : ℕ → α) (n : ℕ) (v : α) (i : ℕ) : α :=
  if i = n then v else f i

/-- If `(S, ≤)` is well-quasi-ordered, then `Finset S` is well-quasi-ordered under
`hoarePreorder`. -/
theorem wellQuasiOrdered_hoarePreorder {S : Type*} [Preorder S] [WellQuasiOrderedLE S] :
    WellQuasiOrdered (hoarePreorder (S := S)) := by
  classical
  by_contra hnot
  rw [WellQuasiOrdered] at hnot
  push Not at hnot
  obtain ⟨f₀, hf₀⟩ := hnot
  have hbad₀ : extendsBadHoare 0 f₀ := ⟨f₀, hf₀, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  let nextSet : (n : ℕ) → (f : ℕ → Finset S) → extendsBadHoare n f →
      {H : Finset S // extendsBadHoare (n + 1) (setAtNat f n H) ∧
        ∀ K : Finset S, extendsBadHoare (n + 1) (setAtNat f n K) → H.card ≤ K.card} :=
    fun n f hf ↦ by
      have hex_card : ∃ c : ℕ, ∃ H : Finset S, H.card = c ∧
          extendsBadHoare (n + 1) (setAtNat f n H) := by
        obtain ⟨g, hgbad, hgeq⟩ := hf
        refine ⟨(g n).card, g n, rfl, g, hgbad, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · have hne : i ≠ n := Nat.ne_of_lt hlt
          simp [setAtNat, hne, hgeq i hlt]
        · simp [setAtNat]
      have hcMin := Nat.find_spec hex_card
      let H : Finset S := Classical.choose hcMin
      have hH := Classical.choose_spec hcMin
      refine ⟨H, hH.2, fun K hK ↦ ?_⟩
      rw [hH.1]
      exact Nat.find_min' hex_card ⟨K, rfl, hK⟩
  let pref : (n : ℕ) → {f : ℕ → Finset S // extendsBadHoare n f} :=
    Nat.rec ⟨f₀, hbad₀⟩ fun n prev ↦
      let nxt := nextSet n prev.1 prev.2
      ⟨setAtNat prev.1 n nxt.1, nxt.2.1⟩
  let G : ℕ → Finset S := fun n ↦ (nextSet n (pref n).1 (pref n).2).1
  have hpref_get : ∀ n i, i < n → (pref n).1 i = G i := by
    intro n
    induction n with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ m ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · have hne : i ≠ m := Nat.ne_of_lt hlt
        change setAtNat (pref m).1 m (G m) i = G i
        simp [setAtNat, hne, ih i hlt]
      · change setAtNat (pref i).1 i (G i) i = G i
        simp [setAtNat]
  have hG_bad : isBadHoareSeq G := by
    intro m n hmn
    obtain ⟨g, hgbad, hgeq⟩ := (pref (n + 1)).2
    have hm : g m = G m := (hgeq m (Nat.lt_succ_of_lt hmn)).trans
      (hpref_get (n + 1) m (Nat.lt_succ_of_lt hmn))
    have hn : g n = G n := (hgeq n (Nat.lt_succ_self n)).trans
      (hpref_get (n + 1) n (Nat.lt_succ_self n))
    rw [← hm, ← hn]
    exact hgbad m n hmn
  have hG_ne : ∀ n, (G n).Nonempty := by
    intro n
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hG_bad n (n + 1) (Nat.lt_succ_self n)
    rw [hempty]
    intro x hx
    simp at hx
  let a : ℕ → S := fun n ↦ Classical.choose (hG_ne n)
  have ha_mem : ∀ n, a n ∈ G n := fun n ↦ Classical.choose_spec (hG_ne n)
  let G' : ℕ → Finset S := fun n ↦ (G n).erase (a n)
  obtain ⟨φ, hφ⟩ := (wellQuasiOrdered_le (α := S)).exists_monotone_subseq a
  let k₀ : ℕ := φ 0
  let mixed : ℕ → Finset S := fun i ↦ if i < k₀ then G i else G' (φ (i - k₀))
  have hnot_bad_mixed : ¬ isBadHoareSeq mixed := by
    intro hbad_m
    have hext : extendsBadHoare (k₀ + 1) (setAtNat (pref k₀).1 k₀ (G' k₀)) := by
      refine ⟨mixed, hbad_m, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · have hne : i ≠ k₀ := Nat.ne_of_lt hlt
        simp [setAtNat, hne, mixed, hlt, hpref_get k₀ i hlt]
      · simp [setAtNat, mixed, k₀]
    have hcard_le := (nextSet k₀ (pref k₀).1 (pref k₀).2).2.2 (G' k₀) hext
    have hcard_lt : (G' k₀).card < (G k₀).card := Finset.card_erase_lt_of_mem (ha_mem k₀)
    exact Nat.not_lt_of_ge hcard_le hcard_lt
  rw [isBadHoareSeq] at hnot_bad_mixed
  push Not at hnot_bad_mixed
  obtain ⟨i, j, hij, hgood⟩ := hnot_bad_mixed
  by_cases hi : i < k₀
  · by_cases hj : j < k₀
    · simp only [mixed, hi, hj, ↓reduceIte] at hgood
      exact hG_bad i j hij hgood
    · simp only [mixed, hi, hj, ↓reduceIte] at hgood
      have hsub : hoarePreorder (G i) (G (φ (j - k₀))) := fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ := hgood x hx
        exact ⟨y, Finset.erase_subset _ _ hy, hxy⟩
      have hilt : i < φ (j - k₀) :=
        lt_of_lt_of_le hi (φ.monotone (Nat.zero_le _))
      exact hG_bad i (φ (j - k₀)) hilt hsub
  · have hj : ¬ j < k₀ := fun hjk ↦ hi (hij.trans hjk)
    simp only [mixed, hi, hj, ↓reduceIte] at hgood
    have hlt_sub : i - k₀ < j - k₀ :=
      Nat.sub_lt_sub_right (Nat.le_of_not_lt hi) hij
    have hφ_lt : φ (i - k₀) < φ (j - k₀) := φ.strictMono hlt_sub
    have hsub : hoarePreorder (G (φ (i - k₀))) (G (φ (j - k₀))) := by
      intro x hx
      by_cases hxa : x = a (φ (i - k₀))
      · subst hxa
        exact ⟨a (φ (j - k₀)), ha_mem _, hφ (i - k₀) (j - k₀) hlt_sub.le⟩
      · have hx' : x ∈ G' (φ (i - k₀)) := Finset.mem_erase.2 ⟨hxa, hx⟩
        obtain ⟨y, hy, hxy⟩ := hgood x hx'
        exact ⟨y, Finset.erase_subset _ _ hy, hxy⟩
    exact hG_bad _ _ hφ_lt hsub

/-- If `c` is order-compatible and `(S, ≤)` is well-quasi-ordered, then `(X_fin, ⊆)` is
well-quasi-ordered. -/
theorem wellQuasiOrderedLE_finitelyGeneratedClosed {S : Type*} [Preorder S]
    {c : ClosureOperator (Set S)} (hoc : IsOrderCompatibleClosure c)
    [WellQuasiOrderedLE S] : WellQuasiOrderedLE (FinitelyGeneratedClosed c) := by
  rw [wellQuasiOrderedLE_iff_exists_lt_le]
  intro Aseq
  have hex : ∀ n : ℕ, ∃ F : Finset S, (Aseq n).1.carrier = c (F : Set S) :=
    fun n ↦ (Aseq n).2
  choose F hF using hex
  obtain ⟨m, n, hmn, hhoare⟩ := wellQuasiOrdered_hoarePreorder F
  refine ⟨m, n, hmn, ?_⟩
  rw [Subtype.mk_le_mk, ClosedSpace.le_iff_subset, hF m, hF n]
  have hsub : (F m : Set S) ⊆ c (F n : Set S) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hhoare x hx
    have hxcl : x ∈ c {x} := c.le_closure {x} (Set.mem_singleton x)
    have hxycl : c {x} ⊆ c {y} := hoc hxy
    have hyFn : c {y} ⊆ c (F n : Set S) := c.monotone (Set.singleton_subset_iff.2 hy)
    exact hyFn (hxycl hxcl)
  exact (c.monotone hsub).trans (c.idempotent _).le

/-- If `c` is an algebraic, order-compatible closure operator on `S` and `(S, ≤)` is
well-quasi-ordered, then `⋆ : X × X → X` is spectral. -/
theorem isSpectralMap_inducedMap_of_orderCompatible_wellQuasiOrdered
    {S : Type*} [Mul S] [Preorder S] {c : ClosureOperator (Set S)}
    (hc : IsAlgebraicClosure c) (hoc : IsOrderCompatibleClosure c) [WellQuasiOrderedLE S] :
    IsSpectralMap (inducedMap c) := by
  have _ : WellQuasiOrderedLE (FinitelyGeneratedClosed c) :=
    wellQuasiOrderedLE_finitelyGeneratedClosed hoc
  exact well_quasi_order_implies_spectrality hc

/-! ### Separate spectrality implies joint spectrality when `(X, ⋆)` is a semilattice -/

/-- If `c` is algebraic and `(ClosedSpace c, ⋆)` is a semilattice (associative, commutative,
idempotent), then joint spectrality of `⋆`, spectrality of all right translations `R_B`, and
spectrality of all left translations `L_A` are equivalent. -/
theorem separate_spectrality_implies_joint_for_semilattices {S : Type*} [Mul S]
    {c : ClosureOperator (Set S)} (hc : IsAlgebraicClosure c)
    (hassoc : ∀ A B C : ClosedSpace c,
      inducedOp c (inducedOp c A B) C = inducedOp c A (inducedOp c B C))
    (hcomm : ∀ A B : ClosedSpace c, inducedOp c A B = inducedOp c B A)
    (hidem : ∀ A : ClosedSpace c, inducedOp c A A = A) :
    List.TFAE
      [IsSpectralMap (inducedMap c),
       ∀ B : ClosedSpace c, IsSpectralMap (rightTrans c B),
       ∀ A : ClosedSpace c, IsSpectralMap (leftTrans c A)] := by
  have _ : SpectralSpace (ClosedSpace c) := hc.spectralSpace
  tfae_have 1 → 2 := fun h ↦ (spectrality_of_star_implies_spectrality_of_all_translations hc h).2
  tfae_have 2 ↔ 3 := by
    constructor
    · intro hR A
      have heq : leftTrans c A = rightTrans c A := funext fun B ↦ hcomm A B
      rw [heq]
      exact hR A
    · intro hL B
      have heq : rightTrans c B = leftTrans c B := funext fun A ↦ hcomm A B
      rw [heq]
      exact hL B
  tfae_have 2 → 1 := by
    intro hR
    let Z := WithConstructibleTopology (ClosedSpace c)
    let _ : CommSemigroup Z :=
      { mul := fun x y ↦ WithTopology.toTopology (constructibleTopology (ClosedSpace c))
          (inducedOp c (WithTopology.ofTopology x) (WithTopology.ofTopology y))
        mul_assoc := fun _ _ _ ↦ congrArg (WithTopology.toTopology _) (hassoc _ _ _)
        mul_comm := fun _ _ ↦ congrArg (WithTopology.toTopology _) (hcomm _ _) }
    have hidemZ : ∀ x : Z, x * x = x := fun x ↦ by
      change WithTopology.toTopology _ (inducedOp c (WithTopology.ofTopology x)
        (WithTopology.ofTopology x)) = x
      rw [hidem, WithTopology.toTopology_ofTopology]
    have hR_cont : ∀ b : Z, Continuous (fun x : Z ↦ x * b) := by
      intro b
      exact (hR (WithTopology.ofTopology b)).continuous_withConstructibleTopology
    have _ : SeparatelyContinuousMul Z :=
      ⟨fun {a} ↦ by
         have heq : (fun x : Z ↦ a * x) = (fun x : Z ↦ x * a) := funext fun x ↦ mul_comm a x
         rw [heq]
         exact hR_cont a,
       fun {b} ↦ hR_cont b⟩
    have hcontZ : ContinuousMul Z :=
      ContinuousMul.of_compactSpace_t2_separatelyContinuousMul_idempotent Z hidemZ
    exact ((equivalent_conditions_on_spectrality hc).out 2 1).1 hcontZ.continuous_mul
  tfae_finish

end Papers.arxiv_2607_25674
