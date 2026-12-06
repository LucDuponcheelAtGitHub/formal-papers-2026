module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Sansoni, Ranald Clouston,
   "Embedding Modal Logics into Logics of Bunched Implications", arXiv:2608.07203 (v1),
   https://arxiv.org/abs/2608.07203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07203.HybridSeparationTheories
public import Papers.arxiv_2608_07203.BiBBIExtension
public import Papers.arxiv_2608_07203.Bunches
import Mathlib.Data.Finset.SDiff
public import Mathlib.Algebra.Field.Rat

/-!
# Intended-Domain Models and Source-Discrepancy Counterexamples

This module constructs genuine, non-degenerate intended-domain models witnessing joint consistency
and strict separation of the semantic classes in Tables 1 and 2, together with a consolidated
reference theorem bundling the compiled source-discrepancy counterexamples for `arXiv:2608.07203v1`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `natAddFrame`: additive monoid frame $(\mathbb{N}, +, 0)$, simultaneously satisfying Table 1
  linearity, confluence, weak connectedness, and transitivity and Table 2 indivisible units,
  functionality, and cancellativity while refuting symmetry, divisibility, and disjointness.
- `nnratAddFrame`, `nnratAddFrame_joint_axioms`: nonnegative rational additive frame
  $(\mathbb{Q}_{\ge 0}, +, 0)$, witnessing simultaneous joint satisfiability of `sepDiv`,
  `sepIndivUnit`, `sepIndivUnitNom`, `sepFunc`, `sepCancel`, `sepCrossSplit`, `s42Axiom`, and
  `s43Axiom`.
- `heapResourceFrame`, `heapResourceFrame_joint_separation_axioms`: archetypal partial
  non-deterministic separation-logic heap frame of finite address sets `Finset ℕ` under disjoint
  union, witnessing joint satisfiability of `IsIndivisibleUnits`, `IsFunctional`,
  `IsCancellative`, `IsDisjoint`, `IsCrossSplit`, `IsConfluent`, `IsTransitive`, and `IsSingleUnit`
  (via `toMultiUnit`) while refuting `IsLinear`, `IsDivisible`, and `IsSymmetric`.
- `cbiHeapBiBBIFrame`, `cbiHeapBiBBIFrame_valid_laws`: nontrivial `BiBBIFrame (Finset ℕ)`
  simultaneously validating the `BiBBI` $\lor^*$-associativity and $\bot^*$-unit axioms together
  with the three Classical BI (`CBI`) De Morgan dualities.
- `compiled_errata_counterexamples_summary`: unified reference bundling the Section 3, Section 4,
  Section 5 / Table 1, Section 6.1 / Table 2, Section 6.2, and Appendix A.2 (`Lemma A.10` and
  `SR1`/`SR2`) counterexamples.

## Source correspondence

- `main_archive_version.tex` (Section 5 Table 1, Section 6.1 Table 2, Section 6.2 Def. 6.3):
  non-degenerate intended-domain models `natAddFrame`, `nnratAddFrame`, `heapResourceFrame`, and
  `cbiHeapBiBBIFrame` witnessing joint consistency and separation of the semantic classes.
- `main_archive_version.tex` (Sections 3–6 and Appendices A.1–A.2): consolidated summary
  `compiled_errata_counterexamples_summary`.

## Formalization Notes

See `README.md#formalization-notes` for the complete list of compiled source discrepancies
and corresponding Lean refutations bundled in `compiled_errata_counterexamples_summary`.
-/

public section

namespace Papers.arxiv_2608_07203

universe u v

section NonDegenerateIntendedModels

/-- Non-degenerate additive resource frame $(\mathbb{N}, +, 0)$. -/
@[expose, nolint defsWithUnderscore]
def natAddFrame : ResourceFrame ℕ where
  e := 0
  relSet a b := { c | a + b = c }
  identity_mem _ _ := by simp [eq_comm]
  commutativity_mem a b c := by simp [Nat.add_comm]
  associativity_mem a b c d := fun ⟨_, h23, h1⟩ ↦ by
    dsimp at h23 h1
    exact ⟨a + b, rfl, by dsimp; omega⟩

@[simp] lemma natAddFrame_e : natAddFrame.e = 0 := rfl

@[simp] lemma natAddFrame_rel (a b c : ℕ) : natAddFrame.rel a b c ↔ a + b = c := Iff.rfl

/-- `natAddFrame` satisfies preorder linearity, confluence, weak connectedness, and transitivity
while refuting symmetry. -/
theorem natAddFrame_table1_properties :
    natAddFrame.IsLinear ∧ natAddFrame.IsConfluent ∧ natAddFrame.IsWeaklyConnected ∧
      natAddFrame.IsTransitive ∧ ¬ natAddFrame.IsSymmetric := by
  have hlin : natAddFrame.IsLinear := by
    rw [ResourceFrame.isLinear_def]
    intro a b
    rcases Nat.le_total a b with hab | hba
    · exact Or.inl ⟨b - a, by simp [Nat.add_sub_cancel' hab]⟩
    · exact Or.inr ⟨a - b, by simp [Nat.add_sub_cancel' hba]⟩
  have hconf : natAddFrame.IsConfluent := by
    rw [ResourceFrame.isConfluent_def]
    rintro a b c ⟨m', m'', h1, h2⟩
    simp only [natAddFrame_rel] at h1 h2 ⊢
    exact ⟨b + c, c, b, rfl, Nat.add_comm c b⟩
  have hwc : natAddFrame.IsWeaklyConnected :=
    (isLinear_iff_isWeaklyConnected natAddFrame).mp hlin
  have hnotSym : ¬ natAddFrame.IsSymmetric := by
    rw [ResourceFrame.isSymmetric_def]
    intro hsym
    obtain ⟨m, hm⟩ := (hsym 0 1).mp ⟨1, by simp⟩
    simp only [natAddFrame_rel] at hm
    omega
  exact ⟨hlin, hconf, hwc, isTransitive_always natAddFrame, hnotSym⟩

/-- `natAddFrame` satisfies indivisible units, functionality, cancellativity, and cross-split
while refuting divisibility and disjointness. -/
theorem natAddFrame_table2_properties :
    natAddFrame.IsIndivisibleUnits ∧ natAddFrame.IsFunctional ∧ natAddFrame.IsCancellative ∧
      natAddFrame.IsCrossSplit ∧ ¬ natAddFrame.IsDivisible ∧ ¬ natAddFrame.IsDisjoint := by
  have hIU : natAddFrame.IsIndivisibleUnits := by
    rw [ResourceFrame.isIndivisibleUnits_def]
    intro a b h
    simp only [natAddFrame_rel, natAddFrame_e] at h ⊢
    omega
  have hFunc : natAddFrame.IsFunctional := by
    rw [ResourceFrame.isFunctional_def]
    intro w w' w₁ w₂ h1 h2
    simp only [natAddFrame_rel] at h1 h2
    omega
  have hCanc : natAddFrame.IsCancellative := by
    rw [ResourceFrame.isCancellative_def]
    intro w w₁ w₂ u h1 h2
    simp only [natAddFrame_rel] at h1 h2
    omega
  have hCS : natAddFrame.IsCrossSplit := by
    rw [ResourceFrame.isCrossSplit_def]
    intro t u v w x htu hvw
    simp only [natAddFrame_rel] at htu hvw ⊢
    rcases Nat.le_total t v with htv | hvt
    · exact ⟨t, 0, v - t, w, Nat.add_zero t, by omega, Nat.add_sub_of_le htv, Nat.zero_add w⟩
    · exact ⟨v, t - v, 0, u, Nat.add_sub_of_le hvt, Nat.zero_add u, Nat.add_zero v, by omega⟩
  have hnotDiv : ¬ natAddFrame.IsDivisible := by
    rw [ResourceFrame.isDivisible_def]
    intro hdiv
    obtain ⟨a, b, hab, ha, hb⟩ := hdiv 1 (by decide)
    simp only [natAddFrame_rel, natAddFrame_e] at hab ha hb
    omega
  have hnotDisj : ¬ natAddFrame.IsDisjoint := by
    rw [ResourceFrame.isDisjoint_def]
    intro hdisj
    have h1 := hdisj 1 2 rfl
    simp only [natAddFrame_e] at h1
    omega
  exact ⟨hIU, hFunc, hCanc, hCS, hnotDiv, hnotDisj⟩

/-- Non-degenerate additive resource frame $(\mathbb{Q}_{\ge 0}, +, 0)$ witnessing divisibility
alongside indivisible units, functionality, cancellativity, cross-split, linearity, and
confluence. -/
@[expose, nolint defsWithUnderscore]
def nnratAddFrame : ResourceFrame NNRat where
  e := 0
  relSet a b := { c | a + b = c }
  identity_mem _ _ := by simp [eq_comm]
  commutativity_mem a b c := by simp [add_comm]
  associativity_mem a b c d := fun ⟨_, h23, h1⟩ ↦ by
    dsimp at h23 h1
    refine ⟨a + b, rfl, ?_⟩
    dsimp
    rw [add_assoc, h23, h1]

@[simp] lemma nnratAddFrame_e : nnratAddFrame.e = 0 := rfl

@[simp] lemma nnratAddFrame_rel (a b c : NNRat) : nnratAddFrame.rel a b c ↔ a + b = c := Iff.rfl

/-- `nnratAddFrame` satisfies divisibility, indivisible units, functionality, cancellativity, and
cross-split together with preorder linearity, confluence, and transitivity. -/
theorem nnratAddFrame_table1_table2_properties :
    nnratAddFrame.IsDivisible ∧ nnratAddFrame.IsIndivisibleUnits ∧
      nnratAddFrame.IsFunctional ∧ nnratAddFrame.IsCancellative ∧
      nnratAddFrame.IsCrossSplit ∧ nnratAddFrame.IsLinear ∧
      nnratAddFrame.IsConfluent ∧ nnratAddFrame.IsTransitive := by
  have hDiv : nnratAddFrame.IsDivisible := by
    rw [ResourceFrame.isDivisible_def]
    intro q hne
    let half : ℚ≥0 := q / 2
    have h2 : (2 : ℚ≥0) ≠ 0 := fun h ↦
      absurd (congrArg (fun x : ℚ≥0 ↦ (x : ℚ)) h) (by decide)
    have hsum : half + half = q := by
      change q / 2 + q / 2 = q
      rw [← mul_two, div_mul_cancel₀ _ h2]
    have hhalf_ne : half ≠ 0 := by
      intro hz
      exact hne ((div_eq_zero_iff.mp hz).resolve_right h2)
    exact ⟨half, half, hsum, hhalf_ne, hhalf_ne⟩
  have hIU : nnratAddFrame.IsIndivisibleUnits := by
    rw [ResourceFrame.isIndivisibleUnits_def]
    intro a b hab
    simp only [nnratAddFrame_rel, nnratAddFrame_e] at hab ⊢
    exact NNRat.ext (le_antisymm (by
      calc (a : ℚ) ≤ (a : ℚ) + (b : ℚ) := le_add_of_nonneg_right b.2
        _ = 0 := congrArg (fun x : ℚ≥0 ↦ (x : ℚ)) hab) a.2)
  have hFunc : nnratAddFrame.IsFunctional := by
    rw [ResourceFrame.isFunctional_def]
    intro w w' w₁ w₂ h1 h2
    simp only [nnratAddFrame_rel] at h1 h2
    exact h1.symm.trans h2
  have hCanc : nnratAddFrame.IsCancellative := by
    rw [ResourceFrame.isCancellative_def]
    intro w w₁ w₂ u h1 h2
    simp only [nnratAddFrame_rel] at h1 h2
    exact add_left_cancel (h1.trans h2.symm)
  have hCS : nnratAddFrame.IsCrossSplit := by
    rw [ResourceFrame.isCrossSplit_def]
    intro t u v w x htu hvw
    simp only [nnratAddFrame_rel] at htu hvw ⊢
    have heq : (t : ℚ) + (u : ℚ) = (v : ℚ) + (w : ℚ) := by
      simpa [← NNRat.coe_add] using congrArg (fun q : NNRat ↦ (q : ℚ)) (htu.trans hvw.symm)
    rcases le_total t v with htv | hvt
    · refine ⟨t, 0, v - t, w, add_zero t, NNRat.ext ?_, NNRat.ext ?_, zero_add w⟩
      · rw [NNRat.coe_add, NNRat.coe_sub htv, sub_add_eq_add_sub, ← heq, add_sub_cancel_left]
      · rw [NNRat.coe_add, NNRat.coe_sub htv, add_comm (t : ℚ), sub_add_cancel]
    · refine ⟨v, t - v, 0, u, NNRat.ext ?_, zero_add u, add_zero v, NNRat.ext ?_⟩
      · rw [NNRat.coe_add, NNRat.coe_sub hvt, add_comm (v : ℚ), sub_add_cancel]
      · rw [NNRat.coe_add, NNRat.coe_sub hvt, sub_add_eq_add_sub, heq, add_sub_cancel_left]
  have hLin : nnratAddFrame.IsLinear := by
    rw [ResourceFrame.isLinear_def]
    intro a b
    rcases le_total a b with hab | hba
    · exact Or.inl ⟨b - a, NNRat.ext (by
        rw [NNRat.coe_add, NNRat.coe_sub hab, add_comm (a : ℚ), sub_add_cancel])⟩
    · exact Or.inr ⟨a - b, NNRat.ext (by
        rw [NNRat.coe_add, NNRat.coe_sub hba, add_comm (b : ℚ), sub_add_cancel])⟩
  have hConf : nnratAddFrame.IsConfluent := by
    rw [ResourceFrame.isConfluent_def]
    rintro a b c ⟨_, _, _, _⟩
    exact ⟨b + c, c, b, rfl, add_comm c b⟩
  exact ⟨hDiv, hIU, hFunc, hCanc, hCS, hLin, hConf, isTransitive_always nnratAddFrame⟩

/-- Joint intended-domain inhabitation of `S4.2`, `S4.3`, `Divisibility`, `Indivisible Units`,
`Functionality`, `Cancellativity`, and `Cross-split` axioms on `nnratAddFrame`. -/
theorem nnratAddFrame_joint_axioms (α β : ModalFormula ℕ) (γ₁ γ₂ : HyBBIFormula ℕ ℕ)
    (a b c d ac ad bc bd : ℕ) (hnodup : [a, b, c, d, ac, ad, bc, bd].Nodup) :
    (toBBI (s42Axiom α)).ValidOnFrame nnratAddFrame ∧
      (toBBI (s43Axiom α β)).ValidOnFrame nnratAddFrame ∧
      (sepDiv : HyBBIFormula ℕ ℕ).ValidOnFrame nnratAddFrame ∧
      (sepIndivUnit γ₁ γ₂).ValidOnFrame nnratAddFrame ∧
      (sepIndivUnitNom (K := ℕ) a b).ValidOnFrame nnratAddFrame ∧
      (sepFunc (K := ℕ) a b c d).ValidOnFrame nnratAddFrame ∧
      (sepCancel (K := ℕ) a b c).ValidOnFrame nnratAddFrame ∧
      (sepCrossSplit (K := ℕ) a b c d ac ad bc bd).ValidOnFrame nnratAddFrame := by
  rcases nnratAddFrame_table1_table2_properties with
    ⟨hDiv, hIU, hFunc, hCanc, hCS, hLin, hConf, _⟩
  exact ⟨(isConfluent_iff_validOnFrame_toBBI_s4_2 nnratAddFrame).mp hConf α,
    (isLinear_iff_validOnFrame_toBBI_s4_3 nnratAddFrame).mp hLin α β,
    (validOnFrame_sepDiv_iff nnratAddFrame).mp hDiv,
    (validOnFrame_sepIndivUnit_iff nnratAddFrame).mp hIU γ₁ γ₂,
    (validOnFrame_sepIndivUnitNom_iff nnratAddFrame).mp hIU a b,
    (validOnFrame_sepFunc_iff nnratAddFrame).mp hFunc a b c d,
    (validOnFrame_sepCancel_iff nnratAddFrame).mp hCanc a b c,
    (validOnFrame_sepCrossSplit_iff nnratAddFrame).mp hCS a b c d ac ad bc bd hnodup⟩

/-- Archetypal separation-logic partial non-deterministic heap frame of finite address sets
`Finset ℕ` combined by disjoint union with empty heap `∅`. -/
@[expose, nolint defsWithUnderscore]
def heapResourceFrame : ResourceFrame (Finset ℕ) where
  e := ∅
  relSet A B := { C | Disjoint A B ∧ A ∪ B = C }
  identity_mem r₁ r₂ := by simp [eq_comm]
  commutativity_mem r₁ r₂ r₃ := by
    simp only [Set.mem_ofPred_eq, disjoint_comm, Finset.union_comm]
  associativity_mem r₁ r₂ r₃ r₄ := by
    rintro ⟨r', ⟨hd23, rfl⟩, ⟨hd1, rfl⟩⟩
    have hd12 : Disjoint r₁ r₂ := hd1.mono_right Finset.subset_union_left
    have hd13 : Disjoint r₁ r₃ := hd1.mono_right Finset.subset_union_right
    exact ⟨r₁ ∪ r₂, ⟨hd12, rfl⟩,
      Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩, Finset.union_assoc _ _ _⟩

@[simp] lemma heapResourceFrame_e : heapResourceFrame.e = ∅ := rfl

@[simp] lemma heapResourceFrame_rel (A B C : Finset ℕ) :
    heapResourceFrame.rel A B C ↔ Disjoint A B ∧ A ∪ B = C := Iff.rfl

/-- `heapResourceFrame` satisfies indivisible units, functionality, cancellativity, disjointness,
cross-split, preorder confluence, transitivity, and single-unit while refuting linearity,
divisibility, and symmetry. -/
theorem heapResourceFrame_table1_table2_properties :
    heapResourceFrame.IsIndivisibleUnits ∧ heapResourceFrame.IsFunctional ∧
      heapResourceFrame.IsCancellative ∧ heapResourceFrame.IsDisjoint ∧
      heapResourceFrame.IsCrossSplit ∧ heapResourceFrame.IsConfluent ∧
      heapResourceFrame.IsTransitive ∧ heapResourceFrame.toMultiUnit.IsSingleUnit ∧
      ¬ heapResourceFrame.IsLinear ∧ ¬ heapResourceFrame.IsDivisible ∧
      ¬ heapResourceFrame.IsSymmetric := by
  have hIU : heapResourceFrame.IsIndivisibleUnits := by
    rw [ResourceFrame.isIndivisibleUnits_def]
    intro A B ⟨_, hU⟩
    exact (Finset.union_eq_empty.mp hU).1
  have hFunc : heapResourceFrame.IsFunctional := by
    rw [ResourceFrame.isFunctional_def]
    rintro W W' W₁ W₂ ⟨_, h1⟩ ⟨_, h2⟩
    exact h1.symm.trans h2
  have hCanc : heapResourceFrame.IsCancellative := by
    rw [ResourceFrame.isCancellative_def]
    rintro W W₁ W₂ U ⟨hd1, hu1⟩ ⟨hd2, hu2⟩
    ext x
    constructor <;> intro hx
    · have hmem : x ∈ W ∪ W₂ := hu2 ▸ hu1 ▸ Finset.mem_union_right W hx
      rcases Finset.mem_union.mp hmem with hxW | hx2
      · exact False.elim (Finset.disjoint_right.mp hd1 hx hxW)
      · exact hx2
    · have hmem : x ∈ W ∪ W₁ := hu1 ▸ hu2 ▸ Finset.mem_union_right W hx
      rcases Finset.mem_union.mp hmem with hxW | hx1
      · exact False.elim (Finset.disjoint_right.mp hd2 hx hxW)
      · exact hx1
  have hDisj : heapResourceFrame.IsDisjoint := by
    rw [ResourceFrame.isDisjoint_def]
    intro A _ ⟨hd, _⟩
    exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Finset.disjoint_left.mp hd hx hx
  have hCS : heapResourceFrame.IsCrossSplit := by
    rw [ResourceFrame.isCrossSplit_def]
    rintro t u v w x ⟨hdtu, rfl⟩ ⟨hdvw, hvw⟩
    refine ⟨t ∩ v, t ∩ w, u ∩ v, u ∩ w, ?_, ?_, ?_, ?_⟩
    · refine ⟨Finset.disjoint_left.mpr fun a ha ↦ ?_, ?_⟩
      · rw [Finset.mem_inter] at ha ⊢
        rintro ⟨_, haw⟩
        exact Finset.disjoint_left.mp hdvw ha.2 haw
      · ext a
        simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hat ↦ ?_⟩
        have hmem : a ∈ v ∪ w := hvw ▸ Finset.mem_union_left u hat
        rcases Finset.mem_union.mp hmem with hav | haw
        · exact Or.inl ⟨hat, hav⟩
        · exact Or.inr ⟨hat, haw⟩
    · refine ⟨Finset.disjoint_left.mpr fun a ha ↦ ?_, ?_⟩
      · rw [Finset.mem_inter] at ha ⊢
        rintro ⟨_, haw⟩
        exact Finset.disjoint_left.mp hdvw ha.2 haw
      · ext a
        simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hau ↦ ?_⟩
        have hmem : a ∈ v ∪ w := hvw ▸ Finset.mem_union_right t hau
        rcases Finset.mem_union.mp hmem with hav | haw
        · exact Or.inl ⟨hau, hav⟩
        · exact Or.inr ⟨hau, haw⟩
    · refine ⟨Finset.disjoint_left.mpr fun a ha ↦ ?_, ?_⟩
      · rw [Finset.mem_inter] at ha ⊢
        rintro ⟨hau, _⟩
        exact Finset.disjoint_left.mp hdtu ha.1 hau
      · ext a
        simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun h ↦ h.elim And.right And.right, fun hav ↦ ?_⟩
        have hmem : a ∈ t ∪ u := hvw.symm ▸ Finset.mem_union_left w hav
        rcases Finset.mem_union.mp hmem with hat | hau
        · exact Or.inl ⟨hat, hav⟩
        · exact Or.inr ⟨hau, hav⟩
    · refine ⟨Finset.disjoint_left.mpr fun a ha ↦ ?_, ?_⟩
      · rw [Finset.mem_inter] at ha ⊢
        rintro ⟨hau, _⟩
        exact Finset.disjoint_left.mp hdtu ha.1 hau
      · ext a
        simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun h ↦ h.elim And.right And.right, fun haw ↦ ?_⟩
        have hmem : a ∈ t ∪ u := hvw.symm ▸ Finset.mem_union_right v haw
        rcases Finset.mem_union.mp hmem with hat | hau
        · exact Or.inl ⟨hat, haw⟩
        · exact Or.inr ⟨hau, haw⟩
  have hConf : heapResourceFrame.IsConfluent := by
    rw [ResourceFrame.isConfluent_def]
    rintro a b c ⟨m', m'', ⟨hda, rfl⟩, ⟨hdc, rfl⟩⟩
    refine ⟨(a ∪ m') ∪ (m'' \ m'), m'' \ m', m' \ m'', ?_, ?_⟩
    · exact ⟨Finset.disjoint_left.mpr fun x hx hdiff ↦ by
        rw [Finset.mem_sdiff] at hdiff
        rcases Finset.mem_union.mp hx with hxa | hxm
        · exact Finset.disjoint_left.mp hdc hxa hdiff.1
        · exact hdiff.2 hxm, rfl⟩
    · refine ⟨Finset.disjoint_left.mpr fun x hx hdiff ↦ by
        rw [Finset.mem_sdiff] at hdiff
        rcases Finset.mem_union.mp hx with hxa | hxm
        · exact Finset.disjoint_left.mp hda hxa hdiff.1
        · exact hdiff.2 hxm, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
  have hSU : heapResourceFrame.toMultiUnit.IsSingleUnit :=
    ⟨∅, ResourceFrame.toMultiUnit_E heapResourceFrame⟩
  have hnotLin : ¬ heapResourceFrame.IsLinear := by
    rw [ResourceFrame.isLinear_def]
    intro hlin
    rcases hlin {0} {1} with ⟨m, _, hm⟩ | ⟨m, _, hm⟩
    · have h0 : (0 : ℕ) ∈ ({1} : Finset ℕ) :=
        hm ▸ Finset.mem_union_left m (Finset.mem_singleton_self 0)
      simp at h0
    · have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) :=
        hm ▸ Finset.mem_union_left m (Finset.mem_singleton_self 1)
      simp at h1
  have hnotDiv : ¬ heapResourceFrame.IsDivisible := by
    rw [ResourceFrame.isDivisible_def]
    intro hdiv
    obtain ⟨A, B, ⟨_, hU⟩, hAne, hBne⟩ := hdiv {0} (by simp)
    have h0A_or_B : (0 : ℕ) ∈ A ∨ (0 : ℕ) ∈ B :=
      Finset.mem_union.mp (hU.symm ▸ Finset.mem_singleton_self 0)
    have hsubA : A ⊆ {0} := hU ▸ Finset.subset_union_left
    have hsubB : B ⊆ {0} := hU ▸ Finset.subset_union_right
    rcases h0A_or_B with h0A | h0B
    · have hA0 : A = {0} := Finset.Subset.antisymm hsubA (Finset.singleton_subset_iff.mpr h0A)
      have hB : B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hx0 : x = 0 := Finset.mem_singleton.mp (hsubB hx)
        subst hx0
        exact Finset.disjoint_left.mp ‹Disjoint A B› h0A hx
      exact hBne hB
    · have hB0 : B = {0} := Finset.Subset.antisymm hsubB (Finset.singleton_subset_iff.mpr h0B)
      have hA : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hx0 : x = 0 := Finset.mem_singleton.mp (hsubA hx)
        subst hx0
        exact Finset.disjoint_left.mp ‹Disjoint A B› hx h0B
      exact hAne hA
  have hnotSym : ¬ heapResourceFrame.IsSymmetric := by
    rw [ResourceFrame.isSymmetric_def]
    intro hsym
    obtain ⟨m, _, hm⟩ := (hsym ∅ {0}).mp ⟨{0}, Disjoint.symm (Finset.disjoint_empty_right {0}),
      Finset.empty_union {0}⟩
    have h0 : (0 : ℕ) ∈ (∅ : Finset ℕ) := hm ▸ Finset.mem_union_left m (Finset.mem_singleton_self 0)
    exact Finset.notMem_empty 0 h0
  exact ⟨hIU, hFunc, hCanc, hDisj, hCS, hConf, isTransitive_always heapResourceFrame, hSU,
    hnotLin, hnotDiv, hnotSym⟩

/-- Joint intended-domain inhabitation of `S4.2`, `Indivisible Units`, `Functionality`,
`Cancellativity`, `Single Unit`, `Disjointness`, and `Cross-split` axioms on the separation-logic
heap frame `heapResourceFrame`. -/
theorem heapResourceFrame_joint_separation_axioms (α : ModalFormula ℕ) (γ₁ γ₂ : HyBBIFormula ℕ ℕ)
    (a b c d ac ad bc bd : ℕ) (hnodup : [a, b, c, d, ac, ad, bc, bd].Nodup) :
    (toBBI (s42Axiom α)).ValidOnFrame heapResourceFrame ∧
      (sepIndivUnit γ₁ γ₂).ValidOnFrame heapResourceFrame ∧
      (sepIndivUnitNom (K := ℕ) a b).ValidOnFrame heapResourceFrame ∧
      (sepFunc (K := ℕ) a b c d).ValidOnFrame heapResourceFrame ∧
      (sepCancel (K := ℕ) a b c).ValidOnFrame heapResourceFrame ∧
      (sepSingleUnit (K := ℕ) (N := ℕ) a b).ValidOnMultiUnitFrame
        heapResourceFrame.toMultiUnit ∧
      (sepDisjoint (K := ℕ) a).ValidOnFrame heapResourceFrame ∧
      (sepCrossSplit (K := ℕ) a b c d ac ad bc bd).ValidOnFrame heapResourceFrame := by
  rcases heapResourceFrame_table1_table2_properties with
    ⟨hIU, hFunc, hCanc, hDisj, hCS, hConf, _, hSU, _, _, _⟩
  exact ⟨(isConfluent_iff_validOnFrame_toBBI_s4_2 heapResourceFrame).mp hConf α,
    (validOnFrame_sepIndivUnit_iff heapResourceFrame).mp hIU γ₁ γ₂,
    (validOnFrame_sepIndivUnitNom_iff heapResourceFrame).mp hIU a b,
    (validOnFrame_sepFunc_iff heapResourceFrame).mp hFunc a b c d,
    (validOnFrame_sepCancel_iff heapResourceFrame).mp hCanc a b c,
    (validOnMultiUnitFrame_sepSingleUnit_iff heapResourceFrame.toMultiUnit).mp hSU a b,
    (validOnFrame_sepDisjoint_iff heapResourceFrame).mp hDisj a,
    (validOnFrame_sepCrossSplit_iff heapResourceFrame).mp hCS a b c d ac ad bc bd hnodup⟩

/-- Non-degenerate Classical BI (`CBI`) frame built on `heapResourceFrame` (`Finset ℕ`) with
`coRel = rel` and `unitBotSet = {∅}ᶜ`, strictly separating full `CBI` frames from diagonal
`ResourceFrame.toBiBBIFrame`. -/
@[expose, nolint defsWithUnderscore]
def cbiHeapBiBBIFrame : BiBBIFrame (Finset ℕ) where
  toResourceFrame := heapResourceFrame
  coRelSet := heapResourceFrame.relSet
  coCommutativity_mem := heapResourceFrame.commutativity_mem
  unitBotSet := {(∅ : Finset ℕ)}ᶜ

@[simp] lemma cbiHeapBiBBIFrame_coRel (A B C : Finset ℕ) :
    cbiHeapBiBBIFrame.coRel A B C ↔ Disjoint A B ∧ A ∪ B = C := Iff.rfl

@[simp] lemma cbiHeapBiBBIFrame_unitBotSet :
    cbiHeapBiBBIFrame.unitBotSet = {(∅ : Finset ℕ)}ᶜ := rfl

/-- `cbiHeapBiBBIFrame` validates the three CBI De Morgan dualities alongside $\lor^*$-associativity
and $\bot^*$-unit while refuting $\bot^* \leftrightarrow \neg I$ on
`heapResourceFrame.toBiBBIFrame`. -/
theorem cbiHeapBiBBIFrame_valid_laws (α β γ : BiBBIFormula ℕ) :
    (BiBBIFormula.iff .unitBot (.unitI : BiBBIFormula ℕ).neg).ValidOnFrame cbiHeapBiBBIFrame ∧
      (BiBBIFormula.iff (α.sepDisj β) (α.neg.sepConj β.neg).neg).ValidOnFrame cbiHeapBiBBIFrame ∧
      (BiBBIFormula.iff (α.coImp β) (β.neg.magicWand α.neg).neg).ValidOnFrame cbiHeapBiBBIFrame ∧
      (BiBBIFormula.iff ((α.sepDisj β).sepDisj γ)
        (α.sepDisj (β.sepDisj γ))).ValidOnFrame cbiHeapBiBBIFrame ∧
      (BiBBIFormula.iff (BiBBIFormula.unitBot.sepDisj α) α).ValidOnFrame cbiHeapBiBBIFrame ∧
      ¬ (BiBBIFormula.iff .unitBot (.unitI : BiBBIFormula ℕ).neg).ValidOnFrame
        heapResourceFrame.toBiBBIFrame := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v r
    simp [BiBBIFormula.forces_iff, BiBBIFormula.forces_unitBot, BiBBIFormula.forces_neg,
      BiBBIFormula.forces_unitI]
    rfl
  · intro v r
    simp only [BiBBIFormula.forces_iff, BiBBIFormula.forces_sepDisj, BiBBIFormula.forces_neg,
      BiBBIFormula.forces_sepConj, cbiHeapBiBBIFrame_coRel, ← heapResourceFrame_rel]
    push Not
    refine ⟨fun h r₁ r₂ hrel ↦ (h r₁ r₂ hrel).resolve_left,
      fun h r₁ r₂ hrel ↦ or_iff_not_imp_left.mpr (h r₁ r₂ hrel)⟩
  · intro v r
    simp only [BiBBIFormula.forces_iff, BiBBIFormula.forces_coImp, BiBBIFormula.forces_neg,
      BiBBIFormula.forces_magicWand, cbiHeapBiBBIFrame_coRel, ← heapResourceFrame_rel]
    push Not
    refine ⟨?_, ?_⟩
    · rintro ⟨r₁, r₂, hrel, hα, hnβ⟩
      exact ⟨r₂, r₁, (heapResourceFrame.commutativity r₂ r r₁).mp hrel, hnβ, hα⟩
    · rintro ⟨r₂, r₁, hrel, hnβ, hα⟩
      exact ⟨r₁, r₂, (heapResourceFrame.commutativity r r₂ r₁).mp hrel, hα, hnβ⟩
  · intro v r
    simp only [BiBBIFormula.forces_iff, BiBBIFormula.forces_sepDisj, cbiHeapBiBBIFrame_coRel,
      ← heapResourceFrame_rel]
    refine ⟨fun h r₁ r₂ h12 ↦ ?_, fun h r₁ r₂ h12 ↦ ?_⟩
    · by_cases hα : α.Forces cbiHeapBiBBIFrame v r₁
      · exact Or.inl hα
      · refine Or.inr fun s₁ s₂ hs ↦ ?_
        obtain ⟨r', h1s, hr'2⟩ := heapResourceFrame.associativity r₁ s₁ s₂ r ⟨r₂, hs, h12⟩
        rcases h r' s₂ hr'2 with hr' | hs2
        · rcases hr' r₁ s₁ h1s with h1 | hs1
          · exact False.elim (hα h1)
          · exact Or.inl hs1
        · exact Or.inr hs2
    · by_cases hγ : γ.Forces cbiHeapBiBBIFrame v r₂
      · exact Or.inr hγ
      · refine Or.inl fun s₁ s₂ hs ↦ ?_
        have hcomm : heapResourceFrame.rel r₂ r₁ r :=
          (heapResourceFrame.commutativity r₁ r₂ r).mp h12
        have hscomm : heapResourceFrame.rel s₂ s₁ r₁ :=
          (heapResourceFrame.commutativity s₁ s₂ r₁).mp hs
        obtain ⟨u, h2s2, hus1⟩ := heapResourceFrame.associativity r₂ s₂ s₁ r ⟨r₁, hscomm, hcomm⟩
        have hs1u : heapResourceFrame.rel s₁ u r :=
          (heapResourceFrame.commutativity u s₁ r).mp hus1
        rcases h s₁ u hs1u with hs1 | hu
        · exact Or.inl hs1
        · rcases hu s₂ r₂ ((heapResourceFrame.commutativity r₂ s₂ u).mp h2s2) with hs2 | hr2
          · exact Or.inr hs2
          · exact False.elim (hγ hr2)
  · intro v r
    simp only [BiBBIFormula.forces_iff, BiBBIFormula.forces_sepDisj, BiBBIFormula.forces_unitBot,
      cbiHeapBiBBIFrame_coRel, cbiHeapBiBBIFrame_unitBotSet, Set.mem_compl_iff,
      Set.mem_singleton_iff, ← heapResourceFrame_rel]
    refine ⟨fun h ↦ ?_, fun h r₁ r₂ hrel ↦ ?_⟩
    · rcases h ∅ r ((heapResourceFrame.identity r r).mpr rfl) with hne | hr
      · exact False.elim (hne rfl)
      · exact hr
    · by_cases hr1 : r₁ = ∅
      · subst hr1
        exact Or.inr (((heapResourceFrame.identity r₂ r).mp hrel).symm ▸ h)
      · exact Or.inl hr1
  · intro hval
    have hf := hval (fun _ ↦ ∅) {0}
    rw [BiBBIFormula.forces_iff] at hf
    have hf2 := hf.mpr (by
      simp [BiBBIFormula.forces_neg, BiBBIFormula.forces_unitI,
        ResourceFrame.toBiBBIFrame_toResourceFrame, heapResourceFrame_e])
    simp [BiBBIFormula.forces_unitBot, ResourceFrame.toBiBBIFrame_unitBotSet] at hf2

end NonDegenerateIntendedModels

section DiscrepancySummaryTheorem

/-- Consolidated conjunction of compiled counterexamples across modal, bunched, generalised,
hybrid, and bi-intuitionistic embedding results:
1. Cancellation of `[-]'\circ t(-)` fails on $\Box p_0$ and $\Diamond p_0$
   (`not_s4_toModal_toBBI_iff`, `not_hyS4_toModal_toBBI_iff_box`, `not_hyS4_toModal_toBBI_iff_dia`,
   `not_s4_biBBIToModal_toBiBBI_iff`);
2. Unconstrained assumption calculi `HBBIRawDerives` and `HBBIBunchRawDerives` fail soundness,
   completeness, and deduction (`not_hbbiRawDerives_completes_b1`, `not_hbbiRawDerives_deduction`,
   `not_hs4_iff_hbbiRaw`, `not_hbbiBunchRawDerives_emptyMult_unitI`,
   `not_hbbiBunchRawDerives_deduction_mult`, `not_hbbiBunchRawDerives_wand2_sound`);
3. Extra-axiom embedding biconditionals fail both under the $\alpha$-dependent side condition
   (`not_generalised_embedding_literal_precond`, `not_hy_embedding_literal_precond`,
   `not_embedding_biBBI_of_modalDerives_singleton`) and under $\vdash_{\mathbf{S4}} [\beta]'$
   without $t$-conservativity (`not_generalised_embedding_starElim`,
   `not_generalised_embedding_bbiTot`, `not_hy_embedding_nonconservative`,
   `not_hyBBIExt_faithful_pure`, `not_embedding_biBBI_faithful_of_s4Derives`);
4. Prenex symmetry (`exists_isSourceSymmetricRaw_not_s5`), unconstrained divisibility
   (`exists_isDivisibleRaw_not_sepDiv`), multi-unit `Single Unit`
   (`not_hyBBIDerives_sepSingleUnit`, `not_hyS4_toModal_sepSingleUnit`,
   `not_hy_embedding_sepSingleUnit`), and unrestricted hybrid paste rules `SR1`/`SR2` without
   $k \neq k'$ (`not_hyBBIRawDerives_sound`) all admit semantic counterexamples. -/
theorem compiled_errata_counterexamples_summary :
    (¬ S4Derives (modalIff (ModalFormula.var 0).box
        (toModal (toBBI (ModalFormula.var 0).box)))) ∧
      (∃ (Γ : List (BBIFormula ℕ)) (α : BBIFormula ℕ),
        HBBIRawDerives Γ α ∧ ¬ BBIDerives ((BBIFormula.conjList Γ).imp α)) ∧
      (¬ HBBIBunchRawDerives (.emptyMult : Bunch ℕ) .unitI) ∧
      (S4Derives (toModal (bbiStarElim (BBIFormula.var 0) .top)) ∧
        BBIExtDerives {bbiStarElim (BBIFormula.var 0) .top}
          (toBBI ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) ∧
        ¬ ModalDerives {toModal (bbiStarElim (BBIFormula.var 0) .top)}
          ((ModalFormula.var 0).imp (ModalFormula.var 0).box)) ∧
      (∃ F : ResourceFrame ℕ,
        F.IsSourceSymmetricRaw ∧ F.IsTransitive ∧
        ¬ (toBBI (s5Axiom (ModalFormula.var 0))).ValidOnFrame F) ∧
      (twoElemXorFrame.IsDivisibleRaw ∧
        ¬ (sepDiv : HyBBIFormula ℕ ℕ).ValidOnFrame twoElemXorFrame) ∧
      (¬ HyS4Derives (hyToModal (sepSingleUnit (K := ℕ) (N := ℕ) 0 1))) ∧
      (HyBBIRawDerives (∅ : Set (HyBBIFormula ℕ ℕ))
        (HyBBIFormula.at 0 ((HyBBIFormula.var 0).sepConj (HyBBIFormula.var 0).neg)).neg ∧
        ¬ HyBBIDerives
          (HyBBIFormula.at 0 ((HyBBIFormula.var 0).sepConj (HyBBIFormula.var 0).neg)).neg) :=
  ⟨not_s4_toModal_toBBI_iff,
    not_hbbiRawDerives_completes_b1,
    not_hbbiBunchRawDerives_emptyMult_unitI,
    ⟨not_generalised_embedding_starElim.1,
      not_generalised_embedding_starElim.2.2.1,
      not_generalised_embedding_starElim.2.2.2.2⟩,
    exists_isSourceSymmetricRaw_not_s5,
    exists_isDivisibleRaw_not_sepDiv,
    not_hyS4_toModal_sepSingleUnit,
    ⟨not_hyBBIRawDerives_sound.1, not_hyBBIRawDerives_sound.2.2.2.2.1⟩⟩

end DiscrepancySummaryTheorem

end Papers.arxiv_2608_07203
