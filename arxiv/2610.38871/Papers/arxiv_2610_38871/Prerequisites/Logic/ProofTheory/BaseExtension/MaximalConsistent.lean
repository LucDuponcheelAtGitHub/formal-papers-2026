module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Joaquim T.
Waddington, Elaine Pimentel, "Connecting Base-Extension Semantics, Beth Semantics, and Ecumenical
Logic", arXiv:2610.38871 (v1), https://arxiv.org/abs/2610.38871. Original paper copyright (c)
2026 Victor Barroso-Nascimento, Joaquim T. Waddington, Elaine Pimentel, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/,
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs were translated and formalized in
Lean 4; no endorsement by or affiliation with the original authors or copyright holders is
implied. See README.md. -/

public import PaperLib.Logic.ProofTheory.BaseExtension.Defs
public import Mathlib.Order.Zorn

/-!
# Maximal Consistent Bases and Chain Completeness

Lindenbaum-style maximal consistent extensions of atomic bases, syntactic dichotomy
(`⊢_M p ∨ p ⊢_M bot`), consistency of unions along maximal chains in `ConsistentBase bot`,
existence of a maximal consistent element on every maximal chain, and the chain-union containment
property.

## Main definitions

- `PaperLib.BaseExtension.ConsistentBase.IsMaximalConsistent`: maximal consistent bases in
  `ConsistentBase bot`.

## Main results

- `PaperLib.BaseExtension.isConsistent_sUnion_chain`: consistency of the union of any inclusion
  chain of consistent atomic bases.
- `PaperLib.BaseExtension.ConsistentBase.exists_isMaximalConsistent_superset`: every consistent
  base extends to a maximal consistent base (via Zorn's Lemma).
- `PaperLib.BaseExtension.ConsistentBase.IsMaximalConsistent.mem_ofAtom_of_not_derives_bot`,
  `PaperLib.BaseExtension.ConsistentBase.IsMaximalConsistent.derives_or_derives_bot`: every
  maximal consistent base `M` contains `AtomicRule.ofAtom p` whenever `p ⊬_M bot`, and satisfies
  `⊢_M p ∨ p ⊢_M bot` for every basic sentence `p`.
- `PaperLib.BaseExtension.ConsistentBase.exists_superset_mem_flag_of_finset`,
  `PaperLib.BaseExtension.ConsistentBase.isConsistent_iUnion_flag`,
  `PaperLib.BaseExtension.ConsistentBase.exists_isMaximalConsistent_mem_flag`,
  `PaperLib.BaseExtension.ConsistentBase.exists_superset_mem_flag`: every maximal chain `α` in
  `ConsistentBase bot` has a consistent union, contains a maximal consistent base `M`, and
  captures every consistent base contained in `⋃ T ∈ α, T.rules`.

## References

- D. van Dalen, *Logic and Structure*, Universitext, Springer, 1980, DOI
  `10.1007/978-1-4471-4558-5`.
- W. Hodges, *A Shorter Model Theory*, Cambridge University Press, 1997, ISBN `0521587131`.
- K. Tent and M. Ziegler, *A Course in Model Theory*, Lecture Notes in Logic, Cambridge University
  Press, 2012, DOI `10.1017/cbo9781139015417`.
-/

public section

universe u

namespace PaperLib.BaseExtension

private lemma finset_subset_sUnion_chain {α : Type u} {C : Set (Set α)}
    (hC : IsChain (· ⊆ ·) C) {F : Finset α} (hF : (F : Set α) ⊆ ⋃₀ C) :
    F = ∅ ∨ ∃ S ∈ C, (F : Set α) ⊆ S := by
  classical
  induction F using Finset.induction with
  | empty => exact Or.inl rfl
  | @insert x F hx ih =>
    have hxC : x ∈ ⋃₀ C := hF (Finset.mem_coe.mpr (Finset.mem_insert_self x F))
    obtain ⟨S₁, hS₁C, hxS₁⟩ := hxC
    have hF' : (F : Set α) ⊆ ⋃₀ C :=
      Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert x F)) hF
    rcases ih hF' with rfl | ⟨S₂, hS₂C, hFS₂⟩
    · refine Or.inr ⟨S₁, hS₁C, ?_⟩
      simpa using hxS₁
    · rcases hC.total hS₁C hS₂C with h12 | h21
      · refine Or.inr ⟨S₂, hS₂C, ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨h12 hxS₁, hFS₂⟩
      · refine Or.inr ⟨S₁, hS₁C, ?_⟩
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hxS₁, hFS₂.trans h21⟩

/-- The union of any inclusion chain of consistent atomic bases is consistent. -/
theorem isConsistent_sUnion_chain {At : Type u} {bot : At}
    {C : Set (Set (AtomicRule At))} (hC : IsChain (· ⊆ ·) C)
    (hcons : ∀ S ∈ C, IsConsistent bot S) : IsConsistent bot (⋃₀ C) := by
  intro hd
  obtain ⟨F, hFsub, hFder⟩ := hd.exists_finset_rules_subset
  rcases finset_subset_sUnion_chain hC hFsub with rfl | ⟨S, hSC, hFS⟩
  · exact isConsistent_empty bot (by simpa using hFder)
  · exact hcons S hSC (hFder.mono_base hFS)

namespace ConsistentBase

variable {At : Type u} {bot : At}

/-- A consistent base `M` is maximal consistent if every consistent extension `T ≥ M` equals
`M`. -/
@[expose]
def IsMaximalConsistent (M : ConsistentBase bot) : Prop :=
  ∀ T : ConsistentBase bot, M ≤ T → M = T

/-- Characterization of `IsMaximalConsistent M` via extensions in `ConsistentBase bot`. -/
theorem isMaximalConsistent_iff (M : ConsistentBase bot) :
    M.IsMaximalConsistent ↔ ∀ T : ConsistentBase bot, M ≤ T → M = T := Iff.rfl

/-- A consistent base `T` extends a maximal consistent base `M` iff `M = T`. -/
@[simp]
theorem IsMaximalConsistent.le_iff {M T : ConsistentBase bot} (hM : M.IsMaximalConsistent) :
    M ≤ T ↔ M = T :=
  ⟨fun h ↦ hM T h, fun h ↦ h.le⟩

/-- Every consistent base extends to a maximal consistent base. -/
theorem exists_isMaximalConsistent_superset (S : ConsistentBase bot) :
    ∃ M : ConsistentBase bot, S ≤ M ∧ M.IsMaximalConsistent := by
  let ℱ : Set (Set (AtomicRule At)) := {R | IsConsistent bot R}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ ℱ, ∀ R ∈ C, R ⊆ ub := by
    intro C hCF hC _
    exact ⟨⋃₀ C, isConsistent_sUnion_chain hC (fun R hR ↦ hCF hR),
      fun R hR ↦ Set.subset_sUnion_of_mem hR⟩
  obtain ⟨M_rules, hSM, hM_max⟩ := zorn_subset_nonempty ℱ hchain S.rules S.consistent
  refine ⟨⟨M_rules, hM_max.prop⟩, hSM, fun T hMT ↦ ConsistentBase.ext ?_⟩
  exact hM_max.eq_of_le T.consistent hMT

/-- If `p` does not derive `bot` in a maximal consistent base `M`, then the atomic axiom for `p`
already belongs to `M.rules`. -/
theorem IsMaximalConsistent.mem_ofAtom_of_not_derives_bot {M : ConsistentBase bot}
    (hM : M.IsMaximalConsistent) {p : At} (hnot : ¬ AtomicDerives M.rules {p} bot) :
    AtomicRule.ofAtom p ∈ M.rules := by
  have hcons : IsConsistent bot (insert (AtomicRule.ofAtom p) M.rules) :=
    (isConsistent_insert_axiom_iff bot M.rules p).mpr hnot
  let M' : ConsistentBase bot := ⟨insert (AtomicRule.ofAtom p) M.rules, hcons⟩
  have hle : M ≤ M' := Set.subset_insert _ _
  have heq : M = M' := hM M' hle
  rw [heq]
  exact Set.mem_insert _ _

/-- Syntactic dichotomy for a maximal consistent base `M`: for every basic sentence `p`, either
`⊢_M p` or `p ⊢_M bot`. -/
theorem IsMaximalConsistent.derives_or_derives_bot {M : ConsistentBase bot}
    (hM : M.IsMaximalConsistent) (p : At) :
    AtomicDerives M.rules ∅ p ∨ AtomicDerives M.rules {p} bot := by
  by_cases hbot : AtomicDerives M.rules {p} bot
  · exact Or.inr hbot
  · exact Or.inl
      (AtomicDerives.rule (hM.mem_ofAtom_of_not_derives_bot hbot)
        (fun _ hp ↦ absurd hp List.not_mem_nil))

/-- Any finite set of atomic rules contained in the union of a maximal chain `α` in
`ConsistentBase bot` is already contained in a single member `T ∈ α`. -/
theorem exists_superset_mem_flag_of_finset (α : Flag (ConsistentBase bot))
    {F : Finset (AtomicRule At)} (hF : (F : Set (AtomicRule At)) ⊆ ⋃ T ∈ α, T.rules) :
    ∃ T ∈ α, (F : Set (AtomicRule At)) ⊆ T.rules := by
  classical
  induction F using Finset.induction with
  | empty =>
    exact ⟨⊥, α.bot_mem, by simp⟩
  | @insert r F _ ih =>
    have hrU : r ∈ ⋃ T ∈ α, T.rules := hF (Finset.mem_coe.mpr (Finset.mem_insert_self r F))
    obtain ⟨T₁, hT₁α, hrT₁⟩ := Set.mem_iUnion₂.mp hrU
    have hF' : (F : Set (AtomicRule At)) ⊆ ⋃ T ∈ α, T.rules :=
      Set.Subset.trans (Finset.coe_subset.mpr (Finset.subset_insert r F)) hF
    obtain ⟨T₂, hT₂α, hFT₂⟩ := ih hF'
    rcases α.le_or_le hT₁α hT₂α with h12 | h21
    · refine ⟨T₂, hT₂α, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨h12 hrT₁, hFT₂⟩
    · refine ⟨T₁, hT₁α, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hrT₁, hFT₂.trans h21⟩

/-- The union of all bases along a maximal chain `α` in `ConsistentBase bot` is consistent. -/
theorem isConsistent_iUnion_flag (α : Flag (ConsistentBase bot)) :
    IsConsistent bot (⋃ T ∈ α, T.rules) := by
  intro hd
  obtain ⟨F, hFsub, hFder⟩ := hd.exists_finset_rules_subset
  obtain ⟨T, _, hFT⟩ := exists_superset_mem_flag_of_finset α hFsub
  exact T.consistent (hFder.mono_base hFT)

/-- Every maximal chain `α` in `ConsistentBase bot` contains a maximal consistent base `M`. -/
theorem exists_isMaximalConsistent_mem_flag (α : Flag (ConsistentBase bot)) :
    ∃ M : ConsistentBase bot, M ∈ α ∧ M.IsMaximalConsistent := by
  let U : ConsistentBase bot := ⟨⋃ T ∈ α, T.rules, isConsistent_iUnion_flag α⟩
  obtain ⟨M, hUM, hM⟩ := U.exists_isMaximalConsistent_superset
  have hcomp : ∀ T ∈ (α : Set (ConsistentBase bot)), M ≤ T ∨ T ≤ M := by
    intro T hTα
    refine Or.inr (Set.Subset.trans ?_ hUM)
    exact Set.subset_biUnion_of_mem hTα
  have hins : (α : Set (ConsistentBase bot)) = insert M (α : Set (ConsistentBase bot)) :=
    α.maxChain.2 (α.chain_le.insert fun T hT _ ↦ hcomp T hT) (Set.subset_insert M _)
  have hMα : M ∈ α := by
    change M ∈ (α : Set (ConsistentBase bot))
    rw [hins]
    exact Set.mem_insert M _
  exact ⟨M, hMα, hM⟩

/-- For any maximal chain `α` in `ConsistentBase bot` and any consistent base `S` contained in the
union `⋃ T ∈ α, T.rules`, there exists `T ∈ α` such that `S ≤ T`. -/
theorem exists_superset_mem_flag (α : Flag (ConsistentBase bot)) (S : ConsistentBase bot)
    (hsub : S.rules ⊆ ⋃ T ∈ α, T.rules) : ∃ T ∈ α, S ≤ T := by
  obtain ⟨M, hMα, hM⟩ := exists_isMaximalConsistent_mem_flag α
  refine ⟨M, hMα, hsub.trans (Set.iUnion₂_subset fun T hTα ↦ ?_)⟩
  rcases α.le_or_le hTα hMα with hTM | hMT
  · exact hTM
  · exact (hM T hMT).ge

end ConsistentBase

end PaperLib.BaseExtension
