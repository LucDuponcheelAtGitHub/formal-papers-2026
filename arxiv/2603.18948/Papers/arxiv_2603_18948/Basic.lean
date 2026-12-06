module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Jialuo Wang, Zixiang Xu,
   "Improvement on the Erdős-Kleitman conjecture via the KKL theorem", arXiv:2603.18948v1,
   https://arxiv.org/abs/2603.18948v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18948.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Disjoint Occurrence, Sections, and Saturated Set Families

Structural theorems on iterated disjoint occurrence, coordinate sections, the
Bucič–Letzter–Sudakov–Tran disjoint-occurrence inequality $|\mathcal{A} \Box \mathcal{B}| \le
|\overline{\mathcal{A}} \cap \mathcal{B}|$, and $s$-saturated set families from Sections 2–3 of
Ge, Wang, and Xu (`arXiv:2603.18948`), built on the core definitions in
`Papers.arxiv_2603_18948.Defs` using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_18948.mem_iterDisjointOcc_iff`: characterization of membership in
  $\mathcal{A}^{\Box m}$ via $m$-tuples of pairwise disjoint members of $\mathcal{A}$.
- `Papers.arxiv_2603_18948.sectionOut_disjSups`,
  `Papers.arxiv_2603_18948.sectionIn_disjSups`,
  `Papers.arxiv_2603_18948.sectionOut_compls_inter`,
  `Papers.arxiv_2603_18948.sectionIn_compls_inter`: coordinate-section identities for disjoint
  occurrence and family complementation.
- `Papers.arxiv_2603_18948.sectionOut_iterDisjointOcc`,
  `Papers.arxiv_2603_18948.sectionIn_iterDisjointOcc_succ`: section identities for iterated
  disjoint occurrence (Equation (1), `Improved_bound_on_s-saturated_families.tex:396`).
- `Papers.arxiv_2603_18948.card_disjSups_le_card_compls_inter`: the
  Bucič–Letzter–Sudakov–Tran disjoint-occurrence inequality $|\mathcal{A} \Box \mathcal{B}| \le
  |\overline{\mathcal{A}} \cap \mathcal{B}|$ for increasing families.
- `Papers.arxiv_2603_18948.IsMatchingSaturated.isUpperSet`: upward closure of $s$-saturated
  families for $s \ge 2$.
- `Papers.arxiv_2603_18948.IsMatchingSaturated.compls_compl_eq`,
  `Papers.arxiv_2603_18948.IsMatchingSaturated.compls_sdiff_univ_eq`: the duality identity
  $\overline{\mathcal{F}^c} = \mathcal{F}^{\Box (s - 1)}$ for $2 \le s \le |V| + 1$.
- `Papers.arxiv_2603_18948.IsMatchingSaturated.intersecting_iterDisjointOcc`,
  `Papers.arxiv_2603_18948.IsMatchingSaturated.card_iterDisjointOcc_le`: intersecting property
  and Erdős–Ko–Rado size bound for $\mathcal{F}^{\Box (s - 1)}$.
- `Papers.arxiv_2603_18948.exists_isMatchingSaturated_fin_three`,
  `Papers.arxiv_2603_18948.exists_isMatchingSaturated_domain_witness`: non-vacuity witnesses on
  `Fin 3`.

## Source correspondence

- `Improved_bound_on_s-saturated_families.tex`
  (`arXiv:2603.18948v1`):
  - Lemma 2.2 (`Improved_bound_on_s-saturated_families.tex:212-214`):
    `Papers.arxiv_2603_18948.card_disjSups_le_card_compls_inter`.
  - Proposition 2.3 (`Improved_bound_on_s-saturated_families.tex:217-219`):
    `Papers.arxiv_2603_18948.IsMatchingSaturated.isUpperSet`.
  - Proposition 2.4 (`Improved_bound_on_s-saturated_families.tex:224-228`):
    `Papers.arxiv_2603_18948.IsMatchingSaturated.compls_compl_eq`,
    `Papers.arxiv_2603_18948.IsMatchingSaturated.compls_sdiff_univ_eq`.
  - Section 3 (Equation (1), `Improved_bound_on_s-saturated_families.tex:396`):
    `Papers.arxiv_2603_18948.sectionOut_iterDisjointOcc`,
    `Papers.arxiv_2603_18948.sectionIn_iterDisjointOcc_succ`.

## Formalization notes

- Proposition 2.4 (`Improved_bound_on_s-saturated_families.tex:224-228`) requires $s \le n + 1$
  (explicit in the standing regime $2 \le s \le n + 1$ of Section 4); for $n = 1, s = 3$,
  $\mathcal{F} = \{\{0\}\}$ is $3$-saturated with
  $\overline{\mathcal{F}^c} = \{\{0\}\} \ne \emptyset = \mathcal{F}^{\Box 2}$.
-/

public section

namespace Papers.arxiv_2603_18948

open scoped FinsetFamily

/-! ### Iterated Disjoint Occurrence Characterization -/

section DisjointOcc

variable {α : Type*} [DecidableEq α] [Fintype α]

lemma mem_iterDisjointOcc_iff {𝒜 : Finset (Finset α)} {m : ℕ} (hm : 1 ≤ m) {X : Finset α} :
    X ∈ iterDisjointOcc 𝒜 m ↔
      ∃ f : Fin m → Finset α, (∀ i, f i ∈ 𝒜) ∧ Pairwise (Function.onFun Disjoint f) ∧
        Finset.univ.biUnion f = X := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d generalizing X with
  | zero =>
    simp only [Nat.add_zero, iterDisjointOcc_one]
    constructor
    · intro hX
      refine ⟨fun _ ↦ X, fun _ ↦ hX, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      ext a
      simp
    · rintro ⟨f, hf, _, rfl⟩
      have hu : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
      rw [hu, Finset.singleton_biUnion]
      exact hf 0
  | succ d ih =>
    have hd : 1 ≤ 1 + d := by omega
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, iterDisjointOcc_succ_of_pos 𝒜 hd,
      Finset.mem_disjSups]
    constructor
    · rintro ⟨A, hA, B, hB, hdisj, rfl⟩
      obtain ⟨f, hfA, hfdisj, rfl⟩ := (ih (X := A) hd).mp hA
      refine ⟨Fin.snoc f B, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hB
        · intro j
          simpa using hfA j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
        · intro h
          exact (h rfl).elim
        · intro j' _
          simp only [Function.onFun, Fin.snoc_last, Fin.snoc_castSucc]
          exact hdisj.symm.mono_right (Finset.subset_biUnion_of_mem f (Finset.mem_univ j'))
        · intro i' _
          simp only [Function.onFun, Fin.snoc_castSucc, Fin.snoc_last]
          exact hdisj.mono_left (Finset.subset_biUnion_of_mem f (Finset.mem_univ i'))
        · intro i' j' hij'
          have hne : i' ≠ j' := fun h ↦ hij' (congrArg Fin.castSucc h.symm)
          simp only [Function.onFun, Fin.snoc_castSucc]
          exact hfdisj hne.symm
      · ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, hi⟩
          revert hi
          refine Fin.lastCases ?_ ?_ i
          · intro hlast
            rw [Fin.snoc_last] at hlast
            exact Or.inr hlast
          · intro j hj
            rw [Fin.snoc_castSucc] at hj
            exact Or.inl ⟨j, hj⟩
        · rintro (⟨j, hj⟩ | hB')
          · exact ⟨j.castSucc, by simpa using hj⟩
          · exact ⟨Fin.last _, by simpa using hB'⟩
    · rintro ⟨f, hf, hfdisj, rfl⟩
      refine ⟨Finset.univ.biUnion (Fin.init f), (ih (X := Finset.univ.biUnion (Fin.init f)) hd).mpr
        ⟨Fin.init f, fun i ↦ hf i.castSucc, fun i j hij ↦
          hfdisj (fun h ↦ hij (Fin.castSucc_inj.mp h)), rfl⟩,
        f (Fin.last _), hf (Fin.last _), ?_, ?_⟩
      · rw [Finset.disjoint_biUnion_left]
        intro i _
        exact hfdisj (Fin.castSucc_lt_last i).ne
      · ext a
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.init]
        constructor
        · rintro (⟨i, hi⟩ | hlast)
          · exact ⟨i.castSucc, hi⟩
          · exact ⟨Fin.last _, hlast⟩
        · rintro ⟨i, hi⟩
          revert hi
          refine Fin.lastCases ?_ ?_ i
          · intro hlast
            exact Or.inr hlast
          · intro j hj
            exact Or.inl ⟨j, hj⟩

end DisjointOcc

/-! ### Coordinate Section Identities -/

section Sections

variable {α : Type*} [DecidableEq α]

lemma sectionOut_disjSups (x : α) (𝒜 ℬ : Finset (Finset α)) :
    sectionOut x (𝒜 ○ ℬ) = sectionOut x 𝒜 ○ sectionOut x ℬ := by
  ext X
  simp only [mem_sectionOut, Finset.mem_disjSups]
  constructor
  · rintro ⟨A, hA, B, hB, hdisj, hU⟩
    have hxU : x ∉ liftSubtype x X := notMem_liftSubtype x X
    rw [← hU, Finset.mem_union, not_or] at hxU
    refine ⟨A.subtype (· ≠ x), ?_, B.subtype (· ≠ x), ?_, ?_, ?_⟩
    · rwa [liftSubtype_subtype_of_notMem hxU.1]
    · rwa [liftSubtype_subtype_of_notMem hxU.2]
    · rw [← liftSubtype_disjoint_iff, liftSubtype_subtype_of_notMem hxU.1,
        liftSubtype_subtype_of_notMem hxU.2]
      exact hdisj
    · apply liftSubtype_injective x
      rw [liftSubtype_union, liftSubtype_subtype_of_notMem hxU.1,
        liftSubtype_subtype_of_notMem hxU.2, hU]
  · rintro ⟨A, hA, B, hB, hdisj, rfl⟩
    exact ⟨liftSubtype x A, hA, liftSubtype x B, hB,
      liftSubtype_disjoint_iff.mpr hdisj, (liftSubtype_union x A B).symm⟩

lemma sectionIn_disjSups (x : α) (𝒜 ℬ : Finset (Finset α)) :
    sectionIn x (𝒜 ○ ℬ) =
      sectionIn x 𝒜 ○ sectionOut x ℬ ∪ sectionOut x 𝒜 ○ sectionIn x ℬ := by
  ext X
  simp only [mem_sectionIn, Finset.mem_union, Finset.mem_disjSups]
  constructor
  · rintro ⟨A, hA, B, hB, hdisj, hU⟩
    have hxU : x ∈ A ∪ B := hU ▸ Finset.mem_insert_self x _
    rcases Finset.mem_union.mp hxU with hxA | hxB
    · have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
      refine Or.inl ⟨A.subtype (· ≠ x), ?_, B.subtype (· ≠ x), ?_, ?_, ?_⟩
      · rwa [insert_liftSubtype_subtype_of_mem hxA]
      · rw [mem_sectionOut, liftSubtype_subtype_of_notMem hxB]
        exact hB
      · rw [← liftSubtype_disjoint_iff, liftSubtype_subtype_of_notMem hxB]
        exact hdisj.mono_left (fun y hy ↦ by
          rw [← insert_liftSubtype_subtype_of_mem hxA]
          exact Finset.mem_insert_of_mem hy)
      · apply insert_liftSubtype_injective x
        dsimp only
        rw [liftSubtype_union, ← Finset.insert_union, insert_liftSubtype_subtype_of_mem hxA,
          liftSubtype_subtype_of_notMem hxB, hU]
    · have hxA : x ∉ A := Finset.disjoint_right.mp hdisj hxB
      refine Or.inr ⟨A.subtype (· ≠ x), ?_, B.subtype (· ≠ x), ?_, ?_, ?_⟩
      · rw [mem_sectionOut, liftSubtype_subtype_of_notMem hxA]
        exact hA
      · rwa [insert_liftSubtype_subtype_of_mem hxB]
      · rw [← liftSubtype_disjoint_iff, liftSubtype_subtype_of_notMem hxA]
        exact hdisj.mono_right (fun y hy ↦ by
          rw [← insert_liftSubtype_subtype_of_mem hxB]
          exact Finset.mem_insert_of_mem hy)
      · apply insert_liftSubtype_injective x
        dsimp only
        rw [liftSubtype_union, ← Finset.union_insert, liftSubtype_subtype_of_notMem hxA,
          insert_liftSubtype_subtype_of_mem hxB, hU]
  · rintro (⟨A, hA, B, hB, hdisj, rfl⟩ | ⟨A, hA, B, hB, hdisj, rfl⟩)
    · refine ⟨insert x (liftSubtype x A), hA, liftSubtype x B, mem_sectionOut.mp hB, ?_, ?_⟩
      · exact Finset.disjoint_insert_left.mpr
          ⟨notMem_liftSubtype x B, liftSubtype_disjoint_iff.mpr hdisj⟩
      · rw [Finset.insert_union, liftSubtype_union]
    · refine ⟨liftSubtype x A, mem_sectionOut.mp hA, insert x (liftSubtype x B), hB, ?_, ?_⟩
      · exact Finset.disjoint_insert_right.mpr
          ⟨notMem_liftSubtype x A, liftSubtype_disjoint_iff.mpr hdisj⟩
      · rw [Finset.union_insert, liftSubtype_union]

section SectionsFintype

variable [Fintype α]

lemma sectionOut_univ (x : α) :
    sectionOut x (Finset.univ : Finset (Finset α)) = Finset.univ := by
  ext A
  simp

lemma sectionIn_univ (x : α) :
    sectionIn x (Finset.univ : Finset (Finset α)) = Finset.univ := by
  ext A
  simp

lemma sectionOut_iterDisjointOcc (x : α) (ℱ : Finset (Finset α)) (m : ℕ) :
    sectionOut x (iterDisjointOcc ℱ m) = iterDisjointOcc (sectionOut x ℱ) m := by
  cases m with
  | zero => simp [sectionOut_univ]
  | succ m =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterDisjointOcc_succ_of_pos ℱ (Nat.succ_pos m),
        iterDisjointOcc_succ_of_pos (sectionOut x ℱ) (Nat.succ_pos m),
        sectionOut_disjSups, ih]

lemma sectionIn_iterDisjointOcc_succ {x : α} {ℱ : Finset (Finset α)}
    (hℱ : IsUpperSet (ℱ : Set (Finset α))) (m : ℕ) :
    sectionIn x (iterDisjointOcc ℱ (m + 1)) =
      sectionIn x ℱ ○ iterDisjointOcc (sectionOut x ℱ) m := by
  induction m with
  | zero =>
    rw [zero_add, iterDisjointOcc_one, iterDisjointOcc_zero, Finset.disjSups_comm,
      disjSups_univ_of_isUpperSet (isUpperSet_sectionIn hℱ)]
  | succ m ih =>
    rw [iterDisjointOcc_succ_of_isUpperSet hℱ (m + 1), sectionIn_disjSups,
      sectionOut_iterDisjointOcc, ih, Finset.disjSups_assoc,
      ← iterDisjointOcc_succ_of_isUpperSet (isUpperSet_sectionOut hℱ) m,
      Finset.disjSups_comm (iterDisjointOcc (sectionOut x ℱ) (m + 1)), Finset.union_self]

lemma sectionOut_compls_inter (x : α) (𝒜 ℬ : Finset (Finset α)) :
    sectionOut x (𝒜ᶜˢ ∩ ℬ) = (sectionIn x 𝒜)ᶜˢ ∩ sectionOut x ℬ := by
  ext A
  simp [compl_liftSubtype]

lemma sectionIn_compls_inter (x : α) (𝒜 ℬ : Finset (Finset α)) :
    sectionIn x (𝒜ᶜˢ ∩ ℬ) = (sectionOut x 𝒜)ᶜˢ ∩ sectionIn x ℬ := by
  ext A
  simp only [Finset.mem_inter, mem_sectionIn, Finset.mem_compls, compl_insert_liftSubtype,
    mem_sectionOut]

end SectionsFintype

end Sections

/-! ### Disjoint-Occurrence Inequality (Lemma 2.2) -/

section DisjointOccBound

private theorem card_disjSups_le_card_compls_inter_aux :
    ∀ (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α],
      Fintype.card α = n →
      ∀ {𝒜 ℬ : Finset (Finset α)},
        IsUpperSet (𝒜 : Set (Finset α)) →
        IsUpperSet (ℬ : Set (Finset α)) →
        (𝒜 ○ ℬ).card ≤ (𝒜ᶜˢ ∩ ℬ).card
  | 0, α, _, _, hcard, 𝒜, ℬ, _, _ => by
    have hemp : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    have hsub : ∀ 𝒞 : Finset (Finset α), 𝒞 ⊆ {∅} := by
      intro 𝒞 X _
      rw [Finset.mem_singleton]
      ext y
      exact hemp.elim y
    rcases Finset.subset_singleton_iff.mp (hsub 𝒜) with rfl | h𝒜1
    · simp
    · rcases Finset.subset_singleton_iff.mp (hsub ℬ) with rfl | hℬ1
      · simp
      · rw [h𝒜1, hℬ1]
        have hc : (∅ : Finset α)ᶜ = ∅ := by ext y; exact hemp.elim y
        simp [Finset.disjSups_singleton, Finset.compls_singleton, hc]
  | n + 1, α, _, _, hcard, 𝒜, ℬ, h𝒜, hℬ => by
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x⟩ := hne
    have hcardSub : Fintype.card {y : α // y ≠ x} = n := by
      simp [Fintype.card_subtype_compl, hcard]
    have hPsub : sectionOut x 𝒜 ○ sectionOut x ℬ ⊆
        (sectionIn x 𝒜 ○ sectionOut x ℬ) ∩ (sectionOut x 𝒜 ○ sectionIn x ℬ) :=
      Finset.subset_inter
        (Finset.disjSups_subset (sectionOut_subset_sectionIn_of_isUpperSet h𝒜) Finset.Subset.rfl)
        (Finset.disjSups_subset Finset.Subset.rfl (sectionOut_subset_sectionIn_of_isUpperSet hℬ))
    have hsplitL : (𝒜 ○ ℬ).card ≤
        (sectionIn x 𝒜 ○ sectionOut x ℬ).card +
          (sectionOut x 𝒜 ○ sectionIn x ℬ).card := by
      rw [card_eq_card_sectionIn_add_card_sectionOut x (𝒜 ○ ℬ),
        sectionOut_disjSups, sectionIn_disjSups, add_comm]
      have hcup := Finset.card_union_add_card_inter
        (sectionIn x 𝒜 ○ sectionOut x ℬ)
        (sectionOut x 𝒜 ○ sectionIn x ℬ)
      have hinter := Finset.card_le_card hPsub
      omega
    have ih1 := card_disjSups_le_card_compls_inter_aux n hcardSub
      (isUpperSet_sectionIn h𝒜) (isUpperSet_sectionOut hℬ)
    have ih2 := card_disjSups_le_card_compls_inter_aux n hcardSub
      (isUpperSet_sectionOut h𝒜) (isUpperSet_sectionIn hℬ)
    have hsplitR : (𝒜ᶜˢ ∩ ℬ).card =
        ((sectionIn x 𝒜)ᶜˢ ∩ sectionOut x ℬ).card +
          ((sectionOut x 𝒜)ᶜˢ ∩ sectionIn x ℬ).card := by
      rw [card_eq_card_sectionIn_add_card_sectionOut x (𝒜ᶜˢ ∩ ℬ),
        sectionIn_compls_inter, sectionOut_compls_inter, add_comm]
    omega

/-- **Bucič–Letzter–Sudakov–Tran Disjoint-Occurrence Inequality**: for any two increasing families
$\mathcal{A}, \mathcal{B} \subseteq 2^V$,
$|\mathcal{A} \Box \mathcal{B}| \le |\overline{\mathcal{A}} \cap \mathcal{B}|$. -/
theorem card_disjSups_le_card_compls_inter {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : IsUpperSet (𝒜 : Set (Finset α)))
    (hℬ : IsUpperSet (ℬ : Set (Finset α))) :
    (𝒜 ○ ℬ).card ≤ (𝒜ᶜˢ ∩ ℬ).card :=
  card_disjSups_le_card_compls_inter_aux (Fintype.card α) rfl h𝒜 hℬ

end DisjointOccBound

/-! ### Saturated Set Families (Propositions 2.3 and 2.4) -/

section Saturated

variable {α : Type*} [DecidableEq α]

/-- **Proposition 2.3**: every $s$-saturated set family ($s \ge 2$)
is upward-closed (increasing). -/
theorem IsMatchingSaturated.isUpperSet {s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) :
    IsUpperSet (ℱ : Set (Finset α)) := by
  intro F F' hFF' hF
  rw [Finset.mem_coe] at hF ⊢
  by_contra hF'not
  have hFne : F ≠ ∅ := hℱ.ne_empty_of_mem hF
  have hF'ne : F' ≠ ∅ := fun h0 ↦ hFne (Finset.subset_empty.mp (h0 ▸ hFF'))
  obtain ⟨M, hM, hMcard⟩ := Finset.exists_isSetMatching_card_eq_setMatchingNum (insert F' ℱ)
  have hle : s ≤ M.card := hMcard ▸ (isMatchingSaturated_iff.mp hℱ).2.2 F' hF'ne hF'not
  have hF'M : F' ∈ M := by
    by_contra hF'notM
    have hM' : Finset.IsSetMatching M ℱ :=
      ⟨fun X hX ↦ (Finset.mem_insert.mp (hM.1 hX)).resolve_left (fun h ↦ hF'notM (h ▸ hX)), hM.2⟩
    have := Finset.le_setMatchingNum_of_isSetMatching hM'
    have := hℱ.setMatchingNum_lt
    omega
  let M₀ : Finset (Finset α) := M.erase F'
  have hM₀_sub : M₀ ⊆ ℱ := by
    intro X hX
    rcases Finset.mem_erase.mp hX with ⟨hne, hXM⟩
    exact (Finset.mem_insert.mp (hM.1 hXM)).resolve_left hne
  have hF_not_M₀ : F ∉ M₀ := by
    intro hFM₀
    rcases Finset.mem_erase.mp hFM₀ with ⟨hne, hFM⟩
    have hdisj : Disjoint F F' := hM.2 hFM hF'M hne
    have hdisjF : Disjoint F F := hdisj.mono_right hFF'
    have hFempty : F = ∅ :=
      Finset.eq_empty_of_forall_notMem fun a ha ↦ Finset.disjoint_left.mp hdisjF ha ha
    exact hFne hFempty
  have hF_disj_M₀ : ∀ X ∈ M₀, Disjoint F X := by
    intro X hX
    rcases Finset.mem_erase.mp hX with ⟨hne, hXM⟩
    have hdisj : Disjoint F' X := hM.2 hF'M hXM hne.symm
    exact hdisj.mono_left hFF'
  have hM₁ : Finset.IsSetMatching (insert F M₀) ℱ := by
    rw [Finset.isSetMatching_iff]
    refine ⟨Finset.insert_subset hF hM₀_sub, ?_⟩
    intro X hX Y hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hX₀
    · exact hF_disj_M₀ Y ((Finset.mem_insert.mp hY).resolve_left (Ne.symm hXY))
    · rcases Finset.mem_insert.mp hY with rfl | hY₀
      · exact (hF_disj_M₀ X hX₀).symm
      · exact (Finset.isSetMatching_iff.mp hM).2 X (Finset.mem_of_mem_erase hX₀)
          Y (Finset.mem_of_mem_erase hY₀) hXY
  have hcard1 : (insert F M₀).card = M.card := by
    rw [Finset.card_insert_of_notMem hF_not_M₀, Finset.card_erase_of_mem hF'M]
    omega
  have := Finset.le_setMatchingNum_of_isSetMatching hM₁
  have := hℱ.setMatchingNum_lt
  omega

/-- Auxiliary decomposition: if `M` is a matching in `ℱ` ($s \ge 2$) of size `s - 1` whose union is
contained in `G`, then `G ∈ iterDisjointOcc ℱ (s - 1)`. -/
private lemma mem_iterDisjointOcc_of_matching_subset [Fintype α] {s : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) {M : Finset (Finset α)}
    (hM : Finset.IsSetMatching M ℱ) (hMcard : M.card = s - 1) {G : Finset α}
    (hsub : M.biUnion id ⊆ G) :
    G ∈ iterDisjointOcc ℱ (s - 1) := by
  have hs1 : 1 ≤ s - 1 := by omega
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A₀, hA₀M⟩ := hMne
  let e : Fin (s - 1) ≃ M := (M.equivFinOfCardEq hMcard).symm
  let i₀ : Fin (s - 1) := e.symm ⟨A₀, hA₀M⟩
  let R : Finset α := G \ M.biUnion id
  let f : Fin (s - 1) → Finset α := fun i ↦ if i = i₀ then (e i).1 ∪ R else (e i).1
  refine (mem_iterDisjointOcc_iff hs1).mpr ⟨f, ?_, ?_, ?_⟩
  · intro i
    dsimp [f]
    split_ifs
    · exact hℱ.isUpperSet hs Finset.subset_union_left (hM.1 (e i).2)
    · exact hM.1 (e i).2
  · intro i j hij
    change Disjoint (f i) (f j)
    have heij : (e i : Finset α) ≠ (e j : Finset α) := fun h ↦
      hij (e.injective (Subtype.ext h))
    have hdisj_ij : Disjoint (e i : Finset α) (e j : Finset α) := hM.2 (e i).2 (e j).2 heij
    have hdisj_R : ∀ k : Fin (s - 1), Disjoint R (e k : Finset α) := fun k ↦
      Finset.disjoint_left.mpr fun x hx hxk ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨(e k : Finset α), (e k).2, hxk⟩)
    dsimp [f]
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · exact Finset.disjoint_union_left.mpr ⟨hdisj_ij, hdisj_R j⟩
    · exact Finset.disjoint_union_right.mpr ⟨hdisj_ij, (hdisj_R i).symm⟩
    · exact hdisj_ij
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp [f] at hi
      split_ifs at hi
      · rcases Finset.mem_union.mp hi with hi' | hiR
        · exact hsub (Finset.mem_biUnion.mpr ⟨(e i : Finset α), (e i).2, hi'⟩)
        · exact (Finset.mem_sdiff.mp hiR).1
      · exact hsub (Finset.mem_biUnion.mpr ⟨(e i : Finset α), (e i).2, hi⟩)
    · intro hxG
      by_cases hxU : x ∈ M.biUnion id
      · obtain ⟨B, hBM, hxB⟩ := Finset.mem_biUnion.mp hxU
        refine ⟨e.symm ⟨B, hBM⟩, ?_⟩
        dsimp [f]
        simp only [Equiv.apply_symm_apply]
        split_ifs
        · exact Finset.mem_union_left _ hxB
        · exact hxB
      · refine ⟨i₀, ?_⟩
        dsimp [f]
        simp only [↓reduceIte]
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxG, hxU⟩)

/-- **Proposition 2.4** (`Improved_bound_on_s-saturated_families.tex:224-228`,
Bucič–Letzter–Sudakov–Tran 2018): for every $s$-saturated set family $\mathcal{F} \subseteq 2^V$
with $2 \le s \le |V| + 1$, $\overline{\mathcal{F}^c} = \mathcal{F}^{\Box (s - 1)}$. -/
theorem IsMatchingSaturated.compls_compl_eq [Fintype α] {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    (hs : 2 ≤ s) (hsn : s ≤ Fintype.card α + 1) :
    ℱᶜᶜˢ = iterDisjointOcc ℱ (s - 1) := by
  have hs1 : 1 ≤ s - 1 := by omega
  ext G
  rw [Finset.mem_compls, Finset.mem_compl, mem_iterDisjointOcc_iff hs1]
  constructor
  · intro hGc
    by_cases hGuniv : G = Finset.univ
    · subst hGuniv
      by_cases hex : ∃ M, Finset.IsSetMatching M ℱ ∧ M.card = s - 1
      · obtain ⟨M, hM, hMcard⟩ := hex
        exact (mem_iterDisjointOcc_iff hs1).mp
          (mem_iterDisjointOcc_of_matching_subset hℱ hs hM hMcard (Finset.subset_univ _))
      · have hall : ∀ A : Finset α, A ≠ ∅ → A ∈ ℱ := by
          intro A hAne
          by_contra hAnot
          obtain ⟨M, hM, hMcard⟩ := Finset.exists_isSetMatching_card_eq_setMatchingNum (insert A ℱ)
          have hle : s ≤ M.card := hMcard ▸ (isMatchingSaturated_iff.mp hℱ).2.2 A hAne hAnot
          have hAM : A ∈ M := by
            by_contra hAnotM
            have hM' : Finset.IsSetMatching M ℱ :=
              ⟨fun X hX ↦ (Finset.mem_insert.mp (hM.1 hX)).resolve_left (fun h ↦ hAnotM (h ▸ hX)),
                hM.2⟩
            have := Finset.le_setMatchingNum_of_isSetMatching hM'
            have := hℱ.setMatchingNum_lt
            omega
          let M₀ := M.erase A
          have hM₀ : Finset.IsSetMatching M₀ ℱ :=
            ⟨fun X hX ↦ (Finset.mem_insert.mp (hM.1 (Finset.mem_of_mem_erase hX))).resolve_left
              (Finset.ne_of_mem_erase hX), hM.2.subset (Finset.erase_subset _ _)⟩
          have hM₀le := Finset.le_setMatchingNum_of_isSetMatching hM₀
          have hM₀lt := hℱ.setMatchingNum_lt
          have hM₀er : M₀.card = M.card - 1 := Finset.card_erase_of_mem hAM
          have hM₀card : M₀.card = s - 1 := by omega
          exact hex ⟨M₀, hM₀, hM₀card⟩
        let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
        let f : Fin (s - 1) → Finset α := fun i ↦
          if i.val + 1 < s - 1 then
            {e ⟨i.val, by omega⟩}
          else
            Finset.univ.image fun k : Fin (Fintype.card α - (s - 2)) ↦ e ⟨(s - 2) + k.val, by omega⟩
        refine ⟨f, ?_, ?_, ?_⟩
        · intro i
          apply hall
          dsimp [f]
          split_ifs
          · exact Finset.singleton_ne_empty _
          · intro hemp
            have hmem : e ⟨(s - 2) + 0, by omega⟩ ∈
                Finset.univ.image fun k : Fin (Fintype.card α - (s - 2)) ↦
                  e ⟨(s - 2) + k.val, by omega⟩ :=
              Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
            rw [hemp] at hmem
            simp at hmem
        · intro i j hij
          change Disjoint (f i) (f j)
          dsimp [f]
          split_ifs with hi hj hj
          · exact Finset.disjoint_singleton.mpr fun h ↦
              hij (Fin.ext (Fin.mk.inj (e.injective h)))
          · rw [Finset.disjoint_singleton_left, Finset.mem_image]
            rintro ⟨k, _, hk⟩
            have := Fin.mk.inj (e.injective hk)
            omega
          · rw [Finset.disjoint_singleton_right, Finset.mem_image]
            rintro ⟨k, _, hk⟩
            have := Fin.mk.inj (e.injective hk)
            omega
          · exact (hij (Fin.ext (by omega))).elim
        · ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          let idx := e.symm x
          by_cases hidx : idx.val < s - 2
          · refine ⟨⟨idx.val, by omega⟩, ?_⟩
            dsimp [f]
            split_ifs
            · rw [Finset.mem_singleton]
              dsimp [idx]
              exact (Equiv.apply_symm_apply e x).symm
            · omega
          · refine ⟨⟨s - 2, by omega⟩, ?_⟩
            dsimp [f]
            split_ifs with hlt
            · omega
            · simp only [Finset.mem_image]
              refine ⟨⟨idx.val - (s - 2), by omega⟩, Finset.mem_univ _, ?_⟩
              have hmk : (⟨(s - 2) + (idx.val - (s - 2)), by omega⟩ :
                  Fin (Fintype.card α)) = idx := by
                apply Fin.ext
                dsimp
                omega
              rw [hmk]
              simp only [idx, Equiv.apply_symm_apply]
    · have hGcne : Gᶜ ≠ ∅ := by
        intro h0
        apply hGuniv
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have hxc : x ∈ Gᶜ := Finset.mem_compl.mpr hx
        rw [h0] at hxc
        simp at hxc
      obtain ⟨M, hM, hMcard⟩ := Finset.exists_isSetMatching_card_eq_setMatchingNum (insert Gᶜ ℱ)
      have hle : s ≤ M.card := hMcard ▸ (isMatchingSaturated_iff.mp hℱ).2.2 Gᶜ hGcne hGc
      have hGcM : Gᶜ ∈ M := by
        by_contra hGcnotM
        have hM' : Finset.IsSetMatching M ℱ :=
          ⟨fun X hX ↦ (Finset.mem_insert.mp (hM.1 hX)).resolve_left (fun h ↦ hGcnotM (h ▸ hX)),
            hM.2⟩
        have := Finset.le_setMatchingNum_of_isSetMatching hM'
        have := hℱ.setMatchingNum_lt
        omega
      let M₀ := M.erase Gᶜ
      have hM₀ : Finset.IsSetMatching M₀ ℱ :=
        ⟨fun X hX ↦ (Finset.mem_insert.mp (hM.1 (Finset.mem_of_mem_erase hX))).resolve_left
          (Finset.ne_of_mem_erase hX), hM.2.subset (Finset.erase_subset _ _)⟩
      have hM₀le := Finset.le_setMatchingNum_of_isSetMatching hM₀
      have hM₀lt := hℱ.setMatchingNum_lt
      have hM₀er : M₀.card = M.card - 1 := Finset.card_erase_of_mem hGcM
      have hM₀card : M₀.card = s - 1 := by omega
      have hsubG : M₀.biUnion id ⊆ G := by
        intro x hx
        obtain ⟨B, hBM₀, hxB⟩ := Finset.mem_biUnion.mp hx
        rcases Finset.mem_erase.mp hBM₀ with ⟨hne, hBM⟩
        have hdisj : Disjoint B Gᶜ := hM.2 hBM hGcM hne
        have hxnotGc : x ∉ Gᶜ := Finset.disjoint_left.mp hdisj hxB
        simpa using hxnotGc
      exact (mem_iterDisjointOcc_iff hs1).mp
        (mem_iterDisjointOcc_of_matching_subset hℱ hs hM₀ hM₀card hsubG)
  · rintro ⟨f, hf, hfdisj, rfl⟩ hGc
    let M : Finset (Finset α) := insert (Finset.univ.biUnion f)ᶜ (Finset.univ.image f)
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hdisj : Disjoint (f i) (f j) := hfdisj hne
      rw [hij] at hdisj
      have hemp : f j = ∅ :=
        Finset.eq_empty_of_forall_notMem fun a ha ↦ Finset.disjoint_left.mp hdisj ha ha
      exact hℱ.ne_empty_of_mem (hf j) hemp
    have hnotmem : (Finset.univ.biUnion f)ᶜ ∉ Finset.univ.image f := by
      rw [Finset.mem_image]
      rintro ⟨i, _, hi⟩
      have hne := hℱ.ne_empty_of_mem (hf i)
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hx1 : x ∈ (Finset.univ.biUnion f)ᶜ := hi ▸ hx
      have hx2 : x ∈ Finset.univ.biUnion f := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
      exact (Finset.mem_compl.mp hx1) hx2
    have hM : Finset.IsSetMatching M ℱ := by
      rw [Finset.isSetMatching_iff]
      refine ⟨?_, ?_⟩
      · intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXimg
        · exact hGc
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXimg
          exact hf i
      · intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hXimg
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hY).resolve_left
            (Ne.symm hXY))
          exact Finset.disjoint_left.mpr fun a ha hb ↦
            (Finset.mem_compl.mp ha) (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hb⟩)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXimg
          rcases Finset.mem_insert.mp hY with rfl | hYimg
          · exact Finset.disjoint_left.mpr fun a ha hb ↦
              (Finset.mem_compl.mp hb) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hYimg
            exact hfdisj (fun h ↦ hXY (congrArg f h))
    have hMcard : M.card = s := by
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hfinj,
        Finset.card_univ, Fintype.card_fin]
      omega
    have := Finset.le_setMatchingNum_of_isSetMatching hM
    have := hℱ.setMatchingNum_lt
    omega

/-- **Proposition 2.4 (`Finset.univ \ ℱ` form)**:
`(Finset.univ \ ℱ)ᶜˢ = iterDisjointOcc ℱ (s - 1)` for every $s$-saturated family
$\mathcal{F} \subseteq 2^V$ with $2 \le s \le |V| + 1$. -/
lemma IsMatchingSaturated.compls_sdiff_univ_eq [Fintype α] {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ)
    (hs : 2 ≤ s) (hsn : s ≤ Fintype.card α + 1) :
    (Finset.univ \ ℱ)ᶜˢ = iterDisjointOcc ℱ (s - 1) :=
  Finset.compl_eq_univ_sdiff ℱ ▸ hℱ.compls_compl_eq hs hsn

lemma IsMatchingSaturated.intersecting_iterDisjointOcc [Fintype α] {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s) :
    (iterDisjointOcc ℱ (s - 1) : Set (Finset α)).Intersecting := by
  have hs1 : 1 ≤ s - 1 := by omega
  intro A hA B hB hdisj
  rw [Finset.mem_coe, mem_iterDisjointOcc_iff hs1] at hA hB
  obtain ⟨f, hf, hfdisj, rfl⟩ := hA
  obtain ⟨g, hg, _, rfl⟩ := hB
  let i₀ : Fin (s - 1) := ⟨0, by omega⟩
  let M : Finset (Finset α) := insert (g i₀) (Finset.univ.image f)
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hd : Disjoint (f i) (f j) := hfdisj hne
    rw [hij] at hd
    have hemp : f j = ∅ :=
      Finset.eq_empty_of_forall_notMem fun a ha ↦ Finset.disjoint_left.mp hd ha ha
    exact hℱ.ne_empty_of_mem (hf j) hemp
  have hnotmem : g i₀ ∉ Finset.univ.image f := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have hd : Disjoint (f i) (g i₀) := hdisj.mono
      (Finset.subset_biUnion_of_mem f (Finset.mem_univ i))
      (Finset.subset_biUnion_of_mem g (Finset.mem_univ i₀))
    rw [hi] at hd
    have hemp : g i₀ = ∅ :=
      Finset.eq_empty_of_forall_notMem fun a ha ↦ Finset.disjoint_left.mp hd ha ha
    exact hℱ.ne_empty_of_mem (hg i₀) hemp
  have hM : Finset.IsSetMatching M ℱ := by
    rw [Finset.isSetMatching_iff]
    refine ⟨?_, ?_⟩
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hXimg
      · exact hg i₀
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXimg
        exact hf i
    · intro X hX Y hY hXY
      rcases Finset.mem_insert.mp hX with rfl | hXimg
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hY).resolve_left
          (Ne.symm hXY))
        exact hdisj.symm.mono
          (Finset.subset_biUnion_of_mem g (Finset.mem_univ i₀))
          (Finset.subset_biUnion_of_mem f (Finset.mem_univ j))
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXimg
        rcases Finset.mem_insert.mp hY with rfl | hYimg
        · exact hdisj.mono
            (Finset.subset_biUnion_of_mem f (Finset.mem_univ i))
            (Finset.subset_biUnion_of_mem g (Finset.mem_univ i₀))
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hYimg
          exact hfdisj (fun h ↦ hXY (congrArg f h))
  have hMcard : M.card = s := by
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hfinj,
      Finset.card_univ, Fintype.card_fin]
    omega
  have := Finset.le_setMatchingNum_of_isSetMatching hM
  have := hℱ.setMatchingNum_lt
  omega

lemma IsMatchingSaturated.card_iterDisjointOcc_le [Fintype α] {s : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : IsMatchingSaturated s ℱ) (hs : 2 ≤ s)
    (hn : 1 ≤ Fintype.card α) :
    (iterDisjointOcc ℱ (s - 1)).card ≤ 2 ^ (Fintype.card α - 1) := by
  have h2 := (hℱ.intersecting_iterDisjointOcc hs).card_le
  rw [Fintype.card_finset] at h2
  have hpow : 2 ^ Fintype.card α = 2 * 2 ^ (Fintype.card α - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  omega

/-- Non-vacuity witness: on `Fin 3`, the principal star `{A : Finset (Fin 3) | 0 ∈ A}` is a
`2`-saturated family of cardinality `4`. -/
lemma exists_isMatchingSaturated_fin_three :
    ∃ ℱ : Finset (Finset (Fin 3)), IsMatchingSaturated 2 ℱ ∧ ℱ.card = 4 := by
  let ℱ : Finset (Finset (Fin 3)) := Finset.univ.filter fun A ↦ (0 : Fin 3) ∈ A
  refine ⟨ℱ, isMatchingSaturated_iff.mpr ⟨by simp [ℱ], ?_, ?_⟩, by decide⟩
  · suffices ℱ.setMatchingNum ≤ 1 by omega
    rw [Finset.setMatchingNum_le_iff]
    intro M hM
    by_contra hgt
    obtain ⟨M₂, hM₂M, hM₂card⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_ge hgt)
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hM₂card
    have hA : (0 : Fin 3) ∈ A :=
      (Finset.mem_filter.mp (hM.1 (hM₂M (Finset.mem_insert_self A {B})))).2
    have hB : (0 : Fin 3) ∈ B :=
      (Finset.mem_filter.mp
        (hM.1 (hM₂M (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))))).2
    exact Finset.disjoint_left.mp
      ((Finset.isSetMatching_iff.mp hM).2 A (hM₂M (Finset.mem_insert_self A {B}))
        B (hM₂M (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))) hAB) hA hB
  · intro A hAne hAnot
    have h0A : (0 : Fin 3) ∉ A := fun h0 ↦ hAnot (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h0⟩)
    have h0mem : ({0} : Finset (Fin 3)) ∈ ℱ := by simp [ℱ]
    have hM : Finset.IsSetMatching {A, ({0} : Finset (Fin 3))} (insert A ℱ) := by
      rw [Finset.isSetMatching_iff]
      refine ⟨Finset.insert_subset (Finset.mem_insert_self A ℱ)
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem h0mem)), ?_⟩
      intro X hX Y hY hXY
      rcases Finset.mem_insert.mp hX with rfl | hX0
      · rw [Finset.mem_singleton.mp ((Finset.mem_insert.mp hY).resolve_left (Ne.symm hXY))]
        exact Finset.disjoint_singleton_right.mpr h0A
      · have hXeq : X = {0} := Finset.mem_singleton.mp hX0
        have hYeq : Y = A :=
          (Finset.mem_insert.mp hY).resolve_right
            (fun h ↦ hXY (hXeq.trans (Finset.mem_singleton.mp h).symm))
        rw [hXeq, hYeq]
        exact Finset.disjoint_singleton_left.mpr h0A
    have hne : A ≠ ({0} : Finset (Fin 3)) := fun h ↦ h0A (h ▸ Finset.mem_singleton_self 0)
    have hle := Finset.le_setMatchingNum_of_isSetMatching hM
    rwa [Finset.card_pair hne] at hle

/-- Non-vacuity domain witness: on the nontrivial finite ground type `Fin 3`, `s = 2` and the
principal star `{A : Finset (Fin 3) | 0 ∈ A}` jointly satisfy `IsMatchingSaturated s ℱ`,
`2 ≤ s`, `s ≤ Fintype.card (Fin 3) + 1`, and `1 ≤ Fintype.card (Fin 3)`. -/
theorem exists_isMatchingSaturated_domain_witness :
    ∃ (s : ℕ) (ℱ : Finset (Finset (Fin 3))),
      IsMatchingSaturated s ℱ ∧ 2 ≤ s ∧ s ≤ Fintype.card (Fin 3) + 1 ∧
        1 ≤ Fintype.card (Fin 3) := by
  obtain ⟨ℱ, hℱ, _⟩ := exists_isMatchingSaturated_fin_three
  exact ⟨2, ℱ, hℱ, le_rfl, by decide, by decide⟩

end Saturated

end Papers.arxiv_2603_18948
