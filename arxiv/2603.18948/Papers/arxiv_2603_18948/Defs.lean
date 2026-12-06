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

public import PaperLib.Combinatorics.SetFamily.ErdosMatching
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Data.Finset.Sups
public import Mathlib.Order.UpperLower.Basic

/-!
# Core Definitions for `arXiv:2603.18948`

Core set-family operations and `simp`/unfolding API built on Mathlib's `Finset.compls`
(`compls_sdiff_univ`, `compls_compl`, `isUpperSet_compls_sdiff_univ`, `card_compls_inter_add`),
`Finset.disjSups` (`isUpperSet_disjSups`, `disjSups_univ_of_isUpperSet`), `iterDisjointOcc`,
`liftSubtype`, `sectionIn`, `sectionOut` (`image_liftSubtype_sectionOut`,
`image_liftSubtype_sectionIn`), `Finset.nonMemberSubfamily`, `Finset.memberSubfamily`, and
`IsMatchingSaturated` (`isMatchingSaturated_iff_no_disjointTuple`); standard Lean axioms.
-/

public section
namespace Papers.arxiv_2603_18948
open Finset
open scoped FinsetFamily

section Compls
variable {α : Type*} [Fintype α] [DecidableEq α] {𝒜 ℬ ℱ : Finset (Finset α)}

lemma compls_sdiff_univ (𝒜 : Finset (Finset α)) :
    (Finset.univ \ 𝒜)ᶜˢ = Finset.univ \ 𝒜ᶜˢ := by
  ext A
  simp

lemma compls_compl (𝒜 : Finset (Finset α)) : 𝒜ᶜᶜˢ = 𝒜ᶜˢᶜ := by
  rw [Finset.compl_eq_univ_sdiff, compls_sdiff_univ, ← Finset.compl_eq_univ_sdiff]

lemma isUpperSet_compls_sdiff_univ (hℱ : IsUpperSet (ℱ : Set (Finset α))) :
    IsUpperSet ((Finset.univ \ ℱ)ᶜˢ : Set (Finset α)) := fun _ _ hAB hA ↦ by
  simp only [mem_coe, mem_compls, mem_sdiff, mem_univ, true_and] at hA ⊢
  exact fun hBc ↦ hA (hℱ (compl_le_compl hAB) hBc)

lemma card_compls_inter_add (𝒜 ℬ : Finset (Finset α)) :
    (𝒜ᶜˢ ∩ ℬ).card + ((Finset.univ \ 𝒜)ᶜˢ ∩ ℬ).card = ℬ.card := by
  rw [compls_sdiff_univ, show (Finset.univ \ 𝒜ᶜˢ) ∩ ℬ = ℬ \ 𝒜ᶜˢ by ext x; simp [and_comm],
    inter_comm 𝒜ᶜˢ ℬ, add_comm]
  exact card_sdiff_add_card_inter ℬ 𝒜ᶜˢ
end Compls

section DisjSups
variable {α : Type*} [DecidableEq α] {𝒜 ℬ : Finset (Finset α)}

lemma isUpperSet_disjSups (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    IsUpperSet (𝒜 ○ ℬ : Set (Finset α)) := fun _ Y hXY hX ↦ by
  rw [mem_coe, mem_disjSups] at hX ⊢
  obtain ⟨A, hA, B, hB, hd, rfl⟩ := hX
  exact ⟨A ∪ (Y \ (A ∪ B)), h𝒜 subset_union_left hA, B, hB,
    disjoint_union_left.mpr ⟨hd, disjoint_left.mpr fun _ hx hxB ↦
      (mem_sdiff.mp hx).2 (mem_union_right _ hxB)⟩,
    by rw [union_right_comm, union_sdiff_of_subset hXY]⟩

lemma disjSups_univ_of_isUpperSet [Fintype α] (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) :
    Finset.univ ○ 𝒜 = 𝒜 := by
  ext X
  simp only [mem_disjSups, mem_univ, true_and]
  exact ⟨fun ⟨_, B, hB, _, hU⟩ ↦ hU ▸ h𝒜 subset_union_right hB,
    fun hX ↦ ⟨∅, X, hX, disjoint_empty_left X, by simp⟩⟩

/-- $m$-fold iterated disjoint occurrence $\mathcal{A}^{\Box m}$. -/
@[nolint defsWithUnderscore]
def iterDisjointOcc [Fintype α] (𝒜 : Finset (Finset α)) : ℕ → Finset (Finset α)
  | 0 => univ
  | 1 => 𝒜
  | m + 2 => (iterDisjointOcc 𝒜 (m + 1)) ○ 𝒜

section Iter
variable [Fintype α]

@[simp] lemma iterDisjointOcc_zero (𝒜 : Finset (Finset α)) :
    iterDisjointOcc 𝒜 0 = univ := by rfl

@[simp] lemma iterDisjointOcc_one (𝒜 : Finset (Finset α)) :
    iterDisjointOcc 𝒜 1 = 𝒜 := by rfl

lemma iterDisjointOcc_succ_of_pos (𝒜 : Finset (Finset α)) {m : ℕ} (hm : 1 ≤ m) :
    iterDisjointOcc 𝒜 (m + 1) = (iterDisjointOcc 𝒜 m) ○ 𝒜 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k]
  rfl

lemma iterDisjointOcc_succ_of_isUpperSet (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) (m : ℕ) :
    iterDisjointOcc 𝒜 (m + 1) = (iterDisjointOcc 𝒜 m) ○ 𝒜 := by
  cases m with
  | zero => exact (disjSups_univ_of_isUpperSet h𝒜).symm
  | succ k => exact iterDisjointOcc_succ_of_pos 𝒜 (Nat.succ_pos k)

lemma disjSups_iterDisjointOcc_of_pos (𝒜 : Finset (Finset α)) {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (iterDisjointOcc 𝒜 m) ○ (iterDisjointOcc 𝒜 k) = iterDisjointOcc 𝒜 (m + k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using (iterDisjointOcc_succ_of_pos 𝒜 hm).symm
  | succ d ih =>
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega, iterDisjointOcc_succ_of_pos 𝒜 (by omega),
      ← disjSups_assoc, ih (by omega), ← iterDisjointOcc_succ_of_pos 𝒜 (by omega)]
    congr 1

lemma isUpperSet_iterDisjointOcc (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) (m : ℕ) :
    IsUpperSet (iterDisjointOcc 𝒜 m : Set (Finset α)) := by
  induction m with
  | zero => exact fun _ Y _ _ ↦ mem_coe.mpr (mem_univ Y)
  | succ _ ih => rw [iterDisjointOcc_succ_of_isUpperSet h𝒜]; exact isUpperSet_disjSups ih

lemma disjSups_iterDisjointOcc_of_isUpperSet (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) (m k : ℕ) :
    (iterDisjointOcc 𝒜 m) ○ (iterDisjointOcc 𝒜 k) = iterDisjointOcc 𝒜 (m + k) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, iterDisjointOcc_zero, disjSups_comm]
    exact disjSups_univ_of_isUpperSet (isUpperSet_iterDisjointOcc h𝒜 m)
  | succ k ih =>
    rw [← Nat.add_assoc, iterDisjointOcc_succ_of_isUpperSet h𝒜 k, ← disjSups_assoc, ih,
      ← iterDisjointOcc_succ_of_isUpperSet h𝒜 (m + k)]

lemma iterDisjointOcc_subset_of_isUpperSet (h𝒜 : IsUpperSet (𝒜 : Set (Finset α))) {m k : ℕ}
    (hmk : m ≤ k) : iterDisjointOcc 𝒜 k ⊆ iterDisjointOcc 𝒜 m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, iterDisjointOcc_succ_of_isUpperSet h𝒜]
    intro _ hX
    obtain ⟨A, hA, _, _, _, rfl⟩ := mem_disjSups.mp hX
    exact ih (Nat.le_add_right m d) (isUpperSet_iterDisjointOcc h𝒜 (m + d) le_sup_left hA)
end Iter
end DisjSups

section Sections
variable {α : Type*}
/-- Lift a subset of `{y : α // y ≠ x}` to `Finset α`. -/
@[nolint defsWithUnderscore]
def liftSubtype (x : α) (A : Finset {y : α // y ≠ x}) : Finset α :=
  A.map (Function.Embedding.subtype _)
@[simp] lemma mem_liftSubtype {x : α} {A : Finset {y : α // y ≠ x}} {y : α} :
    y ∈ liftSubtype x A ↔ ∃ hy : y ≠ x, ⟨y, hy⟩ ∈ A := by simp [liftSubtype]
lemma notMem_liftSubtype (x : α) (A : Finset {y : α // y ≠ x}) : x ∉ liftSubtype x A := by
  simp [liftSubtype]
lemma liftSubtype_injective (x : α) : Function.Injective (liftSubtype x) := fun _ _ hAB ↦ by
  ext y; simpa [liftSubtype, y.2] using Finset.ext_iff.mp hAB y.1
lemma liftSubtype_disjoint_iff {x : α} {A B : Finset {y : α // y ≠ x}} :
    Disjoint (liftSubtype x A) (liftSubtype x B) ↔ Disjoint A B := by
  simp [liftSubtype, disjoint_map]
variable [DecidableEq α]
lemma insert_liftSubtype_injective (x : α) :
    Function.Injective (fun A : Finset {y : α // y ≠ x} ↦ insert x (liftSubtype x A)) := by
  intro A B hAB
  have h1 := congrArg (fun S : Finset α ↦ S.erase x) hAB
  simp only [erase_insert (notMem_liftSubtype x A), erase_insert (notMem_liftSubtype x B)] at h1
  exact liftSubtype_injective x h1
@[simp] lemma subtype_liftSubtype (x : α) (A : Finset {y : α // y ≠ x}) :
    (liftSubtype x A).subtype (· ≠ x) = A := by ext y; simp [liftSubtype, y.2]
@[simp] lemma subtype_insert_liftSubtype (x : α) (A : Finset {y : α // y ≠ x}) :
    (insert x (liftSubtype x A)).subtype (· ≠ x) = A := by ext y; simp [liftSubtype, y.2]
lemma liftSubtype_subtype_of_notMem {x : α} {F : Finset α} (hx : x ∉ F) :
    liftSubtype x (F.subtype (· ≠ x)) = F := by
  ext y; simp only [mem_liftSubtype, mem_subtype]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hy ↦ hx (hy ▸ h), h⟩⟩
lemma insert_liftSubtype_subtype_of_mem {x : α} {F : Finset α} (hx : x ∈ F) :
    insert x (liftSubtype x (F.subtype (· ≠ x))) = F := by
  ext y; simp only [mem_insert, mem_liftSubtype, mem_subtype]
  by_cases hyx : y = x <;> simp [hyx, hx]
lemma liftSubtype_union (x : α) (A B : Finset {y : α // y ≠ x}) :
    liftSubtype x (A ∪ B) = liftSubtype x A ∪ liftSubtype x B := by simp [liftSubtype, map_union]
lemma compl_liftSubtype [Fintype α] (x : α) (A : Finset {y : α // y ≠ x}) :
    (liftSubtype x A)ᶜ = insert x (liftSubtype x Aᶜ) := by
  ext y; by_cases hy : y = x <;> simp [liftSubtype, hy]
lemma compl_insert_liftSubtype [Fintype α] (x : α) (A : Finset {y : α // y ≠ x}) :
    (insert x (liftSubtype x A))ᶜ = liftSubtype x Aᶜ := by
  ext y; by_cases hy : y = x <;> simp [liftSubtype, hy]
/-- Upper coordinate section $\mathcal{F}(x)$ on $V \setminus \{x\}$. -/
@[nolint defsWithUnderscore]
def sectionIn (x : α) (ℱ : Finset (Finset α)) : Finset (Finset {y : α // y ≠ x}) :=
  (ℱ.filter fun F ↦ x ∈ F).image fun F ↦ F.subtype (· ≠ x)
/-- Lower coordinate section $\mathcal{F}(\overline{x})$ on $V \setminus \{x\}$. -/
@[nolint defsWithUnderscore]
def sectionOut (x : α) (ℱ : Finset (Finset α)) : Finset (Finset {y : α // y ≠ x}) :=
  (ℱ.filter fun F ↦ x ∉ F).image fun F ↦ F.subtype (· ≠ x)
@[simp] lemma mem_sectionIn {x : α} {ℱ : Finset (Finset α)} {A : Finset {y : α // y ≠ x}} :
    A ∈ sectionIn x ℱ ↔ insert x (liftSubtype x A) ∈ ℱ := by
  simp only [sectionIn, mem_image, mem_filter]
  exact ⟨fun ⟨_, ⟨hF, hxF⟩, h⟩ ↦ h ▸ by rwa [insert_liftSubtype_subtype_of_mem hxF], fun h ↦
    ⟨insert x (liftSubtype x A), ⟨h, mem_insert_self x _⟩, subtype_insert_liftSubtype x A⟩⟩
@[simp] lemma mem_sectionOut {x : α} {ℱ : Finset (Finset α)} {A : Finset {y : α // y ≠ x}} :
    A ∈ sectionOut x ℱ ↔ liftSubtype x A ∈ ℱ := by
  simp only [sectionOut, mem_image, mem_filter]
  exact ⟨fun ⟨_, ⟨hF, hxF⟩, h⟩ ↦ h ▸ by rwa [liftSubtype_subtype_of_notMem hxF],
    fun h ↦ ⟨liftSubtype x A, ⟨h, notMem_liftSubtype x A⟩, subtype_liftSubtype x A⟩⟩
lemma card_eq_card_sectionIn_add_card_sectionOut (x : α) (ℱ : Finset (Finset α)) :
    ℱ.card = (sectionIn x ℱ).card + (sectionOut x ℱ).card := by
  rw [sectionIn, sectionOut,
    card_image_of_injOn fun _ h₁ _ h₂ h ↦ by
      simpa [insert_liftSubtype_subtype_of_mem (mem_filter.mp h₁).2,
        insert_liftSubtype_subtype_of_mem (mem_filter.mp h₂).2] using
          congrArg (fun S ↦ insert x (liftSubtype x S)) h,
    card_image_of_injOn fun _ h₁ _ h₂ h ↦ by
      simpa [liftSubtype_subtype_of_notMem (mem_filter.mp h₁).2,
        liftSubtype_subtype_of_notMem (mem_filter.mp h₂).2] using congrArg (liftSubtype x) h,
    ← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h ↦ not_not.mpr h)]
  congr 1; ext F; simp only [mem_union, mem_filter]; tauto
lemma sectionOut_subset_sectionIn_of_isUpperSet {x : α} {ℱ : Finset (Finset α)}
    (hℱ : IsUpperSet (ℱ : Set (Finset α))) : sectionOut x ℱ ⊆ sectionIn x ℱ := fun _ hA ↦
  mem_sectionIn.mpr (hℱ (subset_insert x _) (mem_sectionOut.mp hA))
lemma isUpperSet_sectionIn {x : α} {ℱ : Finset (Finset α)}
    (hℱ : IsUpperSet (ℱ : Set (Finset α))) :
    IsUpperSet (sectionIn x ℱ : Set (Finset {y : α // y ≠ x})) := fun _ _ hAB hA ↦
  mem_coe.mpr (mem_sectionIn.mpr (hℱ (insert_subset_insert x (map_subset_map.mpr hAB))
    (mem_sectionIn.mp (mem_coe.mp hA))))
lemma isUpperSet_sectionOut {x : α} {ℱ : Finset (Finset α)}
    (hℱ : IsUpperSet (ℱ : Set (Finset α))) :
    IsUpperSet (sectionOut x ℱ : Set (Finset {y : α // y ≠ x})) := fun _ _ hAB hA ↦
  mem_coe.mpr (mem_sectionOut.mpr (hℱ (map_subset_map.mpr hAB) (mem_sectionOut.mp (mem_coe.mp hA))))

lemma image_liftSubtype_sectionOut (x : α) (ℱ : Finset (Finset α)) :
    (sectionOut x ℱ).image (liftSubtype x) = ℱ.nonMemberSubfamily x := by
  ext F
  simp only [mem_image, mem_sectionOut, mem_nonMemberSubfamily]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨hA, notMem_liftSubtype x A⟩
  · rintro ⟨hF, hxF⟩
    refine ⟨F.subtype (· ≠ x), ?_, liftSubtype_subtype_of_notMem hxF⟩
    rwa [liftSubtype_subtype_of_notMem hxF]

lemma image_liftSubtype_sectionIn (x : α) (ℱ : Finset (Finset α)) :
    (sectionIn x ℱ).image (liftSubtype x) = ℱ.memberSubfamily x := by
  ext F
  simp only [mem_image, mem_sectionIn, mem_memberSubfamily]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨hA, notMem_liftSubtype x A⟩
  · rintro ⟨hF, hxF⟩
    refine ⟨F.subtype (· ≠ x), ?_, liftSubtype_subtype_of_notMem hxF⟩
    rwa [liftSubtype_subtype_of_notMem hxF]
end Sections

section Saturated
variable {α : Type*} [DecidableEq α] {s : ℕ} {ℱ : Finset (Finset α)}
/-- A finite set family $\mathcal{F} \subseteq 2^V$ is *$s$-saturated*
(`Improved_bound_on_s-saturated_families.tex:138-140`) if it contains no $s$ pairwise disjoint
sets and no set can be added to $\mathcal{F}$ while preserving this property. -/
@[nolint defsWithUnderscore]
def IsMatchingSaturated (s : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  (¬ ∃ f : Fin s → Finset α, (∀ i, f i ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint f)) ∧
    ∀ A : Finset α, A ∉ ℱ →
      ∃ f : Fin s → Finset α, (∀ i, f i ∈ insert A ℱ) ∧ Pairwise (Function.onFun Disjoint f)
lemma isMatchingSaturated_def (s : ℕ) (ℱ : Finset (Finset α)) :
    IsMatchingSaturated s ℱ =
      ((¬ ∃ f : Fin s → Finset α, (∀ i, f i ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint f)) ∧
        ∀ A : Finset α, A ∉ ℱ →
          ∃ f : Fin s → Finset α,
            (∀ i, f i ∈ insert A ℱ) ∧ Pairwise (Function.onFun Disjoint f)) := by rfl
lemma isMatchingSaturated_iff_no_disjointTuple :
    IsMatchingSaturated s ℱ ↔
      (¬ ∃ f : Fin s → Finset α, (∀ i, f i ∈ ℱ) ∧ Pairwise (Function.onFun Disjoint f)) ∧
      ∀ A : Finset α, A ∉ ℱ →
        ∃ f : Fin s → Finset α, (∀ i, f i ∈ insert A ℱ) ∧ Pairwise (Function.onFun Disjoint f) :=
  Iff.rfl
lemma IsMatchingSaturated.empty_notMem (hℱ : IsMatchingSaturated s ℱ) : ∅ ∉ ℱ :=
  fun h0 ↦ hℱ.1 ⟨fun _ ↦ ∅, fun _ ↦ h0, fun _ _ _ ↦ disjoint_empty_left ∅⟩
lemma IsMatchingSaturated.ne_empty_of_mem (hℱ : IsMatchingSaturated s ℱ) {F : Finset α}
    (hF : F ∈ ℱ) : F ≠ ∅ := fun hemp ↦ hℱ.empty_notMem (hemp ▸ hF)

private lemma exists_disjointTuple_of_isSetMatching {α : Type*} {s : ℕ}
    {M 𝒢 : Finset (Finset α)} (hM : IsSetMatching M 𝒢) (hsM : s ≤ #M) :
    ∃ f : Fin s → Finset α, (∀ i, f i ∈ 𝒢) ∧ Pairwise (Function.onFun Disjoint f) := by
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq hsM
  let e : Fin s ≃ M' := (Fintype.equivFinOfCardEq (by simp [hM'card])).symm
  refine ⟨fun i ↦ (e i).1, fun i ↦ hM.1 (hM'sub (e i).2), fun i j hij ↦ ?_⟩
  exact hM.2 (hM'sub (e i).2) (hM'sub (e j).2) (Subtype.coe_ne_coe.mpr (e.injective.ne hij))

private lemma le_setMatchingNum_of_disjointTuple {α : Type*} {s : ℕ}
    {𝒢 : Finset (Finset α)} (h0 : ∅ ∉ 𝒢) {f : Fin s → Finset α}
    (hf : ∀ i, f i ∈ 𝒢) (hdisj : Pairwise (Function.onFun Disjoint f)) :
    s ≤ setMatchingNum 𝒢 := by
  classical
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hij
    have hd := hdisj hij
    rw [Function.onFun, h, disjoint_self, Finset.bot_eq_empty] at hd
    exact h0 (hd ▸ hf j)
  have hM : IsSetMatching (Finset.univ.image f) 𝒢 := by
    rw [isSetMatching_iff]
    refine ⟨Finset.image_subset_iff.mpr fun i _ ↦ hf i, ?_⟩
    rintro A hA B hB hAB
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact hdisj fun hij ↦ hAB (congrArg f hij)
  calc s = #(Finset.univ.image f) := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ setMatchingNum 𝒢 := le_setMatchingNum_of_isSetMatching hM

lemma IsMatchingSaturated.setMatchingNum_lt (hℱ : IsMatchingSaturated s ℱ) :
    setMatchingNum ℱ < s := by
  by_contra hle
  push Not at hle
  obtain ⟨M, hM, hMcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  exact hℱ.1 (exists_disjointTuple_of_isSetMatching hM (hMcard ▸ hle))

lemma isMatchingSaturated_iff :
    IsMatchingSaturated s ℱ ↔ ∅ ∉ ℱ ∧ setMatchingNum ℱ < s ∧
      ∀ A : Finset α, A ≠ ∅ → A ∉ ℱ → s ≤ setMatchingNum (insert A ℱ) := by
  constructor
  · intro hℱ
    refine ⟨hℱ.empty_notMem, hℱ.setMatchingNum_lt, fun A hAne hA ↦ ?_⟩
    obtain ⟨f, hf, hdisj⟩ := hℱ.2 A hA
    have h0ins : ∅ ∉ insert A ℱ := by
      simp [hℱ.empty_notMem, hAne.symm]
    exact le_setMatchingNum_of_disjointTuple h0ins hf hdisj
  · rintro ⟨h0, hlt, hadd⟩
    refine ⟨?_, fun A hA ↦ ?_⟩
    · rintro ⟨f, hf, hdisj⟩
      have hle := le_setMatchingNum_of_disjointTuple h0 hf hdisj
      omega
    · by_cases hAne : A = ∅
      · refine ⟨fun _ ↦ ∅, fun _ ↦ ?_, fun _ _ _ ↦ disjoint_empty_left ∅⟩
        simp [hAne]
      · obtain ⟨M, hM, hMcard⟩ := exists_isSetMatching_card_eq_setMatchingNum (insert A ℱ)
        have hsM : s ≤ #M := hMcard ▸ hadd A hAne hA
        exact exists_disjointTuple_of_isSetMatching hM hsM
end Saturated
end Papers.arxiv_2603_18948
