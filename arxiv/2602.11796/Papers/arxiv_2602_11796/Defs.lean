module

public import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation
public import PaperLib.Combinatorics.SetFamily.KupavskiiZakharov
public import PaperLib.GroupTheory.Perm.IntersectionDensity.Basic
public import Mathlib.Combinatorics.Derangements.Finite

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Permutation Diversity, Partial Permutations, and Extremal Families
Core definitions and foundational lemmas for Frankl's diversity theorem for permutations:
stars/degrees/diversity, family isomorphism, partial permutations, extremal families (`HFamily`,
`hittingPermFamily`, `EFamily`), cross-intersection, and Section 3 setup (standard Lean axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset
open PaperLib

/-! ### 1. Stars, Degrees, and Permutation Diversity -/

section Diversity

/-- The star of a permutation family `ℱ` at `p = (x, y)`, i.e. `{σ ∈ ℱ | σ x = y}`. -/
@[nolint defsWithUnderscore]
def permStar {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) (p : Fin n × Fin n) :
    Finset (Equiv.Perm (Fin n)) := ℱ.filter fun σ ↦ σ p.1 = p.2
/-- Definitional unfolding of `permStar`. -/
theorem permStar_def {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) (p : Fin n × Fin n) :
    permStar ℱ p = ℱ.filter fun σ ↦ σ p.1 = p.2 := by rfl
/-- Membership characterization for `permStar`. -/
@[simp, grind =] theorem mem_permStar {n : ℕ} {ℱ : Finset (Equiv.Perm (Fin n))}
    {p : Fin n × Fin n} {σ : Equiv.Perm (Fin n)} :
    σ ∈ permStar ℱ p ↔ σ ∈ ℱ ∧ σ p.1 = p.2 := by simp [permStar_def]

/-- The degree of a permutation family `ℱ` at a pair `p = (x, y)`. -/
@[nolint defsWithUnderscore]
def permDegree {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) (p : Fin n × Fin n) : ℕ :=
  #(permStar ℱ p)
/-- Definitional unfolding of `permDegree`. -/
theorem permDegree_def {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) (p : Fin n × Fin n) :
    permDegree ℱ p = #(permStar ℱ p) := by rfl
/-- The degree at any pair is at most `#ℱ`. -/
theorem permDegree_le_card {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) (p : Fin n × Fin n) :
    permDegree ℱ p ≤ #ℱ := by rw [permDegree_def, permStar_def]; exact Finset.card_filter_le _ _

/-- The maximum degree `Δ(ℱ) = max_p |ℱ[p]|` of a permutation family `ℱ`. -/
@[nolint defsWithUnderscore]
def permMaxDegree {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin n)).sup (permDegree ℱ)
/-- Definitional unfolding of `permMaxDegree`. -/
theorem permMaxDegree_def {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) :
    permMaxDegree ℱ = (Finset.univ : Finset (Fin n × Fin n)).sup (permDegree ℱ) := by rfl
/-- Every pair degree is bounded above by `permMaxDegree`. -/
theorem permDegree_le_permMaxDegree {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n)))
    (p : Fin n × Fin n) : permDegree ℱ p ≤ permMaxDegree ℱ := by
  rw [permMaxDegree_def]; exact Finset.le_sup (Finset.mem_univ p)
/-- Upper-bound characterization of `permMaxDegree`. -/
theorem permMaxDegree_le_iff {n : ℕ} {ℱ : Finset (Equiv.Perm (Fin n))} {m : ℕ} :
    permMaxDegree ℱ ≤ m ↔ ∀ p : Fin n × Fin n, permDegree ℱ p ≤ m := by
  rw [permMaxDegree_def, Finset.sup_le_iff]
  exact ⟨fun h p ↦ h p (Finset.mem_univ p), fun h p _ ↦ h p⟩
/-- For `0 < n`, some pair `p : Fin n × Fin n` attains `permMaxDegree ℱ`. -/
theorem exists_permDegree_eq_permMaxDegree {n : ℕ} (hn : 0 < n)
    (ℱ : Finset (Equiv.Perm (Fin n))) :
    ∃ p : Fin n × Fin n, permDegree ℱ p = permMaxDegree ℱ := by
  rw [permMaxDegree_def]
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ (permDegree ℱ)
  exact ⟨p, hp.symm⟩

/-- The diversity `γ(ℱ) = |ℱ| - Δ(ℱ)` of a permutation family `ℱ`. -/
@[nolint defsWithUnderscore]
def permDiversity {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) : ℕ := #ℱ - permMaxDegree ℱ
/-- Definitional unfolding of `permDiversity`. -/
theorem permDiversity_def {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) :
    permDiversity ℱ = #ℱ - permMaxDegree ℱ := by rfl
/-- Partition identity `permDiversity ℱ + permMaxDegree ℱ = #ℱ`. -/
theorem permDiversity_add_permMaxDegree {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) :
    permDiversity ℱ + permMaxDegree ℱ = #ℱ := by
  rw [permDiversity_def]; exact Nat.sub_add_cancel (permMaxDegree_le_iff.mpr (permDegree_le_card ℱ))
/-- For every pair `p = (x, y)`, `permDiversity ℱ ≤ #{σ ∈ ℱ | σ x ≠ y}`. -/
theorem permDiversity_le_card_filter_ne {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n)))
    (p : Fin n × Fin n) : permDiversity ℱ ≤ #{σ ∈ ℱ | σ p.1 ≠ p.2} := by
  have hp := Finset.card_filter_add_card_filter_not (s := ℱ) (p := fun σ ↦ σ p.1 = p.2)
  have hdeg := permDegree_le_permMaxDegree ℱ p; have hdiv := permDiversity_add_permMaxDegree ℱ
  rw [permDegree_def, permStar_def] at hdeg; simp only [← ne_eq] at hp; omega

private lemma starAt_singleton_permGraph_image {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n)))
    (p : Fin n × Fin n) : (ℱ.image (BooleanFunction.permGraph n)).starAt {p} =
      (permStar ℱ p).image (BooleanFunction.permGraph n) := by
  ext A; simp only [Finset.mem_starAt, Finset.mem_image, Finset.singleton_subset_iff, mem_permStar]
  exact ⟨fun ⟨⟨σ, hσ, h1⟩, hp⟩ ↦ h1 ▸ ⟨σ, ⟨hσ, BooleanFunction.mem_permGraph_iff.mp (h1 ▸ hp)⟩,
      rfl⟩, fun ⟨σ, ⟨hσ, hsp⟩, h1⟩ ↦ h1 ▸ ⟨⟨σ, hσ, rfl⟩, BooleanFunction.mem_permGraph_iff.mpr hsp⟩⟩

/-- `permMaxDegree ℱ` equals the `1`-maximum degree of `ℱ.image (BooleanFunction.permGraph n)`. -/
theorem permMaxDegree_eq_maxDegreeAt_image {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) :
    permMaxDegree ℱ = (ℱ.image (BooleanFunction.permGraph n)).maxDegreeAt 1 := by
  refine le_antisymm (permMaxDegree_le_iff.mpr fun p ↦ ?_) (Finset.maxDegreeAt_le_iff.mpr
    fun X hX ↦ by
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hX
      rw [starAt_singleton_permGraph_image,
        Finset.card_image_of_injective _ (BooleanFunction.permGraph_injective n)]
      exact permDegree_le_permMaxDegree ℱ p)
  rw [permDegree_def, ← Finset.card_image_of_injective _ (BooleanFunction.permGraph_injective n),
    ← starAt_singleton_permGraph_image]
  exact Finset.card_starAt_le_maxDegreeAt _ (Finset.card_singleton p)

/-- Permutation diversity equals `Finset.diversity` on `permGraph` images. -/
theorem permDiversity_eq_diversity_image {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) :
    permDiversity ℱ = (ℱ.image (BooleanFunction.permGraph n)).diversity := by
  rw [permDiversity_def, Finset.diversity_def, permMaxDegree_eq_maxDegreeAt_image,
    Finset.card_image_of_injective _ (BooleanFunction.permGraph_injective n)]

/-- Monotonicity of `permDiversity` under family inclusion. -/
theorem permDiversity_mono {n : ℕ} {ℱ ℱ' : Finset (Equiv.Perm (Fin n))} (h : ℱ ⊆ ℱ') :
    permDiversity ℱ ≤ permDiversity ℱ' := by
  by_cases hn : 0 < n
  · obtain ⟨p, hp⟩ := exists_permDegree_eq_permMaxDegree hn ℱ'
    have := permDiversity_le_card_filter_ne ℱ p; have := permDiversity_add_permMaxDegree ℱ'
    have := Finset.card_le_card (Finset.filter_subset_filter (fun σ ↦ σ p.1 ≠ p.2) h)
    have hp' := Finset.card_filter_add_card_filter_not (s := ℱ') (p := fun σ ↦ σ p.1 = p.2)
    rw [permDegree_def, permStar_def] at hp; simp only [← ne_eq] at hp'; omega
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simpa [permDiversity_def, permMaxDegree_def] using Finset.card_le_card h

end Diversity

/-! ### 2. Permutation-Family Isomorphism -/

section Isomorphism

/-- Two families `ℱ₁, ℱ₂` on `Fin n` are isomorphic if `ℱ₂ = {π * σ * ρ | σ ∈ ℱ₁}`. -/
@[nolint defsWithUnderscore]
def PermFamilyIsomorphic {n : ℕ} (ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∃ π ρ : Equiv.Perm (Fin n), ℱ₁.image (fun σ ↦ π * σ * ρ) = ℱ₂
/-- Definitional unfolding of `PermFamilyIsomorphic`. -/
theorem permFamilyIsomorphic_def {n : ℕ} (ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))) :
    PermFamilyIsomorphic ℱ₁ ℱ₂ =
      ∃ π ρ : Equiv.Perm (Fin n), ℱ₁.image (fun σ ↦ π * σ * ρ) = ℱ₂ := by rfl
/-- Characterization of `PermFamilyIsomorphic`. -/
@[simp, grind =] theorem permFamilyIsomorphic_iff {n : ℕ}
    {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))} : PermFamilyIsomorphic ℱ₁ ℱ₂ ↔
      ∃ π ρ : Equiv.Perm (Fin n), ℱ₁.image (fun σ ↦ π * σ * ρ) = ℱ₂ := by
  rw [permFamilyIsomorphic_def]

private lemma mul_lr_inj {n : ℕ} (π ρ : Equiv.Perm (Fin n)) :
    Function.Injective (fun σ : Equiv.Perm (Fin n) ↦ π * σ * ρ) := fun _ _ h ↦
  mul_left_cancel (mul_right_cancel h)

/-- Reflexivity of `PermFamilyIsomorphic`. -/
theorem PermFamilyIsomorphic.refl {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n))) :
    PermFamilyIsomorphic ℱ ℱ := permFamilyIsomorphic_iff.mpr ⟨1, 1, by simp⟩
/-- Symmetry of `PermFamilyIsomorphic`. -/
theorem PermFamilyIsomorphic.symm {n : ℕ} {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))}
    (h : PermFamilyIsomorphic ℱ₁ ℱ₂) : PermFamilyIsomorphic ℱ₂ ℱ₁ := by
  obtain ⟨π, ρ, rfl⟩ := permFamilyIsomorphic_iff.mp h
  exact permFamilyIsomorphic_iff.mpr ⟨π⁻¹, ρ⁻¹, by ext σ; simp [mul_assoc]⟩
/-- Transitivity of `PermFamilyIsomorphic`. -/
theorem PermFamilyIsomorphic.trans {n : ℕ} {ℱ₁ ℱ₂ ℱ₃ : Finset (Equiv.Perm (Fin n))}
    (h₁₂ : PermFamilyIsomorphic ℱ₁ ℱ₂) (h₂₃ : PermFamilyIsomorphic ℱ₂ ℱ₃) :
    PermFamilyIsomorphic ℱ₁ ℱ₃ := by
  obtain ⟨π₁, ρ₁, rfl⟩ := permFamilyIsomorphic_iff.mp h₁₂
  obtain ⟨π₂, ρ₂, rfl⟩ := permFamilyIsomorphic_iff.mp h₂₃
  exact permFamilyIsomorphic_iff.mpr ⟨π₂ * π₁, ρ₁ * ρ₂, by ext σ; simp [mul_assoc]⟩
/-- Isomorphic permutation families have equal cardinality. -/
theorem PermFamilyIsomorphic.card_eq {n : ℕ} {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))}
    (h : PermFamilyIsomorphic ℱ₁ ℱ₂) : #ℱ₁ = #ℱ₂ := by
  obtain ⟨π, ρ, rfl⟩ := permFamilyIsomorphic_iff.mp h
  exact (Finset.card_image_of_injective ℱ₁ (mul_lr_inj π ρ)).symm

/-- Isomorphic permutation families simultaneously satisfy `Equiv.Perm.IsIntersectingSet`. -/
theorem PermFamilyIsomorphic.isIntersectingSet_iff {n : ℕ}
    {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))} (h : PermFamilyIsomorphic ℱ₁ ℱ₂) :
    Equiv.Perm.IsIntersectingSet (ℱ₁ : Set (Equiv.Perm (Fin n))) ↔
      Equiv.Perm.IsIntersectingSet (ℱ₂ : Set (Equiv.Perm (Fin n))) := by
  obtain ⟨π, ρ, rfl⟩ := permFamilyIsomorphic_iff.mp h
  simp only [Equiv.Perm.isIntersectingSet_iff, Finset.mem_coe, Finset.mem_image]
  exact ⟨fun h₁ _ ⟨σ, hσ, h1⟩ _ ⟨τ, hτ, h2⟩ ↦ h1 ▸ h2 ▸
      (Equiv.Perm.intersecting_mul_right ρ _ _).mpr
        ((Equiv.Perm.intersecting_mul_left π σ τ).mpr (h₁ σ hσ τ hτ)),
    fun h₂ σ hσ τ hτ ↦ (Equiv.Perm.intersecting_mul_left π σ τ).mp
      ((Equiv.Perm.intersecting_mul_right ρ _ _).mp (h₂ _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩))⟩

private lemma permDegree_image_mul {n : ℕ} (ℱ : Finset (Equiv.Perm (Fin n)))
    (π ρ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    permDegree (ℱ.image (fun σ ↦ π * σ * ρ)) p = permDegree ℱ (ρ p.1, π⁻¹ p.2) := by
  rw [permDegree_def, permDegree_def]
  have himg : permStar (ℱ.image (fun σ ↦ π * σ * ρ)) p =
      (permStar ℱ (ρ p.1, π⁻¹ p.2)).image (fun σ ↦ π * σ * ρ) := by
    ext τ; simp only [mem_permStar, Finset.mem_image]
    exact ⟨by rintro ⟨⟨σ, hσ, rfl⟩, hp⟩; exact ⟨σ, ⟨hσ, by simpa using congrArg (π⁻¹ ·) hp⟩, rfl⟩,
      by rintro ⟨σ, ⟨hσ, hsp⟩, rfl⟩; exact ⟨⟨σ, hσ, rfl⟩, by simpa using congrArg (π ·) hsp⟩⟩
  rw [himg, Finset.card_image_of_injective _ (mul_lr_inj π ρ)]

/-- Isomorphic permutation families have the same maximum degree. -/
theorem PermFamilyIsomorphic.permMaxDegree_eq {n : ℕ}
    {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))} (h : PermFamilyIsomorphic ℱ₁ ℱ₂) :
    permMaxDegree ℱ₁ = permMaxDegree ℱ₂ := by
  obtain ⟨π, ρ, rfl⟩ := permFamilyIsomorphic_iff.mp h; refine le_antisymm ?_ ?_
  · rw [permMaxDegree_le_iff]; intro p; have hEq := permDegree_image_mul ℱ₁ π ρ (ρ⁻¹ p.1, π p.2)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hEq
    exact hEq ▸ permDegree_le_permMaxDegree _ _
  · rw [permMaxDegree_le_iff]; intro p
    rw [permDegree_image_mul]; exact permDegree_le_permMaxDegree ℱ₁ (ρ p.1, π⁻¹ p.2)

/-- Isomorphic permutation families have equal permutation diversity. -/
theorem PermFamilyIsomorphic.permDiversity_eq {n : ℕ}
    {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))} (h : PermFamilyIsomorphic ℱ₁ ℱ₂) :
    permDiversity ℱ₁ = permDiversity ℱ₂ := by
  rw [permDiversity_def, permDiversity_def, h.card_eq, h.permMaxDegree_eq]

end Isomorphism

/-! ### 3. Partial Permutations, Avoidance Families, and Diagonal Intervals -/

section PartialPerm

/-- A subset `S ⊆ Fin n × Fin n` is a partial permutation if functional in both coordinates. -/
@[nolint defsWithUnderscore]
def IsPartialPerm (n : ℕ) (S : Finset (Fin n × Fin n)) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) ∧ (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1)
/-- Definitional unfolding of `IsPartialPerm`. -/
theorem isPartialPerm_def (n : ℕ) (S : Finset (Fin n × Fin n)) :
    IsPartialPerm n S = ((∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1)) := by rfl
/-- Characterization of `IsPartialPerm`. -/
@[grind =] theorem isPartialPerm_iff {n : ℕ} {S : Finset (Fin n × Fin n)} :
    IsPartialPerm n S ↔ (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2) ∧
      (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → p.1 = q.1) := by rw [isPartialPerm_def]
/-- Every full permutation graph is a partial permutation. -/
theorem isPartialPerm_permGraph (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsPartialPerm n (BooleanFunction.permGraph n σ) := by
  rw [isPartialPerm_iff]; simp only [BooleanFunction.mem_permGraph_iff]
  exact ⟨fun _ hp _ hq h ↦ by rw [← hp, ← hq, h],
    fun _ hp _ hq h ↦ σ.injective (hp.trans (h.trans hq.symm))⟩
/-- `Prod.fst` preserves cardinality on a partial permutation. -/
theorem IsPartialPerm.card_image_fst {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsPartialPerm n S) : #(S.image Prod.fst) = #S :=
  Finset.card_image_of_injOn fun p hp q hq h ↦ Prod.ext h ((isPartialPerm_iff.mp hS).1 p hp q hq h)
/-- `Prod.snd` preserves cardinality on a partial permutation. -/
theorem IsPartialPerm.card_image_snd {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsPartialPerm n S) : #(S.image Prod.snd) = #S :=
  Finset.card_image_of_injOn fun p hp q hq h ↦ Prod.ext ((isPartialPerm_iff.mp hS).2 p hp q hq h) h

/-- All permutations `σ : Equiv.Perm (Fin n)` whose graph contains `X`. -/
@[nolint defsWithUnderscore]
def permWith (n : ℕ) (X : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦ X ⊆ BooleanFunction.permGraph n σ
/-- Definitional unfolding of `permWith`. -/
theorem permWith_def (n : ℕ) (X : Finset (Fin n × Fin n)) :
    permWith n X = Finset.univ.filter fun σ ↦ X ⊆ BooleanFunction.permGraph n σ := by rfl
/-- Membership characterization for `permWith`. -/
@[simp, grind =] theorem mem_permWith {n : ℕ} {X : Finset (Fin n × Fin n)}
    {σ : Equiv.Perm (Fin n)} : σ ∈ permWith n X ↔ X ⊆ BooleanFunction.permGraph n σ := by
  simp [permWith_def]
/-- Elementwise characterization of membership in `permWith`. -/
theorem mem_permWith_iff_forall {n : ℕ} {X : Finset (Fin n × Fin n)}
    {σ : Equiv.Perm (Fin n)} : σ ∈ permWith n X ↔ ∀ p ∈ X, σ p.1 = p.2 := by
  simp [mem_permWith, Finset.subset_iff]
/-- Antitonicity of `permWith` in the required partial permutation. -/
theorem permWith_anti {n : ℕ} {X₁ X₂ : Finset (Fin n × Fin n)} (h : X₁ ⊆ X₂) :
    permWith n X₂ ⊆ permWith n X₁ := fun _ hσ ↦ mem_permWith.mpr (h.trans (mem_permWith.mp hσ))

/-- Every partial permutation on `Fin n` can be extended to at least one permutation. -/
theorem permWith_nonempty_of_isPartialPerm {n : ℕ} {X : Finset (Fin n × Fin n)}
    (hX : IsPartialPerm n X) : (permWith n X).Nonempty := by
  classical
  let D := X.image Prod.fst; let R := X.image Prod.snd
  let f : {i : Fin n // i ∈ D} → {j : Fin n // j ∈ R} := fun i ↦
    ⟨(Finset.mem_image.mp i.2).choose.2,
      Finset.mem_image_of_mem _ (Finset.mem_image.mp i.2).choose_spec.1⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ Subtype.ext <| by
    have h₁ := (Finset.mem_image.mp i₁.2).choose_spec
    have h₂ := (Finset.mem_image.mp i₂.2).choose_spec
    exact h₁.2.symm.trans (((isPartialPerm_iff.mp hX).2 _ h₁.1 _ h₂.1
      (congrArg Subtype.val h)).trans h₂.2)
  have hcard : Fintype.card {i : Fin n // i ∈ D} = Fintype.card {j : Fin n // j ∈ R} := by
    rw [Fintype.card_coe, Fintype.card_coe, hX.card_image_fst, hX.card_image_snd]
  have hcomp : Fintype.card {i : Fin n // i ∉ D} = Fintype.card {j : Fin n // j ∉ R} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, hcard]
  let eIn := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩)
  let e := (Equiv.sumCompl (· ∈ D)).symm.trans
    ((Equiv.sumCongr eIn (Fintype.equivOfCardEq hcomp)).trans (Equiv.sumCompl (· ∈ R)))
  refine ⟨e, mem_permWith_iff_forall.mpr fun p hp ↦ ?_⟩
  have hpD : p.1 ∈ D := Finset.mem_image_of_mem _ hp
  have hch := (Finset.mem_image.mp hpD).choose_spec
  have hinv : (Equiv.sumCompl (· ∈ D)).symm p.1 = Sum.inl ⟨p.1, hpD⟩ :=
    (Equiv.symm_apply_eq _).mpr (Equiv.sumCompl_apply_inl ⟨p.1, hpD⟩).symm
  simpa [e, hinv, eIn, f] using (isPartialPerm_iff.mp hX).1 _ hch.1 p hp hch.2

/-- The number of permutations extending a partial permutation `X` is `(n - #X).factorial`. -/
theorem card_permWith_eq_factorial {n : ℕ} {X : Finset (Fin n × Fin n)}
    (hX : IsPartialPerm n X) : #(permWith n X) = (n - #X).factorial := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := permWith_nonempty_of_isPartialPerm hX; let D := X.image Prod.fst
  have hfix : ∀ {σ}, σ ∈ permWith n X → ∀ i ∈ D, (σ₀⁻¹ * σ) i = i := fun hσ i hi ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    simp [mem_permWith_iff_forall.mp hσ p hp, ← mem_permWith_iff_forall.mp hσ₀ p hp]
  have hmem : ∀ {σ}, σ ∈ permWith n X → ∀ i, (σ₀⁻¹ * σ) i ∉ D ↔ i ∉ D := fun hσ i ↦
    ⟨fun hi hm ↦ hi ((hfix hσ i hm).symm ▸ hm),
      fun hi hm ↦ hi (((σ₀⁻¹ * _).injective (hfix hσ _ hm)) ▸ hm)⟩
  have hbij : #(Finset.univ : Finset (Equiv.Perm {i : Fin n // i ∉ D})) = #(permWith n X) :=
    Finset.card_bij (fun τ _ ↦ σ₀ * Equiv.Perm.ofSubtype τ)
      (fun τ _ ↦ mem_permWith_iff_forall.mpr fun p hp ↦ by
        simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not.mpr (Finset.mem_image_of_mem _ hp)),
          mem_permWith_iff_forall.mp hσ₀ p hp])
      (fun τ₁ _ τ₂ _ h ↦ Equiv.Perm.ext fun ⟨i, hi⟩ ↦ Subtype.ext <| by
        have h' := Equiv.Perm.congr_fun (mul_left_cancel h) i
        rwa [Equiv.Perm.ofSubtype_apply_of_mem τ₁ hi,
          Equiv.Perm.ofSubtype_apply_of_mem τ₂ hi] at h')
      (fun σ hσ ↦ ⟨(σ₀⁻¹ * σ).subtypePerm (hmem hσ), Finset.mem_univ _,
        (congrArg (σ₀ * ·) (Equiv.Perm.ext fun i ↦ by
          by_cases hi : i ∈ D
          · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (a := i) _ (not_not.mpr hi), hfix hσ i hi]
          · rw [Equiv.Perm.ofSubtype_apply_of_mem (a := i) _ hi]; rfl)).trans
          (mul_inv_cancel_left σ₀ σ)⟩)
  rw [← hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_coe D, hX.card_image_fst]

/-- Permutations containing `X` and avoiding all pairs in `Y`. -/
@[nolint defsWithUnderscore]
def permWithAvoid (n : ℕ) (X Y : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ ↦
    X ⊆ BooleanFunction.permGraph n σ ∧ Disjoint (BooleanFunction.permGraph n σ) Y
/-- Definitional unfolding of `permWithAvoid`. -/
theorem permWithAvoid_def (n : ℕ) (X Y : Finset (Fin n × Fin n)) :
    permWithAvoid n X Y = Finset.univ.filter fun σ ↦
      X ⊆ BooleanFunction.permGraph n σ ∧ Disjoint (BooleanFunction.permGraph n σ) Y := by rfl
/-- Membership characterization for `permWithAvoid`. -/
@[simp, grind =] theorem mem_permWithAvoid {n : ℕ} {X Y : Finset (Fin n × Fin n)}
    {σ : Equiv.Perm (Fin n)} : σ ∈ permWithAvoid n X Y ↔
      X ⊆ BooleanFunction.permGraph n σ ∧ Disjoint (BooleanFunction.permGraph n σ) Y := by
  simp [permWithAvoid_def]
/-- Elementwise characterization of membership in `permWithAvoid`. -/
theorem mem_permWithAvoid_iff_forall {n : ℕ} {X Y : Finset (Fin n × Fin n)}
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ permWithAvoid n X Y ↔ (∀ p ∈ X, σ p.1 = p.2) ∧ ∀ q ∈ Y, σ q.1 ≠ q.2 := by
  simp only [mem_permWithAvoid, Finset.subset_iff, Finset.disjoint_left,
    BooleanFunction.mem_permGraph_iff]
  exact and_congr_right fun _ ↦ ⟨fun h q hq hσ ↦ h hσ hq, fun h _ hp1 hp2 ↦ h _ hp2 hp1⟩
/-- Permutations avoiding the identity graph are derangements, counted by `numDerangements n`. -/
theorem card_permWithAvoid_empty_permGraph_one (n : ℕ) :
    #(permWithAvoid n ∅ (BooleanFunction.permGraph n 1)) = numDerangements n := by
  classical
  rw [← card_derangements_fin_eq_numDerangements]
  refine (Fintype.card_of_subtype _ fun σ ↦ ?_).symm
  simp only [mem_permWithAvoid_iff_forall, Finset.notMem_empty, false_implies, implies_true,
    BooleanFunction.mem_permGraph_iff, Equiv.Perm.one_apply, true_and, Function.mem_fixedPoints_iff,
    mem_derangements_iff_fixedPoints_eq_empty, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h i hi ↦ h (i, i) (by simp) hi, fun h p hp heq ↦ h p.1 (heq.trans hp.symm)⟩

/-- Permutations containing `p` and `q` while avoiding both partial permutations `S` and `T`. -/
@[nolint defsWithUnderscore]
def permAvoidTwo (n : ℕ) (S T : Finset (Fin n × Fin n)) (p q : Fin n × Fin n) :
    Finset (Equiv.Perm (Fin n)) := permWithAvoid n {p, q} (S ∪ T)
/-- Definitional unfolding of `permAvoidTwo`. -/
theorem permAvoidTwo_def (n : ℕ) (S T : Finset (Fin n × Fin n)) (p q : Fin n × Fin n) :
    permAvoidTwo n S T p q = permWithAvoid n {p, q} (S ∪ T) := by rfl
/-- Membership characterization for `permAvoidTwo`. -/
@[simp, grind =] theorem mem_permAvoidTwo {n : ℕ} {S T : Finset (Fin n × Fin n)}
    {p q : Fin n × Fin n} {τ : Equiv.Perm (Fin n)} :
    τ ∈ permAvoidTwo n S T p q ↔ τ p.1 = p.2 ∧ τ q.1 = q.2 ∧
      Disjoint (BooleanFunction.permGraph n τ) S ∧ Disjoint (BooleanFunction.permGraph n τ) T := by
  simp only [permAvoidTwo_def, mem_permWithAvoid, Finset.insert_subset_iff,
    Finset.singleton_subset_iff, BooleanFunction.mem_permGraph_iff, Finset.disjoint_union_right]
  tauto
/-- Elementwise characterization of membership in `permAvoidTwo`. -/
theorem mem_permAvoidTwo_iff_forall {n : ℕ} {S T : Finset (Fin n × Fin n)}
    {p q : Fin n × Fin n} {τ : Equiv.Perm (Fin n)} : τ ∈ permAvoidTwo n S T p q ↔
      τ p.1 = p.2 ∧ τ q.1 = q.2 ∧ (∀ a ∈ S, τ a.1 ≠ a.2) ∧ ∀ b ∈ T, τ b.1 ≠ b.2 := by
  simp only [mem_permAvoidTwo, Finset.disjoint_left, BooleanFunction.mem_permGraph_iff]
  exact ⟨fun ⟨h1, h2, hS, hT⟩ ↦ ⟨h1, h2, fun a ha hτ ↦ hS hτ ha, fun b hb hτ ↦ hT hτ hb⟩,
    fun ⟨h1, h2, hS, hT⟩ ↦ ⟨h1, h2, fun _ hτ ha ↦ hS _ ha hτ, fun _ hτ hb ↦ hT _ hb hτ⟩⟩

/-- Diagonal partial permutation `{(i, i) | a ≤ i.val ∧ i.val < b}` on `Fin n`. -/
@[nolint defsWithUnderscore]
def diagInterval (n a b : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b).image (fun i ↦ (i, i))
/-- Definitional unfolding of `diagInterval`. -/
theorem diagInterval_def (n a b : ℕ) : diagInterval n a b =
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b).image (fun i ↦ (i, i)) := by rfl
/-- Membership characterization for `diagInterval`. -/
@[simp, grind =] theorem mem_diagInterval {n a b : ℕ} {p : Fin n × Fin n} :
    p ∈ diagInterval n a b ↔ p.1 = p.2 ∧ a ≤ p.1.val ∧ p.1.val < b := by
  simp only [diagInterval_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, ⟨ha, hb⟩, hEq⟩ ↦ hEq ▸ ⟨rfl, ha, hb⟩,
    fun ⟨hp, ha, hb⟩ ↦ ⟨p.1, ⟨ha, hb⟩, Prod.ext rfl hp⟩⟩
/-- Cardinality of `diagInterval n a b` when `a ≤ b ≤ n`. -/
theorem card_diagInterval {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    #(diagInterval n a b) = b - a := by
  rw [diagInterval_def, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    ← Finset.card_range (b - a)]
  refine Finset.card_bij (fun i _ ↦ i.val - a)
    (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega))
    (fun _ h1 _ h2 h ↦ Fin.ext (by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega))
    (fun m hm ↦ ⟨⟨a + m, by have := Finset.mem_range.mp hm; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hm; dsimp; omega⟩,
      Nat.add_sub_cancel_left a m⟩)
/-- Every `diagInterval` is a partial permutation. -/
theorem isPartialPerm_diagInterval (n a b : ℕ) : IsPartialPerm n (diagInterval n a b) := by
  rw [isPartialPerm_iff]; simp only [mem_diagInterval]
  exact ⟨fun _ ⟨hp, _⟩ _ ⟨hq, _⟩ h ↦ by rw [← hp, h, hq],
    fun _ ⟨hp, _⟩ _ ⟨hq, _⟩ h ↦ by rw [hp, h, ← hq]⟩

end PartialPerm

/-! ### 4. Extremal Families, Cross-Intersection, and Setup Reductions -/

section ExtremalFamilies

/-- The diversity part `ℋ_k` of `E_k`: permutations moving `0` and fixing all `i ≥ k`. -/
@[nolint defsWithUnderscore]
def HFamily (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  if hn : 0 < n then
    Finset.univ.filter fun σ ↦ σ ⟨0, hn⟩ ≠ ⟨0, hn⟩ ∧ ∀ i : Fin n, k ≤ i.val → σ i = i
  else ∅
/-- Definitional unfolding of `HFamily`. -/
theorem hFamily_def (n k : ℕ) : HFamily n k = if hn : 0 < n then
    Finset.univ.filter fun σ ↦ σ ⟨0, hn⟩ ≠ ⟨0, hn⟩ ∧ ∀ i : Fin n, k ≤ i.val → σ i = i
  else ∅ := by rfl
/-- Membership characterization for `HFamily` given `0 < n`. -/
theorem mem_hFamily_of_pos {n k : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin n)} :
    σ ∈ HFamily n k ↔ σ ⟨0, hn⟩ ≠ ⟨0, hn⟩ ∧ ∀ i : Fin n, k ≤ i.val → σ i = i := by
  rw [hFamily_def]; simp [hn]
/-- Membership characterization for `HFamily` under `[NeZero n]`. -/
@[simp, grind =] theorem mem_hFamily {n k : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)} :
    σ ∈ HFamily n k ↔ σ 0 ≠ 0 ∧ ∀ i : Fin n, k ≤ i.val → σ i = i := by
  rw [mem_hFamily_of_pos (NeZero.pos n), Fin.mk_zero']

private lemma isPartialPerm_insert_diagInterval {n k : ℕ} {p : Fin n × Fin n}
    (hp1 : p.1.val < k) (hp2 : p.2.val < k) : IsPartialPerm n (insert p (diagInterval n k n)) := by
  rw [isPartialPerm_iff]; simp only [Finset.mem_insert, mem_diagInterval]
  refine ⟨?_, ?_⟩ <;> rintro _ (rfl | ⟨ha, _⟩) _ (rfl | ⟨hb, _⟩) h <;>
    first | rfl | rw [← ha, h, hb] | rw [ha, h, ← hb] | (have := congrArg Fin.val h; omega)

/-- Exact cardinality `#(HFamily n k) = k.factorial - (k - 1).factorial` for `1 ≤ k ≤ n`. -/
theorem card_hFamily {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    #(HFamily n k) = k.factorial - (k - 1).factorial := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  let z : Fin n := ⟨0, hn⟩; let X₁ := diagInterval n k n; let X₂ := insert (z, z) X₁
  have hdiff : HFamily n k = permWith n X₁ \ permWith n X₂ := by
    ext σ; simp only [Finset.mem_sdiff, mem_permWith_iff_forall, mem_hFamily_of_pos hn,
      Finset.mem_insert, X₂, X₁, mem_diagInterval]
    exact ⟨fun ⟨h0, hkfix⟩ ↦ ⟨fun p ⟨hp, hpk, _⟩ ↦ by rw [← hp, hkfix p.1 hpk],
        fun h ↦ h0 (h (z, z) (Or.inl rfl))⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun hz ↦ h2 fun p hp ↦ hp.elim (fun h ↦ h ▸ hz) (h1 p),
        fun i hi ↦ h1 (i, i) ⟨rfl, hi, i.isLt⟩⟩⟩
  rw [hdiff, Finset.card_sdiff_of_subset (permWith_anti (Finset.subset_insert _ _)),
    card_permWith_eq_factorial (isPartialPerm_diagInterval n k n),
    card_permWith_eq_factorial (isPartialPerm_insert_diagInterval (by simp [z]; omega)
      (by simp [z]; omega)), Finset.card_insert_of_notMem (by simp [z]; omega),
    card_diagInterval hkn le_rfl]; congr 2 <;> omega

/-- The hitting family `𝒩(𝒢)` of permutations fixing `0` and intersecting every `σ ∈ 𝒢`. -/
@[nolint defsWithUnderscore]
def hittingPermFamily (n : ℕ) (𝒢 : Finset (Equiv.Perm (Fin n))) :
    Finset (Equiv.Perm (Fin n)) :=
  if hn : 0 < n then
    Finset.univ.filter fun π ↦ π ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∀ σ ∈ 𝒢, ∃ v : Fin n, π v = σ v
  else ∅
/-- Definitional unfolding of `hittingPermFamily`. -/
theorem hittingPermFamily_def (n : ℕ) (𝒢 : Finset (Equiv.Perm (Fin n))) :
    hittingPermFamily n 𝒢 = if hn : 0 < n then
      Finset.univ.filter fun π ↦ π ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∀ σ ∈ 𝒢, ∃ v : Fin n, π v = σ v
    else ∅ := by rfl
/-- Membership characterization for `hittingPermFamily` given `0 < n`. -/
theorem mem_hittingPermFamily_of_pos {n : ℕ} (hn : 0 < n)
    {𝒢 : Finset (Equiv.Perm (Fin n))} {π : Equiv.Perm (Fin n)} :
    π ∈ hittingPermFamily n 𝒢 ↔
      π ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∀ σ ∈ 𝒢, Equiv.Perm.Intersecting π σ := by
  rw [hittingPermFamily_def]; simp [hn, Equiv.Perm.intersecting_iff]
/-- Membership characterization for `hittingPermFamily` under `[NeZero n]`. -/
@[simp, grind =] theorem mem_hittingPermFamily {n : ℕ} [NeZero n]
    {𝒢 : Finset (Equiv.Perm (Fin n))} {π : Equiv.Perm (Fin n)} :
    π ∈ hittingPermFamily n 𝒢 ↔ π 0 = 0 ∧ ∀ σ ∈ 𝒢, Equiv.Perm.Intersecting π σ := by
  rw [mem_hittingPermFamily_of_pos (NeZero.pos n), Fin.mk_zero']
/-- `HFamily n k` and `hittingPermFamily n (HFamily n k)` are disjoint. -/
theorem disjoint_hFamily_hittingPermFamily (n k : ℕ) :
    Disjoint (HFamily n k) (hittingPermFamily n (HFamily n k)) := by
  by_cases hn : 0 < n
  · exact Finset.disjoint_left.mpr fun _ h1 h2 ↦
      ((mem_hFamily_of_pos hn).mp h1).1 ((mem_hittingPermFamily_of_pos hn).mp h2).1
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp [hFamily_def]

/-- For `2 ≤ k ≤ n`, `π ∈ hittingPermFamily n (HFamily n k)` iff `π 0 = 0` and `π` fixes at least
one index `i ≥ k`. -/
theorem mem_hittingPermFamily_hFamily_iff {n k : ℕ} [NeZero n] (hk : 2 ≤ k) (hkn : k ≤ n)
    {π : Equiv.Perm (Fin n)} : π ∈ hittingPermFamily n (HFamily n k) ↔
      π 0 = 0 ∧ ∃ i : Fin n, k ≤ i.val ∧ π i = i := by
  rw [mem_hittingPermFamily]
  refine ⟨?_, fun ⟨hπ0, i, hik, hii⟩ ↦ ⟨hπ0, fun σ hσ ↦ Equiv.Perm.intersecting_iff.mpr
    ⟨i, hii.trans ((mem_hFamily.mp hσ).2 i hik).symm⟩⟩⟩
  rintro ⟨hπ0, hhit⟩; refine ⟨hπ0, ?_⟩; by_contra hnone; push Not at hnone
  let T : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p ↦ (π ⟨p.1.val, lt_of_lt_of_le p.1.isLt hkn⟩).val = p.2.val
  have hT_pp : IsPartialPerm k T := by
    rw [isPartialPerm_iff]; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ hp _ hq h ↦ Fin.ext (by rw [← hp, ← hq, h]), fun _ hp _ hq h ↦ Fin.ext <| by
      simpa using congrArg Fin.val (π.injective
        (Fin.ext (hp.trans ((congrArg Fin.val h).trans hq.symm))))⟩
  obtain ⟨τ, hτ⟩ := permWith_nonempty_of_isPartialPerm hT_pp
  have : NeZero k := ⟨by omega⟩; let f : Equiv.Perm (Fin k) := Equiv.addRight (1 : Fin k) * τ
  have hf_ne (j : Fin k) : f j ≠ τ j := fun heq ↦ by
    have hv := congrArg Fin.val (by simpa [f, Equiv.addRight] using heq : (1 : Fin k) = 0)
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k), Fin.val_zero] at hv; omega
  let e : Fin k ≃ {i : Fin n // i.val < k} := ⟨fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hkn⟩,
    i.isLt⟩, fun i ↦ ⟨i.1.val, i.2⟩, fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  let σ := Equiv.Perm.ofSubtype (e.permCongr f)
  have hσ_fix (i : Fin n) (hi : k ≤ i.val) : σ i = i :=
    Equiv.Perm.ofSubtype_apply_of_not_mem _ (Nat.not_lt_of_le hi)
  have hσ_ne (i : Fin n) : σ i ≠ π i := by
    by_cases hi : i.val < k
    · have hσi : (σ i).val = (f ⟨i.val, hi⟩).val := by
        simpa [σ, e] using congrArg Fin.val (Equiv.Perm.ofSubtype_apply_of_mem (e.permCongr f) hi)
      by_cases hpi : (π i).val < k
      · have hτeq : τ ⟨i.val, hi⟩ = ⟨(π i).val, hpi⟩ :=
          mem_permWith_iff_forall.mp hτ (⟨i.val, hi⟩, ⟨(π i).val, hpi⟩) (by simp [T])
        intro heq; exact hf_ne ⟨i.val, hi⟩ (Fin.ext (by
          have hv := congrArg Fin.val heq; rw [hσi] at hv; simpa [hτeq] using hv))
      · intro heq; have hv := congrArg Fin.val heq; have hlt := (f ⟨i.val, hi⟩).isLt; omega
    · rw [hσ_fix i (Nat.le_of_not_lt hi)]; exact (hnone i (Nat.le_of_not_lt hi)).symm
  obtain ⟨v, hv⟩ := Equiv.Perm.intersecting_iff.mp
    (hhit σ (mem_hFamily.mpr ⟨fun h ↦ hσ_ne 0 (h.trans hπ0.symm), hσ_fix⟩))
  exact hσ_ne v hv.symm

/-- The extremal Frankl-type family `E_k = ℋ_k ∪ 𝒩(ℋ_k)` on `Fin n`. -/
@[nolint defsWithUnderscore]
def EFamily (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  HFamily n k ∪ hittingPermFamily n (HFamily n k)
/-- Definitional unfolding of `EFamily`. -/
theorem eFamily_def (n k : ℕ) :
    EFamily n k = HFamily n k ∪ hittingPermFamily n (HFamily n k) := by rfl
/-- Membership characterization for `EFamily`. -/
@[simp, grind =] theorem mem_eFamily {n k : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ EFamily n k ↔ σ ∈ HFamily n k ∨ σ ∈ hittingPermFamily n (HFamily n k) := by
  simp [eFamily_def]
/-- Exact cardinality decomposition of `EFamily n k`. -/
theorem card_eFamily (n k : ℕ) :
    #(EFamily n k) = #(HFamily n k) + #(hittingPermFamily n (HFamily n k)) := by
  rw [eFamily_def, Finset.card_union_of_disjoint (disjoint_hFamily_hittingPermFamily n k)]
/-- For `k < n`, `EFamily n k` is an intersecting family of permutations. -/
theorem isIntersectingSet_eFamily {n k : ℕ} (hkn : k < n) :
    Equiv.Perm.IsIntersectingSet (EFamily n k : Set (Equiv.Perm (Fin n))) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  rw [Equiv.Perm.isIntersectingSet_iff]; intro σ₁ hσ₁ σ₂ hσ₂
  rcases mem_eFamily.mp (Finset.mem_coe.mp hσ₁) with h1 | h1 <;>
    rcases mem_eFamily.mp (Finset.mem_coe.mp hσ₂) with h2 | h2
  · exact Equiv.Perm.intersecting_iff.mpr ⟨⟨k, hkn⟩,
      by rw [((mem_hFamily_of_pos hn).mp h1).2 ⟨k, hkn⟩ le_rfl,
        ((mem_hFamily_of_pos hn).mp h2).2 ⟨k, hkn⟩ le_rfl]⟩
  · exact (((mem_hittingPermFamily_of_pos hn).mp h2).2 σ₁ h1).symm
  · exact ((mem_hittingPermFamily_of_pos hn).mp h1).2 σ₂ h2
  · exact Equiv.Perm.intersecting_iff.mpr ⟨⟨0, hn⟩,
      ((mem_hittingPermFamily_of_pos hn).mp h1).1.trans
        ((mem_hittingPermFamily_of_pos hn).mp h2).1.symm⟩

private lemma isPartialPerm_pair_zero {n : ℕ} [NeZero n] {x₀ : Fin n} (hx₀ : x₀ ≠ 0) :
    IsPartialPerm n ({(0, 0), (x₀, x₀)} : Finset (Fin n × Fin n)) := by
  rw [isPartialPerm_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro _ (rfl | rfl) _ (rfl | rfl) h <;> simp_all [hx₀.symm],
    by rintro _ (rfl | rfl) _ (rfl | rfl) h <;> simp_all [hx₀.symm]⟩

private lemma isPartialPerm_triple_zero {n : ℕ} [NeZero n] {x₀ x y : Fin n}
    (hx₀ : x₀ ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxx₀ : x ≠ x₀) (hyx₀ : y ≠ x₀) :
    IsPartialPerm n ({(0, 0), (x₀, x₀), (x, y)} : Finset (Fin n × Fin n)) := by
  rw [isPartialPerm_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) h <;> simp_all [hx₀.symm, hx0.symm,
    hxx₀.symm], by rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) h <;> simp_all [hx₀.symm,
    hy0.symm, hyx₀.symm]⟩

/-- For `4 ≤ n` and `2 ≤ k ≤ n - 2`,
`permDiversity (EFamily n k) = k.factorial - (k - 1).factorial`. -/
theorem permDiversity_eFamily {n k : ℕ} (hn : 4 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n - 2) :
    permDiversity (EFamily n k) = k.factorial - (k - 1).factorial := by
  have : NeZero n := ⟨by omega⟩; let ℋ := HFamily n k; let 𝒩 := hittingPermFamily n ℋ
  have hdeg_split p : permDegree (EFamily n k) p = permDegree ℋ p + permDegree 𝒩 p := by
    simp only [permDegree_def, permStar_def, eFamily_def, Finset.filter_union]
    exact Finset.card_union_of_disjoint ((disjoint_hFamily_hittingPermFamily n k).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hH_card : #ℋ = k.factorial - (k - 1).factorial := card_hFamily (by omega) (by omega)
  have hH0 : permDegree ℋ (0, 0) = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun σ hσ ↦ (mem_hFamily.mp hσ).1)
  have hdeg_zero : permDegree (EFamily n k) (0, 0) = #𝒩 := by
    rw [hdeg_split, hH0, permDegree_def, permStar_def,
      Finset.filter_eq_self.mpr fun π h ↦ (mem_hittingPermFamily.mp h).1, zero_add]
  have hsub_le {x₀ : Fin n} (hx₀ : k ≤ x₀.val) : permWith n {(0, 0), (x₀, x₀)} ⊆ 𝒩 := fun π hπ ↦
    (mem_hittingPermFamily_hFamily_iff hk (by omega)).mpr ⟨mem_permWith_iff_forall.mp hπ (0, 0)
      (by simp), x₀, hx₀, mem_permWith_iff_forall.mp hπ (x₀, x₀) (by simp)⟩
  have hpair_card {x₀ : Fin n} (hx0 : x₀ ≠ 0) :
      #(permWith n {(0, 0), (x₀, x₀)}) = (n - 2).factorial := by
    rw [card_permWith_eq_factorial (isPartialPerm_pair_zero hx0),
      Finset.card_pair (fun h ↦ hx0 (congrArg Prod.fst h).symm)]
  have hgap_le {x₀ x y : Fin n} (hx₀ : k ≤ x₀.val) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxx0 : x ≠ x₀)
      (hyx0 : y ≠ x₀) : (n - 2).factorial - (n - 3).factorial + permDegree 𝒩 (x, y) ≤ #𝒩 := by
    have hx0_ne : x₀ ≠ 0 := Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega)
    have hc3 : #(permWith n {(0, 0), (x₀, x₀), (x, y)}) = (n - 3).factorial := by
      rw [card_permWith_eq_factorial (isPartialPerm_triple_zero hx0_ne hx0 hy0 hxx0 hyx0),
        Finset.card_insert_of_notMem (by simp [hx0_ne.symm, hx0.symm]),
        Finset.card_pair (fun h ↦ hxx0 (congrArg Prod.fst h).symm)]
    have hfilt : (permWith n {(0, 0), (x₀, x₀)}).filter (· x = y) =
        permWith n {(0, 0), (x₀, x₀), (x, y)} := by
      ext π; simp only [Finset.mem_filter, mem_permWith, Finset.insert_subset_iff,
        Finset.singleton_subset_iff, BooleanFunction.mem_permGraph_iff]; tauto
    have hp1 := Finset.card_filter_add_card_filter_not (s := permWith n {(0, 0), (x₀, x₀)})
      (p := fun π ↦ π x = y)
    have hp2 := Finset.card_filter_add_card_filter_not (s := 𝒩) (p := fun π ↦ π x = y)
    have := Finset.card_le_card (Finset.filter_subset_filter (fun π ↦ ¬ π x = y) (hsub_le hx₀))
    have : permDegree 𝒩 (x, y) = #{π ∈ 𝒩 | π x = y} := by rw [permDegree_def, permStar_def]
    rw [hfilt, hpair_card hx0_ne, hc3] at hp1; omega
  have hsucc {m : ℕ} (hm : 1 ≤ m) :
      m.factorial - (m - 1).factorial = (m - 1) * (m - 1).factorial := by
    cases m with | zero => omega | succ m => simp [Nat.factorial_succ, Nat.add_one_mul]
  have hH_le_gap : #ℋ ≤ (n - 2).factorial - (n - 3).factorial := by
    rw [hH_card, hsucc (by omega), show (n - 2).factorial - (n - 3).factorial =
      (n - 3) * (n - 3).factorial from hsucc (m := n - 2) (by omega)]
    exact Nat.mul_le_mul (by omega) (Nat.factorial_le (by omega))
  have hk_fact : #ℋ ≤ #𝒩 := by
    let x₀ : Fin n := ⟨k, by omega⟩
    have hx0_ne : x₀ ≠ 0 := Fin.ne_of_val_ne (by dsimp [x₀]; change k ≠ 0; omega)
    exact hH_card.symm ▸ (Nat.sub_le _ _).trans ((Nat.factorial_le hkn).trans
      ((hpair_card hx0_ne).symm.le.trans (Finset.card_le_card (hsub_le le_rfl))))
  have hmax : permMaxDegree (EFamily n k) = #𝒩 := by
    refine le_antisymm ?_ (hdeg_zero ▸ permDegree_le_permMaxDegree (EFamily n k) (0, 0))
    rw [permMaxDegree_le_iff]; rintro ⟨x, y⟩; rw [hdeg_split]
    rcases eq_or_ne x 0 with rfl | hx0 <;> rcases eq_or_ne y 0 with rfl | hy0
    · rw [hH0, zero_add]; exact permDegree_le_card 𝒩 (0, 0)
    · have hN0 : permDegree 𝒩 (0, y) = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun π hπ heq ↦ hy0 (heq.symm.trans (mem_hittingPermFamily.mp hπ).1))
      rw [hN0, add_zero]; exact (permDegree_le_card ℋ _).trans hk_fact
    · have hN0 : permDegree 𝒩 (x, 0) = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun π hπ heq ↦ hx0 (π.injective (heq.trans (mem_hittingPermFamily.mp hπ).1.symm)))
      rw [hN0, add_zero]; exact (permDegree_le_card ℋ _).trans hk_fact
    · by_cases hfixed : (k ≤ x.val ∨ k ≤ y.val) ∧ x ≠ y
      · have hH0 : permDegree ℋ (x, y) = 0 := Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun σ hσ hσxy ↦ by
            have hfix := (mem_hFamily.mp hσ).2
            rcases hfixed.1 with hkx | hky
            · exact hfixed.2 ((hfix x hkx).symm.trans hσxy)
            · exact hfixed.2 (σ.injective (hσxy.trans (hfix y hky).symm)))
        rw [hH0, zero_add]; exact permDegree_le_card 𝒩 (x, y)
      · let x₀ : Fin n := if x.val = k then ⟨k + 1, by omega⟩ else ⟨k, by omega⟩
        have hx0_ge : k ≤ x₀.val := by dsimp [x₀]; split_ifs <;> simp
        have hxx0 : x ≠ x₀ := Fin.ne_of_val_ne (by dsimp [x₀]; split_ifs <;> simp <;> omega)
        have hyx0 : y ≠ x₀ := fun h ↦ if hxy : x = y then hxx0 (hxy.trans h) else
          have hlt : y.val < k := by_contra fun hyk ↦
            hfixed ⟨Or.inr (Nat.le_of_not_lt hyk), hxy⟩
          by have := congrArg Fin.val h; omega
        have := hgap_le hx0_ge hx0 hy0 hxx0 hyx0
        have := (permDegree_le_card ℋ (x, y)).trans hH_le_gap; omega
  rw [permDiversity_def, card_eFamily, hmax, Nat.add_sub_cancel, hH_card]

/-- Two families of permutations on `Fin n` are cross-intersecting if every `σ ∈ ℱ₁` intersects
every `π ∈ ℱ₂`. -/
@[nolint defsWithUnderscore]
def CrossIntersecting {n : ℕ} (ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ ⦃σ⦄, σ ∈ ℱ₁ → ∀ ⦃π⦄, π ∈ ℱ₂ → Equiv.Perm.Intersecting σ π
/-- Definitional unfolding of `CrossIntersecting`. -/
theorem crossIntersecting_def {n : ℕ} (ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))) :
    CrossIntersecting ℱ₁ ℱ₂ =
      (∀ ⦃σ⦄, σ ∈ ℱ₁ → ∀ ⦃π⦄, π ∈ ℱ₂ → Equiv.Perm.Intersecting σ π) := by rfl
/-- Characterization of `CrossIntersecting`. -/
@[simp, grind =] theorem crossIntersecting_iff {n : ℕ} {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))} :
    CrossIntersecting ℱ₁ ℱ₂ ↔
      ∀ ⦃σ⦄, σ ∈ ℱ₁ → ∀ ⦃π⦄, π ∈ ℱ₂ → Equiv.Perm.Intersecting σ π := by rw [crossIntersecting_def]
/-- Symmetry of `CrossIntersecting`. -/
theorem CrossIntersecting.symm {n : ℕ} {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))}
    (h : CrossIntersecting ℱ₁ ℱ₂) : CrossIntersecting ℱ₂ ℱ₁ :=
  crossIntersecting_iff.mpr fun _ hπ _ hσ ↦ (crossIntersecting_iff.mp h hσ hπ).symm
/-- Two permutations intersect iff their graphs in `Fin n × Fin n` are not disjoint. -/
theorem intersecting_iff_not_disjoint_permGraph {n : ℕ} {σ π : Equiv.Perm (Fin n)} :
    Equiv.Perm.Intersecting σ π ↔
      ¬ Disjoint (BooleanFunction.permGraph n σ) (BooleanFunction.permGraph n π) := by
  rw [Equiv.Perm.intersecting_iff, Finset.not_disjoint_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(i, σ i), BooleanFunction.mem_permGraph_iff.mpr rfl,
      BooleanFunction.mem_permGraph_iff.mpr hi.symm⟩,
    fun ⟨p, hp1, hp2⟩ ↦ ⟨p.1, (BooleanFunction.mem_permGraph_iff.mp hp1).trans
      (BooleanFunction.mem_permGraph_iff.mp hp2).symm⟩⟩

/-- Two families in `Finset (Finset (Fin n × Fin n))` are cross-intersecting if no set in the
first is disjoint from any set in the second. -/
@[nolint defsWithUnderscore]
def CrossIntersectingGraph {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n × Fin n))) : Prop :=
  Set.CrossIntersecting (𝒜 : Set (Finset (Fin n × Fin n))) (ℬ : Set (Finset (Fin n × Fin n)))
/-- Definitional unfolding of `CrossIntersectingGraph`. -/
theorem crossIntersectingGraph_def {n : ℕ} (𝒜 ℬ : Finset (Finset (Fin n × Fin n))) :
    CrossIntersectingGraph 𝒜 ℬ = Set.CrossIntersecting
      (𝒜 : Set (Finset (Fin n × Fin n))) (ℬ : Set (Finset (Fin n × Fin n))) := by rfl
/-- Characterization of `CrossIntersectingGraph`. -/
@[simp, grind =] theorem crossIntersectingGraph_iff {n : ℕ}
    {𝒜 ℬ : Finset (Finset (Fin n × Fin n))} : CrossIntersectingGraph 𝒜 ℬ ↔
      ∀ ⦃A⦄, A ∈ 𝒜 → ∀ ⦃B⦄, B ∈ ℬ → ¬ Disjoint A B := by
  rw [crossIntersectingGraph_def, Set.crossIntersecting_iff]; simp only [Finset.mem_coe]
/-- Symmetry of `CrossIntersectingGraph`. -/
theorem CrossIntersectingGraph.symm {n : ℕ} {𝒜 ℬ : Finset (Finset (Fin n × Fin n))}
    (h : CrossIntersectingGraph 𝒜 ℬ) : CrossIntersectingGraph ℬ 𝒜 := by
  rw [crossIntersectingGraph_def] at h ⊢; exact h.symm
/-- Replacing a family by supersets of members preserves `CrossIntersectingGraph`. -/
theorem CrossIntersectingGraph.of_forall_subset_left {n : ℕ}
    {𝒜 𝒜' ℬ : Finset (Finset (Fin n × Fin n))}
    (hcov : ∀ A' ∈ 𝒜', ∃ A ∈ 𝒜, A ⊆ A') (h : CrossIntersectingGraph 𝒜 ℬ) :
    CrossIntersectingGraph 𝒜' ℬ := by
  rw [crossIntersectingGraph_iff] at h ⊢
  intro A' hA' B hB hdisj; obtain ⟨A, hA, hAA'⟩ := hcov A' hA'; exact h hA hB (hdisj.mono_left hAA')
/-- Permutation cross-intersection equals `CrossIntersectingGraph` on `permGraph` images. -/
theorem crossIntersecting_iff_crossIntersectingGraph {n : ℕ}
    {ℱ₁ ℱ₂ : Finset (Equiv.Perm (Fin n))} : CrossIntersecting ℱ₁ ℱ₂ ↔
      CrossIntersectingGraph (ℱ₁.image (BooleanFunction.permGraph n))
        (ℱ₂.image (BooleanFunction.permGraph n)) := by
  rw [crossIntersecting_iff, crossIntersectingGraph_iff]
  refine ⟨fun h A hA B hB ↦ ?_, fun h σ hσ π hπ ↦ intersecting_iff_not_disjoint_permGraph.mpr
    (h (Finset.mem_image_of_mem _ hσ) (Finset.mem_image_of_mem _ hπ))⟩
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨π, hπ, rfl⟩ := Finset.mem_image.mp hB
  exact intersecting_iff_not_disjoint_permGraph.mp (h hσ hπ)

/-- Any finite intersecting permutation family embeds in an inclusion-maximal intersecting family
with at least as large diversity. -/
theorem exists_maximal_isIntersectingSet_superset {n : ℕ} {ℱ : Finset (Equiv.Perm (Fin n))}
    (hℱ : Equiv.Perm.IsIntersectingSet (ℱ : Set (Equiv.Perm (Fin n)))) :
    ∃ ℱ' : Finset (Equiv.Perm (Fin n)), ℱ ⊆ ℱ' ∧
      Equiv.Perm.IsIntersectingSet (ℱ' : Set (Equiv.Perm (Fin n))) ∧ (∀ σ : Equiv.Perm (Fin n),
        Equiv.Perm.IsIntersectingSet (insert σ (ℱ' : Set (Equiv.Perm (Fin n)))) → σ ∈ ℱ') ∧
      permDiversity ℱ ≤ permDiversity ℱ' := by
  classical
  let 𝒮 := Finset.univ.filter fun 𝒢 : Finset (Equiv.Perm (Fin n)) ↦
    ℱ ⊆ 𝒢 ∧ Equiv.Perm.IsIntersectingSet (𝒢 : Set (Equiv.Perm (Fin n)))
  obtain ⟨ℱ', hℱ'_mem, hmax⟩ := Finset.exists_max_image 𝒮 Finset.card
    ⟨ℱ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hℱ⟩⟩
  obtain ⟨hsub, hinter⟩ := (Finset.mem_filter.mp hℱ'_mem).2
  refine ⟨ℱ', hsub, hinter, fun σ hσ ↦ by_contra fun hnot ↦ ?_, permDiversity_mono hsub⟩
  have hle := hmax (insert σ ℱ') (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hsub.trans (Finset.subset_insert σ ℱ'), by simpa using hσ⟩)
  rw [Finset.card_insert_of_notMem hnot] at hle; omega

/-- Every permutation family on `Fin n` (`n ≥ 1`) is isomorphic to one whose maximum degree is
attained at `(0, 0)`. -/
theorem exists_isomorphic_zero_zero_maxDegree {n : ℕ} [NeZero n]
    (ℱ : Finset (Equiv.Perm (Fin n))) : ∃ ℱ' : Finset (Equiv.Perm (Fin n)),
      PermFamilyIsomorphic ℱ ℱ' ∧ permDegree ℱ' (0, 0) = permMaxDegree ℱ' := by
  obtain ⟨p, hp⟩ := exists_permDegree_eq_permMaxDegree (NeZero.pos n) ℱ
  let π := Equiv.swap p.2 0; let ρ := Equiv.swap 0 p.1; let ℱ' := ℱ.image (fun σ ↦ π * σ * ρ)
  have hiso : PermFamilyIsomorphic ℱ ℱ' := permFamilyIsomorphic_iff.mpr ⟨π, ρ, rfl⟩
  refine ⟨ℱ', hiso, ?_⟩
  have hdeg : permDegree ℱ' (0, 0) = permDegree ℱ p := by
    rw [show ℱ' = ℱ.image (fun σ ↦ π * σ * ρ) from rfl, permDegree_image_mul,
      Equiv.swap_apply_left 0 p.1]; simp [π, Equiv.swap_inv, Equiv.swap_apply_right]
  rw [hdeg, hp, hiso.permMaxDegree_eq]

end ExtremalFamilies

end Papers.arxiv_2602_11796
