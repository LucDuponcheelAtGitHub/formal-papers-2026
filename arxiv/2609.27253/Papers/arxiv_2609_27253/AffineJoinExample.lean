module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yibo Gao, Yulin Peng, Hanlin Xu, "Bounded
   joins of biclosed sets", arXiv:2609.27253, https://arxiv.org/abs/2609.27253v2. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_27253.AffineCounterexample

import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum

/-!
# Bounded Join and Twelve-Vertex Reachable Graph in Affine Type `Ã₂`

Working entirely under standard Lean axioms, this module formalizes the bounded join and
twelve-vertex reachable graph example of `arXiv:2609.27253v2` in affine type `Ã₂`:

* For `C = I(s₀ * s₁) ∪ I(s₀ * s₂) = {α₀, α₀ + α₁, α₀ + α₂}`, `δ = α₀ + α₁ + α₂`, and right
  weak join `w = s₀ * s₁ * s₂ * s₁ = s₀ * s₂ * s₁ * s₂` of length `4`, establishes
  `I(w) = insert (α₀ + δ) C` with `α₀ + δ ∉ C`, the explicit increasing path
  `1 → s₀ * s₁ * s₀ → s₀ * s₁ * s₂ * s₀ → s₀ * s₁ * s₂ * s₁ * s₀ = t_{α₀ + δ}`, the explicit
  twelve-element determination of `reachableSet affineA2System C` of cardinality `12`, the Bruhat
  interval formula `reachableSet affineA2System C = (· * w⁻¹) '' {y | cs.BruhatLE y w}`, and
  `bruhatPreclosure affineA2System C = affineA2System.twoClosure C = I(w)`.

## Main declarations

* `Papers.arxiv_2609_27253.example_affineA2_join`.

## Source correspondence

`main.tex` (`arXiv:2609.27253v2`):

* Subsection 2.3, Example 2.1 and Figure 2: `example_affineA2_join`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27253

/-! ### Bounded join and twelve-vertex reachable graph in type `Ã₂` -/

section AffineA2Join

private noncomputable abbrev s0A2 : affineA2Matrix.Group := affineA2System.simple 0
private noncomputable abbrev s1A2 : affineA2Matrix.Group := affineA2System.simple 1
private noncomputable abbrev s2A2 : affineA2Matrix.Group := affineA2System.simple 2

private noncomputable abbrev α0A2 : Fin 3 →₀ ℝ := Finsupp.single 0 1
private noncomputable abbrev α1A2 : Fin 3 →₀ ℝ := Finsupp.single 1 1
private noncomputable abbrev α2A2 : Fin 3 →₀ ℝ := Finsupp.single 2 1

private noncomputable abbrev δJoin : Fin 3 →₀ ℝ := α0A2 + α1A2 + α2A2

private noncomputable abbrev setCJoin : Set (Fin 3 →₀ ℝ) :=
  affineA2System.rootInversions (s0A2 * s1A2) ∪ affineA2System.rootInversions (s0A2 * s2A2)

private noncomputable abbrev wJoin : affineA2Matrix.Group :=
  s0A2 * s1A2 * s2A2 * s1A2

private lemma α0A2_eq_vec3 : α0A2 = affineA2Vec 1 0 0 := single_zero_eq_affineA2Vec
private lemma α1A2_eq_vec3 : α1A2 = affineA2Vec 0 1 0 := single_one_eq_affineA2Vec
private lemma α2A2_eq_vec3 : α2A2 = affineA2Vec 0 0 1 := single_two_eq_affineA2Vec

private lemma α01_eq_vec3 : α0A2 + α1A2 = affineA2Vec 1 1 0 := by
  rw [α0A2_eq_vec3, α1A2_eq_vec3, affineA2Vec_add, affineA2Vec_eq_iff]
  norm_num

private lemma α02_eq_vec3 : α0A2 + α2A2 = affineA2Vec 1 0 1 := by
  rw [α0A2_eq_vec3, α2A2_eq_vec3, affineA2Vec_add, affineA2Vec_eq_iff]
  norm_num

private lemma δJoin_eq_vec3 : δJoin = affineA2Vec 1 1 1 := by
  rw [δJoin, α0A2_eq_vec3, α1A2_eq_vec3, α2A2_eq_vec3, affineA2Vec_add, affineA2Vec_add,
    affineA2Vec_eq_iff]
  norm_num

private lemma α0δ_eq_vec3 : α0A2 + δJoin = affineA2Vec 2 1 1 := by
  rw [α0A2_eq_vec3, δJoin_eq_vec3, affineA2Vec_add, affineA2Vec_eq_iff]
  norm_num

private lemma posRoot_α01 :
    (α0A2 + α1A2) ∈ affineA2System.posGeometricRoots ∧
      (∀ h : (α0A2 + α1A2) ∈ affineA2System.posGeometricRoots,
        (affineA2System.reflectionOfPosRoot ⟨α0A2 + α1A2, h⟩).1 = s0A2 * s1A2 * s0A2) ∧
      affineA2System.length (s0A2 * s1A2) = 2 ∧
      affineA2System.rootInversions (s0A2 * s1A2) = {α0A2 + α1A2, α0A2} := by
  have hact : affineA2System.geometricRepresentation s0A2 α1A2 = α0A2 + α1A2 := by
    rw [α01_eq_vec3, α1A2_eq_vec3, affineA2_geom_s0, affineA2Vec_eq_iff]
    norm_num
  have hk : 0 < (α0A2 + α1A2) 0 := by rw [α01_eq_vec3]; norm_num
  obtain ⟨hpos, hrefl, hlen, hinv⟩ := affineA2_step_mul_simple hact hk
  refine ⟨hpos, fun h ↦ ?_, by rw [hlen, affineA2System.length_simple], ?_⟩
  · rw [hrefl h, (affineA2System.isReflection_simple 0).inv]
  · rw [hinv, affineA2_rootInversions_simple]

private lemma setCJoin_eq : setCJoin = {α0A2, α0A2 + α1A2, α0A2 + α2A2} := by
  rw [setCJoin, posRoot_α01.2.2.2, affineA2_posRoot_α02.2.2]
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma wJoin_props :
    wJoin = s0A2 * s2A2 * s1A2 * s2A2 ∧
      affineA2System.length wJoin = 4 ∧
      (∃ h : (α0A2 + δJoin) ∈ affineA2System.posGeometricRoots,
        (affineA2System.reflectionOfPosRoot ⟨α0A2 + δJoin, h⟩).1 =
          s0A2 * s1A2 * s2A2 * s1A2 * s0A2) ∧
      affineA2System.rootInversions wJoin = insert (α0A2 + δJoin) setCJoin ∧
      α0A2 + δJoin ∉ setCJoin := by
  have hb12 : s1A2 * s2A2 * s1A2 = s2A2 * s1A2 * s2A2 := affineA2_braid (by decide)
  have hw_braid : wJoin = s0A2 * s2A2 * s1A2 * s2A2 := by
    calc s0A2 * s1A2 * s2A2 * s1A2
        = s0A2 * (s1A2 * s2A2 * s1A2) := by group
      _ = s0A2 * s2A2 * s1A2 * s2A2 := by rw [hb12]; group
  have hact012 : affineA2System.geometricRepresentation (s0A2 * s1A2) α2A2 = α0A2 + δJoin := by
    rw [α0δ_eq_vec3, α2A2_eq_vec3]
    simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2Vec_eq_iff]
    norm_num
  have hk012 : 0 < (α0A2 + δJoin) 0 := by rw [α0δ_eq_vec3]; norm_num
  obtain ⟨hpos0δ, hrefl0δ, hlen012, hinv012⟩ := affineA2_step_mul_simple hact012 hk012
  have hrefl0δ' :
      (affineA2System.reflectionOfPosRoot ⟨α0A2 + δJoin, hpos0δ⟩).1 =
        s0A2 * s1A2 * s2A2 * s1A2 * s0A2 := by
    rw [hrefl0δ hpos0δ, mul_inv_rev, (affineA2System.isReflection_simple 0).inv,
      (affineA2System.isReflection_simple 1).inv]
    group
  have hact0121 :
      affineA2System.geometricRepresentation (s0A2 * s1A2 * s2A2) α1A2 = α0A2 + α2A2 := by
    rw [α02_eq_vec3, α1A2_eq_vec3]
    simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2,
      affineA2Vec_eq_iff]
    norm_num
  have hk0121 : 0 < (α0A2 + α2A2) 0 := by rw [α02_eq_vec3]; norm_num
  obtain ⟨_, _, hlen_w, hinv_w⟩ := affineA2_step_mul_simple hact0121 hk0121
  have hlen4 : affineA2System.length wJoin = 4 := by
    rw [wJoin, hlen_w, hlen012, posRoot_α01.2.2.1]
  have hinv_eq : affineA2System.rootInversions wJoin = insert (α0A2 + δJoin) setCJoin := by
    rw [wJoin, hinv_w, hinv012, posRoot_α01.2.2.2, setCJoin_eq]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hnotMem : α0A2 + δJoin ∉ setCJoin := by
    rw [setCJoin_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have h0 := congrArg (· 0) h
    · rw [α0δ_eq_vec3, α0A2_eq_vec3] at h0; norm_num at h0
    · rw [α0δ_eq_vec3, α01_eq_vec3] at h0; norm_num at h0
    · rw [α0δ_eq_vec3, α02_eq_vec3] at h0; norm_num at h0
  exact ⟨hw_braid, hlen4, ⟨hpos0δ, hrefl0δ'⟩, hinv_eq, hnotMem⟩

private noncomputable def vertsJoinList : List affineA2Matrix.Group :=
  [1, s0A2, s1A2 * s0A2, s2A2 * s0A2, s1A2 * s2A2 * s0A2, s2A2 * s1A2 * s0A2,
   s1A2 * s2A2 * s1A2 * s0A2, s0A2 * s1A2 * s0A2, s0A2 * s2A2 * s0A2,
   s0A2 * s1A2 * s2A2 * s0A2, s0A2 * s2A2 * s1A2 * s0A2, s0A2 * s1A2 * s2A2 * s1A2 * s0A2]

private noncomputable def vertsJoin : Set affineA2Matrix.Group :=
  {1, s0A2, s1A2 * s0A2, s2A2 * s0A2, s1A2 * s2A2 * s0A2, s2A2 * s1A2 * s0A2,
   s1A2 * s2A2 * s1A2 * s0A2, s0A2 * s1A2 * s0A2, s0A2 * s2A2 * s0A2,
   s0A2 * s1A2 * s2A2 * s0A2, s0A2 * s2A2 * s1A2 * s0A2, s0A2 * s1A2 * s2A2 * s1A2 * s0A2}

private lemma s0_mul_s0_conj (y : affineA2Matrix.Group) :
    s0A2 * (s0A2 * y * s0A2) = y * s0A2 := by
  calc s0A2 * (s0A2 * y * s0A2)
      = (s0A2 * s0A2) * y * s0A2 := by group
    _ = y * s0A2 := by rw [affineA2System.simple_mul_simple_self 0, one_mul]

private lemma mul_s0_mul_s0_conj (x y : affineA2Matrix.Group) :
    x * s0A2 * (s0A2 * y * s0A2) = x * y * s0A2 := by
  calc x * s0A2 * (s0A2 * y * s0A2)
      = x * (s0A2 * s0A2) * y * s0A2 := by group
    _ = x * y * s0A2 := by rw [affineA2System.simple_mul_simple_self 0, mul_one]

private lemma vertsJoin_subset_reachableSet :
    ReachableStep affineA2System setCJoin 1 (s0A2 * s1A2 * s0A2) ∧
      ReachableStep affineA2System setCJoin (s0A2 * s1A2 * s0A2) (s0A2 * s1A2 * s2A2 * s0A2) ∧
      ReachableStep affineA2System setCJoin
        (s0A2 * s1A2 * s2A2 * s0A2) (s0A2 * s1A2 * s2A2 * s1A2 * s0A2) ∧
      vertsJoin ⊆ reachableSet affineA2System setCJoin := by
  have h0C : α0A2 ∈ setCJoin := by rw [setCJoin_eq]; simp
  have h01C : α0A2 + α1A2 ∈ setCJoin := by rw [setCJoin_eq]; simp
  have h02C : α0A2 + α2A2 ∈ setCJoin := by rw [setCJoin_eq]; simp
  have hp01 := posRoot_α01.1
  have ht01 := posRoot_α01.2.1 hp01
  have hp02 := affineA2_posRoot_α02.1
  have ht02 := affineA2_posRoot_α02.2.1 hp02
  have he_0 : ReachableStep affineA2System setCJoin 1 s0A2 :=
    affineA2_reachableStep_of_coord_pos h0C (affineA2System.single_mem_posGeometricRoots 0)
      (affineA2System.reflectionOfPosRoot_single 0) (one_mul s0A2) (k := 0)
      (by rw [affineA2_geom_one, α0A2_eq_vec3]; norm_num)
  have he_010 : ReachableStep affineA2System setCJoin 1 (s0A2 * s1A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h01C hp01 ht01 (one_mul _) (k := 0)
      (by rw [affineA2_geom_one, α01_eq_vec3]; norm_num)
  have he_020 : ReachableStep affineA2System setCJoin 1 (s0A2 * s2A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h02C hp02 ht02 (one_mul _) (k := 0)
      (by rw [affineA2_geom_one, α02_eq_vec3]; norm_num)
  have h0_10 : ReachableStep affineA2System setCJoin s0A2 (s1A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h01C hp01 ht01 (s0_mul_s0_conj s1A2) (k := 1)
      (by rw [α01_eq_vec3, affineA2_geom_s0]; norm_num)
  have h0_20 : ReachableStep affineA2System setCJoin s0A2 (s2A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h02C hp02 ht02 (s0_mul_s0_conj s2A2) (k := 2)
      (by rw [α02_eq_vec3, affineA2_geom_s0]; norm_num)
  have h10_120 : ReachableStep affineA2System setCJoin (s1A2 * s0A2) (s1A2 * s2A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h02C hp02 ht02 (mul_s0_mul_s0_conj s1A2 s2A2) (k := 1)
      (by
        rw [α02_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1]; norm_num)
  have h20_210 : ReachableStep affineA2System setCJoin (s2A2 * s0A2) (s2A2 * s1A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h01C hp01 ht01 (mul_s0_mul_s0_conj s2A2 s1A2) (k := 1)
      (by
        rw [α01_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s2]; norm_num)
  have h120_1210 :
      ReachableStep affineA2System setCJoin (s1A2 * s2A2 * s0A2) (s1A2 * s2A2 * s1A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h01C hp01 ht01 (mul_s0_mul_s0_conj (s1A2 * s2A2) s1A2)
      (k := 2) (by
        rw [α01_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)
  have h010_0120 :
      ReachableStep affineA2System setCJoin (s0A2 * s1A2 * s0A2) (s0A2 * s1A2 * s2A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h02C hp02 ht02 (mul_s0_mul_s0_conj (s0A2 * s1A2) s2A2)
      (k := 0) (by
        rw [α02_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1]; norm_num)
  have h020_0210 :
      ReachableStep affineA2System setCJoin (s0A2 * s2A2 * s0A2) (s0A2 * s2A2 * s1A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h01C hp01 ht01 (mul_s0_mul_s0_conj (s0A2 * s2A2) s1A2)
      (k := 0) (by
        rw [α01_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s2]; norm_num)
  have h0120_01210 :
      ReachableStep affineA2System setCJoin
        (s0A2 * s1A2 * s2A2 * s0A2) (s0A2 * s1A2 * s2A2 * s1A2 * s0A2) :=
    affineA2_reachableStep_of_coord_pos h01C hp01 ht01
      (mul_s0_mul_s0_conj (s0A2 * s1A2 * s2A2) s1A2) (k := 0) (by
        rw [α01_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)
  have hr1 : (1 : affineA2Matrix.Group) ∈ reachableSet affineA2System setCJoin :=
    one_mem_reachableSet affineA2System setCJoin
  have hr_0 := he_0.mem_reachableSet hr1
  have hr_10 := h0_10.mem_reachableSet hr_0
  have hr_20 := h0_20.mem_reachableSet hr_0
  have hr_120 := h10_120.mem_reachableSet hr_10
  have hr_210 := h20_210.mem_reachableSet hr_20
  have hr_1210 := h120_1210.mem_reachableSet hr_120
  have hr_010 := he_010.mem_reachableSet hr1
  have hr_020 := he_020.mem_reachableSet hr1
  have hr_0120 := h010_0120.mem_reachableSet hr_010
  have hr_0210 := h020_0210.mem_reachableSet hr_020
  have hr_01210 := h0120_01210.mem_reachableSet hr_0120
  refine ⟨he_010, h010_0120, h0120_01210, fun x hx ↦ ?_⟩
  simp only [vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

private lemma mem_vertsJoin_of_reachableStep {u v : affineA2Matrix.Group} (hu : u ∈ vertsJoin)
    (hstep : ReachableStep affineA2System setCJoin u v) : v ∈ vertsJoin := by
  obtain ⟨α, hαC, hα, hv_eq, hlt⟩ := reachableStep_iff.mp hstep
  rw [setCJoin_eq, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hαC
  have ht0 : ∀ h : α0A2 ∈ affineA2System.posGeometricRoots,
      (affineA2System.reflectionOfPosRoot ⟨α0A2, h⟩).1 = s0A2 := fun h ↦ by
    rw [show (⟨α0A2, h⟩ : affineA2System.posGeometricRoots) =
        ⟨α0A2, affineA2System.single_mem_posGeometricRoots 0⟩ from Subtype.ext rfl,
      affineA2System.reflectionOfPosRoot_single]
  have ht01 := posRoot_α01.2.1
  have ht02 : ∀ h : α0A2 + α2A2 ∈ affineA2System.posGeometricRoots,
      (affineA2System.reflectionOfPosRoot ⟨α0A2 + α2A2, h⟩).1 = s0A2 * s2A2 * s0A2 :=
    affineA2_posRoot_α02.2.1
  have hb21 : s2A2 * s1A2 * s2A2 = s1A2 * s2A2 * s1A2 := affineA2_braid (by decide)
  simp only [vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hαC with rfl | rfl | rfl
    · rw [hv_eq, ht0, one_mul]; simp [vertsJoin]
    · rw [hv_eq, ht01, one_mul]; simp [vertsJoin]
    · rw [hv_eq, ht02, one_mul]; simp [vertsJoin]
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3, affineA2_geom_s0]; norm_num)).elim
    · rw [hv_eq, ht01, s0_mul_s0_conj]; simp [vertsJoin]
    · rw [hv_eq, ht02, s0_mul_s0_conj]; simp [vertsJoin]
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1]
        norm_num)).elim
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 1 (by
        rw [α01_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1]
        norm_num)).elim
    · rw [hv_eq, ht02, mul_s0_mul_s0_conj]; simp [vertsJoin]
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s2]
        norm_num)).elim
    · rw [hv_eq, ht01, mul_s0_mul_s0_conj]; simp [vertsJoin]
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 2 (by
        rw [α02_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s2]
        norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · rw [hv_eq, ht01, mul_s0_mul_s0_conj]; simp [vertsJoin]
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 1 (by
        rw [α02_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 1 (by
        rw [α01_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · rw [hv_eq, ht02, mul_s0_mul_s0_conj, hb21]; simp [vertsJoin]
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 2 (by
        rw [α01_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 1 (by
        rw [α02_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 1 (by
        rw [α0A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1]
        norm_num)).elim
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α01_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1]
        norm_num)).elim
    · rw [hv_eq, ht02, mul_s0_mul_s0_conj]; simp [vertsJoin]
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 2 (by
        rw [α0A2_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s2]
        norm_num)).elim
    · rw [hv_eq, ht01, mul_s0_mul_s0_conj]; simp [vertsJoin]
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α02_eq_vec3]; simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s2]
        norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · rw [hv_eq, ht01, mul_s0_mul_s0_conj]; simp [vertsJoin]
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α02_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α01_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · rw [hv_eq, ht02, mul_s0_mul_s0_conj, show s0A2 * s2A2 * s1A2 * s2A2 =
        s0A2 * s1A2 * s2A2 * s1A2 by calc s0A2 * s2A2 * s1A2 * s2A2
          = s0A2 * (s2A2 * s1A2 * s2A2) := by group
        _ = s0A2 * s1A2 * s2A2 * s1A2 := by rw [hb21]; group]
      simp [vertsJoin]
  · rcases hαC with rfl | rfl | rfl
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α0A2_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α01_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim
    · exact (affineA2_no_outgoing_step_of_coord_neg hα hv_eq hlt 0 (by
        rw [α02_eq_vec3]
        simp only [affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
        norm_num)).elim

private lemma reachableSet_setCJoin_eq :
    reachableSet affineA2System setCJoin = vertsJoin := by
  refine Set.Subset.antisymm ?_ vertsJoin_subset_reachableSet.2.2.2
  intro w hw
  refine reachableSet_induction (motive := fun x ↦ x ∈ vertsJoin) (by simp [vertsJoin]) ?_ hw
  intro u v _ hstep hu
  exact mem_vertsJoin_of_reachableStep hu hstep

private lemma ncard_vertsJoin : vertsJoin.ncard = 12 := by
  classical
  let tag : affineA2Matrix.Group → ℝ := fun g ↦
    100 * (affineA2System.geometricRepresentation g α0A2) 0 +
      10 * (affineA2System.geometricRepresentation g α0A2) 1 +
      (affineA2System.geometricRepresentation g α0A2) 2
  have hmap :
      vertsJoinList.map tag =
        [100, -100, -110, -101, -121, -112, -122, -10, -1, -221, -212, -322] := by
    simp only [vertsJoinList, List.map_cons, List.map_nil, tag, α0A2_eq_vec3,
      affineA2_geom_one, affineA2_geom_mul, affineA2_geom_s0, affineA2_geom_s1, affineA2_geom_s2]
    norm_num
  have hnodup_map : (vertsJoinList.map tag).Nodup := by
    rw [hmap]
    norm_num
  have hnodup : vertsJoinList.Nodup := List.Nodup.of_map tag hnodup_map
  have hset : (vertsJoinList.toFinset : Set affineA2Matrix.Group) = vertsJoin := by
    ext x
    simp [vertsJoinList, vertsJoin]
  rw [← hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
  rfl

private lemma sublist_0121 {σ : List (Fin 3)} (h : σ.Sublist [0, 1, 2, 1]) :
    σ = [] ∨ σ = [1] ∨ σ = [2] ∨ σ = [2, 1] ∨ σ = [1, 2] ∨ σ = [1, 1] ∨ σ = [1, 2, 1] ∨
      σ = [0] ∨ σ = [0, 1] ∨ σ = [0, 2] ∨ σ = [0, 2, 1] ∨ σ = [0, 1, 2] ∨ σ = [0, 1, 1] ∨
      σ = [0, 1, 2, 1] := by
  cases h with
  | cons _ h =>
    cases h with
    | cons _ h =>
      cases h with
      | cons _ h =>
        cases h with
        | cons _ h => cases h; simp
        | cons_cons _ h => cases h; simp
      | cons_cons _ h =>
        cases h with
        | cons _ h => cases h; simp
        | cons_cons _ h => cases h; simp
    | cons_cons _ h =>
      cases h with
      | cons _ h =>
        cases h with
        | cons _ h => cases h; simp
        | cons_cons _ h => cases h; simp
      | cons_cons _ h =>
        cases h with
        | cons _ h => cases h; simp
        | cons_cons _ h => cases h; simp
  | cons_cons _ h =>
    cases h with
    | cons _ h =>
      cases h with
      | cons _ h =>
        cases h with
        | cons _ h => cases h; simp
        | cons_cons _ h => cases h; simp
      | cons_cons _ h =>
        cases h with
        | cons _ h => cases h; simp
        | cons_cons _ h => cases h; simp
    | cons_cons _ h =>
      cases h with
      | cons _ h =>
        cases h with
        | cons _ h => cases h; simp
        | cons_cons _ h => cases h; simp
      | cons_cons _ h =>
        cases h with
        | cons _ h => cases h; simp
        | cons_cons _ h => cases h; simp

private lemma bruhatIic_mul_inv_eq_vertsJoin :
    (· * wJoin⁻¹) '' {y | affineA2System.BruhatLE y wJoin} = vertsJoin := by
  let ω : List (Fin 3) := [0, 1, 2, 1]
  have hω_prod : affineA2System.wordProd ω = wJoin := by
    simp only [ω, wJoin, affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one,
      mul_assoc]
  have hω_red : affineA2System.IsReduced ω := by
    rw [CoxeterSystem.IsReduced, hω_prod, wJoin_props.2.1]
    rfl
  have hw_inv1 : wJoin⁻¹ = s1A2 * s2A2 * s1A2 * s0A2 := by
    rw [wJoin]
    simp only [mul_inv_rev, (affineA2System.isReflection_simple 0).inv,
      (affineA2System.isReflection_simple 1).inv, (affineA2System.isReflection_simple 2).inv]
    group
  have hb12 : s1A2 * s2A2 * s1A2 = s2A2 * s1A2 * s2A2 := affineA2_braid (by decide)
  have hw_inv2 : wJoin⁻¹ = s2A2 * s1A2 * s2A2 * s0A2 := by
    rw [hw_inv1, hb12]
  have hs1_sq : s1A2 * s1A2 = 1 := affineA2System.simple_mul_simple_self 1
  have hs2_sq : s2A2 * s2A2 = 1 := affineA2System.simple_mul_simple_self 2
  have h_12_inv : s1A2 * s2A2 * wJoin⁻¹ = s2A2 * s0A2 := by
    rw [hw_inv1]
    calc s1A2 * s2A2 * (s1A2 * s2A2 * s1A2 * s0A2)
        = s1A2 * (s2A2 * s1A2 * s2A2) * s1A2 * s0A2 := by group
      _ = (s1A2 * s1A2) * s2A2 * (s1A2 * s1A2) * s0A2 := by rw [← hb12]; group
      _ = s2A2 * s0A2 := by rw [hs1_sq, one_mul, mul_one]
  have h_21_inv : s2A2 * s1A2 * wJoin⁻¹ = s1A2 * s0A2 := by
    rw [hw_inv2]
    calc s2A2 * s1A2 * (s2A2 * s1A2 * s2A2 * s0A2)
        = s2A2 * (s1A2 * s2A2 * s1A2) * s2A2 * s0A2 := by group
      _ = (s2A2 * s2A2) * s1A2 * (s2A2 * s2A2) * s0A2 := by rw [hb12]; group
      _ = s1A2 * s0A2 := by rw [hs2_sq, one_mul, mul_one]
  have h_1_inv : s1A2 * wJoin⁻¹ = s2A2 * s1A2 * s0A2 := by
    rw [hw_inv1]
    calc s1A2 * (s1A2 * s2A2 * s1A2 * s0A2)
        = (s1A2 * s1A2) * s2A2 * s1A2 * s0A2 := by group
      _ = s2A2 * s1A2 * s0A2 := by rw [hs1_sq, one_mul]
  have h_2_inv : s2A2 * wJoin⁻¹ = s1A2 * s2A2 * s0A2 := by
    rw [hw_inv2]
    calc s2A2 * (s2A2 * s1A2 * s2A2 * s0A2)
        = (s2A2 * s2A2) * s1A2 * s2A2 * s0A2 := by group
      _ = s1A2 * s2A2 * s0A2 := by rw [hs2_sq, one_mul]
  have h_121_inv : s1A2 * s2A2 * s1A2 * wJoin⁻¹ = s0A2 := by
    calc s1A2 * s2A2 * s1A2 * wJoin⁻¹
        = s1A2 * (s2A2 * s1A2 * wJoin⁻¹) := by group
      _ = (s1A2 * s1A2) * s0A2 := by rw [h_21_inv]; group
      _ = s0A2 := by rw [hs1_sq, one_mul]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, ← hω_prod,
    affineA2System.bruhatLE_iff_exists_sublist_wordProd_eq hω_red]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨σ, hsub, rfl⟩, rfl⟩
    rw [hω_prod]
    rcases sublist_0121 hsub with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [affineA2System.wordProd_nil, affineA2System.wordProd_cons, mul_one]
    · rw [one_mul, hw_inv1]; simp [vertsJoin]
    · rw [h_1_inv]; simp [vertsJoin]
    · rw [h_2_inv]; simp [vertsJoin]
    · rw [h_21_inv]; simp [vertsJoin]
    · rw [h_12_inv]; simp [vertsJoin]
    · rw [hs1_sq, one_mul, hw_inv1]; simp [vertsJoin]
    · rw [← mul_assoc, h_121_inv]; simp [vertsJoin]
    · rw [hw_inv1]
      simp only [mul_assoc, vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [mul_assoc s0A2, h_1_inv]
      simp only [mul_assoc, vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [mul_assoc s0A2, h_2_inv]
      simp only [mul_assoc, vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [show s0A2 * (s2A2 * s1A2) * wJoin⁻¹ = s0A2 * (s2A2 * s1A2 * wJoin⁻¹) by group,
        h_21_inv]
      simp only [mul_assoc, vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [show s0A2 * (s1A2 * s2A2) * wJoin⁻¹ = s0A2 * (s1A2 * s2A2 * wJoin⁻¹) by group,
        h_12_inv]
      simp only [mul_assoc, vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [hs1_sq, mul_one, hw_inv1]
      simp only [mul_assoc, vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · have hw_eq : s0A2 * (s1A2 * (s2A2 * s1A2)) = wJoin := by group
      rw [hw_eq, mul_inv_cancel]; simp [vertsJoin]
  · intro hz
    rw [hω_prod]
    have hmem_of_sublist (σ : List (Fin 3)) (hsub : σ.Sublist ω)
        (hz : affineA2System.wordProd σ * wJoin⁻¹ = z) :
        ∃ y, (∃ σ' : List (Fin 3), σ'.Sublist ω ∧ affineA2System.wordProd σ' = y) ∧
          y * wJoin⁻¹ = z :=
      ⟨affineA2System.wordProd σ, ⟨σ, hsub, rfl⟩, hz⟩
    simp only [vertsJoin, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine hmem_of_sublist [0, 1, 2, 1] (by decide) ?_
      rw [hω_prod, mul_inv_cancel]
    · refine hmem_of_sublist [1, 2, 1] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one, ← mul_assoc,
        h_121_inv]
    · refine hmem_of_sublist [2, 1] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one, h_21_inv]
    · refine hmem_of_sublist [1, 2] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one, h_12_inv]
    · refine hmem_of_sublist [2] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one, h_2_inv]
    · refine hmem_of_sublist [1] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one, h_1_inv]
    · refine hmem_of_sublist [] (by decide) ?_
      rw [affineA2System.wordProd_nil, one_mul, hw_inv1]
    · refine hmem_of_sublist [0, 2, 1] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one]
      calc s0A2 * (s2A2 * s1A2) * wJoin⁻¹ = s0A2 * (s2A2 * s1A2 * wJoin⁻¹) := by group
        _ = s0A2 * s1A2 * s0A2 := by rw [h_21_inv]; group
    · refine hmem_of_sublist [0, 1, 2] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one]
      calc s0A2 * (s1A2 * s2A2) * wJoin⁻¹ = s0A2 * (s1A2 * s2A2 * wJoin⁻¹) := by group
        _ = s0A2 * s2A2 * s0A2 := by rw [h_12_inv]; group
    · refine hmem_of_sublist [0, 2] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one]
      calc s0A2 * s2A2 * wJoin⁻¹ = s0A2 * (s2A2 * wJoin⁻¹) := by group
        _ = s0A2 * s1A2 * s2A2 * s0A2 := by rw [h_2_inv]; group
    · refine hmem_of_sublist [0, 1] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one]
      calc s0A2 * s1A2 * wJoin⁻¹ = s0A2 * (s1A2 * wJoin⁻¹) := by group
        _ = s0A2 * s2A2 * s1A2 * s0A2 := by rw [h_1_inv]; group
    · refine hmem_of_sublist [0] (by decide) ?_
      simp only [affineA2System.wordProd_cons, affineA2System.wordProd_nil, mul_one, hw_inv1]
      group

/-- Bounded join and twelve-vertex reachable graph in affine type `Ã₂` (`affineA2System`): for
`C = I(s₀ * s₁) ∪ I(s₀ * s₂) = {α₀, α₀ + α₁, α₀ + α₂}`, `δ = α₀ + α₁ + α₂`, and
`w = s₀ * s₁ * s₂ * s₁ = s₀ * s₂ * s₁ * s₂` of length `4`, `w` is the right-weak join of
`s₀ * s₁` and `s₀ * s₂`, `I(w) = insert (α₀ + δ) C` with `α₀ + δ ∉ C`, the path
`1 → s₀ * s₁ * s₀ → s₀ * s₁ * s₂ * s₀ → s₀ * s₁ * s₂ * s₁ * s₀ = t_{α₀ + δ}` witnesses
`α₀ + δ ∈ bruhatPreclosure affineA2System C`, the reachable set `ℛ(C)` consists of the twelve
explicit elements of `(· * w⁻¹) '' {y | cs.BruhatLE y w}` of cardinality `12`, and
`bruhatPreclosure affineA2System C = affineA2System.twoClosure C = I(w)`. -/
theorem example_affineA2_join :
    let cs := affineA2System
    let s₀ := cs.simple 0
    let s₁ := cs.simple 1
    let s₂ := cs.simple 2
    let α₀ : Fin 3 →₀ ℝ := Finsupp.single 0 1
    let α₁ : Fin 3 →₀ ℝ := Finsupp.single 1 1
    let α₂ : Fin 3 →₀ ℝ := Finsupp.single 2 1
    let δ := α₀ + α₁ + α₂
    let C := cs.rootInversions (s₀ * s₁) ∪ cs.rootInversions (s₀ * s₂)
    let w := s₀ * s₁ * s₂ * s₁
    C = {α₀, α₀ + α₁, α₀ + α₂} ∧
    w = s₀ * s₂ * s₁ * s₂ ∧
    cs.length w = 4 ∧
    (cs.RightWeakLE (s₀ * s₁) w ∧ cs.RightWeakLE (s₀ * s₂) w ∧
      ∀ u, cs.RightWeakLE (s₀ * s₁) u → cs.RightWeakLE (s₀ * s₂) u → cs.RightWeakLE w u) ∧
    cs.rootInversions w = insert (α₀ + δ) C ∧
    α₀ + δ ∉ C ∧
    (ReachableStep cs C 1 (s₀ * s₁ * s₀) ∧
      ReachableStep cs C (s₀ * s₁ * s₀) (s₀ * s₁ * s₂ * s₀) ∧
      ReachableStep cs C (s₀ * s₁ * s₂ * s₀) (s₀ * s₁ * s₂ * s₁ * s₀) ∧
      (∃ hα : α₀ + δ ∈ cs.posGeometricRoots,
        (cs.reflectionOfPosRoot ⟨α₀ + δ, hα⟩).1 = s₀ * s₁ * s₂ * s₁ * s₀) ∧
      α₀ + δ ∈ bruhatPreclosure cs C) ∧
    reachableSet cs C =
      {1, s₀, s₁ * s₀, s₂ * s₀, s₁ * s₂ * s₀, s₂ * s₁ * s₀, s₁ * s₂ * s₁ * s₀,
       s₀ * s₁ * s₀, s₀ * s₂ * s₀, s₀ * s₁ * s₂ * s₀, s₀ * s₂ * s₁ * s₀,
       s₀ * s₁ * s₂ * s₁ * s₀} ∧
    (reachableSet cs C).ncard = 12 ∧
    reachableSet cs C = (· * w⁻¹) '' {y | cs.BruhatLE y w} ∧
    bruhatPreclosure cs C = cs.twoClosure C ∧
    cs.twoClosure C = cs.rootInversions w := by
  obtain ⟨hw_braid, hlen4, ⟨hpos0δ, hrefl0δ⟩, hinv_w, hnotMem⟩ := wJoin_props
  obtain ⟨hp1, hp2, hp3, _⟩ := vertsJoin_subset_reachableSet
  have hC_sub_Iw : setCJoin ⊆ affineA2System.rootInversions wJoin := by
    rw [hinv_w]
    exact Set.subset_insert _ _
  have hC_pos : setCJoin ⊆ affineA2System.posGeometricRoots :=
    hC_sub_Iw.trans (affineA2System.rootInversions_subset_posGeometricRoots wJoin)
  have h0δ_cone : α0A2 + δJoin ∈ affineA2System.rootCone {α0A2 + α1A2, α0A2 + α2A2} := by
    refine affineA2System.mem_rootCone.mpr ⟨hpos0δ, ?_⟩
    have hsum : (α0A2 + α1A2) + (α0A2 + α2A2) = α0A2 + δJoin := by
      rw [α01_eq_vec3, α02_eq_vec3, α0δ_eq_vec3, affineA2Vec_add, affineA2Vec_eq_iff]
      norm_num
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have htwoCl_eq : affineA2System.twoClosure setCJoin = affineA2System.rootInversions wJoin := by
    refine Set.Subset.antisymm
      (affineA2System.twoClosure_minimal hC_sub_Iw
        (affineA2System.isTwoClosed_rootInversions wJoin)) ?_
    rw [hinv_w]
    have hcl := (affineA2System.isTwoClosed_def _).mp
      (affineA2System.isTwoClosed_twoClosure hC_pos)
    have h01_cl : α0A2 + α1A2 ∈ affineA2System.twoClosure setCJoin :=
      affineA2System.subset_twoClosure setCJoin (by rw [setCJoin_eq]; simp)
    have h02_cl : α0A2 + α2A2 ∈ affineA2System.twoClosure setCJoin :=
      affineA2System.subset_twoClosure setCJoin (by rw [setCJoin_eq]; simp)
    exact Set.insert_subset (hcl.2 h01_cl h02_cl h0δ_cone)
      (affineA2System.subset_twoClosure setCJoin)
  have hrw1 : affineA2System.RightWeakLE (s0A2 * s1A2) wJoin :=
    affineA2System.rightWeakLE_iff_rootInversions_subset.mpr (Set.subset_union_left.trans hC_sub_Iw)
  have hrw2 : affineA2System.RightWeakLE (s0A2 * s2A2) wJoin :=
    affineA2System.rightWeakLE_iff_rootInversions_subset.mpr
      (Set.subset_union_right.trans hC_sub_Iw)
  have hrw_lub : ∀ u, affineA2System.RightWeakLE (s0A2 * s1A2) u →
      affineA2System.RightWeakLE (s0A2 * s2A2) u → affineA2System.RightWeakLE wJoin u := by
    intro u hu1 hu2
    rw [affineA2System.rightWeakLE_iff_rootInversions_subset, ← htwoCl_eq]
    exact affineA2System.twoClosure_minimal
      (Set.union_subset (affineA2System.rightWeakLE_iff_rootInversions_subset.mp hu1)
        (affineA2System.rightWeakLE_iff_rootInversions_subset.mp hu2))
      (affineA2System.isTwoClosed_rootInversions u)
  have h0δ_pre : α0A2 + δJoin ∈ bruhatPreclosure affineA2System setCJoin := by
    refine mem_bruhatPreclosure.mpr ⟨hpos0δ, ?_⟩
    rw [hrefl0δ]
    exact hp3.mem_reachableSet (hp2.mem_reachableSet
      (hp1.mem_reachableSet (one_mem_reachableSet affineA2System setCJoin)))
  have hreach_bruhat :
      reachableSet affineA2System setCJoin =
        (· * wJoin⁻¹) '' {y | affineA2System.BruhatLE y wJoin} := by
    rw [reachableSet_setCJoin_eq, bruhatIic_mul_inv_eq_vertsJoin]
  have hpre_eq : bruhatPreclosure affineA2System setCJoin = affineA2System.twoClosure setCJoin := by
    rw [htwoCl_eq]
    refine Set.Subset.antisymm ?_ ?_
    · intro β hβ
      obtain ⟨hβ_pos, hβ_reach⟩ := mem_bruhatPreclosure.mp hβ
      rw [hreach_bruhat] at hβ_reach
      obtain ⟨y, hy_le, hy_eq⟩ := hβ_reach
      have hy_mul : y = (affineA2System.reflectionOfPosRoot ⟨β, hβ_pos⟩).1 * wJoin :=
        eq_mul_of_mul_inv_eq hy_eq
      rw [hy_mul] at hy_le
      have hnot_gt :
          ¬ affineA2System.length wJoin <
              affineA2System.length
                ((affineA2System.reflectionOfPosRoot ⟨β, hβ_pos⟩).1 * wJoin) := by
        have := hy_le.length_le
        omega
      have hnot_pos :
          affineA2System.geometricRepresentation wJoin⁻¹ β ∉ affineA2System.posGeometricRoots :=
        fun hp ↦ hnot_gt
          ((affineA2System.length_reflectionOfPosRoot_mul_gt_iff wJoin ⟨β, hβ_pos⟩).mpr hp)
      have hroot :
          affineA2System.geometricRepresentation wJoin⁻¹ β ∈ affineA2System.geometricRoots :=
        (affineA2System.geometricRepresentation_apply_mem_geometricRoots_iff wJoin⁻¹).mpr
          (affineA2System.mem_posGeometricRoots.mp hβ_pos).1
      have hneg :
          affineA2System.geometricRepresentation wJoin⁻¹ β ∈ affineA2System.negGeometricRoots := by
        by_contra hnn
        exact hnot_pos
          ((affineA2System.mem_posGeometricRoots_iff_not_mem_negGeometricRoots hroot).mpr hnn)
      exact affineA2System.mem_rootInversions.mpr ⟨hβ_pos, hneg⟩
    · rw [hinv_w]
      exact Set.insert_subset h0δ_pre (subset_bruhatPreclosure hC_pos)
  exact ⟨setCJoin_eq, hw_braid, hlen4, ⟨hrw1, hrw2, hrw_lub⟩, hinv_w, hnotMem,
    ⟨hp1, hp2, hp3, ⟨hpos0δ, hrefl0δ⟩, h0δ_pre⟩, reachableSet_setCJoin_eq,
    by rw [reachableSet_setCJoin_eq]; exact ncard_vertsJoin, hreach_bruhat, hpre_eq, htwoCl_eq⟩

end AffineA2Join

end Papers.arxiv_2609_27253

end
