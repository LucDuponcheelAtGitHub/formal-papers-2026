module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Cunha Gomes, "A 910-block
   explicit construction guaranteeing a triple intersection with every $6$-subset of $[60]$",
   arXiv:2602.04867v1, https://arxiv.org/abs/2602.04867v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04867.Defs

import Mathlib.Data.Nat.Choose.Basic

/-!
# Remarks on Two-Halves Splits and Generalization to $[2m]$ (Section 5)

Formalizes Section 5 of Paulo Henrique Cunha Gomes, arXiv:2602.04867:

- **Remark ("Why the two-halves split works")**: if `[60]` (or any ground set) is partitioned into
  `ℓ ≥ 3` pairwise disjoint groups each of size at least `2`, there exists a `6`-subset placing at
  most `2` points in every group, so no block formed inside a single group meets it in `≥ 3` points.
- **Proposition (`prop:general`, repaired)**: for any even `m : ℕ` and any bipartition of `[2m]`
  into halves `U₁, U₂` of size `m` each partitioned into `m / 2` disjoint pairs `P₁, P₂`, the
  within-half `3`-pair union family `generalBlockFamily P₁ P₂` has size `2 * (m / 2).choose 3`
  and guarantees a triple intersection with every `6`-subset of `[2m]` whenever `m ≠ 4` (for
  `m = 0, 2` vacuously since `2m < 6`, and non-vacuously for all even `m ≥ 6`).
- **Counterexample at `m = 4`**: at `m = 4` (`n = 8`), `P₁ = {{1, 2}, {3, 4}}` and
  `P₂ = {{5, 6}, {7, 8}}` satisfy every hypothesis of `prop:general`, yet
  `generalBlockFamily P₁ P₂ = ∅` while `[8]` has `6`-subsets such as `{1, 2, 3, 4, 5, 6}`
  (in fact, `IsInterCovering` fails for every valid partition at `m = 4`).

## Main declarations

- `generalBlockFamily`, `generalBlockFamily_def`, `card_generalBlockFamily`
- `prop_general_repaired`, `prop_general_of_six_le`, `generalBlockFamily_thirty_eq_blockFamily`,
  `prop_general_counterexample_four`, `not_isInterCovering_generalBlockFamily_four`
- `exists_six_subset_le_two_of_partition`

## Source correspondence

From `main.tex` (arXiv:2602.04867):
- Section 5, Remark ("Why the two-halves split works"): `exists_six_subset_le_two_of_partition`.
- Section 5, Proposition `\label{prop:general}`: `generalBlockFamily`, `card_generalBlockFamily`,
  `prop_general_repaired`, `prop_general_of_six_le`, `generalBlockFamily_thirty_eq_blockFamily`,
  `prop_general_counterexample_four`, `not_isInterCovering_generalBlockFamily_four`.

## Formalization notes

Proposition `\label{prop:general}` (`main.tex` lines 317–323) assumes only that `m` is even,
omitting the boundary exception `m = 4` (`n = 8`). When `m = 4`, each half has `m / 2 = 2 < 3`
pairs, so the family of `3`-pair unions is empty while `[8]` admits `6`-subsets. The repaired
proposition holds for all even `m ≥ 6` (and vacuously for `m = 0, 2`).
-/

public section

namespace Papers.arxiv_2602_04867

open Finset

/-! ### 1. Generalization to $[2m]$ for Even $m$ (Section 5) -/

section GeneralEven

/-- Union of the two families of `3`-pair blocks formed inside each half `P₁` and `P₂`. -/
def generalBlockFamily (P₁ P₂ : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  Finset.pairTriples P₁ ∪ Finset.pairTriples P₂

/-- Definitional unfolding of `generalBlockFamily`. -/
theorem generalBlockFamily_def (P₁ P₂ : Finset (Finset ℕ)) :
    generalBlockFamily P₁ P₂ = Finset.pairTriples P₁ ∪ Finset.pairTriples P₂ := by rfl

@[simp, grind =]
theorem mem_generalBlockFamily_iff {P₁ P₂ : Finset (Finset ℕ)} {B : Finset ℕ} :
    B ∈ generalBlockFamily P₁ P₂ ↔
      B ∈ Finset.pairTriples P₁ ∨ B ∈ Finset.pairTriples P₂ := by
  simp [generalBlockFamily_def]

/-- For every even `m : ℕ` (including `m = 0, 2, 4`) and any disjoint-pair partitions `P₁, P₂`
of two disjoint halves `U₁, U₂`, the family `generalBlockFamily P₁ P₂` is `6`-uniform on
`groundSet (2 * m)` and has cardinality `2 * (m / 2).choose 3`. -/
theorem card_generalBlockFamily {m : ℕ} (hm : Even m)
    {U₁ U₂ : Finset ℕ} (hdisj : Disjoint U₁ U₂) (hU : U₁ ∪ U₂ = groundSet (2 * m))
    (hU₁ : #U₁ = m) (hU₂ : #U₂ = m) {P₁ P₂ : Finset (Finset ℕ)}
    (hP₁_card : ∀ Q ∈ P₁, #Q = 2) (hpw₁ : (P₁ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₁_cov : P₁.biUnion id = U₁)
    (hP₂_card : ∀ Q ∈ P₂, #Q = 2) (hpw₂ : (P₂ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₂_cov : P₂.biUnion id = U₂) :
    generalBlockFamily P₁ P₂ ⊆ (groundSet (2 * m)).powersetCard 6 ∧
      #(generalBlockFamily P₁ P₂) = 2 * (m / 2).choose 3 := by
  rcases hm with ⟨k, rfl⟩
  have htwo_k : (k + k) / 2 = k := by omega
  have hP₁_size : #P₁ = k := by
    have hsum : #U₁ = ∑ Q ∈ P₁, #Q := by
      rw [← hP₁_cov, Finset.card_biUnion hpw₁]; simp only [id_eq]
    rw [hU₁, Finset.sum_congr rfl fun Q hQ ↦ hP₁_card Q hQ, Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hP₂_size : #P₂ = k := by
    have hsum : #U₂ = ∑ Q ∈ P₂, #Q := by
      rw [← hP₂_cov, Finset.card_biUnion hpw₂]; simp only [id_eq]
    rw [hU₂, Finset.sum_congr rfl fun Q hQ ↦ hP₂_card Q hQ, Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hsub₁ : Finset.pairTriples P₁ ⊆ U₁.powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨hP₁_cov ▸ Finset.subset_biUnion_of_mem id hQ, hP₁_card Q hQ⟩) hpw₁
  have hsub₂ : Finset.pairTriples P₂ ⊆ U₂.powersetCard 6 :=
    Finset.pairTriples_subset_powersetCard
      (fun Q hQ ↦ ⟨hP₂_cov ▸ Finset.subset_biUnion_of_mem id hQ, hP₂_card Q hQ⟩) hpw₂
  have hdisj_fam : Disjoint (Finset.pairTriples P₁) (Finset.pairTriples P₂) := by
    rw [Finset.disjoint_left]
    intro B hB₁ hB₂
    have h1 := (Finset.mem_powersetCard.mp (hsub₁ hB₁)).1
    have h2 := (Finset.mem_powersetCard.mp (hsub₂ hB₂)).1
    have hc := (Finset.mem_powersetCard.mp (hsub₁ hB₁)).2
    have hBemp : B = ∅ := Finset.subset_empty.mp fun x hx ↦
      (Finset.disjoint_left.mp hdisj (h1 hx) (h2 hx)).elim
    rw [hBemp, Finset.card_empty] at hc
    omega
  refine ⟨?_, ?_⟩
  · rw [generalBlockFamily_def, ← hU]
    exact Finset.union_subset
      (hsub₁.trans (Finset.powersetCard_mono Finset.subset_union_left))
      (hsub₂.trans (Finset.powersetCard_mono Finset.subset_union_right))
  · rw [generalBlockFamily_def, Finset.card_union_of_disjoint hdisj_fam,
      Finset.card_pairTriples_eq hP₁_card hpw₁, Finset.card_pairTriples_eq hP₂_card hpw₂,
      hP₁_size, hP₂_size, htwo_k, two_mul]

/-- For every even `m ≥ 6`, `generalBlockFamily P₁ P₂` has size `2 * (m / 2).choose 3` and is a
`(6, 3)`-intersection-covering family on `groundSet (2 * m)`. -/
theorem prop_general_of_six_le {m : ℕ} (hm : Even m) (hm6 : 6 ≤ m)
    {U₁ U₂ : Finset ℕ} (hdisj : Disjoint U₁ U₂) (hU : U₁ ∪ U₂ = groundSet (2 * m))
    (hU₁ : #U₁ = m) (hU₂ : #U₂ = m) {P₁ P₂ : Finset (Finset ℕ)}
    (hP₁_card : ∀ Q ∈ P₁, #Q = 2) (hpw₁ : (P₁ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₁_cov : P₁.biUnion id = U₁)
    (hP₂_card : ∀ Q ∈ P₂, #Q = 2) (hpw₂ : (P₂ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₂_cov : P₂.biUnion id = U₂) :
    Finset.IsInterCovering (groundSet (2 * m)) 6 3 (generalBlockFamily P₁ P₂) ∧
      #(generalBlockFamily P₁ P₂) = 2 * (m / 2).choose 3 := by
  have hm_copy : Even m := hm
  rcases hm with ⟨k, rfl⟩
  have hP₁_size : #P₁ = k := by
    have hsum : #U₁ = ∑ Q ∈ P₁, #Q := by
      rw [← hP₁_cov, Finset.card_biUnion hpw₁]; simp only [id_eq]
    rw [hU₁, Finset.sum_congr rfl fun Q hQ ↦ hP₁_card Q hQ, Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hP₂_size : #P₂ = k := by
    have hsum : #U₂ = ∑ Q ∈ P₂, #Q := by
      rw [← hP₂_cov, Finset.card_biUnion hpw₂]; simp only [id_eq]
    rw [hU₂, Finset.sum_congr rfl fun Q hQ ↦ hP₂_card Q hQ, Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hk3 : 3 ≤ k := by omega
  have hmain := Finset.isInterCovering_pairTriples_union hdisj hU.symm
    hP₁_card hpw₁ hP₁_cov (by omega) hP₂_card hpw₂ hP₂_cov (by omega)
  have hcard := (card_generalBlockFamily hm_copy hdisj hU hU₁ hU₂ hP₁_card hpw₁ hP₁_cov
    hP₂_card hpw₂ hP₂_cov).2
  rw [← generalBlockFamily_def] at hmain
  exact ⟨hmain.1, hcard⟩

/-- For all even `m ≠ 4`, `generalBlockFamily P₁ P₂` has size `2 * (m / 2).choose 3` and is a
`(6, 3)`-intersection-covering family on `groundSet (2 * m)` (non-vacuously for `6 ≤ m`, and
vacuously for `m = 0, 2` where `2 * m < 6`). -/
theorem prop_general_repaired {m : ℕ} (hm : Even m) (hm4 : m ≠ 4)
    {U₁ U₂ : Finset ℕ} (hdisj : Disjoint U₁ U₂) (hU : U₁ ∪ U₂ = groundSet (2 * m))
    (hU₁ : #U₁ = m) (hU₂ : #U₂ = m) {P₁ P₂ : Finset (Finset ℕ)}
    (hP₁_card : ∀ Q ∈ P₁, #Q = 2) (hpw₁ : (P₁ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₁_cov : P₁.biUnion id = U₁)
    (hP₂_card : ∀ Q ∈ P₂, #Q = 2) (hpw₂ : (P₂ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₂_cov : P₂.biUnion id = U₂) :
    Finset.IsInterCovering (groundSet (2 * m)) 6 3 (generalBlockFamily P₁ P₂) ∧
      #(generalBlockFamily P₁ P₂) = 2 * (m / 2).choose 3 := by
  have hm2 : ∃ k, m = 2 * k := by rcases hm with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  rcases hm2 with ⟨k, rfl⟩
  by_cases hk3 : 3 ≤ k
  · exact prop_general_of_six_le hm (by omega) hdisj hU hU₁ hU₂ hP₁_card hpw₁ hP₁_cov
      hP₂_card hpw₂ hP₂_cov
  · have hcards := card_generalBlockFamily hm hdisj hU hU₁ hU₂ hP₁_card hpw₁ hP₁_cov
      hP₂_card hpw₂ hP₂_cov
    refine ⟨⟨hcards.1, fun S hS ↦ ?_⟩, hcards.2⟩
    have hle := Finset.card_le_card (Finset.mem_powersetCard.mp hS).1
    rw [(Finset.mem_powersetCard.mp hS).2, card_groundSet] at hle
    omega

/-- Specialization of `prop_general_of_six_le` at `m = 30` (`2 * 30 = 60`), verifying that
`halfOne`, `halfTwo`, `pairFamOne`, and `pairFamTwo` jointly satisfy every hypothesis and recover
`blockFamily` of size `910`. -/
theorem generalBlockFamily_thirty_eq_blockFamily :
    generalBlockFamily pairFamOne pairFamTwo = blockFamily ∧
      Finset.IsInterCovering (groundSet 60) 6 3 (generalBlockFamily pairFamOne pairFamTwo) ∧
      #(generalBlockFamily pairFamOne pairFamTwo) = 910 := by
  have heq : generalBlockFamily pairFamOne pairFamTwo = blockFamily := by
    rw [generalBlockFamily_def, ← blockFamOne_eq_pairTriples, ← blockFamTwo_eq_pairTriples,
      ← blockFamily_def]
  have h30 := prop_general_of_six_le (m := 30) ⟨15, rfl⟩ (by decide) disjoint_halfOne_halfTwo
    halfOne_union_halfTwo card_halfOne card_halfTwo
    (fun _ h ↦ card_eq_two_of_mem_pairFamOne h) pairwiseDisjoint_pairFamOne biUnion_pairFamOne_eq
    (fun _ h ↦ card_eq_two_of_mem_pairFamTwo h) pairwiseDisjoint_pairFamTwo biUnion_pairFamTwo_eq
  exact ⟨heq, h30.1, h30.2.trans (by decide)⟩

/-- At `m = 4` (`n = 8`), EVERY valid partition of `groundSet 8` into two `4`-element halves each
partitioned into disjoint pairs produces `generalBlockFamily P₁ P₂ = ∅` and therefore fails
`(6, 3)`-intersection covering. -/
theorem not_isInterCovering_generalBlockFamily_four
    {U₁ U₂ : Finset ℕ} (hdisj : Disjoint U₁ U₂) (hU : U₁ ∪ U₂ = groundSet 8)
    (hU₁ : #U₁ = 4) (hU₂ : #U₂ = 4) {P₁ P₂ : Finset (Finset ℕ)}
    (hP₁_card : ∀ Q ∈ P₁, #Q = 2) (hpw₁ : (P₁ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₁_cov : P₁.biUnion id = U₁)
    (hP₂_card : ∀ Q ∈ P₂, #Q = 2) (hpw₂ : (P₂ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hP₂_cov : P₂.biUnion id = U₂) :
    generalBlockFamily P₁ P₂ = ∅ ∧
      ¬ Finset.IsInterCovering (groundSet 8) 6 3 (generalBlockFamily P₁ P₂) := by
  have hcards := card_generalBlockFamily (m := 4) ⟨2, rfl⟩ hdisj hU hU₁ hU₂
    hP₁_card hpw₁ hP₁_cov hP₂_card hpw₂ hP₂_cov
  have hzero : #(generalBlockFamily P₁ P₂) = 0 := by
    rw [hcards.2]
    decide
  have hemp : generalBlockFamily P₁ P₂ = ∅ := Finset.card_eq_zero.mp hzero
  refine ⟨hemp, fun hcov ↦ ?_⟩
  rw [Finset.isInterCovering_iff] at hcov
  have hS : ({1, 2, 3, 4, 5, 6} : Finset ℕ) ∈ (groundSet 8).powersetCard 6 := by
    rw [Finset.mem_powersetCard, groundSet_def]
    decide
  obtain ⟨B, hB, _⟩ := hcov.2 _ hS
  rw [hemp] at hB
  exact Finset.notMem_empty B hB

/-- Concrete counterexample at `m = 4` (`n = 8`): `U₁ = {1, 2, 3, 4}`, `U₂ = {5, 6, 7, 8}`,
`P₁ = {{1, 2}, {3, 4}}`, and `P₂ = {{5, 6}, {7, 8}}` satisfy every partition hypothesis while
failing `(6, 3)`-intersection covering on `groundSet 8`. -/
theorem prop_general_counterexample_four :
    let m : ℕ := 4
    let U₁ : Finset ℕ := {1, 2, 3, 4}
    let U₂ : Finset ℕ := {5, 6, 7, 8}
    let P₁ : Finset (Finset ℕ) := {{1, 2}, {3, 4}}
    let P₂ : Finset (Finset ℕ) := {{5, 6}, {7, 8}}
    Even m ∧ Disjoint U₁ U₂ ∧ U₁ ∪ U₂ = groundSet (2 * m) ∧ #U₁ = m ∧ #U₂ = m ∧
      (∀ Q ∈ P₁, #Q = 2) ∧ (P₁ : Set (Finset ℕ)).PairwiseDisjoint id ∧ P₁.biUnion id = U₁ ∧
      (∀ Q ∈ P₂, #Q = 2) ∧ (P₂ : Set (Finset ℕ)).PairwiseDisjoint id ∧ P₂.biUnion id = U₂ ∧
      #(generalBlockFamily P₁ P₂) = 2 * (m / 2).choose 3 ∧
      ¬ Finset.IsInterCovering (groundSet (2 * m)) 6 3 (generalBlockFamily P₁ P₂) := by
  intro m U₁ U₂ P₁ P₂
  have hdisj : Disjoint U₁ U₂ := by decide
  have hU : U₁ ∪ U₂ = groundSet 8 := by
    rw [groundSet_def]
    decide
  have hpw₁ : (P₁ : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro a ha b hb hab
    simp only [P₁, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  have hpw₂ : (P₂ : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro a ha b hb hab
    simp only [P₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact (hab rfl).elim | decide
  have hfail := not_isInterCovering_generalBlockFamily_four hdisj hU (by decide) (by decide)
    (by decide) hpw₁ (by decide) (by decide) hpw₂ (by decide)
  refine ⟨⟨2, rfl⟩, hdisj, hU, by decide, by decide, by decide, hpw₁, by decide,
    by decide, hpw₂, by decide, ?_, hfail.2⟩
  rw [hfail.1]
  decide

end GeneralEven

/-! ### 2. Remark: Why More Than Two Groups Cannot Force a Within-Group Triple -/

section MultiGroupRemark

/-- If `groundSet 60` contains `ℓ ≥ 3` pairwise disjoint subsets `G : Fin ℓ → Finset ℕ` each of
cardinality at least `2`, then there exists a `6`-subset `S ⊆ groundSet 60` intersecting every
`G i` in at most `2` elements, so any block `B ⊆ G i` intersects `S` in at most `2` points. -/
theorem exists_six_subset_le_two_of_partition {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {G : Fin ℓ → Finset ℕ} (hGU : ∀ i, G i ⊆ groundSet 60)
    (hpw : (Set.univ : Set (Fin ℓ)).PairwiseDisjoint G) (hG2 : ∀ i, 2 ≤ #(G i)) :
    ∃ S ∈ (groundSet 60).powersetCard 6,
      (∀ i, #(S ∩ G i) ≤ 2) ∧ (∀ i, ∀ B ⊆ G i, #(S ∩ B) ≤ 2) := by
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  let i₁ : Fin ℓ := ⟨1, by omega⟩
  let i₂ : Fin ℓ := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  obtain ⟨S₀, hS₀G, hS₀card⟩ := (G i₀).exists_subset_card_eq (hG2 i₀)
  obtain ⟨S₁, hS₁G, hS₁card⟩ := (G i₁).exists_subset_card_eq (hG2 i₁)
  obtain ⟨S₂, hS₂G, hS₂card⟩ := (G i₂).exists_subset_card_eq (hG2 i₂)
  have hd01 : Disjoint S₀ S₁ :=
    (hpw (Set.mem_univ i₀) (Set.mem_univ i₁) h01).mono hS₀G hS₁G
  have hd02 : Disjoint S₀ S₂ :=
    (hpw (Set.mem_univ i₀) (Set.mem_univ i₂) h02).mono hS₀G hS₂G
  have hd12 : Disjoint S₁ S₂ :=
    (hpw (Set.mem_univ i₁) (Set.mem_univ i₂) h12).mono hS₁G hS₂G
  have hd0_12 : Disjoint S₀ (S₁ ∪ S₂) := Finset.disjoint_union_right.mpr ⟨hd01, hd02⟩
  let S : Finset ℕ := S₀ ∪ (S₁ ∪ S₂)
  have hSU : S ⊆ groundSet 60 :=
    Finset.union_subset (hS₀G.trans (hGU i₀))
      (Finset.union_subset (hS₁G.trans (hGU i₁)) (hS₂G.trans (hGU i₂)))
  have hScard : #S = 6 := by
    rw [Finset.card_union_of_disjoint hd0_12, Finset.card_union_of_disjoint hd12,
      hS₀card, hS₁card, hS₂card]
  have hSGi : ∀ i, #(S ∩ G i) ≤ 2 := by
    intro i
    by_cases hi0 : i = i₀
    · subst hi0
      have hinter : S ∩ G i₀ = S₀ := by
        ext x
        simp only [S, Finset.mem_inter, Finset.mem_union]
        refine ⟨?_, fun hx ↦ ⟨Or.inl hx, hS₀G hx⟩⟩
        rintro ⟨hx | hx | hx, hxG⟩
        · exact hx
        · exact ((Finset.disjoint_left.mp (hpw (Set.mem_univ i₁) (Set.mem_univ i₀) h01.symm)
            (hS₁G hx) hxG)).elim
        · exact ((Finset.disjoint_left.mp (hpw (Set.mem_univ i₂) (Set.mem_univ i₀) h02.symm)
            (hS₂G hx) hxG)).elim
      rw [hinter, hS₀card]
    · by_cases hi1 : i = i₁
      · subst hi1
        have hinter : S ∩ G i₁ = S₁ := by
          ext x
          simp only [S, Finset.mem_inter, Finset.mem_union]
          refine ⟨?_, fun hx ↦ ⟨Or.inr (Or.inl hx), hS₁G hx⟩⟩
          rintro ⟨hx | hx | hx, hxG⟩
          · exact ((Finset.disjoint_left.mp (hpw (Set.mem_univ i₀) (Set.mem_univ i₁) h01)
              (hS₀G hx) hxG)).elim
          · exact hx
          · exact ((Finset.disjoint_left.mp (hpw (Set.mem_univ i₂) (Set.mem_univ i₁) h12.symm)
              (hS₂G hx) hxG)).elim
        rw [hinter, hS₁card]
      · by_cases hi2 : i = i₂
        · subst hi2
          have hinter : S ∩ G i₂ = S₂ := by
            ext x
            simp only [S, Finset.mem_inter, Finset.mem_union]
            refine ⟨?_, fun hx ↦ ⟨Or.inr (Or.inr hx), hS₂G hx⟩⟩
            rintro ⟨hx | hx | hx, hxG⟩
            · exact ((Finset.disjoint_left.mp (hpw (Set.mem_univ i₀) (Set.mem_univ i₂) h02)
                (hS₀G hx) hxG)).elim
            · exact ((Finset.disjoint_left.mp (hpw (Set.mem_univ i₁) (Set.mem_univ i₂) h12)
                (hS₁G hx) hxG)).elim
            · exact hx
          rw [hinter, hS₂card]
        · have hemp : S ∩ G i = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            rw [Finset.mem_inter] at hx
            rcases hx with ⟨hxS, hxGi⟩
            simp only [S, Finset.mem_union] at hxS
            rcases hxS with hx0 | hx1 | hx2
            · exact Finset.disjoint_left.mp
                (hpw (Set.mem_univ i₀) (Set.mem_univ i) (Ne.symm hi0)) (hS₀G hx0) hxGi
            · exact Finset.disjoint_left.mp
                (hpw (Set.mem_univ i₁) (Set.mem_univ i) (Ne.symm hi1)) (hS₁G hx1) hxGi
            · exact Finset.disjoint_left.mp
                (hpw (Set.mem_univ i₂) (Set.mem_univ i) (Ne.symm hi2)) (hS₂G hx2) hxGi
          rw [hemp, Finset.card_empty]
          decide
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨hSU, hScard⟩, hSGi, fun i B hBG ↦ ?_⟩
  exact (Finset.card_le_card (Finset.inter_subset_inter_left hBG)).trans (hSGi i)

end MultiGroupRemark

end Papers.arxiv_2602_04867
