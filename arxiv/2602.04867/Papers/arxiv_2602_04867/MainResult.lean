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

public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Papers.arxiv_2602_04867.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Main Triple-Intersection Theorem, $(5,5)$-Partition Guarantee, Worked Example, and Shuffles

Formalizes Sections 3, 7, 8, and Appendix A of Paulo Henrique Cunha Gomes, arXiv:2602.04867:

- Section 7.1 (stars-and-bars for $x_1 + x_2 = 6$): `weakCompositions_two_six_eq`,
  `card_weakCompositions_two_six`, `exists_ge_three_of_add_eq_six`.
- Section 7.2 (`lem:triple-to-3pairs`, `prop:55-guarantee`): `exists_mem_blockFamOne_superset`,
  `exists_mem_blockFamTwo_superset`, `lem_triple_to_three_pairs`, `prop_55_guarantee`, proved
  following the paper's pair-mapping argument via `uniquePairOne` and `uniquePairTwo`.
- Section 3 (`thm:main` and worked example): `thm_main`, `thm_main_johnsonDist`,
  `thm_main_isDistDominatingSet`, `thm_main_distDomNum_fin_sixty`, `workedExample_props`.
- Section 8 and Appendix A: `card_trios_of_six_subset`, `exists_trio_mem_block`, and
  `shuffledConstruction_isInterCovering` (arbitrary permutations of `[60]`).

## Main declarations

- `weakCompositions_two_six_eq`, `exists_ge_three_of_add_eq_six`
- `exists_mem_blockFamOne_superset`, `exists_mem_blockFamTwo_superset`,
  `lem_triple_to_three_pairs`, `prop_55_guarantee`
- `thm_main`, `thm_main_johnsonDist`, `thm_main_isDistDominatingSet`,
  `not_isDistDominatingSet_two_blockFamily`, `thm_main_distDomNum_fin_sixty`,
  `thm_main_pairTriples_bridge`, `proof_union_two_pairs_counterexample`
- `workedExampleSet`, `workedExampleBlock`, `workedExample_props`
- `card_trios_of_six_subset`, `exists_trio_mem_block`, `shuffledConstruction_isInterCovering`

## Source correspondence

From `main.tex` (arXiv:2602.04867):
- Section 3 (`thm:main` and worked example): `thm_main`, `thm_main_johnsonDist`,
  `thm_main_isDistDominatingSet`, `not_isDistDominatingSet_two_blockFamily`,
  `thm_main_distDomNum_fin_sixty`, `workedExample_props`.
- Section 7 (`sec:55-guarantee`, `lem:triple-to-3pairs`, `prop:55-guarantee`):
  `weakCompositions_two_six_eq`, `lem_triple_to_three_pairs`, `prop_55_guarantee`.
- Section 8 and Appendix A: `card_trios_of_six_subset`, `exists_trio_mem_block`,
  `shuffledConstruction_isInterCovering`.

## Formalization notes

In the printed proof of Theorem 1 (`main.tex` line 182), when `|{pi_t(a), pi_t(b), pi_t(c)}| = 2`,
the text writes `B = pi_t(a) ∪ pi_t(b) ∪ R` instead of the union of the two distinct pairs in
`D = {pi_t(a), pi_t(b), pi_t(c)}` with `R`; if `pi_t(a) = pi_t(b)` this omits `pi_t(c)` and
has cardinality `4` (verified in `proof_union_two_pairs_counterexample`). The theorem statement
itself is unaffected and is proved cleanly here using `D ∪ {R}`.
-/

public section

namespace Papers.arxiv_2602_04867

open Finset

/-! ### 1. Stars-and-Bars Viewpoint for the $(5,5)$ Split (Section 7.1) -/

section StarsAndBarsTwo

/-- Explicit enumeration of the `7` weak compositions of `6` into `2` nonnegative parts. -/
theorem weakCompositions_two_six_eq :
    Combinatorics.weakCompositions 2 6 =
      {[0, 6], [1, 5], [2, 4], [3, 3], [4, 2], [5, 1], [6, 0]} := by
  decide

/-- There are `7` nonnegative integer solutions to `x₁ + x₂ = 6`. -/
theorem card_weakCompositions_two_six : #(Combinatorics.weakCompositions 2 6) = 7 := by
  rw [weakCompositions_two_six_eq]
  decide

/-- Every solution to `x₁ + x₂ = 6` in `ℕ` has `x₁ ≥ 3` or `x₂ ≥ 3`. -/
theorem exists_ge_three_of_add_eq_six {x₁ x₂ : ℕ} (h : x₁ + x₂ = 6) : 3 ≤ x₁ ∨ 3 ≤ x₂ := by
  omega

/-- Every weak composition in `weakCompositions 2 6` contains a part of size at least `3`. -/
theorem exists_mem_ge_three_of_mem_weakCompositions_two_six {K : List ℕ}
    (hK : K ∈ Combinatorics.weakCompositions 2 6) : ∃ x ∈ K, 3 ≤ x := by
  rw [weakCompositions_two_six_eq] at hK
  rcases Finset.mem_insert.mp hK with rfl | hK
  · exact ⟨6, by simp, by decide⟩
  · rcases Finset.mem_insert.mp hK with rfl | hK
    · exact ⟨5, by simp, by decide⟩
    · rcases Finset.mem_insert.mp hK with rfl | hK
      · exact ⟨4, by simp, by decide⟩
      · rcases Finset.mem_insert.mp hK with rfl | hK
        · exact ⟨3, by simp, by decide⟩
        · rcases Finset.mem_insert.mp hK with rfl | hK
          · exact ⟨4, by simp, by decide⟩
          · rcases Finset.mem_insert.mp hK with rfl | hK
            · exact ⟨5, by simp, by decide⟩
            · rw [Finset.mem_singleton] at hK
              subst hK
              exact ⟨6, by simp, by decide⟩

end StarsAndBarsTwo

/-! ### 2. From a Triple to Recombined Blocks (Section 7.2) -/

section TripleToThreePairs

private lemma exists_third_pair_of_card_two {P : Finset (Finset ℕ)} {D : Finset (Finset ℕ)}
    (hP : #P = 15) (hDP : D ⊆ P) (hD : #D = 2) :
    ∃ R ∈ P, R ∉ D := by
  have hdiff : #(P \ D) = 13 := by
    rw [Finset.card_sdiff_of_subset hDP, hP, hD]
  have hne : (P \ D).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨R, hR⟩
  exact ⟨R, (Finset.mem_sdiff.mp hR).1, (Finset.mem_sdiff.mp hR).2⟩

private lemma card_image_pair_of_three {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (π : ℕ → Finset ℕ) (hπcard : ∀ x ∈ ({a, b, c} : Finset ℕ), #(π x) = 2)
    (hπmem : ∀ x ∈ ({a, b, c} : Finset ℕ), x ∈ π x) :
    #({π a, π b, π c} : Finset (Finset ℕ)) = 2 ∨
      #({π a, π b, π c} : Finset (Finset ℕ)) = 3 := by
  let D : Finset (Finset ℕ) := {π a, π b, π c}
  have hle : #D ≤ 3 := Finset.card_le_three
  have hge : 2 ≤ #D := by
    by_contra hlt
    have hDle1 : #D ≤ 1 := by omega
    have haD : π a ∈ D := Finset.mem_insert_self _ _
    have hbD : π b ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hcD : π c ∈ D :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have heqab : π a = π b := Finset.card_le_one.mp hDle1 (π a) haD (π b) hbD
    have heqac : π a = π c := Finset.card_le_one.mp hDle1 (π a) haD (π c) hcD
    have hsub : ({a, b, c} : Finset ℕ) ⊆ π a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hπmem x (by simp)
      · rw [heqab]
        exact hπmem x (by simp)
      · rw [heqac]
        exact hπmem x (by simp)
    have hcard3 : ({a, b, c} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hle2 := Finset.card_le_card hsub
    rw [hcard3, hπcard a (by simp)] at hle2
    omega
  change #D = 2 ∨ #D = 3
  omega

/-- Every `3`-subset `T ⊆ halfOne` is contained in at least one block `B ∈ blockFamOne`. -/
theorem exists_mem_blockFamOne_superset {T : Finset ℕ} (hTU : T ⊆ halfOne) (hT : #T = 3) :
    ∃ B ∈ blockFamOne, T ⊆ B := by
  rcases Finset.card_eq_three.mp hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have haU : a ∈ halfOne := hTU (by simp)
  have hbU : b ∈ halfOne := hTU (by simp)
  have hcU : c ∈ halfOne := hTU (by simp)
  have haπ := uniquePairOne_mem_and_mem haU
  have hbπ := uniquePairOne_mem_and_mem hbU
  have hcπ := uniquePairOne_mem_and_mem hcU
  let D : Finset (Finset ℕ) := {uniquePairOne a, uniquePairOne b, uniquePairOne c}
  have hDP : D ⊆ pairFamOne := by
    intro P hP
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact haπ.1
    · exact hbπ.1
    · exact hcπ.1
  have hTsubD : ({a, b, c} : Finset ℕ) ⊆ D.biUnion id := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨uniquePairOne x, by simp [D], haπ.2⟩
    · exact Finset.mem_biUnion.mpr ⟨uniquePairOne x, by simp [D], hbπ.2⟩
    · exact Finset.mem_biUnion.mpr ⟨uniquePairOne x, by simp [D], hcπ.2⟩
  have hcardD := card_image_pair_of_three hab hac hbc uniquePairOne
    (fun x hx ↦ card_eq_two_of_mem_pairFamOne (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haπ.1
      · exact hbπ.1
      · exact hcπ.1))
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haπ.2
      · exact hbπ.2
      · exact hcπ.2)
  rcases hcardD with hD2 | hD3
  · obtain ⟨R, hRP, hRD⟩ := exists_third_pair_of_card_two card_pairFamOne hDP hD2
    let D' : Finset (Finset ℕ) := insert R D
    have hD'sub : D' ⊆ pairFamOne := Finset.insert_subset_iff.mpr ⟨hRP, hDP⟩
    have hD'card : #D' = 3 := by
      rw [Finset.card_insert_of_notMem hRD, hD2]
    refine ⟨D'.biUnion id, ?_, ?_⟩
    · rw [blockFamOne_eq_pairTriples, Finset.mem_pairTriples]
      exact ⟨D', Finset.mem_powersetCard.mpr ⟨hD'sub, hD'card⟩, rfl⟩
    · exact hTsubD.trans
        (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.subset_insert R D))
  · refine ⟨D.biUnion id, ?_, hTsubD⟩
    rw [blockFamOne_eq_pairTriples, Finset.mem_pairTriples]
    exact ⟨D, Finset.mem_powersetCard.mpr ⟨hDP, hD3⟩, rfl⟩

/-- Every `3`-subset `T ⊆ halfTwo` is contained in at least one block `B ∈ blockFamTwo`. -/
theorem exists_mem_blockFamTwo_superset {T : Finset ℕ} (hTU : T ⊆ halfTwo) (hT : #T = 3) :
    ∃ B ∈ blockFamTwo, T ⊆ B := by
  rcases Finset.card_eq_three.mp hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have haU : a ∈ halfTwo := hTU (by simp)
  have hbU : b ∈ halfTwo := hTU (by simp)
  have hcU : c ∈ halfTwo := hTU (by simp)
  have haπ := uniquePairTwo_mem_and_mem haU
  have hbπ := uniquePairTwo_mem_and_mem hbU
  have hcπ := uniquePairTwo_mem_and_mem hcU
  let D : Finset (Finset ℕ) := {uniquePairTwo a, uniquePairTwo b, uniquePairTwo c}
  have hDP : D ⊆ pairFamTwo := by
    intro Q hQ
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact haπ.1
    · exact hbπ.1
    · exact hcπ.1
  have hTsubD : ({a, b, c} : Finset ℕ) ⊆ D.biUnion id := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨uniquePairTwo x, by simp [D], haπ.2⟩
    · exact Finset.mem_biUnion.mpr ⟨uniquePairTwo x, by simp [D], hbπ.2⟩
    · exact Finset.mem_biUnion.mpr ⟨uniquePairTwo x, by simp [D], hcπ.2⟩
  have hcardD := card_image_pair_of_three hab hac hbc uniquePairTwo
    (fun x hx ↦ card_eq_two_of_mem_pairFamTwo (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haπ.1
      · exact hbπ.1
      · exact hcπ.1))
    (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact haπ.2
      · exact hbπ.2
      · exact hcπ.2)
  rcases hcardD with hD2 | hD3
  · obtain ⟨R, hRP, hRD⟩ := exists_third_pair_of_card_two card_pairFamTwo hDP hD2
    let D' : Finset (Finset ℕ) := insert R D
    have hD'sub : D' ⊆ pairFamTwo := Finset.insert_subset_iff.mpr ⟨hRP, hDP⟩
    have hD'card : #D' = 3 := by
      rw [Finset.card_insert_of_notMem hRD, hD2]
    refine ⟨D'.biUnion id, ?_, ?_⟩
    · rw [blockFamTwo_eq_pairTriples, Finset.mem_pairTriples]
      exact ⟨D', Finset.mem_powersetCard.mpr ⟨hD'sub, hD'card⟩, rfl⟩
    · exact hTsubD.trans
        (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.subset_insert R D))
  · refine ⟨D.biUnion id, ?_, hTsubD⟩
    rw [blockFamTwo_eq_pairTriples, Finset.mem_pairTriples]
    exact ⟨D, Finset.mem_powersetCard.mpr ⟨hDP, hD3⟩, rfl⟩

/-- For `t : Fin 2` and any `3`-subset `T` of the `t`-th half (`halfOne` or `halfTwo`), there
exists a block in the corresponding recombined family (`blockFamOne` or `blockFamTwo`) containing
`T`. -/
theorem lem_triple_to_three_pairs (t : Fin 2) {T : Finset ℕ}
    (hTU : T ⊆ if t = 0 then halfOne else halfTwo) (hT : #T = 3) :
    ∃ B ∈ if t = 0 then blockFamOne else blockFamTwo, T ⊆ B := by
  fin_cases t
  · simpa using exists_mem_blockFamOne_superset (by simpa using hTU) hT
  · simpa using exists_mem_blockFamTwo_superset (by simpa using hTU) hT

/-- For every `6`-subset `S ⊆ groundSet 60`, there exists a recombined block `B ∈ blockFamily`
such that `3 ≤ #(S ∩ B)`. -/
theorem prop_55_guarantee {S : Finset ℕ} (hS : S ∈ (groundSet 60).powersetCard 6) :
    ∃ B ∈ blockFamily, 3 ≤ #(S ∩ B) := by
  obtain ⟨hSU, hScard⟩ := Finset.mem_powersetCard.mp hS
  have hpart : S = (S ∩ halfOne) ∪ (S ∩ halfTwo) := by
    rw [← Finset.inter_union_distrib_left, halfOne_union_halfTwo, Finset.inter_eq_left.mpr hSU]
  have hdisj : Disjoint (S ∩ halfOne) (S ∩ halfTwo) :=
    disjoint_halfOne_halfTwo.mono Finset.inter_subset_right Finset.inter_subset_right
  have hsum : #(S ∩ halfOne) + #(S ∩ halfTwo) = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hScard]
  rcases exists_ge_three_of_add_eq_six hsum with h1 | h2
  · obtain ⟨T, hTS₁, hTcard⟩ := (S ∩ halfOne).exists_subset_card_eq h1
    obtain ⟨B, hB, hTB⟩ :=
      exists_mem_blockFamOne_superset (hTS₁.trans Finset.inter_subset_right) hTcard
    have hTS : T ⊆ S := hTS₁.trans Finset.inter_subset_left
    refine ⟨B, mem_blockFamily_iff.mpr (Or.inl hB), ?_⟩
    calc
      3 = #T := hTcard.symm
      _ ≤ #(S ∩ B) := Finset.card_le_card (Finset.subset_inter hTS hTB)
  · obtain ⟨T, hTS₂, hTcard⟩ := (S ∩ halfTwo).exists_subset_card_eq h2
    obtain ⟨B, hB, hTB⟩ :=
      exists_mem_blockFamTwo_superset (hTS₂.trans Finset.inter_subset_right) hTcard
    have hTS : T ⊆ S := hTS₂.trans Finset.inter_subset_left
    refine ⟨B, mem_blockFamily_iff.mpr (Or.inr hB), ?_⟩
    calc
      3 = #T := hTcard.symm
      _ ≤ #(S ∩ B) := Finset.card_le_card (Finset.subset_inter hTS hTB)

end TripleToThreePairs

/-! ### 3. Main Result (Theorem 1), Johnson Covering Radius, and Worked Example -/

section MainTheoremAndExample

/-- The explicit `910`-block family `blockFamily` has cardinality `910` and is a
`(6, 3)`-intersection-covering family on `groundSet 60`. -/
theorem thm_main :
    #blockFamily = 910 ∧ Finset.IsInterCovering (groundSet 60) 6 3 blockFamily := by
  refine ⟨card_blockFamily, ?_⟩
  rw [Finset.isInterCovering_iff]
  exact ⟨blockFamily_subset_powersetCard, fun _ hS ↦ prop_55_guarantee hS⟩

/-- Every `6`-subset `S ⊆ groundSet 60` lies within Johnson distance `3` of some block in
`blockFamily`. -/
theorem thm_main_johnsonDist {S : Finset ℕ} (hS : S ∈ (groundSet 60).powersetCard 6) :
    ∃ B ∈ blockFamily, Finset.johnsonDist S B ≤ 3 := by
  obtain ⟨B, hB, hSB⟩ := prop_55_guarantee hS
  have hScard : #S = 6 := (Finset.mem_powersetCard.mp hS).2
  exact ⟨B, hB, (Finset.johnsonDist_le_iff_le_card_inter hScard).mpr hSB⟩

/-- `blockFamily` lifts to a `3`-distance-dominating set in
`SimpleGraph.johnsonGraph ↥(groundSet 60) 6`. -/
theorem thm_main_isDistDominatingSet :
    (SimpleGraph.johnsonGraph ↥(groundSet 60) 6).IsDistDominatingSet 3
      (coveringVertices (groundSet 60) 6 blockFamily :
        Set {A : Finset ↥(groundSet 60) // #A = 6}) := by
  have hcov := (isInterCovering_iff_isDistDominatingSet (by decide : 3 ≤ 6)).mp thm_main.2
  simpa using hcov.2

/-- Covering-radius sharpness: `blockFamily` is NOT a `2`-distance-dominating set in
`SimpleGraph.johnsonGraph ↥(groundSet 60) 6` (witnessed by `{1, 3, 5, 31, 33, 35}`, which lies at
Johnson distance at least `3` from every block in `blockFamily`), so its exact covering radius in
`J(60, 6)` is `3`. -/
theorem not_isDistDominatingSet_two_blockFamily :
    (∃ S ∈ (groundSet 60).powersetCard 6, ∀ B ∈ blockFamily, 3 ≤ Finset.johnsonDist S B) ∧
      ¬ (SimpleGraph.johnsonGraph ↥(groundSet 60) 6).IsDistDominatingSet 2
          (coveringVertices (groundSet 60) 6 blockFamily :
            Set {A : Finset ↥(groundSet 60) // #A = 6}) := by
  let S₀ : Finset ℕ := {1, 3, 5, 31, 33, 35}
  have hS₀ : S₀ ∈ (groundSet 60).powersetCard 6 := by
    rw [Finset.mem_powersetCard, groundSet_def]
    decide
  have h₁ : #(S₀ ∩ halfOne) = 3 := by rw [halfOne_eq_Icc]; decide
  have h₂ : #(S₀ ∩ halfTwo) = 3 := by rw [halfTwo_eq_Icc]; decide
  have hle3 : ∀ B ∈ blockFamily, #(S₀ ∩ B) ≤ 3 := by
    intro B hB
    rcases mem_blockFamily_iff.mp hB with hB₁ | hB₂
    · have hsub := (Finset.mem_powersetCard.mp (blockFamOne_subset_powersetCard_halfOne hB₁)).1
      exact (Finset.card_le_card (Finset.inter_subset_inter_left hsub)).trans_eq h₁
    · have hsub := (Finset.mem_powersetCard.mp (blockFamTwo_subset_powersetCard_halfTwo hB₂)).1
      exact (Finset.card_le_card (Finset.inter_subset_inter_left hsub)).trans_eq h₂
  refine ⟨⟨S₀, hS₀, fun B hB ↦ ?_⟩, fun hdom2 ↦ ?_⟩
  · have hb := hle3 B hB
    have hS₀card : #S₀ = 6 := (Finset.mem_powersetCard.mp hS₀).2
    rw [Finset.johnsonDist_eq_sub_card_inter, hS₀card]
    omega
  · have hcov4 : Finset.IsInterCovering (groundSet 60) 6 4 blockFamily :=
      (isInterCovering_iff_isDistDominatingSet (by decide : 4 ≤ 6)).mpr
        ⟨blockFamily_subset_powersetCard, hdom2⟩
    obtain ⟨B, hB, h4⟩ := (Finset.isInterCovering_iff.mp hcov4).2 S₀ hS₀
    have hb := hle3 B hB
    omega

/-- Upper bound `γ₃(J(60, 6)) ≤ 910` on the distance-`3` domination number of `J(Fin 60, 6)`. -/
theorem thm_main_distDomNum_fin_sixty :
    (SimpleGraph.johnsonGraph (Fin 60) 6).distDomNum 3 ≤ 910 := by
  rw [← (johnsonGraphIsoGroundSet 60 6).distDomNum_eq 3]
  have hle :=
    (SimpleGraph.johnsonGraph ↥(groundSet 60) 6).distDomNum_le_of_isDistDominatingSet
      thm_main_isDistDominatingSet
  rwa [card_coveringVertices blockFamily_subset_powersetCard, card_blockFamily] at hle

/-- Equivalence check deriving `(6, 3)`-covering and cardinality `910` of `blockFamily` via
`Finset.isInterCovering_pairTriples_union`. -/
theorem thm_main_pairTriples_bridge :
    Finset.IsInterCovering (groundSet 60) 6 3 blockFamily ∧ #blockFamily = 910 := by
  have h := Finset.isInterCovering_pairTriples_union disjoint_halfOne_halfTwo
    halfOne_union_halfTwo.symm (fun _ h ↦ card_eq_two_of_mem_pairFamOne h)
    pairwiseDisjoint_pairFamOne biUnion_pairFamOne_eq (by rw [card_pairFamOne]; decide)
    (fun _ h ↦ card_eq_two_of_mem_pairFamTwo h) pairwiseDisjoint_pairFamTwo
    biUnion_pairFamTwo_eq (by rw [card_pairFamTwo]; decide)
  rw [← blockFamOne_eq_pairTriples, ← blockFamTwo_eq_pairTriples, ← blockFamily_def,
    card_pairFamOne, card_pairFamTwo] at h
  exact ⟨h.1, h.2.trans (by decide)⟩

/-- When `uniquePairOne a = uniquePairOne b` (`a = 1, b = 2, c = 3`) and `R = P₃ = {5, 6}`,
the union `uniquePairOne a ∪ uniquePairOne b ∪ R` has cardinality `4`, omits `c`, and does not
belong to `blockFamily` (unlike `(insert R D).biUnion id`). -/
theorem proof_union_two_pairs_counterexample :
    let a : ℕ := 1;
    let b : ℕ := 2;
    let c : ℕ := 3;
    let R : Finset ℕ := pairOne ⟨2, by decide⟩;
    let D : Finset (Finset ℕ) := {uniquePairOne a, uniquePairOne b, uniquePairOne c};
    #D = 2 ∧ R ∈ pairFamOne ∧ R ∉ D ∧
      #(uniquePairOne a ∪ uniquePairOne b ∪ R) = 4 ∧
      c ∉ uniquePairOne a ∪ uniquePairOne b ∪ R ∧
      (uniquePairOne a ∪ uniquePairOne b ∪ R) ∉ blockFamily := by
  intro a b c R D
  have ha : uniquePairOne a = pairOne ⟨0, by decide⟩ :=
    uniquePairOne_eq_of_mem (mem_pairFamOne_iff.mpr ⟨⟨0, by decide⟩, rfl⟩)
      (mem_pairOne_iff.mpr (Or.inl rfl))
  have hb : uniquePairOne b = pairOne ⟨0, by decide⟩ :=
    uniquePairOne_eq_of_mem (mem_pairFamOne_iff.mpr ⟨⟨0, by decide⟩, rfl⟩)
      (mem_pairOne_iff.mpr (Or.inr rfl))
  have hc : uniquePairOne c = pairOne ⟨1, by decide⟩ :=
    uniquePairOne_eq_of_mem (mem_pairFamOne_iff.mpr ⟨⟨1, by decide⟩, rfl⟩)
      (mem_pairOne_iff.mpr (Or.inl rfl))
  have hD : D = {{1, 2}, {3, 4}} := by
    simp only [D, ha, hb, hc, pairOne_def]
    decide
  have hcardD : #D = 2 := by rw [hD]; decide
  have hRfam : R ∈ pairFamOne := mem_pairFamOne_iff.mpr ⟨⟨2, by decide⟩, rfl⟩
  have hRnot : R ∉ D := by rw [hD]; dsimp only [R]; rw [pairOne_def]; decide
  have hU : uniquePairOne a ∪ uniquePairOne b ∪ R = {1, 2, 5, 6} := by
    rw [ha, hb]
    dsimp only [R]
    rw [pairOne_def, pairOne_def]
    decide
  have hcardU : #(uniquePairOne a ∪ uniquePairOne b ∪ R) = 4 := by rw [hU]; decide
  have hcnot : c ∉ uniquePairOne a ∪ uniquePairOne b ∪ R := by rw [hU]; decide
  have hnotB : (uniquePairOne a ∪ uniquePairOne b ∪ R) ∉ blockFamily := by
    intro hmem
    have h6 := (Finset.mem_powersetCard.mp (blockFamily_subset_powersetCard hmem)).2
    omega
  exact ⟨hcardD, hRfam, hRnot, hcardU, hcnot, hnotB⟩

/-- Worked example input `S = {1, 2, 7, 9, 31, 45}`. -/
def workedExampleSet : Finset ℕ :=
  {1, 2, 7, 9, 31, 45}

/-- Worked example covering block `B = P₁ ∪ P₄ ∪ P₅ = {1, 2, 7, 8, 9, 10}`. -/
def workedExampleBlock : Finset ℕ :=
  {1, 2, 7, 8, 9, 10}

theorem workedExampleSet_def : workedExampleSet = {1, 2, 7, 9, 31, 45} := by rfl

theorem workedExampleBlock_def : workedExampleBlock = {1, 2, 7, 8, 9, 10} := by rfl

/-- Verification that `workedExampleSet` is a `6`-subset of `groundSet 60` meeting `halfOne` in `4`
elements and `workedExampleBlock ∈ blockFamOne ⊆ blockFamily` in `4` elements. -/
theorem workedExample_props :
    workedExampleSet ∈ (groundSet 60).powersetCard 6 ∧
      #(workedExampleSet ∩ halfOne) = 4 ∧
      workedExampleBlock =
        pairOne ⟨0, by decide⟩ ∪ pairOne ⟨3, by decide⟩ ∪ pairOne ⟨4, by decide⟩ ∧
      workedExampleBlock ∈ blockFamOne ∧
      workedExampleBlock ∈ blockFamily ∧
      #(workedExampleSet ∩ workedExampleBlock) = 4 := by
  have hmem : workedExampleSet ∈ (groundSet 60).powersetCard 6 := by
    rw [workedExampleSet_def, Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, by decide⟩
    rw [mem_groundSet_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hinter : workedExampleSet ∩ halfOne = {1, 2, 7, 9} := by
    ext x
    rw [workedExampleSet_def, Finset.mem_inter, mem_halfOne_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hpair : workedExampleBlock =
      pairOne ⟨0, by decide⟩ ∪ pairOne ⟨3, by decide⟩ ∪ pairOne ⟨4, by decide⟩ := by
    ext x
    rw [workedExampleBlock_def]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_pairOne_iff]
    omega
  have hB₁ : workedExampleBlock ∈ blockFamOne :=
    mem_blockFamOne_iff_exists_lt.mpr
      ⟨⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, by decide, by decide, hpair⟩
  have hB : workedExampleBlock ∈ blockFamily := mem_blockFamily_iff.mpr (Or.inl hB₁)
  have hSB : #(workedExampleSet ∩ workedExampleBlock) = 4 := by
    rw [workedExampleSet_def, workedExampleBlock_def]
    decide
  refine ⟨hmem, ?_, hpair, hB₁, hB, hSB⟩
  rw [hinter]
  decide

end MainTheoremAndExample

/-! ### 4. Trio Coverage (Section 8) and Shuffled Construction (Appendix A) -/

section TriosAndShuffle

/-- Every `6`-subset `S` has `C(6, 3) = 20` subsets of size `3` ("trios"). -/
theorem card_trios_of_six_subset {α : Type*} {S : Finset α} (hS : #S = 6) :
    #(S.powersetCard 3) = 20 := by
  rw [Finset.card_powersetCard, hS]
  decide

/-- For every `6`-subset `S ⊆ groundSet 60`, at least one of its `20` `3`-element subsets appears
inside a block of `blockFamily`. -/
theorem exists_trio_mem_block {S : Finset ℕ} (hS : S ∈ (groundSet 60).powersetCard 6) :
    ∃ T ∈ S.powersetCard 3, ∃ B ∈ blockFamily, T ⊆ B := by
  obtain ⟨B, hB, hSB⟩ := prop_55_guarantee hS
  obtain ⟨T, hTSB, hTcard⟩ := (S ∩ B).exists_subset_card_eq hSB
  refine ⟨T, Finset.mem_powersetCard.mpr ⟨hTSB.trans Finset.inter_subset_left, hTcard⟩, B, hB,
    hTSB.trans Finset.inter_subset_right⟩

/-- Applying any permutation `σ` of `↥(groundSet 60)` (pushed forward to `Finset ℕ`) to the
`(5, 5)` pair partitions `pairFamOne` and `pairFamTwo` yields a `910`-block `(6, 3)`-covering
family on `groundSet 60`. -/
theorem shuffledConstruction_isInterCovering (σ : Equiv.Perm ↥(groundSet 60)) :
    let f : ℕ → ℕ := fun x ↦ if hx : x ∈ groundSet 60 then (σ ⟨x, hx⟩).1 else x;
    let P₁' : Finset (Finset ℕ) := pairFamOne.image (Finset.image f);
    let P₂' : Finset (Finset ℕ) := pairFamTwo.image (Finset.image f);
    let ℬ' : Finset (Finset ℕ) := Finset.pairTriples P₁' ∪ Finset.pairTriples P₂';
    Finset.IsInterCovering (groundSet 60) 6 3 ℬ' ∧ #ℬ' = 910 := by
  intro f P₁' P₂' ℬ'
  have hf_mem : ∀ {x : ℕ}, x ∈ groundSet 60 → f x ∈ groundSet 60 := by
    intro x hx
    simp only [f, hx, ↓reduceDIte]
    exact (σ ⟨x, hx⟩).2
  have hf_injOn : Set.InjOn f (groundSet 60 : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    dsimp only [f] at hxy
    split_ifs at hxy
    exact congrArg Subtype.val (σ.injective (Subtype.ext hxy))
  have hf_surj : ∀ y ∈ groundSet 60, ∃ x ∈ groundSet 60, f x = y := by
    intro y hy
    refine ⟨(σ.symm ⟨y, hy⟩).1, (σ.symm ⟨y, hy⟩).2, ?_⟩
    simp only [f, (σ.symm ⟨y, hy⟩).2, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
  let A' : Finset ℕ := halfOne.image f
  let C' : Finset ℕ := halfTwo.image f
  have hU₁ : halfOne ⊆ groundSet 60 := halfOne_union_halfTwo ▸ Finset.subset_union_left
  have hU₂ : halfTwo ⊆ groundSet 60 := halfOne_union_halfTwo ▸ Finset.subset_union_right
  have hdisj : Disjoint A' C' := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, hx12⟩
    have hx_eq : x₁ = x₂ := hf_injOn (hU₁ hx₁) (hU₂ hx₂) hx12.symm
    subst hx_eq
    exact Finset.disjoint_left.mp disjoint_halfOne_halfTwo hx₁ hx₂
  have hAC : groundSet 60 = A' ∪ C' := by
    ext y
    simp only [A', C', Finset.mem_union, Finset.mem_image]
    constructor
    · intro hy
      rcases hf_surj y hy with ⟨x, hx, rfl⟩
      rw [← halfOne_union_halfTwo, Finset.mem_union] at hx
      rcases hx with hx1 | hx2
      · exact Or.inl ⟨x, hx1, rfl⟩
      · exact Or.inr ⟨x, hx2, rfl⟩
    · rintro (⟨x, hx1, rfl⟩ | ⟨x, hx2, rfl⟩)
      · exact hf_mem (hU₁ hx1)
      · exact hf_mem (hU₂ hx2)
  have himg_inj_one : Set.InjOn (Finset.image f) (pairFamOne : Set (Finset ℕ)) := by
    intro P hP Q hQ heq
    have hPU : P ⊆ groundSet 60 :=
      (biUnion_pairFamOne_eq ▸ Finset.subset_biUnion_of_mem id hP).trans hU₁
    have hQU : Q ⊆ groundSet 60 :=
      (biUnion_pairFamOne_eq ▸ Finset.subset_biUnion_of_mem id hQ).trans hU₁
    ext x
    constructor
    · intro hx
      have hfx : f x ∈ Q.image f := heq ▸ Finset.mem_image_of_mem f hx
      rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
      exact hf_injOn (hQU hy) (hPU hx) hfy ▸ hy
    · intro hx
      have hfx : f x ∈ P.image f := heq.symm ▸ Finset.mem_image_of_mem f hx
      rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
      exact hf_injOn (hPU hy) (hQU hx) hfy ▸ hy
  have himg_inj_two : Set.InjOn (Finset.image f) (pairFamTwo : Set (Finset ℕ)) := by
    intro P hP Q hQ heq
    have hPU : P ⊆ groundSet 60 :=
      (biUnion_pairFamTwo_eq ▸ Finset.subset_biUnion_of_mem id hP).trans hU₂
    have hQU : Q ⊆ groundSet 60 :=
      (biUnion_pairFamTwo_eq ▸ Finset.subset_biUnion_of_mem id hQ).trans hU₂
    ext x
    constructor
    · intro hx
      have hfx : f x ∈ Q.image f := heq ▸ Finset.mem_image_of_mem f hx
      rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
      exact hf_injOn (hQU hy) (hPU hx) hfy ▸ hy
    · intro hx
      have hfx : f x ∈ P.image f := heq.symm ▸ Finset.mem_image_of_mem f hx
      rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
      exact hf_injOn (hPU hy) (hQU hx) hfy ▸ hy
  have hP₁'_card : ∀ Q ∈ P₁', #Q = 2 := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
    have hPU : P ⊆ groundSet 60 :=
      (biUnion_pairFamOne_eq ▸ Finset.subset_biUnion_of_mem id hP).trans hU₁
    rw [Finset.card_image_of_injOn (hf_injOn.mono hPU), card_eq_two_of_mem_pairFamOne hP]
  have hP₂'_card : ∀ Q ∈ P₂', #Q = 2 := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨P, hP, rfl⟩
    have hPU : P ⊆ groundSet 60 :=
      (biUnion_pairFamTwo_eq ▸ Finset.subset_biUnion_of_mem id hP).trans hU₂
    rw [Finset.card_image_of_injOn (hf_injOn.mono hPU), card_eq_two_of_mem_pairFamTwo hP]
  have hpw₁ : (P₁' : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases Finset.mem_image.mp hQ₁ with ⟨P₁, hP₁, rfl⟩
    rcases Finset.mem_image.mp hQ₂ with ⟨P₂, hP₂, rfl⟩
    have hPne : P₁ ≠ P₂ := fun h ↦ hne (congrArg (Finset.image f) h)
    have hdisjP := pairwiseDisjoint_pairFamOne hP₁ hP₂ hPne
    have hP₁U : P₁ ⊆ groundSet 60 :=
      (biUnion_pairFamOne_eq ▸ Finset.subset_biUnion_of_mem id hP₁).trans hU₁
    have hP₂U : P₂ ⊆ groundSet 60 :=
      (biUnion_pairFamOne_eq ▸ Finset.subset_biUnion_of_mem id hP₂).trans hU₁
    change Disjoint (P₁.image f) (P₂.image f)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, hx12⟩
    have hxeq := hf_injOn (hP₂U hx₂) (hP₁U hx₁) hx12
    exact Finset.disjoint_left.mp hdisjP hx₁ (hxeq ▸ hx₂)
  have hpw₂ : (P₂' : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    rcases Finset.mem_image.mp hQ₁ with ⟨P₁, hP₁, rfl⟩
    rcases Finset.mem_image.mp hQ₂ with ⟨P₂, hP₂, rfl⟩
    have hPne : P₁ ≠ P₂ := fun h ↦ hne (congrArg (Finset.image f) h)
    have hdisjP := pairwiseDisjoint_pairFamTwo hP₁ hP₂ hPne
    have hP₁U : P₁ ⊆ groundSet 60 :=
      (biUnion_pairFamTwo_eq ▸ Finset.subset_biUnion_of_mem id hP₁).trans hU₂
    have hP₂U : P₂ ⊆ groundSet 60 :=
      (biUnion_pairFamTwo_eq ▸ Finset.subset_biUnion_of_mem id hP₂).trans hU₂
    change Disjoint (P₁.image f) (P₂.image f)
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    rcases Finset.mem_image.mp hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hy₂ with ⟨x₂, hx₂, hx12⟩
    have hxeq := hf_injOn (hP₂U hx₂) (hP₁U hx₁) hx12
    exact Finset.disjoint_left.mp hdisjP hx₁ (hxeq ▸ hx₂)
  have hcov₁ : P₁'.biUnion id = A' := by
    ext y
    simp only [P₁', A', Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨Q, ⟨P, hP, rfl⟩, hy⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, biUnion_pairFamOne_eq ▸ Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← biUnion_pairFamOne_eq, Finset.mem_biUnion] at hx
      rcases hx with ⟨P, hP, hxP⟩
      exact ⟨P.image f, ⟨P, hP, rfl⟩, Finset.mem_image_of_mem f hxP⟩
  have hcov₂ : P₂'.biUnion id = C' := by
    ext y
    simp only [P₂', C', Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨Q, ⟨P, hP, rfl⟩, hy⟩
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact ⟨x, biUnion_pairFamTwo_eq ▸ Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← biUnion_pairFamTwo_eq, Finset.mem_biUnion] at hx
      rcases hx with ⟨P, hP, hxP⟩
      exact ⟨P.image f, ⟨P, hP, rfl⟩, Finset.mem_image_of_mem f hxP⟩
  have hcardP₁' : #P₁' = 15 := by
    rw [Finset.card_image_of_injOn himg_inj_one, card_pairFamOne]
  have hcardP₂' : #P₂' = 15 := by
    rw [Finset.card_image_of_injOn himg_inj_two, card_pairFamTwo]
  have hmain := Finset.isInterCovering_pairTriples_union hdisj hAC hP₁'_card hpw₁ hcov₁
    (by omega) hP₂'_card hpw₂ hcov₂ (by omega)
  rw [hcardP₁', hcardP₂'] at hmain
  have hcardℬ' : #ℬ' = 910 := hmain.2.trans (by decide)
  exact ⟨hmain.1, hcardℬ'⟩

end TriosAndShuffle

end Papers.arxiv_2602_04867
