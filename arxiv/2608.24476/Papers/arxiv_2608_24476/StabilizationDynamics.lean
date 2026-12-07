module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.OneStepStabilization
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FinCases

/-!
# Stabilization Dynamics: Non-Classical $S_{n,2}$, Regions $(A, B, C)$, and Exact-Round Data

Formalization of Section 6 and Section 6.1 of `arXiv:2608.24476v2`:

1. **Non-classicality of $S_{\bullet,2}$** (`prop:S2_not_classical`): explicit witnesses
   $\rho = (2, 3, 0, 1) \notin S_{4,2}$ and $\pi = (3, 4, 1, 0, 2) \in S_{5,2}$ containing
   $\rho$ via positions `(0, 1, 3, 4)`, showing $\bigcup_{n \ge 0} S_{n,2}$ is not closed under
   classical permutation patterns.
2. **Nonlocal characterization of $S_{n,2}$** (`prop:Sn2` and Figure 2 `\label{fig:Sn2}`): region
   counts `regionA`, `regionB`, `regionC`, the decompositions $\Theta(\pi)_\ell = A + C$ and
   $\Theta(\pi)_r = B + C$ for $\ell < r$ with $\pi_r < \pi_\ell$, and the exact equivalence
   $\pi \notin S_{n,2} \iff \exists \ell < r,\; A \ge B \ge 1$.
3. **Exact-round stabilization data** (Section 6.1 and Table 1 `\label{tabl:stabilization_time}`):
   stabilization time `permStabTime` ($T_n$), exact-round counts `exactRoundCount` ($E_{n,k}$),
   distribution `probPermStabTime`, expectation identity `expectedPermStabTime_eq_sum`, and
   verified rows of Table 1 for `n = 1, 2, 3, 4`.

## Source correspondence

- `v1.tex`, Section 6 and Section 6.1:
  - `\label{prop:S2_not_classical}`:
    `Papers.arxiv_2608_24476.witnessPermFive`,
    `Papers.arxiv_2608_24476.perm3412_not_mem_permStabilizeSet_two`,
    `Papers.arxiv_2608_24476.witnessPermFive_mem_permStabilizeSet_two`,
    `Papers.arxiv_2608_24476.witnessPermFive_contains_perm3412`,
    `Papers.arxiv_2608_24476.permStabilizeSet_two_not_classical`.
  - `\label{prop:Sn2}` and Figure 2:
    `Papers.arxiv_2608_24476.regionA`,
    `Papers.arxiv_2608_24476.regionB`,
    `Papers.arxiv_2608_24476.regionC`,
    `Papers.arxiv_2608_24476.val_lehmerTheta_left_eq_regionA_add_regionC`,
    `Papers.arxiv_2608_24476.val_lehmerTheta_right_eq_regionB_add_regionC`,
    `Papers.arxiv_2608_24476.not_mem_permStabilizeSet_two_iff`,
    `Papers.arxiv_2608_24476.mem_permStabilizeSet_two_iff`.
  - Section 6.1 and `\label{tabl:stabilization_time}`:
    `Papers.arxiv_2608_24476.permStabTime`,
    `Papers.arxiv_2608_24476.permStabTime_le_iff`,
    `Papers.arxiv_2608_24476.permStabTime_le_sub_one`,
    `Papers.arxiv_2608_24476.permStabTime_eq_zero_iff`,
    `Papers.arxiv_2608_24476.exists_permStabTime_eq_sub_one`,
    `Papers.arxiv_2608_24476.exactRoundCount`,
    `Papers.arxiv_2608_24476.exactRoundCount_zero`,
    `Papers.arxiv_2608_24476.exactRoundCount_eq_sdiff`,
    `Papers.arxiv_2608_24476.exactRoundCount_one`,
    `Papers.arxiv_2608_24476.exactRoundCount_eq_zero_of_le`,
    `Papers.arxiv_2608_24476.exactRoundCount_sub_one_pos`,
    `Papers.arxiv_2608_24476.sum_exactRoundCount`,
    `Papers.arxiv_2608_24476.probPermStabTime`,
    `Papers.arxiv_2608_24476.expectedPermStabTime`,
    `Papers.arxiv_2608_24476.sum_probPermStabTime_eq_one`,
    `Papers.arxiv_2608_24476.expectedPermStabTime_eq_sum`,
    `Papers.arxiv_2608_24476.table_exactRoundCount_one`,
    `Papers.arxiv_2608_24476.table_exactRoundCount_two`,
    `Papers.arxiv_2608_24476.table_exactRoundCount_three`,
    `Papers.arxiv_2608_24476.table_exactRoundCount_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476

open Finset
open Combinatorics
open Combinatorics.InversionSequence

section NonClassicalLevelTwo

/-- The witness permutation `π = (3, 4, 1, 0, 2) ∈ S_5` (`(4, 5, 2, 1, 3)` in `1`-based
notation) used in `prop:S2_not_classical`. -/
def witnessPermFive : Equiv.Perm (Fin 5) :=
  ⟨![3, 4, 1, 0, 2], ![3, 2, 4, 0, 1],
    fun i ↦ by fin_cases i <;> rfl,
    fun i ↦ by fin_cases i <;> rfl⟩

theorem witnessPermFive_def :
    witnessPermFive =
      ⟨![3, 4, 1, 0, 2], ![3, 2, 4, 0, 1],
        fun i ↦ by fin_cases i <;> rfl,
        fun i ↦ by fin_cases i <;> rfl⟩ := by rfl

@[simp, grind =]
theorem witnessPermFive_apply (i : Fin 5) :
    witnessPermFive i = ![3, 4, 1, 0, 2] i := by rfl

/-- Orbit computation and non-membership in `S_{4,2}` for `ρ = (2, 3, 0, 1)`. -/
theorem perm3412_not_mem_permStabilizeSet_two :
    let ρ : Equiv.Perm (Fin 4) := PatternPerm.perm3412.perm
    lehmerTheta ρ = ofBound ![0, 1, 0, 1] (fun i ↦ by fin_cases i <;> decide) ∧
      invSeqTheta (lehmerTheta ρ) =
        ofBound ![0, 1, 0, 2] (fun i ↦ by fin_cases i <;> decide) ∧
      invSeqTheta^[2] (lehmerTheta ρ) =
        ofBound ![0, 1, 0, 3] (fun i ↦ by fin_cases i <;> decide) ∧
      invSeqTheta (lehmerTheta ρ) ≠ invSeqTheta^[2] (lehmerTheta ρ) ∧
      ρ ∉ permStabilizeSet 4 2 := by
  intro ρ
  have h1 : lehmerTheta ρ = ofBound ![0, 1, 0, 1] (fun i ↦ by fin_cases i <;> decide) := by
    ext i; fin_cases i <;> decide
  have h2 : invSeqTheta (lehmerTheta ρ) =
      ofBound ![0, 1, 0, 2] (fun i ↦ by fin_cases i <;> decide) := by
    ext i; fin_cases i <;> decide
  have h3 : invSeqTheta^[2] (lehmerTheta ρ) =
      ofBound ![0, 1, 0, 3] (fun i ↦ by fin_cases i <;> decide) := by
    ext i; fin_cases i <;> decide
  have hne : invSeqTheta (lehmerTheta ρ) ≠ invSeqTheta^[2] (lehmerTheta ρ) := by
    rw [h2, h3]
    intro heq
    have hval := congrArg (fun τ : InversionSequence 4 ↦ (τ 3 : ℕ)) heq
    revert hval
    decide
  have hnot : ρ ∉ permStabilizeSet 4 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, mem_permStabilizeSet_succ_iff, mem_invSeqStabilizeSet,
      Function.iterate_one, mem_invSeqFixedPoints]
    intro hfix
    apply hne
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, hfix]
  exact ⟨h1, h2, h3, hne, hnot⟩

/-- Orbit computation and membership in `S_{5,2}` for `π = (3, 4, 1, 0, 2)`. -/
theorem witnessPermFive_mem_permStabilizeSet_two :
    lehmerTheta witnessPermFive =
        ofBound ![0, 1, 0, 0, 2] (fun i ↦ by fin_cases i <;> decide) ∧
      invSeqTheta (lehmerTheta witnessPermFive) =
        ofBound ![0, 1, 0, 0, 4] (fun i ↦ by fin_cases i <;> decide) ∧
      witnessPermFive ∈ permStabilizeSet 5 2 := by
  have h1 : lehmerTheta witnessPermFive =
      ofBound ![0, 1, 0, 0, 2] (fun i ↦ by fin_cases i <;> decide) := by
    ext i; fin_cases i <;> decide
  have h2 : invSeqTheta (lehmerTheta witnessPermFive) =
      ofBound ![0, 1, 0, 0, 4] (fun i ↦ by fin_cases i <;> decide) := by
    ext i; fin_cases i <;> decide
  have hmem : witnessPermFive ∈ permStabilizeSet 5 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, mem_permStabilizeSet_succ_iff, mem_invSeqStabilizeSet,
      Function.iterate_one, mem_invSeqFixedPoints]
    ext i
    fin_cases i <;> decide
  exact ⟨h1, h2, hmem⟩

/-- `witnessPermFive` contains `PatternPerm.perm3412` via positions `(0, 1, 3, 4)`. -/
theorem witnessPermFive_contains_perm3412 :
    witnessPermFive.ContainsPattern PatternPerm.perm3412 := by
  rw [Equiv.Perm.containsPattern_iff_exists_orderEmbedding]
  let e : Fin 4 ↪o Fin 5 :=
    OrderEmbedding.ofStrictMono ![0, 1, 3, 4]
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
  refine ⟨e, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> decide

/-- `prop:S2_not_classical`: the union `⋃ n ≥ 0, S_{n,2}` is not closed under classical
permutation patterns. -/
theorem permStabilizeSet_two_not_classical :
    ∃ (n m : ℕ) (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)),
      π ∈ permStabilizeSet n 2 ∧
        (∃ hn : 0 < m, π.ContainsPattern (PatternPerm.ofPerm hn ρ)) ∧
        ρ ∉ permStabilizeSet m 2 := by
  refine ⟨5, 4, witnessPermFive, PatternPerm.perm3412.perm,
    witnessPermFive_mem_permStabilizeSet_two.2.2, ⟨by decide, ?_⟩,
    perm3412_not_mem_permStabilizeSet_two.2.2.2.2⟩
  have heq :
      PatternPerm.ofPerm (by decide : 0 < 4) PatternPerm.perm3412.perm = PatternPerm.perm3412 :=
    PatternPerm.ext_iff.mpr ⟨rfl, fun _ ↦ rfl⟩
  rw [heq]
  exact witnessPermFive_contains_perm3412

end NonClassicalLevelTwo

section LevelTwoCharacterization

/-- Count `A = #{i < l | π r < π i ∧ π i < π l}` in Figure 2 (`fig:Sn2`). -/
def regionA {n : ℕ} (π : Equiv.Perm (Fin n)) (l r : Fin n) : ℕ :=
  #{i : Fin n | i < l ∧ π r < π i ∧ π i < π l}

/-- Count `B = #{m | l < m ∧ m < r ∧ π m < π r}` in Figure 2 (`fig:Sn2`). -/
def regionB {n : ℕ} (π : Equiv.Perm (Fin n)) (l r : Fin n) : ℕ :=
  #{m : Fin n | l < m ∧ m < r ∧ π m < π r}

/-- Count `C = #{i < l | π i < π r}` in Figure 2 (`fig:Sn2`). -/
def regionC {n : ℕ} (π : Equiv.Perm (Fin n)) (l r : Fin n) : ℕ :=
  #{i : Fin n | i < l ∧ π i < π r}

theorem regionA_def {n : ℕ} :
    (@regionA n) = fun π l r ↦ #{i : Fin n | i < l ∧ π r < π i ∧ π i < π l} := by rfl

theorem regionB_def {n : ℕ} :
    (@regionB n) = fun π l r ↦ #{m : Fin n | l < m ∧ m < r ∧ π m < π r} := by rfl

theorem regionC_def {n : ℕ} :
    (@regionC n) = fun π l r ↦ #{i : Fin n | i < l ∧ π i < π r} := by rfl

@[simp, grind =]
theorem regionA_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (l r : Fin n) :
    regionA π l r = #{i : Fin n | i < l ∧ π r < π i ∧ π i < π l} := by rfl

@[simp, grind =]
theorem regionB_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (l r : Fin n) :
    regionB π l r = #{m : Fin n | l < m ∧ m < r ∧ π m < π r} := by rfl

@[simp, grind =]
theorem regionC_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (l r : Fin n) :
    regionC π l r = #{i : Fin n | i < l ∧ π i < π r} := by rfl

/-- Figure 2 (`fig:Sn2`) left-index decomposition: for `l < r` and `π r < π l`,
`(lehmerTheta π l : ℕ) = regionA π l r + regionC π l r`. -/
theorem val_lehmerTheta_left_eq_regionA_add_regionC {n : ℕ} (π : Equiv.Perm (Fin n))
    {l r : Fin n} (hlr : l < r) (hπ : π r < π l) :
    (lehmerTheta π l : ℕ) = regionA π l r + regionC π l r := by
  rw [val_lehmerTheta, regionA_apply, regionC_apply]
  let S := Finset.univ.filter fun i : Fin n ↦ i < l ∧ π i < π l
  let SA := Finset.univ.filter fun i : Fin n ↦ i < l ∧ π r < π i ∧ π i < π l
  let SC := Finset.univ.filter fun i : Fin n ↦ i < l ∧ π i < π r
  change S.card = SA.card + SC.card
  have hunion : S = SA ∪ SC := by
    ext i
    simp only [S, SA, SC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hil, hiπ⟩
      rcases lt_trichotomy (π i) (π r) with hlt | heq | hgt
      · exact Or.inr ⟨hil, hlt⟩
      · exact absurd (π.injective heq) (hil.trans hlr).ne
      · exact Or.inl ⟨hil, hgt, hiπ⟩
    · rintro (⟨hil, _, hiπ⟩ | ⟨hil, hir⟩)
      · exact ⟨hil, hiπ⟩
      · exact ⟨hil, hir.trans hπ⟩
  have hdisj : Disjoint SA SC := by
    rw [Finset.disjoint_left]
    intro i hiA hiC
    simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
    simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and] at hiC
    exact absurd (hiC.2.trans hiA.2.1) (lt_irrefl _)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Figure 2 (`fig:Sn2`) right-index decomposition: for `l < r` and `π r < π l`,
`(lehmerTheta π r : ℕ) = regionB π l r + regionC π l r`. -/
theorem val_lehmerTheta_right_eq_regionB_add_regionC {n : ℕ} (π : Equiv.Perm (Fin n))
    {l r : Fin n} (hlr : l < r) (hπ : π r < π l) :
    (lehmerTheta π r : ℕ) = regionB π l r + regionC π l r := by
  rw [val_lehmerTheta, regionB_apply, regionC_apply]
  let S := Finset.univ.filter fun i : Fin n ↦ i < r ∧ π i < π r
  let SB := Finset.univ.filter fun m : Fin n ↦ l < m ∧ m < r ∧ π m < π r
  let SC := Finset.univ.filter fun i : Fin n ↦ i < l ∧ π i < π r
  change S.card = SB.card + SC.card
  have hunion : S = SB ∪ SC := by
    ext i
    simp only [S, SB, SC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hir, hiπ⟩
      rcases lt_trichotomy i l with hil | rfl | hli
      · exact Or.inr ⟨hil, hiπ⟩
      · exact absurd (hπ.trans hiπ) (lt_irrefl _)
      · exact Or.inl ⟨hli, hir, hiπ⟩
    · rintro (⟨_, hir, hiπ⟩ | ⟨hil, hiπ⟩)
      · exact ⟨hir, hiπ⟩
      · exact ⟨hil.trans hlr, hiπ⟩
  have hdisj : Disjoint SB SC := by
    rw [Finset.disjoint_left]
    intro i hiB hiC
    simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and] at hiB
    simp only [SC, Finset.mem_filter, Finset.mem_univ, true_and] at hiC
    exact absurd (hiC.1.trans hiB.1) (lt_irrefl _)
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- `prop:Sn2`: `π ∉ S_{n,2}` if and only if there exist `l < r` such that
`regionA π l r ≥ regionB π l r ≥ 1`. -/
theorem not_mem_permStabilizeSet_two_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∉ permStabilizeSet n 2 ↔
      ∃ l r : Fin n, l < r ∧ regionB π l r ≤ regionA π l r ∧ 1 ≤ regionB π l r := by
  have hiff : π ∈ permStabilizeSet n 2 ↔
      ∀ l q r : Fin n, l < q → q < r →
        ¬ ((lehmerTheta π q : ℕ) < (lehmerTheta π r : ℕ) ∧
          (lehmerTheta π r : ℕ) ≤ (lehmerTheta π l : ℕ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, mem_permStabilizeSet_succ_iff,
      mem_invSeqStabilizeSet_one_iff, avoids101_and_avoids201_iff]
  rw [hiff]
  push Not
  constructor
  · rintro ⟨l, q, r, hlq, hqr, hqr_val, hrl⟩
    have hlr : l < r := hlq.trans hqr
    have hπ : π r < π l := by
      rcases lt_trichotomy (π l) (π r) with hlt | heq | hgt
      · have hθ := lehmerTheta_lt_of_lt hlr hlt
        omega
      · exact absurd (π.injective heq) hlr.ne
      · exact hgt
    have hL := val_lehmerTheta_left_eq_regionA_add_regionC π hlr hπ
    have hR := val_lehmerTheta_right_eq_regionB_add_regionC π hlr hπ
    have hBA : regionB π l r ≤ regionA π l r := by omega
    refine ⟨l, r, hlr, hBA, ?_⟩
    rcases lt_trichotomy (π q) (π r) with hqπ | hqeq | hqgt
    · rw [regionB_apply]
      exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlq, hqr, hqπ⟩⟩
    · exact absurd (π.injective hqeq) hqr.ne
    · have hex : ∃ m : Fin n, m < r ∧ π m < π r ∧ ¬ m < q := by
        by_contra hnone
        push Not at hnone
        have hsub : (Finset.univ.filter fun i : Fin n ↦ i < r ∧ π i < π r) ⊆
            Finset.univ.filter fun i : Fin n ↦ i < q ∧ π i < π q := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨hnone i hi.1 hi.2, hi.2.trans hqgt⟩
        have hle := Finset.card_le_card hsub
        rw [← val_lehmerTheta π r, ← val_lehmerTheta π q] at hle
        omega
      obtain ⟨m, hmr, hmπ, hnq⟩ := hex
      have hqm : q < m := by
        rcases eq_or_lt_of_le (not_lt.mp hnq) with rfl | hlt
        · exact absurd (hqgt.trans hmπ) (lt_irrefl _)
        · exact hlt
      rw [regionB_apply]
      exact Finset.card_pos.mpr
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlq.trans hqm, hmr, hmπ⟩⟩
  · rintro ⟨l, r, hlr, hBA, hB1⟩
    have hBpos : 0 < regionB π l r := hB1
    rw [regionB_apply, Finset.card_pos] at hBpos
    obtain ⟨m, hm⟩ := hBpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨hlm, hmr, hmπ⟩
    have hApos : 0 < regionA π l r := hB1.trans hBA
    rw [regionA_apply, Finset.card_pos] at hApos
    obtain ⟨i, hi⟩ := hApos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hπ : π r < π l := hi.2.1.trans hi.2.2
    have hL := val_lehmerTheta_left_eq_regionA_add_regionC π hlr hπ
    have hR := val_lehmerTheta_right_eq_regionB_add_regionC π hlr hπ
    have hrl : (lehmerTheta π r : ℕ) ≤ (lehmerTheta π l : ℕ) := by omega
    have hmr_val : (lehmerTheta π m : ℕ) < (lehmerTheta π r : ℕ) :=
      lehmerTheta_lt_of_lt hmr hmπ
    exact ⟨l, m, r, hlm, hmr, hmr_val, hrl⟩

/-- Positive form of `prop:Sn2`: `π ∈ S_{n,2}` if and only if every `l < r` with
`1 ≤ regionB π l r` satisfies `regionA π l r < regionB π l r`. -/
theorem mem_permStabilizeSet_two_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ permStabilizeSet n 2 ↔
      ∀ l r : Fin n, l < r → 1 ≤ regionB π l r → regionA π l r < regionB π l r := by
  rw [← not_iff_not, not_mem_permStabilizeSet_two_iff]
  push Not
  exact ⟨fun ⟨l, r, hlr, hBA, hB1⟩ ↦ ⟨l, r, hlr, hB1, hBA⟩,
    fun ⟨l, r, hlr, hB1, hBA⟩ ↦ ⟨l, r, hlr, hBA, hB1⟩⟩

end LevelTwoCharacterization

section ExactRoundData

/-- Every permutation `π : Equiv.Perm (Fin n)` stabilizes at some step `k ≤ n`. -/
theorem permStabTime_nonempty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ((Finset.range (n + 1)).filter fun k ↦ π ∈ permStabilizeSet n k).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_one), ?_⟩⟩
    rw [permStabilizeSet_zero, Finset.mem_singleton]
    exact Subsingleton.elim π 1
  · refine ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    rw [permStabilizeSet_eq_univ_of_one_le hn le_rfl]
    exact Finset.mem_univ π

/-- Stabilization time $T_n(\pi) = \min\{k \ge 0 : \Theta^k(\pi) \in FP_n\}$ for
`π : Equiv.Perm (Fin n)`. -/
def permStabTime {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.range (n + 1)).filter fun k ↦ π ∈ permStabilizeSet n k).min'
    (permStabTime_nonempty π)

theorem permStabTime_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permStabTime π =
      ((Finset.range (n + 1)).filter fun k ↦ π ∈ permStabilizeSet n k).min'
        (permStabTime_nonempty π) := by rfl

theorem permStabTime_mem {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π ∈ permStabilizeSet n (permStabTime π) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (permStabTime_nonempty π))).2

theorem permStabTime_le_n {n : ℕ} (π : Equiv.Perm (Fin n)) : permStabTime π ≤ n :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp
    (Finset.mem_filter.mp (Finset.min'_mem _ (permStabTime_nonempty π))).1)

/-- Characterization `T_n(π) ≤ k ↔ π ∈ S_{n,k}`. -/
theorem permStabTime_le_iff {n k : ℕ} (π : Equiv.Perm (Fin n)) :
    permStabTime π ≤ k ↔ π ∈ permStabilizeSet n k := by
  constructor
  · intro hle
    exact permStabilizeSet_subset_of_le hle (permStabTime_mem π)
  · intro hmem
    by_cases hk : k ≤ n
    · exact Finset.min'_le _ k (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hmem⟩)
    · exact (permStabTime_le_n π).trans (Nat.le_of_not_ge hk)

/-- Universal upper bound `T_n(π) ≤ n - 1` for every `n ≥ 1`. -/
theorem permStabTime_le_sub_one {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    permStabTime π ≤ n - 1 := by
  rw [permStabTime_le_iff, permStabilizeSet_eq_univ_of_one_le hn le_rfl]
  exact Finset.mem_univ π

/-- Strict upper bound `T_n(π) < n` for every `n ≥ 1`. -/
theorem permStabTime_lt {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    permStabTime π < n :=
  (permStabTime_le_sub_one hn π).trans_lt (Nat.sub_lt hn Nat.zero_lt_one)

/-- `T_n(π) = 0` if and only if `π = 1`. -/
theorem permStabTime_eq_zero_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permStabTime π = 0 ↔ π = 1 := by
  rw [← Nat.le_zero, permStabTime_le_iff, mem_permStabilizeSet_zero_iff]

/-- Sharpness of `T_n ≤ n - 1`: for every `n ≥ 2`, there exists `π ∈ S_n` with
`T_n(π) = n - 1`. -/
theorem exists_permStabTime_eq_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ∃ π : Equiv.Perm (Fin n), permStabTime π = n - 1 := by
  have hne : permStabilizeSet n (n - 2) ≠ Finset.univ := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · intro hEq
      have hcard := congrArg Finset.card hEq
      rw [permStabilizeSet_zero, Finset.card_singleton, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin] at hcard
      revert hcard
      decide
    · exact permStabilizeSet_sub_two_ne_univ hn3
  have hex : ∃ π : Equiv.Perm (Fin n), π ∉ permStabilizeSet n (n - 2) := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨π, hπ⟩ := hex
  rw [← permStabTime_le_iff] at hπ
  have hle := permStabTime_le_sub_one (by omega : 1 ≤ n) π
  exact ⟨π, by omega⟩

/-- Exact-round count $E_{n,k} = \#\{\pi \in S_n : T_n(\pi) = k\}$. -/
def exactRoundCount (n k : ℕ) : ℕ :=
  #{π : Equiv.Perm (Fin n) | permStabTime π = k}

theorem exactRoundCount_def (n k : ℕ) :
    exactRoundCount n k = #{π : Equiv.Perm (Fin n) | permStabTime π = k} := by rfl

/-- First column of Table 1: `E_{n,0} = 1` for every `n ≥ 0`. -/
theorem exactRoundCount_zero (n : ℕ) : exactRoundCount n 0 = 1 := by
  rw [exactRoundCount_def]
  have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ permStabTime π = 0) = {1} := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      permStabTime_eq_zero_iff]
  rw [hset, Finset.card_singleton]

/-- Set-difference formula `E_{n,k} = |S_{n,k} \ S_{n,k-1}|` for `k ≥ 1`. -/
theorem exactRoundCount_eq_sdiff {n k : ℕ} (hk : 1 ≤ k) :
    exactRoundCount n k = (permStabilizeSet n k \ permStabilizeSet n (k - 1)).card := by
  rw [exactRoundCount_def]
  congr 1
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    ← permStabTime_le_iff]
  omega

/-- Second column of Table 1: `E_{n,1} = C_n - 1` for every `n ≥ 0`. -/
theorem exactRoundCount_one (n : ℕ) : exactRoundCount n 1 = catalan n - 1 := by
  rw [exactRoundCount_eq_sdiff le_rfl, Nat.sub_self,
    Finset.card_sdiff_of_subset (permStabilizeSet_subset_succ n 0),
    card_permStabilizeSet_one, permStabilizeSet_zero, Finset.card_singleton]

/-- Vanishing beyond the worst-case bound: `E_{n,k} = 0` for `k ≥ n ≥ 1`. -/
theorem exactRoundCount_eq_zero_of_le {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    exactRoundCount n k = 0 := by
  rw [exactRoundCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _ h
  have := permStabTime_lt hn π
  omega

/-- Final nonzero column of Table 1: `1 ≤ E_{n, n - 1}` for every `n ≥ 2`. -/
theorem exactRoundCount_sub_one_pos {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ exactRoundCount n (n - 1) := by
  obtain ⟨π, hπ⟩ := exists_permStabTime_eq_sub_one hn
  rw [exactRoundCount_def]
  exact Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hπ⟩⟩

/-- Row sum identity: `∑ k ∈ range n, E_{n,k} = n!` for every `n ≥ 1`. -/
theorem sum_exactRoundCount {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, exactRoundCount n k = Nat.factorial n := by
  simp_rw [exactRoundCount_def]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  have huniv : (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
      permStabTime π ∈ Finset.range n) = Finset.univ := by
    ext π
    simp [permStabTime_lt hn π]
  rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Probability $\mathbb{P}(T_n = k) = E_{n,k} / n!$ for a uniformly random permutation
in `S_n`. -/
def probPermStabTime (n k : ℕ) : ℚ :=
  (exactRoundCount n k : ℚ) / (Nat.factorial n : ℚ)

theorem probPermStabTime_def (n k : ℕ) :
    probPermStabTime n k = (exactRoundCount n k : ℚ) / (Nat.factorial n : ℚ) := by rfl

/-- Expected stabilization time $\mathbb{E}[T_n] = \frac{1}{n!} \sum_{\pi \in S_n} T_n(\pi)$. -/
def expectedPermStabTime (n : ℕ) : ℚ :=
  (∑ π : Equiv.Perm (Fin n), (permStabTime π : ℚ)) / (Nat.factorial n : ℚ)

theorem expectedPermStabTime_def (n : ℕ) :
    expectedPermStabTime n =
      (∑ π : Equiv.Perm (Fin n), (permStabTime π : ℚ)) / (Nat.factorial n : ℚ) := by rfl

/-- Total probability identity: `∑ k ∈ range n, P(T_n = k) = 1` for every `n ≥ 1`. -/
theorem sum_probPermStabTime_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, probPermStabTime n k = 1 := by
  simp_rw [probPermStabTime_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_exactRoundCount hn]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Expected-value formula `E[T_n] = (∑ k ∈ range n, k * E_{n,k}) / n!` for `n ≥ 1`. -/
theorem expectedPermStabTime_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    expectedPermStabTime n =
      (∑ k ∈ Finset.range n, (k : ℚ) * (exactRoundCount n k : ℚ)) / (Nat.factorial n : ℚ) := by
  rw [expectedPermStabTime_def]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun (π : Equiv.Perm (Fin n)) _ ↦ Finset.mem_range.mpr (permStabTime_lt hn π))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum :
      (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ permStabTime π = k),
        (permStabTime π : ℚ)) =
      ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ permStabTime π = k),
        (k : ℚ) := by
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [(Finset.mem_filter.mp hπ).2]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_comm, exactRoundCount_def]

/-- Table 1 (`tabl:stabilization_time`), row `n = 1`: `E_{1,0} = 1`. -/
theorem table_exactRoundCount_one : exactRoundCount 1 0 = 1 :=
  exactRoundCount_zero 1

/-- Table 1 (`tabl:stabilization_time`), row `n = 2`: `E_{2,0} = 1, E_{2,1} = 1`. -/
theorem table_exactRoundCount_two :
    exactRoundCount 2 0 = 1 ∧ exactRoundCount 2 1 = 1 := by
  refine ⟨exactRoundCount_zero 2, ?_⟩
  rw [exactRoundCount_one, catalan_eq_centralBinom_div]
  decide

/-- Table 1 (`tabl:stabilization_time`), row `n = 3`: `E_{3,0} = 1, E_{3,1} = 4, E_{3,2} = 1`. -/
theorem table_exactRoundCount_three :
    exactRoundCount 3 0 = 1 ∧ exactRoundCount 3 1 = 4 ∧ exactRoundCount 3 2 = 1 := by
  have h0 : exactRoundCount 3 0 = 1 := exactRoundCount_zero 3
  have h1 : exactRoundCount 3 1 = 4 := by
    rw [exactRoundCount_one, catalan_eq_centralBinom_div]
    decide
  have hsum := sum_exactRoundCount (n := 3) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hfact : Nat.factorial 3 = 6 := by decide
  omega

private lemma invSeqStabilizeSet_four_one_eq_erase :
    invSeqStabilizeSet 4 1 = Finset.univ.erase (extremalInvSeq 4) := by
  ext σ
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, mem_invSeqStabilizeSet_one_iff,
    avoids101_and_avoids201_iff]
  constructor
  · intro hall heq
    subst heq
    refine hall 1 2 3 (by decide) (by decide) ⟨?_, ?_⟩ <;> simp [val_extremalInvSeq]
  · intro hne a b c hab hbc ⟨hbc_lt, hca_le⟩
    apply hne
    have h0 := val_le_coe σ 0
    have h1 := val_le_coe σ 1
    have h2 := val_le_coe σ 2
    have h3 := val_le_coe σ 3
    have hab' : a.1 < b.1 := hab
    have hbc' : b.1 < c.1 := hbc
    have hvals : (σ 0 : ℕ) = 0 ∧ (σ 1 : ℕ) = 1 ∧ (σ 2 : ℕ) = 0 ∧ (σ 3 : ℕ) = 1 := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp_all only [Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two] <;> omega
    ext i
    fin_cases i <;> simp [val_extremalInvSeq, hvals.2.1, hvals.2.2.1, hvals.2.2.2]

/-- Table 1 (`tabl:stabilization_time`), row `n = 4`:
`E_{4,0} = 1, E_{4,1} = 13, E_{4,2} = 9, E_{4,3} = 1`. -/
theorem table_exactRoundCount_four :
    exactRoundCount 4 0 = 1 ∧ exactRoundCount 4 1 = 13 ∧
      exactRoundCount 4 2 = 9 ∧ exactRoundCount 4 3 = 1 := by
  have h0 : exactRoundCount 4 0 = 1 := exactRoundCount_zero 4
  have h1 : exactRoundCount 4 1 = 13 := by
    rw [exactRoundCount_one, catalan_eq_centralBinom_div]
    decide
  have hcard1 : (permStabilizeSet 4 1).card = 14 := by
    rw [card_permStabilizeSet_one, catalan_eq_centralBinom_div]
    decide
  have hcard2 : (permStabilizeSet 4 2).card = 23 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, card_permStabilizeSet_succ,
      invSeqStabilizeSet_four_one_eq_erase]
    have hmem : extremalInvSeq 4 ∈ (Finset.univ : Finset (InversionSequence 4)) :=
      Finset.mem_univ _
    rw [Finset.card_erase_of_mem hmem, Finset.card_univ, InversionSequence.card]
    decide
  have h2 : exactRoundCount 4 2 = 9 := by
    rw [exactRoundCount_eq_sdiff (by decide),
      Finset.card_sdiff_of_subset (permStabilizeSet_subset_succ 4 1), hcard2, hcard1]
  have hsum := sum_exactRoundCount (n := 4) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hsum
  have hfact : Nat.factorial 4 = 24 := by decide
  omega

end ExactRoundData

end Papers.arxiv_2608_24476
