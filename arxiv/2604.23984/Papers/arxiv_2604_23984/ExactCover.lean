module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Koshkarov, Nadia Tahiri,
   "Polynomial-time completion of phylogenetic tree sets", arXiv:2604.23984,
   https://arxiv.org/abs/2604.23984. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.WithBot

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.CourseOfValues
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import PaperLib.Computability.ParameterizedComplexity.PromiseFPT

/-!
# Parameterized Complexity of `(k, δ)`-Exact Cover

This module formalizes Section 4.1 (`submission.tex:419-475`) of Koshkarov and Tahiri,
*Polynomial-time completion of phylogenetic tree sets* (`arXiv:2604.23984`): the `(k, δ)`-Exact
Cover decision problem arising from optimal subtree selection, its NP-completeness even for
`δ = 3` (Lemma 3), the size-bound rejection rule `|U| > kδ` (Proposition 1), the subset dynamic
programming algorithm with work bound `O(2^(kδ) · |ℱ| · |U|)`, and formal Turing-machine
fixed-parameter tractability in both `k * δ` and `k + δ` (Theorem 5).

## Main definitions

* `Papers.arxiv_2604_23984.IsExactCoverFamily`, `HasExactCover`, `maxSubsetCard`:
  abstract `(k, δ)`-Exact Cover on finite sets (`Finset α`).
* `Papers.arxiv_2604_23984.exactCoverDP`, `exactCoverDPWork`: subset dynamic programming
  recurrence and exact operation-count bound.
* `Papers.arxiv_2604_23984.maxSetLen`, `ExactCoverLang`, `ExactCoverDelta3Lang`:
  encoded decision problems on `Cslib.Complexity.SetSystem × ℕ`.
* `Papers.arxiv_2604_23984.x3cToExactCover`: polynomial-time many-one reduction from 3-Exact
  Cover (`Cslib.Complexity.ThreeExactCover`) into `δ = 3` instances.
* `Papers.arxiv_2604_23984.paramKDelta`, `paramKPlusDelta`, `exactCoverDecidePad`:
  parameterizations and unary-padded bottom-up bitmask DP decider.

## Main results

* `Papers.arxiv_2604_23984.proposition_size_bound_rejection`: Proposition 1 (`|U| > kδ` implies
  no exact cover of size at most `k`).
* `Papers.arxiv_2604_23984.exactCoverDP_le_iff`, `exactCoverDPWork_le`: correctness and
  `2^(kδ) · |ℱ| · |U|` work bound for the subset DP (Theorem 5, combinatorial part).
* `Papers.arxiv_2604_23984.lemma_exact_cover_npComplete`,
  `Papers.arxiv_2604_23984.lemma_exact_cover_delta3_npComplete`: Lemma 3 (`(k, δ)`-Exact Cover
  is NP-complete, even for `δ = 3`).
* `Papers.arxiv_2604_23984.theorem_exact_cover_mem_FPT`,
  `Papers.arxiv_2604_23984.theorem_exact_cover_mem_FPT_combined`: Theorem 5 (membership in
  `Cslib.Complexity.FPT` parameterized by `k * δ` and by `k + δ`).
-/

public section

namespace Papers.arxiv_2604_23984

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Abstract `(k, δ)`-Exact Cover on Finite Sets -/

section AbstractExactCover

variable {α : Type*}

/-- The maximum subset size `δ = max_{F ∈ ℱ} |F|` (with `0` for an empty family). -/
def maxSubsetCard (ℱ : Finset (Finset α)) : ℕ :=
  ℱ.sup Finset.card

theorem card_le_maxSubsetCard {ℱ : Finset (Finset α)} {F : Finset α} (hF : F ∈ ℱ) :
    F.card ≤ maxSubsetCard ℱ :=
  Finset.le_sup (f := Finset.card) hF

/-- Operation count of the exact-cover DP with the size-bound rejection pre-check:
`|U| + |ℱ|` when `|U| > k · δ`, and `2^|U| · |ℱ| · |U|` otherwise. -/
def exactCoverDPWork (U : Finset α) (ℱ : Finset (Finset α)) (k : ℕ) : ℕ :=
  if k * maxSubsetCard ℱ < U.card then U.card + ℱ.card
  else 2 ^ U.card * ℱ.card * U.card

theorem exactCoverDPWork_of_gt {U : Finset α} {ℱ : Finset (Finset α)} {k : ℕ}
    (hgt : k * maxSubsetCard ℱ < U.card) :
    exactCoverDPWork U ℱ k = U.card + ℱ.card := by
  simp [exactCoverDPWork, hgt]

/-- **Work bound for subset DP.** When `|U| ≤ k · δ`, the DP work count is bounded by
`2^(k · δ) · |ℱ| · |U|`. -/
theorem exactCoverDPWork_le {U : Finset α} {ℱ : Finset (Finset α)} {k : ℕ}
    (hle : U.card ≤ k * maxSubsetCard ℱ) :
    exactCoverDPWork U ℱ k ≤ 2 ^ (k * maxSubsetCard ℱ) * ℱ.card * U.card := by
  simp only [exactCoverDPWork, Nat.not_lt.mpr hle, ↓reduceIte]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hle))

variable [DecidableEq α]

/-- A subfamily `𝒞 ⊆ ℱ` is an exact cover of `U` when its sets are pairwise disjoint and their
union equals `U`. -/
def IsExactCoverFamily (U : Finset α) (ℱ : Finset (Finset α)) (𝒞 : Finset (Finset α)) : Prop :=
  𝒞 ⊆ ℱ ∧ (𝒞 : Set (Finset α)).PairwiseDisjoint id ∧ 𝒞.biUnion id = U

/-- `(U, ℱ, k)` is a yes-instance of `(k, δ)`-Exact Cover if there exists an exact cover
`𝒞 ⊆ ℱ` of `U` with `|𝒞| ≤ k`. -/
def HasExactCover (U : Finset α) (ℱ : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ 𝒞, IsExactCoverFamily U ℱ 𝒞 ∧ 𝒞.card ≤ k

/-- **Size-bound rejection.** If `|U| > k · δ` where `δ = max_{F ∈ ℱ} |F|`, then `(U, ℱ, k)` has
no exact cover of size at most `k`. -/
theorem proposition_size_bound_rejection {U : Finset α} {ℱ : Finset (Finset α)} {k : ℕ}
    (hgt : k * maxSubsetCard ℱ < U.card) : ¬ HasExactCover U ℱ k := by
  rintro ⟨𝒞, ⟨hsub, hdisj, hunion⟩, hcard⟩
  have hU : U.card = ∑ C ∈ 𝒞, C.card := by
    rw [← hunion, Finset.card_biUnion hdisj]
    rfl
  have hsum : ∑ C ∈ 𝒞, C.card ≤ 𝒞.card * maxSubsetCard ℱ := by
    simpa [smul_eq_mul] using
      Finset.sum_le_card_nsmul 𝒞 Finset.card (maxSubsetCard ℱ)
        (fun C hC => card_le_maxSubsetCard (hsub hC))
  have hmul : 𝒞.card * maxSubsetCard ℱ ≤ k * maxSubsetCard ℱ :=
    Nat.mul_le_mul_right _ hcard
  omega

private theorem isExactCoverFamily_erase_empty {U : Finset α} {ℱ 𝒞 : Finset (Finset α)}
    (h𝒞 : IsExactCoverFamily U ℱ 𝒞) :
    IsExactCoverFamily U ℱ (𝒞.erase ∅) := by
  refine ⟨(Finset.erase_subset ∅ 𝒞).trans h𝒞.1,
    h𝒞.2.1.subset (Finset.coe_subset.mpr (Finset.erase_subset ∅ 𝒞)), ?_⟩
  rw [← h𝒞.2.2]
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase]
  exact ⟨fun ⟨C, ⟨_, hC⟩, hx⟩ => ⟨C, hC, hx⟩,
    fun ⟨C, hC, hx⟩ => ⟨C, ⟨fun h => by simp [h] at hx, hC⟩, hx⟩⟩

private theorem isExactCoverFamily_erase {X : Finset α} {ℱ 𝒞 : Finset (Finset α)} {F : Finset α}
    (h𝒞 : IsExactCoverFamily X ℱ 𝒞) (hF : F ∈ 𝒞) :
    IsExactCoverFamily (X \ F) ℱ (𝒞.erase F) := by
  refine ⟨(Finset.erase_subset F 𝒞).trans h𝒞.1,
    h𝒞.2.1.subset (Finset.coe_subset.mpr (Finset.erase_subset F 𝒞)), ?_⟩
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, Finset.mem_sdiff, ← h𝒞.2.2]
  constructor
  · rintro ⟨C, ⟨hCF, hC⟩, hxC⟩
    exact ⟨⟨C, hC, hxC⟩, fun hxF => Finset.disjoint_left.mp (h𝒞.2.1 hC hF hCF) hxC hxF⟩
  · rintro ⟨⟨C, hC, hxC⟩, hxF⟩
    exact ⟨C, ⟨fun h => hxF (h ▸ hxC), hC⟩, hxC⟩

private theorem isExactCoverFamily_insert {X : Finset α} {ℱ 𝒞 : Finset (Finset α)} {F : Finset α}
    (hFℱ : F ∈ ℱ) (hFne : F.Nonempty) (hFX : F ⊆ X) (h𝒞 : IsExactCoverFamily (X \ F) ℱ 𝒞) :
    IsExactCoverFamily X ℱ (insert F 𝒞) ∧ F ∉ 𝒞 := by
  have hdisjF : ∀ C ∈ 𝒞, Disjoint F C := fun C hC =>
    Finset.disjoint_left.mpr fun x hxF hxC =>
      (Finset.mem_sdiff.mp (h𝒞.2.2 ▸ Finset.mem_biUnion.mpr ⟨C, hC, hxC⟩)).2 hxF
  have hFnot : F ∉ 𝒞 := fun hmem =>
    let ⟨x, hx⟩ := hFne
    Finset.disjoint_left.mp (hdisjF F hmem) hx hx
  refine ⟨⟨Finset.insert_subset hFℱ h𝒞.1, ?_, ?_⟩, hFnot⟩
  · rw [Finset.coe_insert]
    exact h𝒞.2.1.insert fun C hC _ => hdisjF C hC
  · rw [Finset.biUnion_insert, id_eq, h𝒞.2.2, Finset.union_sdiff_of_subset hFX]

private theorem finset_inf_le_coe_iff {β : Type*} (s : Finset β)
    (f : β → WithTop ℕ) (k : ℕ) :
    s.inf f ≤ (k : WithTop ℕ) ↔ ∃ b ∈ s, f b ≤ (k : WithTop ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, inf_le_iff, ih]
    simp only [Finset.mem_insert, exists_eq_or_imp]

/-- Subset dynamic programming table `DP[X]` computing the minimum number of pairwise disjoint sets
from `ℱ` whose union is `X` (or `⊤` if no exact cover of `X` exists). -/
def exactCoverDP (ℱ : Finset (Finset α)) (X : Finset α) : WithTop ℕ :=
  if _hX : X = ∅ then 0
  else
    ((ℱ.filter fun F => F.Nonempty ∧ F ⊆ X).attach).inf fun F =>
      exactCoverDP ℱ (X \ F.1) + 1
termination_by X.card
decreasing_by
  obtain ⟨hFne, hFsub⟩ := (Finset.mem_filter.mp F.2).2
  exact Finset.card_lt_card (Finset.sdiff_ssubset hFsub hFne)

theorem exactCoverDP_empty (ℱ : Finset (Finset α)) : exactCoverDP ℱ ∅ = 0 := by
  rw [exactCoverDP]
  simp

private theorem exactCoverDP_of_ne_empty (ℱ : Finset (Finset α)) {X : Finset α} (hX : X ≠ ∅) :
    exactCoverDP ℱ X =
      ((ℱ.filter fun F => F.Nonempty ∧ F ⊆ X).attach).inf fun F =>
        exactCoverDP ℱ (X \ F.1) + 1 := by
  rw [exactCoverDP, dite_eq_right_iff.mpr fun h => absurd h hX]

private theorem withTop_add_one_le_coe_iff (a : WithTop ℕ) (k : ℕ) :
    a + 1 ≤ (k : WithTop ℕ) ↔ ∃ k', k = k' + 1 ∧ a ≤ (k' : WithTop ℕ) := by
  cases a with
  | top => simp
  | coe n =>
    change ((n : WithTop ℕ) + (1 : ℕ)) ≤ (k : WithTop ℕ) ↔
      ∃ k', k = k' + 1 ∧ (n : WithTop ℕ) ≤ (k' : WithTop ℕ)
    norm_cast
    exact ⟨fun h => ⟨k - 1, by omega, by omega⟩, fun ⟨k', hk, h⟩ => by omega⟩

/-- **Exact correctness of subset DP.**
`exactCoverDP ℱ U ≤ k` if and only if `U` admits an exact cover from `ℱ` of size at most `k`. -/
theorem exactCoverDP_le_iff {U : Finset α} {ℱ : Finset (Finset α)} {k : ℕ} :
    exactCoverDP ℱ U ≤ (k : WithTop ℕ) ↔ HasExactCover U ℱ k := by
  induction hn : U.card using Nat.strong_induction_on generalizing U k with
  | ind n ih =>
    by_cases hU : U = ∅
    · subst hU
      rw [exactCoverDP_empty]
      simp only [zero_le, true_iff]
      exact ⟨∅, ⟨Finset.empty_subset _, by simp, by simp⟩, by simp⟩
    · rw [exactCoverDP_of_ne_empty ℱ hU, finset_inf_le_coe_iff]
      constructor
      · rintro ⟨⟨F, hFmem⟩, -, hle⟩
        obtain ⟨hFℱ, hFne, hFU⟩ := Finset.mem_filter.mp hFmem
        obtain ⟨k', rfl, hprev⟩ := (withTop_add_one_le_coe_iff _ k).mp hle
        have hlt : (U \ F).card < n := hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hFU hFne)
        obtain ⟨𝒞, h𝒞, hcard⟩ := (ih (U \ F).card hlt rfl).mp hprev
        obtain ⟨hins, hFnot⟩ := isExactCoverFamily_insert hFℱ hFne hFU h𝒞
        refine ⟨insert F 𝒞, hins, ?_⟩
        rw [Finset.card_insert_of_notMem hFnot]
        omega
      · rintro ⟨𝒞, h𝒞, hcard⟩
        let 𝒞' := 𝒞.erase ∅
        have h𝒞' : IsExactCoverFamily U ℱ 𝒞' := isExactCoverFamily_erase_empty h𝒞
        have hcard' : 𝒞'.card ≤ k := (Finset.card_erase_le).trans hcard
        have h𝒞'ne : 𝒞'.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          exact hU (by rw [← h𝒞'.2.2, hempty]; simp)
        obtain ⟨F, hF⟩ := h𝒞'ne
        have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hF)
        have hFU : F ⊆ U := fun x hx => h𝒞'.2.2 ▸ Finset.mem_biUnion.mpr ⟨F, hF, hx⟩
        have hFmem : F ∈ ℱ.filter fun G => G.Nonempty ∧ G ⊆ U :=
          Finset.mem_filter.mpr ⟨h𝒞'.1 hF, hFne, hFU⟩
        have hkpos : 1 ≤ k := (Finset.one_le_card.mpr ⟨F, hF⟩).trans hcard'
        have herase_card : (𝒞'.erase F).card ≤ k - 1 := by
          rw [Finset.card_erase_of_mem hF]
          omega
        have hlt : (U \ F).card < n := hn ▸ Finset.card_lt_card (Finset.sdiff_ssubset hFU hFne)
        have hdp : exactCoverDP ℱ (U \ F) ≤ ((k - 1 : ℕ) : WithTop ℕ) :=
          (ih (U \ F).card hlt rfl).mpr ⟨𝒞'.erase F, isExactCoverFamily_erase h𝒞' hF, herase_card⟩
        exact ⟨⟨F, hFmem⟩, Finset.mem_attach _ _,
          (withTop_add_one_le_coe_iff _ k).mpr ⟨k - 1, by omega, hdp⟩⟩

/-- Every exact cover can be trimmed to at most `|U|` nonempty sets. -/
theorem hasExactCover_min_card_iff {U : Finset α} {ℱ : Finset (Finset α)} {k : ℕ} :
    HasExactCover U ℱ k ↔ HasExactCover U ℱ (min U.card k) := by
  constructor
  · rintro ⟨𝒞, h𝒞, hcard⟩
    let 𝒞' := 𝒞.erase ∅
    have h𝒞' := isExactCoverFamily_erase_empty h𝒞
    have hleU : 𝒞'.card ≤ U.card := by
      have hU : U.card = ∑ C ∈ 𝒞', C.card := by
        rw [← h𝒞'.2.2, Finset.card_biUnion h𝒞'.2.1]
        rfl
      have h1 : 𝒞'.card ≤ ∑ C ∈ 𝒞', C.card := by
        calc 𝒞'.card = ∑ _C ∈ 𝒞', 1 := by simp
          _ ≤ ∑ C ∈ 𝒞', C.card :=
            Finset.sum_le_sum fun C hC =>
              Finset.one_le_card.mpr
                (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hC))
      omega
    exact ⟨𝒞', h𝒞', le_min hleU ((Finset.card_erase_le).trans hcard)⟩
  · rintro ⟨𝒞, h𝒞, hcard⟩
    exact ⟨𝒞, h𝒞, hcard.trans (min_le_right _ _)⟩

end AbstractExactCover

/-! ### Part 2: Encoded Language and NP-Completeness (Lemma 3) -/

/-- Maximum subset length `δ = max_{F ∈ S.sets} |F|` of a `Cslib.Complexity.SetSystem`. -/
def maxSetLen (S : SetSystem) : ℕ :=
  (S.sets.map List.length).foldl max 0

private theorem foldl_max_le_iff {l : List ℕ} {init m : ℕ} :
    l.foldl max init ≤ m ↔ init ≤ m ∧ ∀ a ∈ l, a ≤ m := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, max_le_iff]
    simp [and_assoc]

private theorem le_foldl_max_init (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left init a).trans (ih (max init a))

private theorem le_foldl_max_of_mem {l : List ℕ} {init a : ℕ} (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact (le_max_right init a).trans (le_foldl_max_init l (max init a))
    · exact ih hmem

theorem length_le_maxSetLen {S : SetSystem} {F : List ℕ} (hF : F ∈ S.sets) :
    F.length ≤ maxSetLen S :=
  le_foldl_max_of_mem (List.mem_map.mpr ⟨F, hF, rfl⟩)

theorem maxSetLen_le_iff {S : SetSystem} {m : ℕ} :
    maxSetLen S ≤ m ↔ ∀ F ∈ S.sets, F.length ≤ m := by
  simp only [maxSetLen, foldl_max_le_iff, Nat.zero_le, true_and, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem maxSetLen_eq_of_forall_eq {S : SetSystem} {m : ℕ} (hne : S.sets ≠ [])
    (h : ∀ F ∈ S.sets, F.length = m) : maxSetLen S = m := by
  apply le_antisymm
  · exact maxSetLen_le_iff.mpr fun F hF => (h F hF).le
  · obtain ⟨F, t, hS⟩ := List.exists_cons_of_ne_nil hne
    have hF : F ∈ S.sets := hS ▸ List.mem_cons_self
    exact (h F hF).symm.le.trans (length_le_maxSetLen hF)

private theorem computableInPolyTime_maxSetLen :
    ComputableInPolyTime maxSetLen encSetSystem encUnary := by
  unfold maxSetLen
  have hmap : ComputableInPolyTime (fun S : SetSystem => S.sets.map List.length)
      encSetSystem (encList encUnary) :=
    ComputableInPolyTime.mapWith
      ((length encNat).comp (snd encBool (encList encNat)))
      (const false) computableInPolyTime_setSystemSets
  exact (unary_foldl_max 0).comp hmap

attribute [local fun_prop] computableInPolyTime_maxSetLen

/-- The encoded **`(k, δ)`-Exact Cover** decision problem on `SetSystem × ℕ`. -/
def ExactCoverLang : Set (SetSystem × ℕ) :=
  {x | x.1.ground.Nodup ∧ (∀ F ∈ x.1.sets, F.Nodup ∧ ∀ u ∈ F, u ∈ x.1.ground) ∧
    ∃ D : Finset (List ℕ), (∀ F ∈ D, F ∈ x.1.sets) ∧ D.card ≤ x.2 ∧
      ∀ u ∈ x.1.ground, (D.filter (u ∈ ·)).card = 1}

/-- The `δ = 3` specialization of **`(k, δ)`-Exact Cover**. -/
def ExactCoverDelta3Lang : Set (SetSystem × ℕ) :=
  {x ∈ ExactCoverLang | maxSetLen x.1 = 3}

/-- Exact equivalence between the encoded language `ExactCoverLang` and the abstract `Finset`
predicate `HasExactCover` on valid set systems. -/
theorem mem_ExactCoverLang_iff_hasExactCover (S : SetSystem) (k : ℕ) :
    (S, k) ∈ ExactCoverLang ↔
      S.ground.Nodup ∧ (∀ F ∈ S.sets, F.Nodup ∧ ∀ u ∈ F, u ∈ S.ground) ∧
        HasExactCover S.ground.toFinset (S.sets.map List.toFinset).toFinset k := by
  simp only [ExactCoverLang, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun hvalid => ?_
  constructor
  · rintro ⟨D, hDsub, hDcard, hDcov⟩
    refine ⟨D.image List.toFinset, ⟨?_, ?_, ?_⟩, Finset.card_image_le.trans hDcard⟩
    · intro A hA
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hA
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨F, hDsub F hF, rfl⟩)
    · intro A hA B hB hne
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro u huA huB
      obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨F₂, hF₂, rfl⟩ := Finset.mem_image.mp hB
      have hFne : F₁ ≠ F₂ := fun h => hne (congrArg List.toFinset h)
      have huU : u ∈ S.ground := (hvalid F₁ (hDsub F₁ hF₁)).2 u (List.mem_toFinset.mp huA)
      have hle : 2 ≤ (D.filter (u ∈ ·)).card :=
        Finset.one_lt_card.mpr
          ⟨F₁, Finset.mem_filter.mpr ⟨hF₁, List.mem_toFinset.mp huA⟩,
            F₂, Finset.mem_filter.mpr ⟨hF₂, List.mem_toFinset.mp huB⟩, hFne⟩
      have heq := hDcov u huU
      omega
    · ext u
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨F, hF, rfl⟩, huF⟩
        exact (hvalid F (hDsub F hF)).2 u (List.mem_toFinset.mp huF)
      · intro huU
        have hpos : 0 < (D.filter (u ∈ ·)).card := by rw [hDcov u huU]; exact Nat.one_pos
        obtain ⟨F, hF⟩ := Finset.card_pos.mp hpos
        obtain ⟨hFD, huF⟩ := Finset.mem_filter.mp hF
        exact ⟨F.toFinset, ⟨F, hFD, rfl⟩, List.mem_toFinset.mpr huF⟩
  · rintro ⟨𝒞, h𝒞, hcard⟩
    let 𝒞' := 𝒞.erase ∅
    have h𝒞' := isExactCoverFamily_erase_empty h𝒞
    have hex : ∀ A ∈ 𝒞', ∃ F ∈ S.sets, F.toFinset = A := fun A hA =>
      List.mem_map.mp (List.mem_toFinset.mp (h𝒞'.1 hA))
    classical
    let pick : Finset ℕ → List ℕ := fun A =>
      if h : A ∈ 𝒞' then (hex A h).choose else []
    have hpick_mem : ∀ A (hA : A ∈ 𝒞'), pick A ∈ S.sets := fun A hA => by
      simp only [pick, hA, ↓reduceDIte]
      exact (hex A hA).choose_spec.1
    have hpick_fin : ∀ A (hA : A ∈ 𝒞'), (pick A).toFinset = A := fun A hA => by
      simp only [pick, hA, ↓reduceDIte]
      exact (hex A hA).choose_spec.2
    let D := 𝒞'.image pick
    refine ⟨D, ?_, Finset.card_image_le.trans (Finset.card_erase_le.trans hcard), ?_⟩
    · intro F hF
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hF
      exact hpick_mem A hA
    · intro u huU
      have hu : u ∈ 𝒞'.biUnion id := h𝒞'.2.2.symm ▸ List.mem_toFinset.mpr huU
      obtain ⟨A, hA, huA⟩ := Finset.mem_biUnion.mp hu
      simp only [id_eq] at huA
      have huniq : D.filter (u ∈ ·) = {pick A} := by
        ext F
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_image, D]
        constructor
        · rintro ⟨⟨B, hB, rfl⟩, huB⟩
          have huB' : u ∈ B := hpick_fin B hB ▸ List.mem_toFinset.mpr huB
          have hBA : B = A := by
            by_contra hne
            exact Finset.disjoint_left.mp (h𝒞'.2.1 hB hA hne) huB' huA
          rw [hBA]
        · rintro rfl
          refine ⟨⟨A, hA, rfl⟩, ?_⟩
          rw [← List.mem_toFinset, hpick_fin A hA]
          exact huA
      rw [huniq, Finset.card_singleton]

private def setSystemValid (S : SetSystem) : Bool :=
  decide S.ground.Nodup &&
    S.sets.all fun F => decide F.Nodup && F.all fun u => decide (u ∈ S.ground)

private theorem setSystemValid_eq_true_iff (S : SetSystem) :
    setSystemValid S = true ↔
      S.ground.Nodup ∧ ∀ F ∈ S.sets, F.Nodup ∧ ∀ u ∈ F, u ∈ S.ground := by
  simp [setSystemValid]

private theorem computableInPolyTime_setSystemValid :
    ComputableInPolyTime setSystemValid encSetSystem encBool := by
  unfold setSystemValid
  have h1 : ComputableInPolyTime (fun S : SetSystem => decide S.ground.Nodup)
      encSetSystem encBool :=
    decide_nodup computableInPolyTime_setSystemGround
  have h2 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ =>
        decide p.2.Nodup && p.2.all fun u => decide (u ∈ p.1.ground))
      (encPair encSetSystem (encList encNat)) encBool := by
    have ha : ComputableInPolyTime (fun p : SetSystem × List ℕ => decide p.2.Nodup)
        (encPair encSetSystem (encList encNat)) encBool :=
      decide_nodup (snd encSetSystem (encList encNat))
    have hb : ComputableInPolyTime
        (fun p : SetSystem × List ℕ => p.2.all fun u => decide (u ∈ p.1.ground))
        (encPair encSetSystem (encList encNat)) encBool := by
      fun_prop
    exact bool_and.comp (ha.prod hb)
  exact bool_and.comp (h1.prod (allWithInput computableInPolyTime_setSystemSets h2))

attribute [local fun_prop] computableInPolyTime_setSystemValid

private def exactCoverCheck (p : (SetSystem × ℕ) × List (List ℕ)) : Bool :=
  setSystemValid p.1.1 &&
    decide (p.2.length ≤ p.1.2) &&
    p.1.1.ground.all fun u => (p.2.filter fun F => decide (u ∈ F)).length == 1

private theorem computableInPolyTime_exactCoverCheck :
    ComputableInPolyTime exactCoverCheck (encPair encSetCover encNatSetList) encBool := by
  unfold exactCoverCheck
  have h2 : ComputableInPolyTime
      (fun p : (SetSystem × ℕ) × List (List ℕ) => decide (p.2.length ≤ p.1.2))
      (encPair encSetCover encNatSetList) encBool :=
    binary_le'
      (unary_to_binary.comp ((length (encList encNat)).comp (snd encSetCover encNatSetList)))
      ((snd encSetSystem encNat).comp (fst encSetCover encNatSetList))
  have h3 : ComputableInPolyTime
      (fun p : (SetSystem × ℕ) × List (List ℕ) =>
        p.1.1.ground.all fun u => (p.2.filter fun F => decide (u ∈ F)).length == 1)
      (encPair encSetCover encNatSetList) encBool := by
    fun_prop
  exact bool_and.comp ((bool_and.comp ((by fun_prop : ComputableInPolyTime
    (fun p : (SetSystem × ℕ) × List (List ℕ) => setSystemValid p.1.1)
    (encPair encSetCover encNatSetList) encBool).prod h2)).prod h3)

private theorem exactCoverCheck_iff (x : SetSystem × ℕ) (l : List (List ℕ)) (hl : l.Nodup) :
    exactCoverCheck (x, l) = true ↔
      x.1.ground.Nodup ∧ (∀ F ∈ x.1.sets, F.Nodup ∧ ∀ u ∈ F, u ∈ x.1.ground) ∧
        l.toFinset.card ≤ x.2 ∧ ∀ u ∈ x.1.ground, (l.toFinset.filter (u ∈ ·)).card = 1 := by
  simp only [exactCoverCheck, Bool.and_eq_true, setSystemValid_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq, List.toFinset_card_of_nodup hl]
  rw [and_assoc, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall₂_congr fun u _ => ?_
  rw [← List.toFinset_card_of_nodup (hl.filter fun F => decide (u ∈ F)), List.toFinset_filter]
  simp

/-- `(k, δ)`-Exact Cover belongs to `NP`. -/
theorem exactCoverLang_mem_NP : ExactCoverLang ∈ NP encSetCover := by
  convert mem_NP_of_subsetWitness (enc := encSetCover) (encγ := encList encNat)
    (vs := fun x => x.1.sets) (check := exactCoverCheck)
    (P := fun x D => x.1.ground.Nodup ∧ (∀ F ∈ x.1.sets, F.Nodup ∧ ∀ u ∈ F, u ∈ x.1.ground) ∧
      D.card ≤ x.2 ∧ ∀ u ∈ x.1.ground, (D.filter (u ∈ ·)).card = 1)
    (by fun_prop) computableInPolyTime_exactCoverCheck
    (fun x l hl _ => exactCoverCheck_iff x l hl) using 1
  ext x
  simp only [ExactCoverLang, Set.mem_ofPred_eq]
  tauto

/-- The `δ = 3` restriction of `(k, δ)`-Exact Cover belongs to `NP`. -/
theorem exactCoverDelta3Lang_mem_NP : ExactCoverDelta3Lang ∈ NP encSetCover := by
  let check3 : (SetSystem × ℕ) × List (List ℕ) → Bool :=
    fun p => exactCoverCheck p && (maxSetLen p.1.1 == 3)
  have hcheck3 : ComputableInPolyTime check3 (encPair encSetCover encNatSetList) encBool :=
    bool_and.comp (computableInPolyTime_exactCoverCheck.prod (unary_beq
      (computableInPolyTime_maxSetLen.comp
        ((fst encSetSystem encNat).comp (fst encSetCover encNatSetList))) (const 3)))
  convert mem_NP_of_subsetWitness (enc := encSetCover) (encγ := encList encNat)
    (vs := fun x => x.1.sets) (check := check3)
    (P := fun x D => (x.1.ground.Nodup ∧ (∀ F ∈ x.1.sets, F.Nodup ∧ ∀ u ∈ F, u ∈ x.1.ground) ∧
      D.card ≤ x.2 ∧ ∀ u ∈ x.1.ground, (D.filter (u ∈ ·)).card = 1) ∧ maxSetLen x.1 = 3)
    (by fun_prop) hcheck3 (fun x l hl _ => by
      simp only [check3, Bool.and_eq_true, exactCoverCheck_iff x l hl, beq_iff_eq]) using 1
  ext x
  simp only [ExactCoverDelta3Lang, ExactCoverLang, Set.mem_ofPred_eq]
  tauto

private def yesInstanceDelta3 : SetSystem × ℕ :=
  ({ ground := [0, 1, 2], sets := [[0, 1, 2]] }, 1)

private def noInstanceDelta3 : SetSystem × ℕ :=
  ({ ground := [0, 1, 2, 3], sets := [[0, 1, 2], [0, 1, 3]] }, 1)

private theorem yesInstanceDelta3_mem : yesInstanceDelta3 ∈ ExactCoverLang := by
  refine ⟨by decide, by decide, {[0, 1, 2]}, ?_, by decide, ?_⟩
  · intro F hF
    simp only [Finset.mem_singleton] at hF
    simp [yesInstanceDelta3, hF]
  · intro u hu
    simp only [yesInstanceDelta3, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl <;> decide

private theorem noInstanceDelta3_notMem : noInstanceDelta3 ∉ ExactCoverLang := by
  rw [mem_ExactCoverLang_iff_hasExactCover]
  rintro ⟨-, -, hcov⟩
  exact proposition_size_bound_rejection (U := [0, 1, 2, 3].toFinset)
    (ℱ := ([[0, 1, 2], [0, 1, 3]].map List.toFinset).toFinset) (k := 1) (by decide) hcov

/-- Polynomial-time many-one reduction from 3-Exact Cover (`Cslib.Complexity.ThreeExactCover`) to
`(k, δ)`-Exact Cover with `δ = 3`. -/
def x3cToExactCover (C : List (List ℕ)) : SetSystem × ℕ :=
  if C.isEmpty then yesInstanceDelta3
  else
    let U := C.flatten.eraseDupsBy fun a b => decide (a = b)
    if (C.all fun F => (F.length == 3) && decide F.Nodup) && (U.length % 3 == 0) then
      ({ ground := U, sets := C }, U.length / 3)
    else noInstanceDelta3

theorem maxSetLen_x3cToExactCover (C : List (List ℕ)) :
    maxSetLen (x3cToExactCover C).1 = 3 := by
  unfold x3cToExactCover
  dsimp only
  split_ifs with h1 h2
  · decide
  · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    exact maxSetLen_eq_of_forall_eq (by simpa [List.isEmpty_iff] using h1)
      (fun F hF => (h2.1 F hF).1)
  · decide

private theorem computableInPolyTime_x3cToExactCover :
    ComputableInPolyTime x3cToExactCover encNatSetList encSetCover := by
  unfold x3cToExactCover
  have hU : ComputableInPolyTime
      (fun C : List (List ℕ) => C.flatten.eraseDupsBy fun a b => decide (a = b))
      encNatSetList (encList encNat) :=
    eraseDupsByWithInput (flatten encNat) (decide_eq' (fst _ _).snd' (snd _ _))
  have hUlen : ComputableInPolyTime
      (fun C : List (List ℕ) => (C.flatten.eraseDupsBy fun a b => decide (a = b)).length)
      encNatSetList encUnary :=
    (length encNat).comp hU
  have hall : ComputableInPolyTime
      (fun C : List (List ℕ) => C.all fun F => (F.length == 3) && decide F.Nodup)
      encNatSetList encBool :=
    allWithInput id' (bool_and.comp
      ((unary_beq ((length encNat).comp (snd _ _)) (const 3)).prod (decide_nodup (snd _ _))))
  have hmod : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (C.flatten.eraseDupsBy fun a b => decide (a = b)).length % 3 == 0)
      encNatSetList encBool :=
    unary_beq (unary_mod' hUlen (const 3)) (const 0)
  have hinner := ComputableInPolyTime.ite (bool_and.comp (hall.prod hmod))
    ((computableInPolyTime_setSystemMk hU id').prod
      (unary_to_binary.comp (unary_div' hUlen (const 3))))
    (const noInstanceDelta3)
  exact ComputableInPolyTime.ite (listIsEmpty' (encList encNat)) (const yesInstanceDelta3) hinner

private theorem three_mul_card_eq_length_of_isExactCover {C : List (List ℕ)} {D : Finset (List ℕ)}
    (htriples : ∀ F ∈ C, F.length = 3 ∧ F.Nodup) (hD : IsExactCover C D) :
    3 * D.card = (C.flatten.eraseDupsBy fun a b => decide (a = b)).length := by
  set U := C.flatten.eraseDupsBy fun a b => decide (a = b)
  have hUnodup : U.Nodup := List.nodup_eraseDupsBy_eq C.flatten
  have hUmem : ∀ u, u ∈ U ↔ u ∈ C.flatten := fun _ => List.mem_eraseDupsBy_eq
  have h1 : ∑ u ∈ U.toFinset, (D.filter (u ∈ ·)).card = U.length := by
    have hconst : ∀ u ∈ U.toFinset, (D.filter (u ∈ ·)).card = 1 := fun u hu =>
      hD.2 u ((hUmem u).mp (List.mem_toFinset.mp hu))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one,
      List.toFinset_card_of_nodup hUnodup]
  have h2 : ∑ F ∈ D, (U.toFinset.filter (· ∈ F)).card = 3 * D.card := by
    have hconst : ∀ F ∈ D, (U.toFinset.filter (· ∈ F)).card = 3 := fun F hF => by
      have hFC : F ∈ C := hD.1 F hF
      have hfilt : U.toFinset.filter (· ∈ F) = F.toFinset := by
        ext u
        simp only [Finset.mem_filter, List.mem_toFinset, hUmem]
        exact ⟨fun h => h.2, fun hu => ⟨List.mem_flatten.mpr ⟨F, hFC, hu⟩, hu⟩⟩
      rw [hfilt, List.toFinset_card_of_nodup (htriples F hFC).2, (htriples F hFC).1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdouble :
      ∑ u ∈ U.toFinset, (D.filter (u ∈ ·)).card = ∑ F ∈ D, (U.toFinset.filter (· ∈ F)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  omega

theorem x3cToExactCover_mem_iff (C : List (List ℕ)) :
    x3cToExactCover C ∈ ExactCoverLang ↔ C ∈ ThreeExactCover := by
  unfold x3cToExactCover
  dsimp only
  split_ifs with h1 h2
  · have hnil : C = [] := List.isEmpty_iff.mp h1
    subst hnil
    exact ⟨fun _ => ⟨by simp, ∅, by simp [IsExactCover]⟩, fun _ => yesInstanceDelta3_mem⟩
  · simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    obtain ⟨htriples, hmod⟩ := h2
    set U := C.flatten.eraseDupsBy fun a b => decide (a = b)
    have hUnodup : U.Nodup := List.nodup_eraseDupsBy_eq C.flatten
    have hUmem : ∀ u, u ∈ U ↔ u ∈ C.flatten := fun _ => List.mem_eraseDupsBy_eq
    constructor
    · rintro ⟨-, -, D, hDsub, -, hDcov⟩
      exact ⟨htriples, D, hDsub, fun u hu => hDcov u ((hUmem u).mpr hu)⟩
    · rintro ⟨-, D, hD⟩
      have h3D : 3 * D.card = U.length :=
        three_mul_card_eq_length_of_isExactCover htriples hD
      refine ⟨hUnodup, fun F hF => ⟨(htriples F hF).2, fun u hu =>
        (hUmem u).mpr (List.mem_flatten.mpr ⟨F, hF, hu⟩)⟩,
        D, hD.1, by omega, fun u hu => hD.2 u ((hUmem u).mp hu)⟩
  · refine ⟨fun h => absurd h noInstanceDelta3_notMem, ?_⟩
    rintro ⟨htriples, D, hD⟩
    exfalso
    apply h2
    have h3D := three_mul_card_eq_length_of_isExactCover htriples hD
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨htriples, by omega⟩

theorem x3cToExactCover_mem_delta3_iff (C : List (List ℕ)) :
    x3cToExactCover C ∈ ExactCoverDelta3Lang ↔ C ∈ ThreeExactCover := by
  simp only [ExactCoverDelta3Lang, Set.mem_ofPred_eq, maxSetLen_x3cToExactCover, and_true]
  exact x3cToExactCover_mem_iff C

/-- **NP-completeness of `(k, δ)`-Exact Cover.** -/
theorem lemma_exact_cover_npComplete : NPComplete encSetCover ExactCoverLang :=
  ⟨exactCoverLang_mem_NP, ThreeExactCover_npComplete.2.trans
    ⟨x3cToExactCover, computableInPolyTime_x3cToExactCover,
      fun C => (x3cToExactCover_mem_iff C).symm⟩⟩

/-- **NP-completeness for `δ = 3`.** `(k, δ)`-Exact Cover remains NP-complete even when
restricted to instances with maximum subset size `δ = 3`. -/
theorem lemma_exact_cover_delta3_npComplete : NPComplete encSetCover ExactCoverDelta3Lang :=
  ⟨exactCoverDelta3Lang_mem_NP, ThreeExactCover_npComplete.2.trans
    ⟨x3cToExactCover, computableInPolyTime_x3cToExactCover,
      fun C => (x3cToExactCover_mem_delta3_iff C).symm⟩⟩

/-! ### Part 3: Bottom-Up Bitmask DP and Formal FPT Membership (Theorem 5) -/

/-- Parameter `k * δ` where `δ = maxSetLen S`. -/
def paramKDelta (x : SetSystem × ℕ) : ℕ :=
  x.2 * maxSetLen x.1

/-- Combined parameter `k + δ` where `δ = maxSetLen S`. -/
def paramKPlusDelta (x : SetSystem × ℕ) : ℕ :=
  x.2 + maxSetLen x.1

/-- Padding exponent `ν(S, k) = |U|` if `|U| ≤ k * δ`, else `0`. -/
def exactCoverPadExp (x : SetSystem × ℕ) : ℕ :=
  if decide (x.1.ground.length ≤ x.2 * maxSetLen x.1) then x.1.ground.length else 0

theorem exactCoverPadExp_le_paramKDelta (x : SetSystem × ℕ) :
    exactCoverPadExp x ≤ paramKDelta x := by
  unfold exactCoverPadExp paramKDelta
  split_ifs with h
  · exact of_decide_eq_true h
  · exact Nat.zero_le _

/-- Bitmask encoding of a subset `F` relative to the ordered ground list `U`. -/
def setMask (U F : List ℕ) : ℕ :=
  ofBits (U.map fun u => decide (u ∈ F))

/-- Single course-of-values step for the bottom-up bitmask DP table.
`T` holds `[DP[0], …, DP[mask - 1]]`, with `cap = |U| + 1` representing `+∞`. -/
def exactCoverDPStep (cap : ℕ) (masks : List ℕ) (T : List ℕ) : ℕ :=
  let mask := T.length
  if mask == 0 then 0
  else
    masks.foldl
      (fun acc m =>
        if (m != 0) && ((m &&& mask) == m) then
          min acc (T.getD (mask - min mask m) 0 + 1)
        else acc)
      cap

/-- Unary-padded bottom-up bitmask DP decider for `ExactCoverLang`.
When invoked with `pad = 2 ^ exactCoverPadExp x`, it checks validity and the size bound
`|U| ≤ k · δ`, fills the DP table of length `pad`, and tests `DP[pad - 1] ≤ min(|U|, k)`. -/
def exactCoverDecidePad (x : (SetSystem × ℕ) × ℕ) : Bool :=
  let S := x.1.1
  let k := x.1.2
  let pad := x.2
  if setSystemValid S && decide (S.ground.length ≤ k * maxSetLen S) then
    let cap := S.ground.length + 1
    let masks := S.sets.map (setMask S.ground)
    let table := List.courseOfValues (exactCoverDPStep cap masks) pad
    let ans := table.getD (pad - 1) 0
    decide (ans ≤ S.ground.length) && decide (ans ≤ k)
  else false

/-! #### Bitmask Algebra Helpers -/

private theorem testBit_ofBits (l : List Bool) (i : ℕ) :
    (ofBits l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [ofBits]
  | cons b l ih =>
    cases i with
    | zero => simp [ofBits, List.getD]
    | succ i =>
      rw [ofBits, List.foldr_cons, Nat.testBit_bit_succ, ← ofBits, ih]
      rfl

private theorem testBit_setMask (U F : List ℕ) (i : ℕ) :
    (setMask U F).testBit i =
      if h : i < U.length then decide (U[i] ∈ F) else false := by
  rw [setMask, testBit_ofBits]
  by_cases h : i < U.length
  · simp only [h, ↓reduceDIte]
    rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map]
  · simp only [h, ↓reduceDIte]
    rw [List.getD_eq_default _ _ (by simp; omega)]

private theorem testBit_setMask_of_lt {U F : List ℕ} {i : ℕ} (hi : i < U.length) :
    (setMask U F).testBit i = decide (U[i] ∈ F) := by
  rw [testBit_setMask]
  simp only [hi, ↓reduceDIte]

private theorem add_eq_or_of_and_eq_zero : ∀ a b : ℕ, (a &&& b) = 0 → a + b = (a ||| b) := by
  intro a b
  induction hsum : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    intro hand
    by_cases h0 : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := h0
      subst hsum
      simp
    · have hlt : a / 2 + b / 2 < s := by omega
      have hdiv : (a / 2 &&& b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        have hbit := congrArg (fun n => n.testBit (i + 1)) hand
        rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hbit
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact hbit
      have hih := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl hdiv
      have h0bit := congrArg (fun n => n.testBit 0) hand
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.zero_testBit] at h0bit
      have hor0 := Nat.testBit_or a b 0
      rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hor0
      have hmod : a % 2 + b % 2 = (a ||| b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one (a ||| b) with hab | hab <;>
          simp [ha, hb, hab] at h0bit hor0 ⊢
      have hdiv_or : (a ||| b) / 2 = (a / 2 ||| b / 2) := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp [Nat.testBit_or, ← Nat.testBit_succ]
      omega

private theorem sub_eq_xor_of_and_eq {m mask : ℕ} (hsub : (m &&& mask) = m) :
    m ≤ mask ∧ mask - m = mask ^^^ m := by
  have hdisj : ((mask ^^^ m) &&& m) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hbit := congrArg (fun n => n.testBit i) hsub
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hbit ⊢
    cases hm : m.testBit i <;> cases hM : mask.testBit i <;> simp_all
  have hor : ((mask ^^^ m) ||| m) = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hbit := congrArg (fun n => n.testBit i) hsub
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and] at hbit ⊢
    cases hm : m.testBit i <;> cases hM : mask.testBit i <;> simp_all
  have hadd : (mask ^^^ m) + m = mask := by
    rw [add_eq_or_of_and_eq_zero _ _ hdisj, hor]
  exact ⟨by omega, by omega⟩

private theorem testBit_two_pow_sub_one (n i : ℕ) :
    (2 ^ n - 1).testBit i = decide (i < n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    cases i with
    | zero =>
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have hodd : (2 ^ (n + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]
        omega
      simp [Nat.testBit_zero, hodd]
    | succ i =>
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
        rw [Nat.pow_succ]
        omega
      rw [Nat.testBit_succ, hdiv, ih]
      simp

private def maskToFinset (U : List ℕ) (mask : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin U.length => mask.testBit i.1).image fun i => U[i.1]

private theorem maskToFinset_zero (U : List ℕ) : maskToFinset U 0 = ∅ := by
  simp [maskToFinset]

private theorem maskToFinset_full (U : List ℕ) :
    maskToFinset U (2 ^ U.length - 1) = U.toFinset := by
  ext u
  simp only [maskToFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    testBit_two_pow_sub_one, List.mem_toFinset, List.mem_iff_getElem]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i.1, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, decide_eq_true hi, h⟩⟩

private theorem setMask_ne_zero_iff {U F : List ℕ} (hFU : ∀ u ∈ F, u ∈ U) :
    setMask U F ≠ 0 ↔ F.toFinset.Nonempty := by
  constructor
  · intro hne
    by_contra hempty
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_setMask, Nat.zero_testBit]
    split_ifs with hi
    · simp only [decide_eq_false_iff_not]
      intro hu
      exact hempty ⟨U[i], List.mem_toFinset.mpr hu⟩
    · rfl
  · rintro ⟨u, hu⟩ h0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hFU u (List.mem_toFinset.mp hu))
    have hbit := congrArg (fun n => n.testBit i) h0
    rw [testBit_setMask_of_lt hi, Nat.zero_testBit] at hbit
    exact Bool.noConfusion (hbit.symm.trans (decide_eq_true (List.mem_toFinset.mp hu)))

private theorem setMask_and_eq_iff {U F : List ℕ} (hU : U.Nodup) (hFU : ∀ u ∈ F, u ∈ U)
    (mask : ℕ) :
    (setMask U F &&& mask) = setMask U F ↔ F.toFinset ⊆ maskToFinset U mask := by
  constructor
  · intro hand u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hFU u (List.mem_toFinset.mp hu))
    have hbit := congrArg (fun n => n.testBit i) hand
    rw [Nat.testBit_and, testBit_setMask_of_lt hi,
      decide_eq_true (List.mem_toFinset.mp hu), Bool.true_and] at hbit
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩, rfl⟩
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, testBit_setMask]
    split_ifs with hi
    · by_cases hu : U[i] ∈ F
      · rw [decide_eq_true hu, Bool.true_and]
        obtain ⟨j, hj, hEq⟩ := Finset.mem_image.mp (hsub (List.mem_toFinset.mpr hu))
        have hji : j.1 = i := (List.Nodup.getElem_inj_iff hU).mp hEq
        simpa [hji] using (Finset.mem_filter.mp hj).2
      · simp [hu]
    · simp

private theorem maskToFinset_sub_setMask {U F : List ℕ}
    {mask : ℕ} (hsub : (setMask U F &&& mask) = setMask U F) :
    maskToFinset U (mask - setMask U F) = maskToFinset U mask \ F.toFinset := by
  rw [(sub_eq_xor_of_and_eq hsub).2]
  ext u
  simp only [maskToFinset, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Nat.testBit_xor, testBit_setMask_of_lt i.2] at hi
    by_cases hu : U[i.1] ∈ F
    · rw [decide_eq_true hu] at hi
      have hmask : mask.testBit i.1 = true := by
        have hbit := congrArg (fun n => n.testBit i.1) hsub
        rw [Nat.testBit_and, testBit_setMask_of_lt i.2,
          decide_eq_true hu, Bool.true_and] at hbit
        exact hbit
      simp [hmask] at hi
    · rw [decide_eq_false hu, Bool.xor_false] at hi
      exact ⟨⟨i, hi, rfl⟩, hu⟩
  · rintro ⟨⟨i, hi, rfl⟩, hu⟩
    refine ⟨i, ?_, rfl⟩
    rw [Nat.testBit_xor, testBit_setMask_of_lt i.2,
      decide_eq_false hu, Bool.xor_false]
    exact hi

private theorem maskToFinset_nonempty_of_pos {U : List ℕ} {mask : ℕ}
    (hpos : 0 < mask) (hlt : mask < 2 ^ U.length) :
    (maskToFinset U mask).Nonempty := by
  have hne : mask ≠ 0 := Nat.ne_of_gt hpos
  have hex : ∃ i, mask.testBit i = true := by
    by_contra hall
    push Not at hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases h : mask.testBit i
    · rfl
    · exact absurd h (hall i)
  obtain ⟨i, hi⟩ := hex
  have hilt : i < U.length := by
    by_contra hge
    have hfalse : mask.testBit i = false :=
      Nat.testBit_eq_false_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    exact Bool.noConfusion (hi.symm.trans hfalse)
  exact ⟨U[i], Finset.mem_image.mpr
    ⟨⟨i, hilt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩

/-! #### Correctness of `exactCoverDPStep` and `exactCoverDecidePad` -/

private theorem foldl_min_le_init (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun acc m => if p m then min acc (f m) else acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.foldl_cons]
    split_ifs
    · exact (ih _).trans (min_le_left _ _)
    · exact ih _

private theorem exactCoverDPStep_le (cap : ℕ) (masks : List ℕ) (T : List ℕ) :
    exactCoverDPStep cap masks T ≤ cap := by
  unfold exactCoverDPStep
  dsimp only
  split_ifs
  · exact Nat.zero_le cap
  · exact foldl_min_le_init masks _ _ cap

private theorem foldl_min_le_iff (l : List ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (init r : ℕ) :
    l.foldl (fun acc m => if p m then min acc (f m) else acc) init ≤ r ↔
      init ≤ r ∨ ∃ m ∈ l, p m = true ∧ f m ≤ r := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    cases hp : p a
    · simp [hp]
    · simp only [hp, ↓reduceIte, min_le_iff, List.mem_cons, exists_eq_or_imp, true_and]
      tauto

private theorem dpVal_le_iff_exactCoverDP_le {S : SetSystem}
    (hU : S.ground.Nodup) (hF : ∀ F ∈ S.sets, ∀ u ∈ F, u ∈ S.ground) :
    let cap := S.ground.length + 1
    let masks := S.sets.map (setMask S.ground)
    let ℱ := (S.sets.map List.toFinset).toFinset
    ∀ mask < 2 ^ S.ground.length, ∀ r ≤ S.ground.length,
      List.courseOfValuesVal (exactCoverDPStep cap masks) mask ≤ r ↔
        exactCoverDP ℱ (maskToFinset S.ground mask) ≤ (r : WithTop ℕ) := by
  intro cap masks ℱ mask
  induction mask using Nat.strong_induction_on with
  | ind mask ih =>
    intro hlt r hr
    by_cases h0 : mask = 0
    · subst h0
      simp [List.courseOfValuesVal, exactCoverDPStep, maskToFinset_zero, exactCoverDP_empty]
    · have hpos : 0 < mask := Nat.pos_of_ne_zero h0
      have hXne : maskToFinset S.ground mask ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp (maskToFinset_nonempty_of_pos hpos hlt)
      rw [exactCoverDP_of_ne_empty ℱ hXne, finset_inf_le_coe_iff]
      simp only [List.courseOfValuesVal, exactCoverDPStep, List.length_courseOfValues,
        beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_min_le_iff]
      have hcapr : ¬ cap ≤ r := by omega
      simp only [hcapr, false_or, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
      constructor
      · rintro ⟨m, hm_mem, ⟨hm0, hsub⟩, hstep⟩
        obtain ⟨F, hFmem, rfl⟩ := List.mem_map.mp hm_mem
        have hFU := hF F hFmem
        have hFne : F.toFinset.Nonempty := (setMask_ne_zero_iff hFU).mp hm0
        have hFsubX : F.toFinset ⊆ maskToFinset S.ground mask :=
          (setMask_and_eq_iff hU hFU mask).mp hsub
        have hmle : setMask S.ground F ≤ mask := (sub_eq_xor_of_and_eq hsub).1
        have hprev_lt : mask - setMask S.ground F < mask := by omega
        rw [min_eq_right hmle, List.getD_courseOfValues _ _ hprev_lt] at hstep
        have hdp_prev :=
          (ih (mask - setMask S.ground F) hprev_lt (hprev_lt.trans hlt) (r - 1) (by omega)).mp
            (by omega)
        rw [maskToFinset_sub_setMask hsub] at hdp_prev
        have hfilt : F.toFinset ∈ ℱ.filter fun G => G.Nonempty ∧ G ⊆ maskToFinset S.ground mask :=
          Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨F, hFmem, rfl⟩), hFne, hFsubX⟩
        exact ⟨⟨F.toFinset, hfilt⟩, Finset.mem_attach _ _,
          (withTop_add_one_le_coe_iff _ r).mpr ⟨r - 1, by omega, hdp_prev⟩⟩
      · rintro ⟨⟨G, hGmem⟩, -, hle⟩
        obtain ⟨hGℱ, hGne, hGsub⟩ := Finset.mem_filter.mp hGmem
        obtain ⟨F, hFmem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hGℱ)
        have hFU := hF F hFmem
        have hm0 : setMask S.ground F ≠ 0 := (setMask_ne_zero_iff hFU).mpr hGne
        have hsub : (setMask S.ground F &&& mask) = setMask S.ground F :=
          (setMask_and_eq_iff hU hFU mask).mpr hGsub
        have hmle : setMask S.ground F ≤ mask := (sub_eq_xor_of_and_eq hsub).1
        have hprev_lt : mask - setMask S.ground F < mask := by omega
        obtain ⟨r', rfl, hdp_prev⟩ := (withTop_add_one_le_coe_iff _ r).mp hle
        rw [← maskToFinset_sub_setMask hsub] at hdp_prev
        have hval_prev :=
          (ih (mask - setMask S.ground F) hprev_lt (hprev_lt.trans hlt) r' (by omega)).mpr hdp_prev
        refine ⟨setMask S.ground F, List.mem_map.mpr ⟨F, hFmem, rfl⟩, ⟨hm0, hsub⟩, ?_⟩
        rw [min_eq_right hmle, List.getD_courseOfValues _ _ hprev_lt]
        omega

theorem exactCoverDecidePad_eq_true_iff (x : SetSystem × ℕ) :
    exactCoverDecidePad (x, 2 ^ exactCoverPadExp x) = true ↔ x ∈ ExactCoverLang := by
  rcases x with ⟨S, k⟩
  rw [mem_ExactCoverLang_iff_hasExactCover]
  unfold exactCoverDecidePad
  dsimp only
  by_cases hvalid : setSystemValid S && decide (S.ground.length ≤ k * maxSetLen S)
  · simp only [hvalid, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    simp only [Bool.and_eq_true, setSystemValid_eq_true_iff, decide_eq_true_eq] at hvalid
    obtain ⟨⟨hUnodup, hFvalid⟩, hle⟩ := hvalid
    have hexp : exactCoverPadExp (S, k) = S.ground.length := by
      simp [exactCoverPadExp, hle]
    rw [hexp]
    have hpow : 0 < 2 ^ S.ground.length := Nat.two_pow_pos _
    have hlast : 2 ^ S.ground.length - 1 < 2 ^ S.ground.length := by omega
    rw [List.getD_courseOfValues _ _ hlast]
    have hUcard : S.ground.toFinset.card = S.ground.length :=
      List.toFinset_card_of_nodup hUnodup
    have hdp := dpVal_le_iff_exactCoverDP_le hUnodup (fun F hF => (hFvalid F hF).2)
      (2 ^ S.ground.length - 1) hlast (min S.ground.length k) (min_le_left _ _)
    rw [maskToFinset_full, exactCoverDP_le_iff] at hdp
    have hcov_iff :
        HasExactCover S.ground.toFinset (S.sets.map List.toFinset).toFinset
          (min S.ground.length k) ↔
        HasExactCover S.ground.toFinset (S.sets.map List.toFinset).toFinset k := by
      rw [← hUcard, ← hasExactCover_min_card_iff]
    rw [hcov_iff] at hdp
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨hUnodup, hFvalid, hdp.mp (le_min h1 h2)⟩
    · rintro ⟨-, -, hcov⟩
      have hval := hdp.mpr hcov
      exact ⟨hval.trans (min_le_left _ _), hval.trans (min_le_right _ _)⟩
  · simp only [hvalid, Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨hUnodup, hFvalid, hcov⟩
    apply hvalid
    simp only [Bool.and_eq_true, setSystemValid_eq_true_iff, decide_eq_true_eq]
    refine ⟨⟨hUnodup, hFvalid⟩, ?_⟩
    by_contra hgt
    push Not at hgt
    have hUcard : S.ground.toFinset.card = S.ground.length :=
      List.toFinset_card_of_nodup hUnodup
    have hmax : maxSubsetCard (S.sets.map List.toFinset).toFinset ≤ maxSetLen S := by
      rw [maxSubsetCard, Finset.sup_le_iff]
      intro A hA
      obtain ⟨F, hF, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hA)
      rw [List.toFinset_card_of_nodup (hFvalid F hF).1]
      exact length_le_maxSetLen hF
    have hgt' : k * maxSubsetCard (S.sets.map List.toFinset).toFinset < S.ground.toFinset.card := by
      rw [hUcard]
      exact (Nat.mul_le_mul_left k hmax).trans_lt hgt
    exact proposition_size_bound_rejection hgt' hcov

/-! #### Polynomial-Time Certificates and FPT Membership -/

private theorem computableInPolyTime_sizeBound :
    ComputableInPolyTime (fun x : SetSystem × ℕ => decide (x.1.ground.length ≤ x.2 * maxSetLen x.1))
      encSetCover encBool := by
  have hU : ComputableInPolyTime (fun x : SetSystem × ℕ => x.1.ground.length)
      encSetCover encNat :=
    unary_to_binary.comp ((length encNat).comp
      (computableInPolyTime_setSystemGround.comp (fst encSetSystem encNat)))
  have hmax : ComputableInPolyTime (fun x : SetSystem × ℕ => maxSetLen x.1)
      encSetCover encNat :=
    unary_to_binary.comp (computableInPolyTime_maxSetLen.comp (fst encSetSystem encNat))
  exact binary_le' hU (binary_mul' (snd encSetSystem encNat) hmax)

private theorem computableInPolyTime_exactCoverPadExp :
    ComputableInPolyTime exactCoverPadExp encSetCover encUnary := by
  unfold exactCoverPadExp
  exact ComputableInPolyTime.ite computableInPolyTime_sizeBound
    ((length encNat).comp (computableInPolyTime_setSystemGround.comp (fst encSetSystem encNat)))
    (const 0)

private theorem computableInPolyTime_setMask :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => setMask p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encNat := by
  unfold setMask
  have hbits : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => p.1.map fun u => decide (u ∈ p.2))
      (encPair (encList encNat) (encList encNat)) encBits :=
    mapToBitsWithInput (fst _ _) (by fun_prop)
  exact bitsToNat.comp hbits

private theorem computableInPolyTime_exactCoverDPStep :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ => exactCoverDPStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encNat)) (encList encUnary)) encUnary := by
  unfold exactCoverDPStep
  let encP := encPair (encPair encUnary (encList encNat)) (encList encUnary)
  let encPar := encPair encUnary (encList encUnary)
  let encQ := encPair (encPair encPar encUnary) encNat
  have hcond0 : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.2.length == 0)
      encP encBool :=
    unary_beq ((length encUnary).comp (snd _ _)) (const 0)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × ℕ) × ℕ =>
        if (q.2 != 0) && ((q.2 &&& q.1.1.2.length) == q.2) then
          min q.1.2 (q.1.1.2.getD (q.1.1.2.length - min q.1.1.2.length q.2) 0 + 1)
        else q.1.2)
      encQ encUnary := by
    have hT : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => q.1.1.2)
        encQ (encList encUnary) :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hacc : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (snd _ _).comp (fst _ _)
    have hm : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => q.2) encQ encNat :=
      snd _ _
    have hlenU : ComputableInPolyTime (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => q.1.1.2.length)
        encQ encUnary :=
      (length encUnary).comp hT
    have hcond : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × ℕ) × ℕ => (q.2 != 0) && ((q.2 &&& q.1.1.2.length) == q.2))
        encQ encBool :=
      bool_and.comp ((ComputableInPolyTime.bne hm (const 0)).prod
        (ComputableInPolyTime.beq (binary_and' hm (unary_to_binary.comp hlenU)) hm))
    have hget : ComputableInPolyTime
        (fun q : ((ℕ × List ℕ) × ℕ) × ℕ =>
          q.1.1.2.getD (q.1.1.2.length - min q.1.1.2.length q.2) 0)
        encQ encUnary :=
      listGetDWithInput hT (unary_sub' hlenU (binary_min_unary' hlenU hm)) 0
    exact ComputableInPolyTime.ite hcond (unary_min' hacc (unary_add' hget (const 1))) hacc
  have hcapP : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ => p.1.1) encP encUnary :=
    (fst _ _).comp (fst _ _)
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × List ℕ =>
        p.1.2.foldl
          (fun acc m =>
            if (m != 0) && ((m &&& p.2.length) == m) then
              min acc (p.2.getD (p.2.length - min p.2.length m) 0 + 1)
            else acc)
          p.1.1)
      encP encUnary := by
    refine foldlWith (encA := encNat) (encL := encList encNat) (encB := encUnary)
      (encP := encPar) (par := fun p : (ℕ × List ℕ) × List ℕ => (p.1.1, p.2))
      (list := fun p => p.1.2) (init := fun p => p.1.1)
      (step := fun par acc m =>
        if (m != 0) && ((m &&& par.2.length) == m) then
          min acc (par.2.getD (par.2.length - min par.2.length m) 0 + 1)
        else acc)
      (hcapP.prod (snd _ _)) ((snd _ _).comp (fst _ _)) hcapP hstep
      (B := fun p => p.1.1) hcapP.polyBounded fun p i _ => ?_
    simpa only [encUnary_apply, List.length_replicate] using
      foldl_min_le_init (p.1.2.take i) _ _ p.1.1
  exact ComputableInPolyTime.ite hcond0 (const 0) hfold

private theorem computableInPolyTime_exactCoverDecidePad :
    ComputableInPolyTime exactCoverDecidePad (encPair encSetCover encUnary) encBool := by
  unfold exactCoverDecidePad
  let encIn := encPair encSetCover encUnary
  have hS : ComputableInPolyTime (fun x : (SetSystem × ℕ) × ℕ => x.1.1) encIn encSetSystem :=
    (fst encSetSystem encNat).comp (fst encSetCover encUnary)
  have hk : ComputableInPolyTime (fun x : (SetSystem × ℕ) × ℕ => x.1.2) encIn encNat :=
    (snd encSetSystem encNat).comp (fst encSetCover encUnary)
  have hpad : ComputableInPolyTime (fun x : (SetSystem × ℕ) × ℕ => x.2) encIn encUnary :=
    snd encSetCover encUnary
  have hUlen : ComputableInPolyTime (fun x : (SetSystem × ℕ) × ℕ => x.1.1.ground.length)
      encIn encUnary :=
    (length encNat).comp (computableInPolyTime_setSystemGround.comp hS)
  have hcap : ComputableInPolyTime (fun x : (SetSystem × ℕ) × ℕ => x.1.1.ground.length + 1)
      encIn encUnary :=
    unary_add' hUlen (const 1)
  have hmasks : ComputableInPolyTime
      (fun x : (SetSystem × ℕ) × ℕ => x.1.1.sets.map (setMask x.1.1.ground))
      encIn (encList encNat) :=
    mapWith computableInPolyTime_setMask
      (computableInPolyTime_setSystemGround.comp hS)
      (computableInPolyTime_setSystemSets.comp hS)
  have htable : ComputableInPolyTime
      (fun x : (SetSystem × ℕ) × ℕ =>
        List.courseOfValues
          (exactCoverDPStep (x.1.1.ground.length + 1) (x.1.1.sets.map (setMask x.1.1.ground)))
          x.2)
      encIn (encList encUnary) := by
    refine courseOfValuesWith (encIn := encIn) (encPar := encPair encUnary (encList encNat))
      (encElem := encUnary)
      (par := fun x : (SetSystem × ℕ) × ℕ =>
        (x.1.1.ground.length + 1, x.1.1.sets.map (setMask x.1.1.ground)))
      (count := Prod.snd) (step := fun p T => exactCoverDPStep p.1 p.2 T)
      (hcap.prod hmasks) hpad computableInPolyTime_exactCoverDPStep
      (elemBound := fun x => x.1.1.ground.length + 1) hcap.polyBounded fun x i _ => ?_
    simpa only [encUnary_apply, List.length_replicate, List.courseOfValuesVal] using
      exactCoverDPStep_le (x.1.1.ground.length + 1) (x.1.1.sets.map (setMask x.1.1.ground)) _
  have hans := listGetDWithInput htable (unary_sub' hpad (const 1)) 0
  have hcheck := bool_and.comp
    ((unary_le' hans hUlen).prod (binary_le' (unary_to_binary.comp hans) hk))
  have hcond := bool_and.comp
    ((computableInPolyTime_setSystemValid.comp hS).prod
      (computableInPolyTime_sizeBound.comp (fst encSetCover encUnary)))
  exact ComputableInPolyTime.ite hcond hcheck (const false)

/-- **FPT in `k * δ`.** `(k, δ)`-Exact Cover is fixed-parameter tractable when parameterized by
`k * δ`. -/
theorem theorem_exact_cover_mem_FPT :
    ExactCoverLang ∈ FPT encSetCover paramKDelta := by
  rw [mem_FPT_iff_computableInFPTTime]
  refine ⟨fun x => exactCoverDecidePad (x, 2 ^ exactCoverPadExp x), ?_, fun x =>
    (exactCoverDecidePad_eq_true_iff x).symm⟩
  exact PaperLib.Computability.computableInFPTTime_of_computableInPolyTime_pad
    (h := id) computableInPolyTime_exactCoverDecidePad computableInPolyTime_exactCoverPadExp
    exactCoverPadExp_le_paramKDelta

/-- **FPT in combined parameter `k + δ`.** `(k, δ)`-Exact Cover is fixed-parameter tractable when
parameterized by the combined parameter `k + δ`. -/
theorem theorem_exact_cover_mem_FPT_combined :
    ExactCoverLang ∈ FPT encSetCover paramKPlusDelta :=
  FPT_subset_FPT_of_le_comp (h := fun t => t ^ 2)
    (fun x => by
      dsimp only [paramKDelta, paramKPlusDelta]
      nlinarith)
    theorem_exact_cover_mem_FPT

/-! ### Part 4: Unconditional Non-Degenerate YES and NO Witnesses -/

/-- Non-degenerate YES witness for abstract `(k, δ)`-Exact Cover: `{0, 1, 2, 3, 4, 5}` is exactly
covered by two disjoint 3-sets from a 3-set family of size 3. -/
theorem exactCover_yes_witness :
    HasExactCover ({0, 1, 2, 3, 4, 5} : Finset ℕ)
      ({{0, 1, 2}, {3, 4, 5}, {1, 2, 3}} : Finset (Finset ℕ)) 2 := by
  refine ⟨{{0, 1, 2}, {3, 4, 5}}, ⟨by decide, ?_, by decide⟩, by decide⟩
  intro A hA B hB hne
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact absurd rfl hne
  · decide
  · decide
  · exact absurd rfl hne

/-- Non-degenerate NO witness for abstract `(k, δ)`-Exact Cover via size-bound rejection:
`k * δ = 2 * 3 = 6 < 7 = |U|`. -/
theorem exactCover_no_witness :
    ¬ HasExactCover ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ)
      ({{0, 1, 2}, {3, 4, 5}, {4, 5, 6}} : Finset (Finset ℕ)) 2 :=
  proposition_size_bound_rejection (by decide)

/-- Non-degenerate YES witness for `ExactCoverDelta3Lang` (and `ExactCoverLang`) with `|D| = 2`
and `δ = 3`. -/
theorem exactCoverDelta3Lang_yes_witness :
    ({ ground := [0, 1, 2, 3, 4, 5], sets := [[0, 1, 2], [3, 4, 5], [1, 2, 3]] }, 2) ∈
      ExactCoverDelta3Lang := by
  refine ⟨?_, by decide⟩
  rw [mem_ExactCoverLang_iff_hasExactCover]
  refine ⟨by decide, by decide, ?_⟩
  simpa using exactCover_yes_witness

/-- Non-degenerate NO witness for `ExactCoverLang` with `|U| = 4 ≤ 2 * 3 = k * δ` (passes the
size-bound check, yet admits no exact cover). -/
theorem exactCoverLang_no_witness :
    ({ ground := [0, 1, 2, 3], sets := [[0, 1, 2], [0, 1, 3]] }, 2) ∉ ExactCoverLang := by
  rintro ⟨-, -, D, hDsub, -, hDcov⟩
  have hmem : ∀ F ∈ D, F = [0, 1, 2] ∨ F = [0, 1, 3] := fun F hF => by
    simpa using hDsub F hF
  have h0 := hDcov 0 (by decide)
  rw [Finset.filter_true_of_mem fun F hF => by rcases hmem F hF with rfl | rfl <;> decide] at h0
  obtain ⟨F, rfl⟩ := Finset.card_eq_one.mp h0
  rcases hmem F (Finset.mem_singleton_self F) with rfl | rfl
  · simpa [Finset.filter_singleton] using hDcov 3 (by decide)
  · simpa [Finset.filter_singleton] using hDcov 2 (by decide)

end Papers.arxiv_2604_23984
