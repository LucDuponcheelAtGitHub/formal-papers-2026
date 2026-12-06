module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Goldbring, "Computable presentations
   of reduced group C*-algebras of groups with the rapid decay property", arXiv:2610.05990,
   https://arxiv.org/abs/2610.05990v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05990.Defs

import TauCeti.Computability.RE

/-!
# Computability of Group Sobolev Norms Squared

Effective computation of the rational squared Sobolev norm $\|x\|_{H^s}^2 \in \mathbb{Q}$ from a
word-problem decision oracle (`RD.tex`, `arXiv:2610.05990v1`, lines 195–197, Lemma 2.2):

- Elementary word-problem-driven group-algebra arithmetic over `Fin k`: `findInvLetter`,
  `invWordByWP`, `sameElemByWP`, `dedupWordsByWP`, `coeffAtWordByWP`, `allFinWords`,
  `wordLengthByWP`, and `sobolevNormSqByWP`.
- Exact agreement of `sobolevNormSqByWP` with the real Sobolev norm squared
  (`cast_sobolevNormSqByWP_eq`), computability (`computable_sobolevNormSqByWP_param`,
  `computable_sobolevNormSqByWP`), and uniform partial-recursive evaluation `sobolevNormSqByCode`
  given a `Nat.Partrec.Code` (`partrec_sobolevNormSqByCode`, `sobolevNormSqByCode_eq_some`).
- Valuation bridge `exists_fin_wordProblem_bridge` and existential computability theorem
  `exists_computable_sobolevNormSq`.

## Main declarations

- `Papers.arxiv_2610_05990.sobolevNormSqByWP`, `sobolevNormSqByWP_nonneg`,
  `cast_sobolevNormSqByWP_eq`, `computable_sobolevNormSqByWP_param`,
  `computable_sobolevNormSqByWP`.
- `Papers.arxiv_2610_05990.sobolevNormSqByCode`,
  `partrec_sobolevNormSqByCode`, `sobolevNormSqByCode_eq_some`.
- `Papers.arxiv_2610_05990.exists_fin_wordProblem_bridge`,
  `Papers.arxiv_2610_05990.exists_computable_sobolevNormSq`.

## Source correspondence

- `RD.tex` (`arXiv:2610.05990v1`, lines 195–197).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_05990

open Computability
open scoped Papers.arxiv_2610_05990 Pointwise

section SobolevComputability

/-- Searches `Fin k` using `wp` for an inverse letter of `i`. -/
def findInvLetter (k : ℕ) (wp : List (Fin k) → Bool) (i : Fin k) : Fin k :=
  ((List.finRange k).find? fun j ↦ wp [i, j]).getD i

/-- Definitional unfolding of `findInvLetter`. -/
theorem findInvLetter_def (k : ℕ) (wp : List (Fin k) → Bool) (i : Fin k) :
    findInvLetter k wp i = ((List.finRange k).find? fun j ↦ wp [i, j]).getD i := by
  rw [findInvLetter]

/-- Formal word inversion on `List (Fin k)` induced by `findInvLetter`. -/
def invWordByWP (k : ℕ) (wp : List (Fin k) → Bool) (w : List (Fin k)) : List (Fin k) :=
  w.reverse.map (findInvLetter k wp)

/-- Definitional unfolding of `invWordByWP`. -/
theorem invWordByWP_def (k : ℕ) (wp : List (Fin k) → Bool) (w : List (Fin k)) :
    invWordByWP k wp w = w.reverse.map (findInvLetter k wp) := by
  rw [invWordByWP]

/-- Equivalence test on `List (Fin k)` via `wp (u ++ invWordByWP k wp v)`. -/
def sameElemByWP (k : ℕ) (wp : List (Fin k) → Bool) (u v : List (Fin k)) : Bool :=
  wp (u ++ invWordByWP k wp v)

/-- Definitional unfolding of `sameElemByWP`. -/
theorem sameElemByWP_def (k : ℕ) (wp : List (Fin k) → Bool) (u v : List (Fin k)) :
    sameElemByWP k wp u v = wp (u ++ invWordByWP k wp v) := by
  rw [sameElemByWP]

/-- Deduplicates a list of words modulo `sameElemByWP`. -/
def dedupWordsByWP (k : ℕ) (wp : List (Fin k) → Bool) (ws : List (List (Fin k))) :
    List (List (Fin k)) :=
  ws.foldr (fun w rest ↦ bif rest.any (sameElemByWP k wp w) then rest else w :: rest) []

/-- Definitional unfolding of `dedupWordsByWP`. -/
theorem dedupWordsByWP_def (k : ℕ) (wp : List (Fin k) → Bool) (ws : List (List (Fin k))) :
    dedupWordsByWP k wp ws =
      ws.foldr (fun w rest ↦ bif rest.any (sameElemByWP k wp w) then rest else w :: rest) [] := by
  rw [dedupWordsByWP]

/-- Sums coefficients of terms in `x` whose words match `u` modulo `sameElemByWP`. -/
def coeffAtWordByWP (k : ℕ) (wp : List (Fin k) → Bool) (x : FormalComb (Fin k))
    (u : List (Fin k)) : GaussianRat :=
  (x.map fun p ↦ bif sameElemByWP k wp p.2 u then p.1 else 0).sum

/-- Definitional unfolding of `coeffAtWordByWP`. -/
theorem coeffAtWordByWP_def (k : ℕ) (wp : List (Fin k) → Bool) (x : FormalComb (Fin k))
    (u : List (Fin k)) :
    coeffAtWordByWP k wp x u =
      (x.map fun p ↦ bif sameElemByWP k wp p.2 u then p.1 else 0).sum := by
  rw [coeffAtWordByWP]

/-- Exhaustive list of all words over `Fin k` of length `m`. -/
def allFinWords : (k : ℕ) → ℕ → List (List (Fin k))
  | _, 0 => [[]]
  | k, m + 1 => (List.finRange k).flatMap fun i ↦ (allFinWords k m).map (i :: ·)

/-- Minimal word length of `u : List (Fin k)` by bounded search over `allFinWords`. -/
def wordLengthByWP (k : ℕ) (wp : List (Fin k) → Bool) (u : List (Fin k)) : ℕ :=
  ((List.range (u.length + 1)).find? fun m ↦ (allFinWords k m).any (sameElemByWP k wp u)).getD
    u.length

/-- Definitional unfolding of `wordLengthByWP`. -/
theorem wordLengthByWP_def (k : ℕ) (wp : List (Fin k) → Bool) (u : List (Fin k)) :
    wordLengthByWP k wp u =
      ((List.range (u.length + 1)).find? fun m ↦
        (allFinWords k m).any (sameElemByWP k wp u)).getD u.length := by
  rw [wordLengthByWP]

/-- Explicit rational-valued Sobolev norm squared $\|x\|_{H^s}^2 \in \mathbb{Q}$ computed purely
from `k` and `wp`. -/
def sobolevNormSqByWP (k : ℕ) (wp : List (Fin k) → Bool) (x : FormalComb (Fin k))
    (s : ℕ) : ℚ :=
  ((dedupWordsByWP k wp (x.map Prod.snd)).map fun u ↦
    gaussianRatNormSq (coeffAtWordByWP k wp x u) *
      ((1 + wordLengthByWP k wp u : ℕ) : ℚ) ^ (2 * s)).sum

/-- Definitional unfolding of `sobolevNormSqByWP`. -/
theorem sobolevNormSqByWP_def (k : ℕ) (wp : List (Fin k) → Bool) (x : FormalComb (Fin k))
    (s : ℕ) :
    sobolevNormSqByWP k wp x s =
      ((dedupWordsByWP k wp (x.map Prod.snd)).map fun u ↦
        gaussianRatNormSq (coeffAtWordByWP k wp x u) *
          ((1 + wordLengthByWP k wp u : ℕ) : ℚ) ^ (2 * s)).sum := by
  rw [sobolevNormSqByWP]

private lemma mem_allFinWords_iff {k m : ℕ} {w : List (Fin k)} :
    w ∈ allFinWords k m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [allFinWords, List.length_eq_zero_iff]
  | succ m ih =>
    rw [allFinWords, List.mem_flatMap]; cases w with
    | nil => simp
    | cons a u =>
      simp only [List.mem_map, List.mem_finRange, true_and, List.length_cons, Nat.succ.injEq]
      exact ⟨fun ⟨i, u', hu', h⟩ ↦ by injection h with _ hu; exact hu ▸ ih.mp hu',
        fun hu ↦ ⟨a, u, ih.mpr hu, rfl⟩⟩

private lemma dedupWordsByWP_mem_subset {k : ℕ} (wp : List (Fin k) → Bool) :
    ∀ ws : List (List (Fin k)), ∀ w ∈ dedupWordsByWP k wp ws, w ∈ ws
  | [], _, h => by simp [dedupWordsByWP_def] at h
  | a :: l, w, h => by
    dsimp only [dedupWordsByWP, List.foldr_cons] at h
    cases hc : (dedupWordsByWP k wp l).any (sameElemByWP k wp a) <;>
      simp only [dedupWordsByWP] at hc
    · rw [hc, Bool.cond_false] at h
      exact (List.mem_cons.mp h).elim (fun h' ↦ h' ▸ List.mem_cons_self)
        (fun h' ↦ List.mem_cons_of_mem a (dedupWordsByWP_mem_subset wp l w h'))
    · rw [hc, Bool.cond_true] at h
      exact List.mem_cons_of_mem a (dedupWordsByWP_mem_subset wp l w h)

private lemma findInvLetter_spec {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1) (i : Fin k) :
    val (findInvLetter k wp i) = (val i)⁻¹ := by
  have hex : ∃ j ∈ List.finRange k, wp [i, j] = true := by
    have hinv : (val i)⁻¹ ∈ (Set.range val)⁻¹ := Set.inv_mem_inv.mpr ⟨i, rfl⟩
    rw [hS.inv_eq] at hinv; obtain ⟨j, hj⟩ := hinv
    exact ⟨j, List.mem_finRange j, (hwp [i, j]).mpr (by simp [hj])⟩
  obtain ⟨j₀, hj₀⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hwp0 : wp [i, j₀] = true := List.find?_some (p := fun j ↦ wp [i, j]) hj₀
  have hspec := (hwp [i, j₀]).mp hwp0
  have hget : findInvLetter k wp i = j₀ := by simp [findInvLetter_def, hj₀]
  rw [hget]; simp only [evalWord_cons, evalWord_nil, mul_one] at hspec
  exact eq_inv_of_mul_eq_one_right hspec

private lemma evalWord_invWordByWP {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1) (w : List (Fin k)) :
    evalWord val (invWordByWP k wp w) = (evalWord val w)⁻¹ := by
  induction w with
  | nil => simp [invWordByWP_def]
  | cons i w ih =>
    simp only [invWordByWP_def, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      evalWord_append, evalWord_cons, evalWord_nil, mul_one] at ih ⊢
    rw [ih, findInvLetter_spec hS hwp i, mul_inv_rev]

private lemma sameElemByWP_iff {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    (u v : List (Fin k)) :
    sameElemByWP k wp u v = true ↔ evalWord val u = evalWord val v := by
  rw [sameElemByWP_def, hwp, evalWord_append, evalWord_invWordByWP hS hwp, mul_inv_eq_one]

private lemma dedupWordsByWP_spec {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1) :
    ∀ ws : List (List (Fin k)),
      ((dedupWordsByWP k wp ws).map (evalWord val)).Nodup ∧
      ∀ w ∈ ws, evalWord val w ∈ (dedupWordsByWP k wp ws).map (evalWord val)
  | [] => by simp [dedupWordsByWP_def]
  | w :: ws => by
    obtain ⟨hnodup, hcov⟩ := dedupWordsByWP_spec hS hwp ws
    dsimp only [dedupWordsByWP, List.foldr_cons]
    change ((bif (dedupWordsByWP k wp ws).any (sameElemByWP k wp w) then
        dedupWordsByWP k wp ws else w :: dedupWordsByWP k wp ws).map (evalWord val)).Nodup ∧
      ∀ u ∈ w :: ws, evalWord val u ∈
        (bif (dedupWordsByWP k wp ws).any (sameElemByWP k wp w) then
          dedupWordsByWP k wp ws else w :: dedupWordsByWP k wp ws).map (evalWord val)
    set rest := dedupWordsByWP k wp ws
    cases hany : rest.any (sameElemByWP k wp w)
    · rw [Bool.cond_false]
      have hnotmem : evalWord val w ∉ rest.map (evalWord val) := fun hmem ↦ by
        obtain ⟨v, hv_mem, hveq⟩ := List.mem_map.mp hmem
        have ht : rest.any (sameElemByWP k wp w) = true :=
          List.any_eq_true.mpr ⟨v, hv_mem, (sameElemByWP_iff hS hwp w v).mpr hveq.symm⟩
        simp [ht] at hany
      refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnodup⟩, fun u hu ↦ (List.mem_cons.mp hu).elim
        (fun h ↦ h ▸ List.mem_map.mpr ⟨u, List.mem_cons_self, rfl⟩)
        (fun hu' ↦ by
          obtain ⟨v, hv1, hv2⟩ := List.mem_map.mp (hcov u hu')
          exact List.mem_map.mpr ⟨v, List.mem_cons_of_mem w hv1, hv2⟩)⟩
    · rw [Bool.cond_true]
      obtain ⟨v, hv_mem, hveq⟩ := List.any_eq_true.mp hany
      rw [sameElemByWP_iff hS hwp] at hveq
      refine ⟨hnodup, fun u hu ↦ (List.mem_cons.mp hu).elim
        (fun h ↦ h ▸ List.mem_map.mpr ⟨v, hv_mem, hveq.symm⟩) (hcov u)⟩

private lemma gaussianRatToComplex_coeffAtWordByWP {G : Type*} [Group G] {k : ℕ}
    {val : Fin k → G} (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    (x : FormalComb (Fin k)) (u : List (Fin k)) :
    gaussianRatToComplex (coeffAtWordByWP k wp x u) =
      (evalFormalComb val x).coeff (evalWord val u) := by
  classical
  induction x with
  | nil => simp [coeffAtWordByWP_def]
  | cons p x ih =>
    rw [coeffAtWordByWP_def, List.map_cons, List.sum_cons, map_add, ← coeffAtWordByWP_def, ih,
      evalFormalComb_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single]
    congr 1
    by_cases h : evalWord val p.2 = evalWord val u
    · have ht : sameElemByWP k wp p.2 u = true := (sameElemByWP_iff hS hwp p.2 u).mpr h
      simp [ht, h]
    · have hf : sameElemByWP k wp p.2 u = false :=
        Bool.eq_false_iff.mpr fun ht ↦ h ((sameElemByWP_iff hS hwp p.2 u).mp ht)
      simp [hf, h]

private lemma find?_range_spec {p : ℕ → Bool} :
    ∀ {n m : ℕ}, (List.range n).find? p = some m → m < n ∧ p m = true ∧ ∀ j < m, p j = false
  | 0, _, h => by simp at h
  | n + 1, m, h => by
    rw [List.range_succ, List.find?_append] at h
    cases h1 : (List.range n).find? p with
    | some k =>
      rw [h1, Option.some_or, Option.some.injEq] at h; subst h
      obtain ⟨hk1, hk2, hk3⟩ := find?_range_spec h1
      exact ⟨hk1.trans (Nat.lt_succ_self n), hk2, hk3⟩
    | none =>
      rw [h1, Option.none_or] at h
      cases hp : p n
      · simp [hp] at h
      · simp only [List.find?_cons, hp, Option.some.injEq] at h; subst h
        exact ⟨Nat.lt_succ_self n, hp, fun j hj ↦
          Bool.eq_false_iff.mpr (List.find?_eq_none.mp h1 j (List.mem_range.mpr hj))⟩

private lemma wordLengthByWP_eq_wordLength {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    (u : List (Fin k)) :
    wordLengthByWP k wp u = Group.wordLength (Set.range val) (evalWord val u) := by
  let test : ℕ → Bool := fun m ↦ (allFinWords k m).any (sameElemByWP k wp u)
  have htest_true : ∀ m, test m = true ↔
      ∃ w : List (Fin k), w.length = m ∧ evalWord val w = evalWord val u := fun m ↦ by
    dsimp only [test]; rw [List.any_eq_true]
    exact ⟨fun ⟨w, hw1, hw2⟩ ↦ ⟨w, mem_allFinWords_iff.mp hw1,
        ((sameElemByWP_iff hS hwp u w).mp hw2).symm⟩,
      fun ⟨w, hw1, hw2⟩ ↦ ⟨w, mem_allFinWords_iff.mpr hw1,
        (sameElemByWP_iff hS hwp u w).mpr hw2.symm⟩⟩
  obtain ⟨m₀, hm₀⟩ := Option.isSome_iff_exists.mp <| List.find?_isSome.mpr
    ⟨u.length, List.mem_range.mpr (Nat.lt_succ_self _), (htest_true u.length).mpr ⟨u, rfl, rfl⟩⟩
  obtain ⟨_, hm₀_true, hm₀_min⟩ := find?_range_spec hm₀
  obtain ⟨w₀, hw₀_len, hw₀_eq⟩ := (htest_true m₀).mp hm₀_true
  have hle₁ : Group.wordLength (Set.range val) (evalWord val u) ≤ m₀ := by
    rw [← hw₀_eq, ← hw₀_len]; exact wordLength_le_length_of_evalWord_eq rfl
  obtain ⟨wmin, hwmin_eq, hwmin_len⟩ :=
    exists_list_evalWord_eq_length_eq_wordLength hS (evalWord val u)
  have hle₂ : m₀ ≤ Group.wordLength (Set.range val) (evalWord val u) := by
    by_contra! hgt
    have hfalse := hm₀_min _ hgt
    have htrue := (htest_true _).mpr ⟨wmin, hwmin_len, hwmin_eq⟩
    simp [htrue] at hfalse
  have hget : wordLengthByWP k wp u = m₀ := by
    rw [wordLengthByWP_def,
      show (fun m ↦ (allFinWords k m).any (sameElemByWP k wp u)) = test from rfl, hm₀]; rfl
  rw [hget]; exact le_antisymm hle₂ hle₁

/-- Nonnegativity of `sobolevNormSqByWP k wp x s`. -/
theorem sobolevNormSqByWP_nonneg (k : ℕ) (wp : List (Fin k) → Bool)
    (x : FormalComb (Fin k)) (s : ℕ) : 0 ≤ sobolevNormSqByWP k wp x s := by
  rw [sobolevNormSqByWP_def]
  refine List.sum_nonneg fun q hq ↦ ?_
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hq
  exact mul_nonneg (gaussianRatNormSq_nonneg _) (pow_nonneg (by positivity) _)

/-- Exact agreement of `sobolevNormSqByWP k wp x s` with the group Sobolev norm squared. -/
theorem cast_sobolevNormSqByWP_eq {G : Type*} [Group G] {k : ℕ} {val : Fin k → G}
    (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    {wp : List (Fin k) → Bool} (hwp : ∀ w, wp w = true ↔ evalWord val w = 1)
    (x : FormalComb (Fin k)) (s : ℕ) :
    ((sobolevNormSqByWP k wp x s : ℚ) : ℝ) =
      ∑ g ∈ (evalFormalComb val x).coeff.support,
        ‖(evalFormalComb val x).coeff g‖ ^ 2 *
          (1 + (Group.wordLength (Set.range val) g : ℝ)) ^ (2 * (s : ℝ)) := by
  classical
  set f := evalFormalComb val x
  set reps := dedupWordsByWP k wp (x.map Prod.snd)
  obtain ⟨hnodup, hcov⟩ := dedupWordsByWP_spec hS hwp (x.map Prod.snd)
  have hsupp : f.coeff.support ⊆ (reps.map (evalWord val)).toFinset := by
    intro g hg; rw [List.mem_toFinset, List.mem_map]; by_contra! hnot
    have hg_zero : f.coeff g = 0 := by
      suffices h : ∀ y : FormalComb (Fin k),
          (∀ p ∈ y, evalWord val p.2 ≠ g) → (evalFormalComb val y).coeff g = 0 from
        h x fun p hp hpg ↦ by
          obtain ⟨u, hu1, hu2⟩ := List.mem_map.mp (hcov p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩))
          exact hnot u hu1 (hu2.trans hpg)
      intro y hy; induction y with
      | nil => simp
      | cons p y ihy =>
        rw [evalFormalComb_cons, MonoidAlgebra.coeff_add, Finsupp.add_apply,
          ihy (fun q hq ↦ hy q (List.mem_cons_of_mem p hq)), add_zero,
          MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm (hy p List.mem_cons_self))]
    exact (Finsupp.mem_support_iff.mp hg) hg_zero
  have hsum_eq :
      ∑ g ∈ (reps.map (evalWord val)).toFinset,
        ‖f.coeff g‖ ^ 2 * (1 + (Group.wordLength (Set.range val) g : ℝ)) ^ (2 * (s : ℝ)) =
      ∑ g ∈ f.coeff.support,
        ‖f.coeff g‖ ^ 2 * (1 + (Group.wordLength (Set.range val) g : ℝ)) ^ (2 * (s : ℝ)) := by
    symm; refine Finset.sum_subset hsupp fun g _ hg_not ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hg_not, norm_zero, sq, zero_mul, zero_mul]
  rw [← hsum_eq, sobolevNormSqByWP_def, Rat.cast_list_sum, List.map_map,
    List.sum_toFinset _ hnodup, List.map_map]
  congr 1; refine List.map_congr_left fun u _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [Rat.cast_mul, Rat.cast_pow, cast_gaussianRatNormSq,
    gaussianRatToComplex_coeffAtWordByWP hS hwp x u, wordLengthByWP_eq_wordLength hS hwp u]
  push_cast
  rw [← Real.rpow_natCast (1 + (Group.wordLength (Set.range val) (evalWord val u) : ℝ)) (2 * s)]
  congr 2; push_cast; ring

private lemma computable_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {p : α → β → Bool} (hL : Computable L) (hp : Computable₂ p) :
    Computable fun a ↦ (L a).any (p a) :=
  (Computable.list_foldr (Primrec.or.to_comp.comp Computable.fst Computable.snd).to₂ false |>.comp
    (Computable.list_map hL hp)).of_eq fun a ↦ by induction L a <;> simp [*]

private lemma computable_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {L : α → List β} {p : α → β → Bool} (hL : Computable L) (hp : Computable₂ p) :
    Computable fun a ↦ (L a).find? (p a) := by
  have hop : Computable₂ fun (q : α × β) (acc : Option β) ↦
      bif p q.1 q.2 then some q.2 else acc :=
    Computable.to₂ <| Computable.cond (hp.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst))
      (Computable.option_some.comp (Computable.snd.comp Computable.fst)) Computable.snd
  have hpair : Computable fun a ↦ (L a).map fun b ↦ (a, b) :=
    Computable.list_map hL (Computable.fst.pair Computable.snd).to₂
  refine ((Computable.list_foldr hop none).comp hpair).of_eq fun a ↦ ?_
  induction L a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons, List.find?_cons, ih]
    cases p a b <;> rfl

private lemma computable_allFinWords (k : ℕ) : Computable (allFinWords k) := by
  have hstep : Computable₂ fun (_ : ℕ) (p : ℕ × List (List (Fin k))) ↦
      (List.finRange k).flatMap fun i ↦ p.2.map (i :: ·) := by
    refine Computable₂.mk ?_
    have hrow : Computable₂ fun (q : (ℕ × (ℕ × List (List (Fin k)))) × Fin k)
        (u : List (Fin k)) ↦ q.2 :: u :=
      (Computable.list_cons.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂
    exact (Primrec.list_flatten.to_comp.comp (Computable.list_map
      (Computable.const (List.finRange k))
      (Computable.list_map (Computable.snd.comp (Computable.snd.comp Computable.fst))
        hrow).to₂)).of_eq fun _ ↦ rfl
  refine (Computable.nat_rec Computable.id (Computable.const ([[]] : List (List (Fin k))))
    hstep).of_eq fun m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => dsimp only [id_eq] at ih ⊢; rw [ih]; rfl

private lemma computable_sameElemByWP_param {α : Type*} [Primcodable α] {k : ℕ}
    {wp : α → List (Fin k) → Bool} (hwp : Computable₂ wp) :
    Computable fun q : α × List (Fin k) × List (Fin k) ↦ sameElemByWP k (wp q.1) q.2.1 q.2.2 := by
  have hfinv : Computable₂ fun (a : α) (i : Fin k) ↦ findInvLetter k (wp a) i :=
    Computable₂.mk <| (Primrec.option_getD.to_comp.comp
      (computable_list_find? (Computable.const (List.finRange k))
        (hwp.comp (Computable.fst.comp Computable.fst)
          (Computable.list_cons.comp (Computable.snd.comp Computable.fst)
            (Computable.list_cons.comp Computable.snd (Computable.const [])))).to₂)
      Computable.snd).of_eq fun _ ↦ rfl
  have hinvW : Computable₂ fun (a : α) (w : List (Fin k)) ↦ invWordByWP k (wp a) w :=
    Computable₂.mk <| (Computable.list_map (Primrec.list_reverse.to_comp.comp Computable.snd)
      (hfinv.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).of_eq fun _ ↦ rfl
  exact (hwp.comp Computable.fst
    (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
      (hinvW.comp Computable.fst (Computable.snd.comp Computable.snd)))).of_eq fun _ ↦ rfl

private lemma computable_dedupWordsByWP_param {α : Type*} [Primcodable α] {k : ℕ}
    {wp : α → List (Fin k) → Bool}
    (hsame : Computable fun q : α × List (Fin k) × List (Fin k) ↦
      sameElemByWP k (wp q.1) q.2.1 q.2.2) :
    Computable₂ fun (a : α) (ws : List (List (Fin k))) ↦ dedupWordsByWP k (wp a) ws := by
  have hany : Computable₂ fun (aw : α × List (Fin k)) (rest : List (List (Fin k))) ↦
      rest.any (sameElemByWP k (wp aw.1) aw.2) :=
    Computable₂.mk <| computable_list_any Computable.snd
      (hsame.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair Computable.snd))).to₂
  have hop : Computable₂ fun (aw : α × List (Fin k)) (rest : List (List (Fin k))) ↦
      bif rest.any (sameElemByWP k (wp aw.1) aw.2) then rest else aw.2 :: rest :=
    Computable.to₂ <| Computable.cond (hany.comp Computable.fst Computable.snd) Computable.snd
      (Computable.list_cons.comp (Computable.snd.comp Computable.fst) Computable.snd)
  have hpair : Computable fun p : α × List (List (Fin k)) ↦ p.2.map fun w ↦ (p.1, w) :=
    Computable.list_map Computable.snd
      ((Computable.fst.comp Computable.fst).pair Computable.snd).to₂
  refine Computable₂.mk <| ((Computable.list_foldr hop ([] : List (List (Fin k)))).comp
    hpair).of_eq fun p ↦ ?_
  rcases p with ⟨a, ws⟩; dsimp only
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, List.foldr_cons, dedupWordsByWP_def] at ih ⊢
    rw [ih]

private lemma computable_coeffAtWordByWP_param {α : Type*} [Primcodable α] {k : ℕ}
    {wp : α → List (Fin k) → Bool}
    (hsame : Computable fun q : α × List (Fin k) × List (Fin k) ↦
      sameElemByWP k (wp q.1) q.2.1 q.2.2) :
    Computable fun q : α × FormalComb (Fin k) × List (Fin k) ↦
      coeffAtWordByWP k (wp q.1) q.2.1 q.2.2 :=
  (computable_list_sum.comp <| Computable.list_map (Computable.fst.comp Computable.snd)
    (Computable.cond
      (hsame.comp ((Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp Computable.snd).pair
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      (Computable.fst.comp Computable.snd) (Computable.const (0 : GaussianRat))).to₂).of_eq
    fun _ ↦ rfl

private lemma computable_wordLengthByWP_param {α : Type*} [Primcodable α] {k : ℕ}
    {wp : α → List (Fin k) → Bool}
    (hsame : Computable fun q : α × List (Fin k) × List (Fin k) ↦
      sameElemByWP k (wp q.1) q.2.1 q.2.2) :
    Computable fun q : α × List (Fin k) ↦ wordLengthByWP k (wp q.1) q.2 :=
  (Primrec.option_getD.to_comp.comp
    (computable_list_find? (Primrec.list_range.to_comp.comp
        (Computable.succ.comp (Computable.list_length.comp Computable.snd)))
      (computable_list_any ((computable_allFinWords k).comp Computable.snd)
        (hsame.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
          ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
            Computable.snd))).to₂).to₂)
    (Computable.list_length.comp Computable.snd)).of_eq fun _ ↦ rfl

/-- Parameterized computability of `sobolevNormSqByWP` when `wp : α → List (Fin k) → Bool` is
`Computable₂`. -/
theorem computable_sobolevNormSqByWP_param {α : Type*} [Primcodable α] {k : ℕ}
    {wp : α → List (Fin k) → Bool} (hwp : Computable₂ wp) :
    Computable fun p : α × FormalComb (Fin k) × ℕ ↦
      sobolevNormSqByWP k (wp p.1) p.2.1 p.2.2 := by
  have hsame := computable_sameElemByWP_param hwp
  have hdedup := computable_dedupWordsByWP_param hsame
  have hcoeff := computable_coeffAtWordByWP_param hsame
  have hwlen := computable_wordLengthByWP_param hsame
  have hreps : Computable fun p : α × FormalComb (Fin k) × ℕ ↦
      dedupWordsByWP k (wp p.1) (p.2.1.map Prod.snd) :=
    (hdedup.comp Computable.fst (Computable.list_map (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd).to₂)).of_eq fun _ ↦ rfl
  have hterm : Computable₂ fun (p : α × FormalComb (Fin k) × ℕ) (u : List (Fin k)) ↦
      gaussianRatNormSq (coeffAtWordByWP k (wp p.1) p.2.1 u) *
        ((1 + wordLengthByWP k (wp p.1) u : ℕ) : ℚ) ^ (2 * p.2.2) :=
    Computable₂.mk <| (computable_rat_mul.comp
      (computable_gaussianRatNormSq.comp
        (hcoeff.comp ((Computable.fst.comp Computable.fst).pair
          ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))))
      (computable_rat_pow.comp
        (computable_rat_ofNat.comp (Primrec.nat_add.to_comp.comp (Computable.const 1)
          (hwlen.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Computable.snd.comp (Computable.snd.comp Computable.fst))))).of_eq fun _ ↦ rfl
  exact (computable_list_sum.comp (Computable.list_map hreps hterm)).of_eq fun _ ↦ rfl

/-- Computability of `sobolevNormSqByWP k wp` when `wp` is computable. -/
theorem computable_sobolevNormSqByWP {k : ℕ} {wp : List (Fin k) → Bool} (hwp : Computable wp) :
    Computable fun p : FormalComb (Fin k) × ℕ ↦ sobolevNormSqByWP k wp p.1 p.2 :=
  ((computable_sobolevNormSqByWP_param (α := Unit) (hwp.comp Computable.snd).to₂).comp
    ((Computable.const ()).pair Computable.id)).of_eq fun p ↦ by dsimp only; congr 1

private lemma list_find?_congr {α : Type*} {p q : α → Bool} :
    ∀ l : List α, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a List.mem_cons_self]
    rw [list_find?_congr l fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

private lemma list_any_congr {α : Type*} {p q : α → Bool} :
    ∀ l : List α, (∀ a ∈ l, p a = q a) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, h a List.mem_cons_self,
      list_any_congr l fun b hb ↦ h b (List.mem_cons_of_mem a hb)]

private def maxWordLen {S : Type*} (x : FormalComb S) : ℕ :=
  (x.map fun p ↦ p.2.length).foldr max 0

private lemma length_le_maxWordLen {S : Type*} {x : FormalComb S} {p : GaussianRat × List S}
    (hp : p ∈ x) : p.2.length ≤ maxWordLen x := by
  induction x with
  | nil => cases hp
  | cons q x ih =>
    exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ le_max_left _ _)
      (fun h ↦ (ih h).trans (le_max_right _ _))

private def queryBound {S : Type*} (x : FormalComb S) : ℕ := max 2 (2 * maxWordLen x)

private lemma sobolevNormSqByWP_eq_of_eqOn {k : ℕ} {wp₁ wp₂ : List (Fin k) → Bool}
    (x : FormalComb (Fin k)) (s : ℕ)
    (heq : ∀ w : List (Fin k), w.length ≤ queryBound x → wp₁ w = wp₂ w) :
    sobolevNormSqByWP k wp₁ x s = sobolevNormSqByWP k wp₂ x s := by
  have hfinv : findInvLetter k wp₁ = findInvLetter k wp₂ := funext fun i ↦ by
    dsimp only [findInvLetter]; rw [list_find?_congr _ fun j _ ↦ heq [i, j] (by simp [queryBound])]
  have hinvW : invWordByWP k wp₁ = invWordByWP k wp₂ := funext fun w ↦ by
    simp [invWordByWP_def, hfinv]
  have hsame : ∀ u v : List (Fin k), u.length ≤ maxWordLen x → v.length ≤ maxWordLen x →
      sameElemByWP k wp₁ u v = sameElemByWP k wp₂ u v := fun u v hu hv ↦ by
    rw [sameElemByWP_def, sameElemByWP_def, hinvW]; refine heq _ ?_
    rw [List.length_append, show (invWordByWP k wp₂ v).length = v.length by simp [invWordByWP_def]]
    exact (Nat.add_le_add hu hv).trans (by rw [← two_mul]; exact le_max_right _ _)
  have hdedup : ∀ ws : List (List (Fin k)), (∀ w ∈ ws, w.length ≤ maxWordLen x) →
      dedupWordsByWP k wp₁ ws = dedupWordsByWP k wp₂ ws := fun ws hws ↦ by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have hws' : ∀ v ∈ ws, v.length ≤ maxWordLen x :=
        fun v hv ↦ hws v (List.mem_cons_of_mem w hv)
      have hih := ih hws'
      dsimp only [dedupWordsByWP, List.foldr_cons]
      rw [show List.foldr (fun w rest ↦ bif rest.any (sameElemByWP k wp₁ w) then rest else
        w :: rest) [] ws = dedupWordsByWP k wp₁ ws from rfl,
        show List.foldr (fun w rest ↦ bif rest.any (sameElemByWP k wp₂ w) then rest else
        w :: rest) [] ws = dedupWordsByWP k wp₂ ws from rfl, hih,
        list_any_congr _ fun v hv ↦ hsame w v (hws w List.mem_cons_self)
          (hws' v (dedupWordsByWP_mem_subset wp₂ ws v hv))]
  have hws_x : ∀ w ∈ x.map Prod.snd, w.length ≤ maxWordLen x := fun w hw ↦
    let ⟨_, hp, hpw⟩ := List.mem_map.mp hw; hpw ▸ length_le_maxWordLen hp
  rw [sobolevNormSqByWP_def, sobolevNormSqByWP_def, hdedup (x.map Prod.snd) hws_x]
  congr 1; refine List.map_congr_left fun u hu ↦ ?_
  have hu_le := hws_x u (dedupWordsByWP_mem_subset wp₂ _ u hu)
  have hcoeff : coeffAtWordByWP k wp₁ x u = coeffAtWordByWP k wp₂ x u := by
    rw [coeffAtWordByWP_def, coeffAtWordByWP_def]; congr 1
    exact List.map_congr_left fun p hp ↦ by rw [hsame p.2 u (length_le_maxWordLen hp) hu_le]
  have hwlen : wordLengthByWP k wp₁ u = wordLengthByWP k wp₂ u := by
    dsimp only [wordLengthByWP]
    rw [list_find?_congr _ fun m hm ↦ list_any_congr _ fun w hw ↦ hsame u w hu_le
      ((mem_allFinWords_iff.mp hw).le.trans ((Nat.lt_succ_iff.mp (List.mem_range.mp hm)).trans
        hu_le))]
  rw [hcoeff, hwlen]

private def allWordsUpTo (k B : ℕ) : List (List (Fin k)) :=
  (List.range (B + 1)).flatMap (allFinWords k)

private lemma mem_allWordsUpTo_iff {k B : ℕ} {w : List (Fin k)} :
    w ∈ allWordsUpTo k B ↔ w.length ≤ B := by
  rw [allWordsUpTo, List.mem_flatMap]
  simp only [List.mem_range, Nat.lt_succ_iff, mem_allFinWords_iff]
  exact ⟨fun ⟨_, hm, hw⟩ ↦ hw ▸ hm, fun h ↦ ⟨w.length, h, rfl⟩⟩

private def fuelReady (k fuel : ℕ) (c : Nat.Partrec.Code) (B : ℕ) : Bool :=
  (allWordsUpTo k B).all fun w ↦ (Nat.Partrec.Code.evaln fuel c (Encodable.encode w)).isSome

private def wpOfFuel (k fuel : ℕ) (c : Nat.Partrec.Code) (w : List (Fin k)) : Bool :=
  match Nat.Partrec.Code.evaln fuel c (Encodable.encode w) with
  | some n => decide (n = Encodable.encode true)
  | none => false

/-- Uniform partial recursive evaluator of `sobolevNormSqByWP k` given a `Nat.Partrec.Code`
computing the word-problem decision function on `List (Fin k)`. -/
def sobolevNormSqByCode (k : ℕ) (p : Nat.Partrec.Code × FormalComb (Fin k) × ℕ) : Part ℚ :=
  Nat.rfindOpt fun fuel ↦
    if fuelReady k fuel p.1 (queryBound p.2.1) then
      some (sobolevNormSqByWP k (wpOfFuel k fuel p.1) p.2.1 p.2.2)
    else none

private lemma sobolevNormSqByCode_def (k : ℕ) (p : Nat.Partrec.Code × FormalComb (Fin k) × ℕ) :
    sobolevNormSqByCode k p =
      Nat.rfindOpt fun fuel ↦
        if fuelReady k fuel p.1 (queryBound p.2.1) then
          some (sobolevNormSqByWP k (wpOfFuel k fuel p.1) p.2.1 p.2.2)
        else none := by
  rw [sobolevNormSqByCode]

private lemma computable_allWordsUpTo (k : ℕ) : Computable (allWordsUpTo k) :=
  (Primrec.list_flatten.to_comp.comp
    (Computable.list_map (Primrec.list_range.to_comp.comp Computable.succ)
      ((computable_allFinWords k).comp Computable.snd).to₂)).of_eq fun _ ↦ rfl

private lemma computable_queryBound (k : ℕ) : Computable (queryBound (S := Fin k)) :=
  Primrec.nat_max.to_comp.comp (Computable.const 2) (Primrec.nat_mul.to_comp.comp
    (Computable.const 2) ((Computable.list_foldr (Primrec.nat_max.to_comp.comp
      Computable.fst Computable.snd).to₂ 0).comp (Computable.list_map Computable.id
        (Computable.list_length.comp (Computable.snd.comp Computable.snd)).to₂)))

private lemma computable_evaln_word (k : ℕ) :
    Computable fun q : (ℕ × Nat.Partrec.Code) × List (Fin k) ↦
      Nat.Partrec.Code.evaln q.1.1 q.1.2 (Encodable.encode q.2) :=
  (Nat.Partrec.Code.primrec_evaln.to_comp.comp
    (Computable.fst.pair (Computable.encode.comp Computable.snd))).of_eq fun _ ↦ rfl

private lemma computable_fuelReady (k : ℕ) :
    Computable₂ fun (p : Nat.Partrec.Code × FormalComb (Fin k) × ℕ) (fuel : ℕ) ↦
      fuelReady k fuel p.1 (queryBound p.2.1) := by
  have hB : Computable fun q : (Nat.Partrec.Code × FormalComb (Fin k) × ℕ) × ℕ ↦
      queryBound q.1.2.1 :=
    (computable_queryBound k).comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
  have hnot := computable_list_any ((computable_allWordsUpTo k).comp hB)
    (Primrec.not.to_comp.comp (Primrec.option_isSome.to_comp.comp ((computable_evaln_word k).comp
      (((Computable.snd.comp Computable.fst).pair
        (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair Computable.snd)))).to₂
  exact Computable₂.mk <| (Primrec.not.to_comp.comp hnot).of_eq fun q ↦ by
    simp [fuelReady, List.all_eq_not_any_not]

private lemma computable_wpOfFuel (k : ℕ) :
    Computable₂ fun (fc : ℕ × Nat.Partrec.Code) (w : List (Fin k)) ↦ wpOfFuel k fc.1 fc.2 w :=
  Computable₂.mk <| (Computable.option_casesOn (computable_evaln_word k) (Computable.const false)
    (Primrec.eq.decide.to_comp.comp Computable.snd
      (Computable.const (Encodable.encode true))).to₂).of_eq fun ⟨fc, w⟩ ↦ by
    dsimp only [wpOfFuel]; cases Nat.Partrec.Code.evaln fc.1 fc.2 (Encodable.encode w) <;> rfl

/-- `sobolevNormSqByCode k` is partial recursive in `(c, x, s)`. -/
theorem partrec_sobolevNormSqByCode (k : ℕ) : Partrec (sobolevNormSqByCode k) := by
  have hsob : Computable fun q : (Nat.Partrec.Code × FormalComb (Fin k) × ℕ) × ℕ ↦
      sobolevNormSqByWP k (wpOfFuel k q.2 q.1.1) q.1.2.1 q.1.2.2 :=
    ((computable_sobolevNormSqByWP_param (α := ℕ × Nat.Partrec.Code)
        (computable_wpOfFuel k)).comp ((Computable.snd.pair
      (Computable.fst.comp Computable.fst)).pair (Computable.snd.comp Computable.fst))).of_eq
      fun _ ↦ rfl
  have hopt : Computable₂ fun (p : Nat.Partrec.Code × FormalComb (Fin k) × ℕ) (fuel : ℕ) ↦
      if fuelReady k fuel p.1 (queryBound p.2.1) then
        some (sobolevNormSqByWP k (wpOfFuel k fuel p.1) p.2.1 p.2.2) else none :=
    Computable₂.mk <| (Computable.cond (computable_fuelReady k)
      (Computable.option_some.comp hsob) (Computable.const none)).of_eq fun q ↦ by
      dsimp only; cases fuelReady k q.2 q.1.1 (queryBound q.1.2.1) <;> rfl
  exact (Partrec.rfindOpt hopt).of_eq fun _ ↦ rfl

/-- When `c` computes `wp`, `sobolevNormSqByCode k (c, x, s)` outputs `sobolevNormSqByWP k wp x s`.
-/
theorem sobolevNormSqByCode_eq_some {k : ℕ} {c : Nat.Partrec.Code} {wp : List (Fin k) → Bool}
    (hc : ∀ w : List (Fin k), Encodable.encode (wp w) ∈ c.eval (Encodable.encode w))
    (x : FormalComb (Fin k)) (s : ℕ) :
    sobolevNormSqByCode k (c, x, s) = Part.some (sobolevNormSqByWP k wp x s) := by
  have hwp_fuel : ∀ fuel, fuelReady k fuel c (queryBound x) = true →
      sobolevNormSqByWP k (wpOfFuel k fuel c) x s = sobolevNormSqByWP k wp x s := by
    intro fuel hready; refine sobolevNormSqByWP_eq_of_eqOn x s fun w hw ↦ ?_
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
      (List.all_eq_true.mp hready w (mem_allWordsUpTo_iff.mpr hw))
    have hneq : n = Encodable.encode (wp w) :=
      Part.mem_unique (Nat.Partrec.Code.evaln_sound hn) (hc w)
    have hbool : decide (Encodable.encode (wp w) = Encodable.encode true) = wp w := by
      cases h : wp w
      · exact decide_eq_false (Encodable.encode_injective.ne (by decide))
      · exact decide_eq_true rfl
    rw [wpOfFuel, hn, hneq]; exact hbool
  have hword : ∀ w : List (Fin k), ∃ fw,
      (Nat.Partrec.Code.evaln fw c (Encodable.encode w)).isSome = true := fun w ↦ by
    obtain ⟨fw, hfw⟩ := Nat.Partrec.Code.evaln_complete.mp (hc w)
    exact ⟨fw, by simp [Option.mem_def.mp hfw]⟩
  choose fw hfw using hword
  let F : ℕ := (allWordsUpTo k (queryBound x)).foldr (fun w acc ↦ max (fw w) acc) 0
  have hle_F : ∀ w ∈ allWordsUpTo k (queryBound x), fw w ≤ F := by
    have hgen : ∀ L : List (List (Fin k)),
        ∀ w ∈ L, fw w ≤ L.foldr (fun v acc ↦ max (fw v) acc) 0 := fun L ↦ by
      induction L with
      | nil => intro _ hw; cases hw
      | cons a l ih =>
        intro w hw; exact (List.mem_cons.mp hw).elim (fun h ↦ h ▸ le_max_left _ _)
          (fun hw' ↦ (ih w hw').trans (le_max_right _ _))
    exact hgen _
  have hF : fuelReady k F c (queryBound x) = true := List.all_eq_true.mpr fun w hw ↦ by
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (hfw w)
    simp [Option.mem_def.mp (Nat.Partrec.Code.evaln_mono (hle_F w hw) (Option.mem_def.mpr hn))]
  rw [sobolevNormSqByCode_def]
  refine Part.eq_some_iff.mpr ((Nat.rfindOpt_mono ?_).mpr ⟨F, by simp [hF, hwp_fuel F hF]⟩)
  intro q m n hmn hqm; dsimp only at hqm ⊢; split_ifs at hqm with hm
  · obtain rfl := Option.some.inj hqm
    have hfn : fuelReady k n c (queryBound x) = true := List.all_eq_true.mpr fun w hw ↦ by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hm w hw)
      simp [Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hmn (Option.mem_def.mpr hv))]
    simp [hfn, hwp_fuel m hm, hwp_fuel n hfn]
  · cases hqm

/-- Bridges a finite `Primcodable` symmetric generating valuation `val : S → G` with solvable
word problem to a canonical `Fin k` generating valuation with a computable boolean word-problem
predicate and formal-combination translation. -/
theorem exists_fin_wordProblem_bridge {S G : Type*} [Group G] [Finite S] [Primcodable S]
    {val : S → G} (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    (hwp : HasSolvableWordProblemOn val) :
    ∃ (k : ℕ) (val' : Fin k → G) (wp : List (Fin k) → Bool)
      (mapComb : FormalComb S → FormalComb (Fin k)),
      Set.range val' = Set.range val ∧ Group.IsSymmetricGeneratingSet (Set.range val') ∧
      (∀ w, wp w = true ↔ evalWord val' w = 1) ∧ Computable wp ∧
      Computable mapComb ∧ ∀ x, evalFormalComb val' (mapComb x) = evalFormalComb val x := by
  obtain ⟨k, val', e, rfl, hrange, hS'⟩ := exists_fin_isSymmetricGeneratingSet hS
  have hwp' := (hasSolvableWordProblemOn_iff_of_isSymmetricGeneratingSet hS' hS).mpr hwp
  obtain ⟨dec, hdec⟩ := hasSolvableWordProblemOn_iff.mp hwp'
  let wp : List (Fin k) → Bool := fun w ↦ @decide (evalWord (val ∘ e.symm) w = 1) (dec w)
  have hwp_eq : ∀ w, wp w = true ↔ evalWord (val ∘ e.symm) w = 1 :=
    fun w ↦ by simp only [wp]; exact iff_of_eq decide_eq_true_eq
  let mapComb : FormalComb S → FormalComb (Fin k) := substFormalComb (fun s ↦ [e s])
  have hmap_comp : Computable mapComb :=
    computable_substFormalComb (Computable.list_cons.comp (computable_of_finite (e : S → Fin k))
      (Computable.const ([] : List (Fin k))))
  exact ⟨k, val ∘ e.symm, wp, mapComb, hrange, hS', hwp_eq, hdec, hmap_comp,
    fun x ↦ evalFormalComb_substFormalComb (fun s ↦ by simp) x⟩

/-- Computable rational Sobolev norm squared on `FormalComb S × ℕ`. -/
theorem exists_computable_sobolevNormSq {S G : Type*} [Group G] [Finite S] [Primcodable S]
    {val : S → G} (hS : Group.IsSymmetricGeneratingSet (Set.range val))
    (hwp : HasSolvableWordProblemOn val) :
    ∃ normSq : FormalComb S × ℕ → ℚ, Computable normSq ∧
      ∀ (x : FormalComb S) (s : ℕ),
        ((normSq (x, s) : ℚ) : ℝ) =
          ∑ g ∈ (evalFormalComb val x).coeff.support,
            ‖(evalFormalComb val x).coeff g‖ ^ 2 *
              (1 + (Group.wordLength (Set.range val) g : ℝ)) ^ (2 * (s : ℝ)) := by
  obtain ⟨k, val', wp, mapComb, hrange, hS', hwp_eq, hdec, hmap_comp, hmap_eval⟩ :=
    exists_fin_wordProblem_bridge hS hwp
  refine ⟨fun p ↦ sobolevNormSqByWP k wp (mapComb p.1) p.2,
    ((computable_sobolevNormSqByWP hdec).comp
      ((hmap_comp.comp Computable.fst).pair Computable.snd)).of_eq fun _ ↦ rfl,
    fun x s ↦ ?_⟩
  rw [cast_sobolevNormSqByWP_eq hS' hwp_eq (mapComb x) s, hmap_eval x, hrange]

end SobolevComputability

end Papers.arxiv_2610_05990

end
