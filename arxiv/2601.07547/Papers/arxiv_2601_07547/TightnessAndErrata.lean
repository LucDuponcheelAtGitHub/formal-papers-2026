module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentu Song, Kui Cai, Tony Q. S. Quek, "On
   the Sequence Reconstruction Problem for the Single-Deletion Two-Substitution Channel",
   arXiv:2601.07547 (v2), https://arxiv.org/abs/2601.07547. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07547.SwapIntersections

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness Constructions and Source-Errata Counterexamples

This module establishes sharp asymptotic tightness constructions for the single-deletion
two-substitution channel intersection size $|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')|$ and
formalizes explicit counterexamples documenting discrepancies in `arXiv:2601.07547v2`, all
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07547.modThreeWord`, `Papers.arxiv_2601_07547.modThreeSwapWord`,
  `Papers.arxiv_2601_07547.main_thm_tight_of_three_le`:
  for $q \ge 3$ and $n \ge 8$, the period-$3$ word $x_k = k \bmod 3$ swapped at positions $(3, 4)$
  achieves $(q^2 - 1) n^2 - (3 q^2 + 5 q - 5) n + O_q(1)$.
* `Papers.arxiv_2601_07547.binAltWord`, `Papers.arxiv_2601_07547.binAltHeadSwapWord`,
  `Papers.arxiv_2601_07547.main_thm_tight_binary`:
  for $q = 2$ and $n \ge 6$, the binary alternating word $0101\cdots$ swapped at positions $(0, 1)$
  achieves the sharp binary bound $3 n^2 - 18 n + O(1)$.
* `Papers.arxiv_2601_07547.altWord`, `Papers.arxiv_2601_07547.altSwapWord`,
  `Papers.arxiv_2601_07547.altSwapRunEnd`, `Papers.arxiv_2601_07547.altSwapRuns`:
  the alternating sequence pair $\bm x = 101010\cdots$, $\bm x' = 100110\cdots$ and its
  adjacent-swap run decomposition.
* `Papers.arxiv_2601_07547.altSeq_delSubBallInter_bounds`,
  `Papers.arxiv_2601_07547.not_altSeq_claim`:
  exact asymptotic bounds $(q^2 - 1) n^2 - (3 q^2 + 7 q - 7) n + O_q(1)$ for the alternating
  pair, refuting the claimed $(q^2 - 1) n^2 - (3 q^2 + 5 q - 5) n + O_q(1)$ asymptotic.
* `Papers.arxiv_2601_07547.counterexample_claim_eight_two_two`,
  `Papers.arxiv_2601_07547.not_claim_eight_two_two_const`,
  `Papers.arxiv_2601_07547.counterexample_claim_eight'_two_two`,
  `Papers.arxiv_2601_07547.not_claim_eight'_two_two_const`:
  exact linear growth $(q - 1) n + q$ refuting $O_q(1)$ bounds in Claim 8 Part 2.2 and Claim 8'
  Part 2.2.
* `Papers.arxiv_2601_07547.counterexample_claim_nine_footnote`:
  proof that $d_{\mathrm{H}}(\bm x'_{[n]\setminus\{1\}}, \bm x'_{[n]\setminus\{5\}}) = 2$ and
  $|E^1_1 \cap E^1_5| \ge (n - 4)(q - 1)$ on the alternating pair, refuting the footnote distance
  claim $d_{\mathrm{H}} = 3$ and any $O_q(1)$ intersection bound.
* `Papers.arxiv_2601_07547.counterexample_claim_four`:
  refutation of both unadjusted equalities in Claim 4 on the alternating pair.

## Source correspondence

* Section I, Theorem 1 tightness (`arXiv:2601.07547v2`, lines 278–282):
  `main_thm_tight_of_three_le`, `main_thm_tight_binary`.
* Section III.A, Claim 4 (lines 1244–1256): `counterexample_claim_four`.
* Section III.A, alternating-sequence example (lines 1391–1401):
  `altWord`, `altSwapWord`, `altSwapRuns`, `altSeq_delSubBallInter_bounds`, `not_altSeq_claim`.
* Appendix, Claim 8 Part 2.2 (lines 2508–2510, 2740–2746) & Claim 8' Part 2.2 (lines 2777–2779):
  `counterexample_claim_eight_two_two`, `not_claim_eight_two_two_const`,
  `counterexample_claim_eight'_two_two`, `not_claim_eight'_two_two_const`.
* Appendix, Claim 9 Part 2.1 & footnote (lines 2883–2885, 2960–2974):
  `counterexample_claim_nine_footnote`.
-/

public section

namespace Papers.arxiv_2601_07547

open Finset

/-! ### Reusable Construction Helpers -/

private lemma deleteAt_swap_eq {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h12 : i₂.val = i₁.val + 1) (hx1 : x' i₁ = x i₂)
    (hrest : ∀ k : Fin n, k ≠ i₁ → k ≠ i₂ → x' k = x k) :
    TauCeti.deleteAt x i₁ = TauCeti.deleteAt x' i₂ := by
  funext r
  rw [TauCeti.deleteAt_apply, TauCeti.deleteAt_apply]
  by_cases hr : r.val < i₁.val
  · have ha : Fin.deleteIdx i₁ r = ⟨r.val, by omega⟩ := Fin.ext (Fin.deleteIdx_of_lt hr)
    have hb : Fin.deleteIdx i₂ r = ⟨r.val, by omega⟩ :=
      Fin.ext (Fin.deleteIdx_of_lt (by omega))
    rw [ha, hb]
    exact (hrest _ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)).symm
  · by_cases hreq : r.val = i₁.val
    · have ha : Fin.deleteIdx i₁ r = i₂ :=
        Fin.ext (by rw [Fin.deleteIdx_of_ge (by omega)]; omega)
      have hb : Fin.deleteIdx i₂ r = i₁ :=
        Fin.ext (by rw [Fin.deleteIdx_of_lt (by omega)]; exact hreq)
      rw [ha, hb, hx1]
    · have ha : Fin.deleteIdx i₁ r = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_ge (by omega))
      have hb : Fin.deleteIdx i₂ r = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_ge (by omega))
      rw [ha, hb]
      exact (hrest _ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)).symm

private lemma isAdjacentSwap_of_swap {n q : ℕ} {x x' : Fin n → Fin q} {i₁ i₂ : Fin n}
    (h12 : i₂.val = i₁.val + 1) (hne : x i₁ ≠ x i₂)
    (hx1 : x' i₁ = x i₂) (hx2 : x' i₂ = x i₁)
    (hrest : ∀ k : Fin n, k ≠ i₁ → k ≠ i₂ → x' k = x k) :
    IsAdjacentSwap x x' i₁ i₂ ∧ hammingDist x x' = 2 := by
  have hlt : i₁ < i₂ := Fin.lt_def.mpr (by omega)
  have hdiff : diffSupp x x' = {i₁, i₂} := by
    ext k
    simp only [mem_diffSupp, mem_insert, mem_singleton]
    constructor
    · intro hk; by_contra h; push Not at h; exact hk (hrest k h.1 h.2).symm
    · rintro (rfl | rfl)
      · rw [hx1]; exact hne
      · rw [hx2]; exact hne.symm
  have hd1 := deleteAt_swap_eq h12 hx1 hrest
  have hd2 := (deleteAt_swap_eq h12 hx2.symm fun k h1 h2 ↦ (hrest k h1 h2).symm).symm
  refine ⟨isAdjacentSwap_iff.mpr ⟨hdiff, hlt, hd1, hd2⟩, ?_⟩
  rw [← card_diffSupp_eq_hammingDist, hdiff, card_pair (ne_of_lt hlt)]

private lemma isRunEndpoints_id {n q : ℕ} {x : Fin n → Fin q}
    (hsep : ∀ k : Fin n, ∀ h : k.val + 1 < n, x k ≠ x ⟨k.val + 1, h⟩) :
    IsRunEndpoints x id :=
  isRunEndpoints_iff_range.mpr ⟨strictMono_id, fun p ↦
    ⟨fun _ ↦ mem_runEndpoints.mpr (hsep p), fun _ ↦ ⟨p, rfl⟩⟩⟩

private lemma delSubBallInter_bounds_interior {n q m' : ℕ} {x x' : Fin n → Fin q}
    {i₁ i₂ : Fin n} {j' : Fin m' → Fin n} {τ : Fin n} {τ' : Fin m'}
    (hs : IsAdjacentSwapRuns x x' i₁ i₂ id j' τ τ')
    (h1 : 1 ≤ τ.val) (h2 : τ.val + 2 < n) (h3 : 1 ≤ τ'.val) (h4 : τ'.val + 2 < m')
    (hσ₁ : sigma1 id τ = 0) (hσ₂ : sigma2 id τ = 0) :
    let δ₁ : ℤ := if 2 ≤ τ.val then
      if x ⟨τ.val - 1, by omega⟩ = x i₂ then 1 else 0 else 0
    let δ₂ : ℤ := if τ.val + 3 < n then
      if x ⟨τ.val + 2, by omega⟩ = x i₁ then 1 else 0 else 0
    let main : ℤ := ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
      (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5 + (δ₁ + δ₂) * ((q : ℤ) - 1)) * (n : ℤ)
    main - (99 * (q : ℤ) - 34) ≤ ((delSubBallInter 1 2 x x').card : ℤ) ∧
      ((delSubBallInter 1 2 x x').card : ℤ) ≤ main + (4 * (q : ℤ) ^ 2 + 105 * (q : ℤ) - 74) := by
  intro δ₁ δ₂ main
  have hq : 2 ≤ q := hs.swap.two_le_q
  set M := eSingle x x' i₁ ∪ eSingle x x' i₂
  set L := leftDiagUnion x x' id τ
  set R := rightDiagUnion x x' id τ
  set Ω := omegaSet x x' i₁ i₂ id τ
  set C₁ := runEPair x x' id j' ((τ.val : ℤ) - 1) ((τ'.val : ℤ) + 2)
  set C₂ := runEPair x x' id j' ((τ.val : ℤ) + 2) ((τ'.val : ℤ) - 1)
  have hM := (claim_one_card hs.swap).2
  have hL := card_leftDiagUnion_sdiff_eSingle hs h1
  have hR := card_rightDiagUnion_sdiff_eSingle hs h2
  have h3_card := claim_three hs
  have h5 := claim_five_both hs h1 h2 h3 h4
  obtain ⟨A, _, hA_card, hA_eq⟩ := claim_two hs
  have hΩ_decomp : Ω = ((L \ M) ∪ (R \ M)) ∪ M := by
    ext v; simp only [Ω, L, R, M, mem_omegaSet, mem_union, mem_sdiff]; tauto
  have hΩ_card : Ω.card = ((L \ M) ∪ (R \ M)).card + M.card := by
    rw [hΩ_decomp, card_union_of_disjoint
      (disjoint_union_left.mpr ⟨sdiff_disjoint, sdiff_disjoint⟩)]
  have hLR_u := card_union_add_card_inter (L \ M) (R \ M)
  have hLR_inter : ((L \ M) ∩ (R \ M)).card ≤ 3 * (6 * q - 6) :=
    (card_le_card fun v hv ↦ by
      simp only [mem_inter, mem_sdiff] at hv ⊢; exact ⟨hv.1.1, hv.2.1⟩).trans h3_card
  have hB_eq : delSubBallInter 1 2 x x' = (C₁ ∪ C₂ ∪ Ω) ∪ A := by
    rw [hA_eq]; ext v; simp only [Ω, C₁, C₂, mem_omegaSet, mem_union]; tauto
  have hB_lo : (C₁ ∪ C₂ ∪ Ω).card ≤ (delSubBallInter 1 2 x x').card := by
    rw [hB_eq]; exact card_le_card subset_union_left
  have hB_hi : (delSubBallInter 1 2 x x').card ≤ (C₁ ∪ C₂ ∪ Ω).card + A.card := by
    rw [hB_eq]; exact card_union_le _ _
  dsimp only at hL hR h5
  have hδ₁_eq : (if sigma1 id τ = 0 ∧ 2 ≤ τ.val then
      if x (id ⟨τ.val - 1, by omega⟩) = x i₂ then (1 : ℤ) else 0 else 0) = δ₁ := by
    simp [δ₁, hσ₁]
  have hδ₂_eq : (if sigma2 id τ = 0 ∧ τ.val + 3 < n then
      if x (id ⟨τ.val + 2, by omega⟩) = x i₁ then (1 : ℤ) else 0 else 0) = δ₂ := by
    simp [δ₂, hσ₂]
  have hσ₁_ite : (if 0 < sigma1 id τ then (1 : ℤ) else 0) = 0 := by simp [hσ₁]
  have hσ₂_ite : (if 0 < sigma2 id τ then (1 : ℤ) else 0) = 0 := by simp [hσ₂]
  rw [hδ₁_eq, hσ₁_ite] at hL
  rw [hδ₂_eq, hσ₂_ite] at hR
  have hr_cast : ((n - 2 - τ.val : ℕ) : ℤ) = (n : ℤ) - 2 - (τ.val : ℤ) := by omega
  rw [hr_cast] at hR
  have h_sum :
      (((q : ℤ) - 1) ^ 2 * (n : ℤ) ^ 2 -
          (4 * (q : ℤ) ^ 2 - 9 * (q : ℤ) + 5) * (n : ℤ) +
          (4 * (q : ℤ) ^ 2 - 9 * (q : ℤ) + 6)) +
        (((q : ℤ) - 1) * (2 * (τ.val : ℤ) - 2 + 0 - δ₁) * (n : ℤ) +
          ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * ((τ.val : ℤ) + 1)) +
        (((q : ℤ) - 1) * (2 * ((n : ℤ) - 2 - (τ.val : ℤ)) - 2 + 0 - δ₂) * (n : ℤ) +
          ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * (((n : ℤ) - 2 - (τ.val : ℤ)) + 1)) +
        2 * ((q : ℤ) - 1) * (n : ℤ) =
      main + (4 * (q : ℤ) ^ 2 - 9 * (q : ℤ) + 6) := by
    dsimp only [main]; ring
  have h6q : 6 ≤ 6 * q := by omega
  zify [h6q] at hΩ_card hLR_u hLR_inter hB_lo hB_hi hA_card
  constructor <;> linarith

/-! ### Theorem 1 Tightness for $q \ge 3$ -/

/-- Periodic length-$n$ word $x_k = k \bmod 3$ over $\Sigma_q$ for $q \ge 3$. -/
def modThreeWord (q : ℕ) (hq : 3 ≤ q) (n : ℕ) : Fin n → Fin q :=
  fun k ↦ ⟨k.val % 3, by omega⟩

theorem modThreeWord_def (q : ℕ) (hq : 3 ≤ q) (n : ℕ) :
    modThreeWord q hq n = fun k ↦ ⟨k.val % 3, by omega⟩ := by rfl

@[simp]
theorem modThreeWord_apply (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (k : Fin n) :
    modThreeWord q hq n k = ⟨k.val % 3, by omega⟩ := by rfl

/-- Word obtained from `modThreeWord` by swapping the adjacent positions $3$ and $4$
($0$-based), yielding $0, 1, 2, 1, 0, 2, 0, 1, 2, \dots$ with all runs of length $1$. -/
def modThreeSwapWord (q : ℕ) (hq : 3 ≤ q) (n : ℕ) : Fin n → Fin q :=
  fun k ↦ if k.val = 3 then ⟨1, by omega⟩ else if k.val = 4 then ⟨0, by omega⟩
    else modThreeWord q hq n k

theorem modThreeSwapWord_def (q : ℕ) (hq : 3 ≤ q) (n : ℕ) :
    modThreeSwapWord q hq n =
      fun k ↦ if k.val = 3 then ⟨1, by omega⟩ else if k.val = 4 then ⟨0, by omega⟩
        else modThreeWord q hq n k := by rfl

@[simp]
theorem modThreeSwapWord_apply (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (k : Fin n) :
    modThreeSwapWord q hq n k =
      if k.val = 3 then ⟨1, by omega⟩ else if k.val = 4 then ⟨0, by omega⟩
        else ⟨k.val % 3, by omega⟩ := by rfl

private lemma modThree_swapRuns (q : ℕ) (hq : 3 ≤ q) (n : ℕ) (hn : 8 ≤ n) :
    IsAdjacentSwapRuns (modThreeWord q hq n) (modThreeSwapWord q hq n)
        ⟨3, by omega⟩ ⟨4, by omega⟩ id id ⟨3, by omega⟩ ⟨3, by omega⟩ ∧
      hammingDist (modThreeWord q hq n) (modThreeSwapWord q hq n) = 2 := by
  have hswap := isAdjacentSwap_of_swap (x := modThreeWord q hq n)
    (x' := modThreeSwapWord q hq n) (i₁ := ⟨3, by omega⟩) (i₂ := ⟨4, by omega⟩)
    (by dsimp)
    (by intro h; have := congrArg Fin.val h; simp at this)
    (by apply Fin.ext; simp)
    (by apply Fin.ext; simp)
    (fun k hk1 hk2 ↦ by
      have h1 : k.val ≠ 3 := fun h ↦ hk1 (Fin.ext h)
      have h2 : k.val ≠ 4 := fun h ↦ hk2 (Fin.ext h)
      simp [h1, h2])
  have hr1 : IsRunEndpoints (modThreeWord q hq n) id :=
    isRunEndpoints_id fun k hk h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
  have hr2 : IsRunEndpoints (modThreeSwapWord q hq n) id :=
    isRunEndpoints_id fun k hk h ↦ by
      have hv := congrArg Fin.val h
      simp only [modThreeSwapWord_apply] at hv
      split_ifs at hv <;> simp at hv <;> omega
  refine ⟨isAdjacentSwapRuns_iff.mpr ⟨hswap.1, hr1, hr2, ?_, le_rfl, ?_, le_rfl⟩, hswap.2⟩
  · intro _; exact Fin.lt_def.mpr (by dsimp; omega)
  · intro _; exact Fin.lt_def.mpr (by dsimp; omega)

/-- Asymptotic tightness of the single-deletion two-substitution intersection bound for all
alphabets $q \ge 3$: for $n \ge 8$, the pair `modThreeWord` and `modThreeSwapWord` has
Hamming distance $2$ and intersection cardinality
$(q^2 - 1) n^2 - (3 q^2 + 5 q - 5) n + O_q(1)$. -/
theorem main_thm_tight_of_three_le (q : ℕ) (hq : 3 ≤ q) :
    ∃ C₁ C₂ : ℤ, ∀ n : ℕ, 8 ≤ n →
      ∃ x x' : Fin n → Fin q,
        hammingDist x x' = 2 ∧
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C₁ ≤
          ((delSubBallInter 1 2 x x').card : ℤ) ∧
        ((delSubBallInter 1 2 x x').card : ℤ) ≤
          ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
            (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) + C₂ := by
  refine ⟨-(99 * (q : ℤ) - 34), 4 * (q : ℤ) ^ 2 + 105 * (q : ℤ) - 74, fun n hn ↦ ?_⟩
  refine ⟨modThreeWord q hq n, modThreeSwapWord q hq n, ?_⟩
  obtain ⟨hs, hdist⟩ := modThree_swapRuns q hq n hn
  have hσ₁ : sigma1 id (⟨3, by omega⟩ : Fin n) = 0 := by
    rw [sigma1_of_pos id (by dsimp; omega)]; dsimp
  have hσ₂ : sigma2 id (⟨3, by omega⟩ : Fin n) = 0 := by
    rw [sigma2_of_lt id (by dsimp; omega)]; dsimp
  have hb := delSubBallInter_bounds_interior hs (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) hσ₁ hσ₂
  dsimp only at hb
  have hne1 : modThreeWord q hq n ⟨2, by omega⟩ ≠ modThreeWord q hq n ⟨4, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hne2 : modThreeWord q hq n ⟨5, by omega⟩ ≠ modThreeWord q hq n ⟨3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [show (2 : ℕ) ≤ 3 by omega, show (3 : ℕ) + 3 < n by omega, ↓reduceIte,
    hne1, hne2] at hb
  refine ⟨hdist, by linarith [hb.1], by linarith [hb.2]⟩

/-! ### Sharp Binary Tightness ($q = 2$) -/

/-- Binary alternating word $0, 1, 0, 1, \dots$ of length $n$. -/
def binAltWord (n : ℕ) : Fin n → Fin 2 :=
  fun k ↦ ⟨k.val % 2, by omega⟩

theorem binAltWord_def (n : ℕ) :
    binAltWord n = fun k ↦ ⟨k.val % 2, by omega⟩ := by rfl

@[simp]
theorem binAltWord_apply (n : ℕ) (k : Fin n) :
    binAltWord n k = ⟨k.val % 2, by omega⟩ := by rfl

/-- Binary word $1, 0, 0, 1, 0, 1, \dots$ obtained from `binAltWord` by swapping the leading
positions $0$ and $1$. -/
def binAltHeadSwapWord (n : ℕ) : Fin n → Fin 2 :=
  fun k ↦ if k.val = 0 then ⟨1, by decide⟩ else if k.val = 1 then ⟨0, by decide⟩
    else binAltWord n k

theorem binAltHeadSwapWord_def (n : ℕ) :
    binAltHeadSwapWord n =
      fun k ↦ if k.val = 0 then ⟨1, by decide⟩ else if k.val = 1 then ⟨0, by decide⟩
        else binAltWord n k := by rfl

@[simp]
theorem binAltHeadSwapWord_apply (n : ℕ) (k : Fin n) :
    binAltHeadSwapWord n k =
      if k.val = 0 then ⟨1, by decide⟩ else if k.val = 1 then ⟨0, by decide⟩
        else ⟨k.val % 2, by omega⟩ := by rfl

private lemma binAlt_swapRuns (n : ℕ) (hn : 6 ≤ n) :
    let j' : Fin (n - 1) → Fin n := fun r ↦
      if r.val = 0 then ⟨0, by omega⟩ else ⟨r.val + 1, by omega⟩
    IsAdjacentSwapRuns (binAltWord n) (binAltHeadSwapWord n)
        ⟨0, by omega⟩ ⟨1, by omega⟩ id j' ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      hammingDist (binAltWord n) (binAltHeadSwapWord n) = 2 := by
  intro j'
  have hswap := isAdjacentSwap_of_swap (x := binAltWord n) (x' := binAltHeadSwapWord n)
    (i₁ := ⟨0, by omega⟩) (i₂ := ⟨1, by omega⟩)
    (by dsimp)
    (by intro h; have := congrArg Fin.val h; simp at this)
    (by apply Fin.ext; simp)
    (by apply Fin.ext; simp)
    (fun k hk1 hk2 ↦ by
      have h1 : k.val ≠ 0 := fun h ↦ hk1 (Fin.ext h)
      have h2 : k.val ≠ 1 := fun h ↦ hk2 (Fin.ext h)
      simp [h1, h2])
  have hr1 : IsRunEndpoints (binAltWord n) id :=
    isRunEndpoints_id fun k hk h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
  have hr2 : IsRunEndpoints (binAltHeadSwapWord n) j' := by
    rw [isRunEndpoints_iff_range]
    refine ⟨fun a b hab ↦ ?_, fun p ↦ ?_⟩
    · dsimp [j']; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
    · rw [mem_runEndpoints]
      constructor
      · rintro ⟨r, rfl⟩ h heq
        have hv := congrArg Fin.val heq
        dsimp [j'] at h hv
        split_ifs at h hv <;> simp only [binAltHeadSwapWord_apply] at hv <;>
          split_ifs at hv <;> dsimp at hv <;> omega
      · intro hp
        by_cases hp0 : p.val = 0
        · exact ⟨⟨0, by omega⟩, Fin.ext (by dsimp [j']; omega)⟩
        · by_cases hp1 : p.val = 1
          · exfalso
            refine hp (by omega) (Fin.ext ?_)
            simp only [binAltHeadSwapWord_apply, hp1]; simp
          · refine ⟨⟨p.val - 1, by omega⟩, Fin.ext ?_⟩
            dsimp [j']; split_ifs <;> dsimp <;> omega
  refine ⟨isAdjacentSwapRuns_iff.mpr ⟨hswap.1, hr1, hr2, ?_, le_rfl, ?_, le_rfl⟩, hswap.2⟩
  · intro h; simp at h
  · intro h; simp at h

/-- Sharp binary tightness ($q = 2$): for $n \ge 6$, the head-swapped binary alternating pair
`binAltWord` and `binAltHeadSwapWord` has Hamming distance $2$ and achieves
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| = 3 n^2 - 18 n + O(1)$. -/
theorem main_thm_tight_binary :
    ∃ C₁ C₂ : ℤ, ∀ n : ℕ, 6 ≤ n →
      ∃ x x' : Fin n → Fin 2,
        hammingDist x x' = 2 ∧
        3 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + C₁ ≤ ((delSubBallInter 1 2 x x').card : ℤ) ∧
        ((delSubBallInter 1 2 x x').card : ℤ) ≤ 3 * (n : ℤ) ^ 2 - 18 * (n : ℤ) + C₂ := by
  refine ⟨-32, 132, fun n hn ↦ ?_⟩
  refine ⟨binAltWord n, binAltHeadSwapWord n, ?_⟩
  let j' : Fin (n - 1) → Fin n := fun r ↦
    if r.val = 0 then ⟨0, by omega⟩ else ⟨r.val + 1, by omega⟩
  obtain ⟨hs, hdist⟩ := binAlt_swapRuns n hn
  change IsAdjacentSwapRuns (binAltWord n) (binAltHeadSwapWord n)
    ⟨0, by omega⟩ ⟨1, by omega⟩ id j' ⟨0, by omega⟩ ⟨0, by omega⟩ at hs
  set M := eSingle (binAltWord n) (binAltHeadSwapWord n) ⟨0, by omega⟩ ∪
    eSingle (binAltWord n) (binAltHeadSwapWord n) ⟨1, by omega⟩
  set R := rightDiagUnion (binAltWord n) (binAltHeadSwapWord n) id ⟨0, by omega⟩
  have hL_emp : leftDiagUnion (binAltWord n) (binAltHeadSwapWord n) id ⟨0, by omega⟩ = ∅ := by
    ext v; simp [mem_leftDiagUnion]
  have hC1_emp : runEPair (binAltWord n) (binAltHeadSwapWord n) id j'
      (((⟨0, by omega⟩ : Fin n).val : ℤ) - 1)
      (((⟨0, by omega⟩ : Fin (n - 1)).val : ℤ) + 2) = ∅ :=
    runEPair_eq_empty_of_out _ _ _ _ (by dsimp; omega)
  have hC2_emp : runEPair (binAltWord n) (binAltHeadSwapWord n) id j'
      (((⟨0, by omega⟩ : Fin n).val : ℤ) + 2)
      (((⟨0, by omega⟩ : Fin (n - 1)).val : ℤ) - 1) = ∅ :=
    runEPair_eq_empty_of_out _ _ _ _ (by dsimp; omega)
  obtain ⟨A, _, hA_card, hA_eq⟩ := claim_two hs
  rw [hL_emp, hC1_emp, hC2_emp, empty_union, union_empty, union_empty] at hA_eq
  have hRM_eq : R ∪ M = (R \ M) ∪ M := by
    ext v; simp only [mem_union, mem_sdiff]; tauto
  have hRM_card : (R ∪ M).card = (R \ M).card + M.card := by
    rw [hRM_eq, card_union_of_disjoint sdiff_disjoint]
  have hB_lo : (R ∪ M).card ≤ (delSubBallInter 1 2 (binAltWord n) (binAltHeadSwapWord n)).card :=
    by rw [hA_eq]; exact card_le_card subset_union_left
  have hB_hi : (delSubBallInter 1 2 (binAltWord n) (binAltHeadSwapWord n)).card ≤
      (R ∪ M).card + A.card := by
    rw [hA_eq]; exact card_union_le _ _
  have hM := (claim_one_card hs.swap).2
  have hR := card_rightDiagUnion_sdiff_eSingle hs (by dsimp; omega)
  have hσ₂ : sigma2 id (⟨0, by omega⟩ : Fin n) = 0 := by
    rw [sigma2_of_lt id (by dsimp; omega)]; dsimp
  have hxeq : binAltWord n (id ⟨2, by omega⟩) = binAltWord n ⟨0, by omega⟩ := by
    apply Fin.ext; simp
  dsimp only at hR
  simp only [hσ₂, show (0 : ℕ) + 3 < n by omega, and_self, ↓reduceIte,
    show ¬ (0 < (0 : ℕ)) by omega, hxeq] at hR
  have hr_cast : ((n - 2 - 0 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [hr_cast] at hR
  zify at hRM_card hB_lo hB_hi hA_card
  refine ⟨hdist, ?_, ?_⟩ <;> norm_num at hM hR hA_card ⊢ <;> linarith

/-! ### Alternating-Sequence Construction and Errata Counterexamples -/

/-- Alternating $q$-ary word $1, 0, 1, 0, \dots$ of length $n$ for $q \ge 2$. -/
def altWord (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : Fin n → Fin q :=
  fun k ↦ ⟨(k.val + 1) % 2, by omega⟩

theorem altWord_def (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    altWord q hq n = fun k ↦ ⟨(k.val + 1) % 2, by omega⟩ := by rfl

@[simp]
theorem altWord_apply (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (k : Fin n) :
    altWord q hq n k = ⟨(k.val + 1) % 2, by omega⟩ := by rfl

/-- Word $1, 0, 0, 1, 1, 0, 1, 0, \dots$ obtained from `altWord` by swapping the adjacent
positions $2$ and $3$ ($0$-based). -/
def altSwapWord (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : Fin n → Fin q :=
  fun k ↦ if k.val = 2 then ⟨0, by omega⟩ else if k.val = 3 then ⟨1, by omega⟩
    else altWord q hq n k

theorem altSwapWord_def (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    altSwapWord q hq n =
      fun k ↦ if k.val = 2 then ⟨0, by omega⟩ else if k.val = 3 then ⟨1, by omega⟩
        else altWord q hq n k := by rfl

@[simp]
theorem altSwapWord_apply (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (k : Fin n) :
    altSwapWord q hq n k =
      if k.val = 2 then ⟨0, by omega⟩ else if k.val = 3 then ⟨1, by omega⟩
        else ⟨(k.val + 1) % 2, by omega⟩ := by rfl

/-- Run right-endpoints of `altSwapWord` for $n \ge 6$: $\{0\}, \{1, 2\}, \{3, 4\}$, and
singleton runs $\{r + 2\}$ for $r \ge 3$. -/
def altSwapRunEnd (n : ℕ) (hn : 6 ≤ n) (r : Fin (n - 2)) : Fin n :=
  if r.val = 0 then ⟨0, by omega⟩
  else if r.val = 1 then ⟨2, by omega⟩
  else if r.val = 2 then ⟨4, by omega⟩
  else ⟨r.val + 2, by omega⟩

theorem altSwapRunEnd_def (n : ℕ) (hn : 6 ≤ n) :
    altSwapRunEnd n hn = fun r ↦
      if r.val = 0 then ⟨0, by omega⟩
      else if r.val = 1 then ⟨2, by omega⟩
      else if r.val = 2 then ⟨4, by omega⟩
      else ⟨r.val + 2, by omega⟩ := by rfl

@[simp]
theorem altSwapRunEnd_apply (n : ℕ) (hn : 6 ≤ n) (r : Fin (n - 2)) :
    altSwapRunEnd n hn r =
      if r.val = 0 then ⟨0, by omega⟩
      else if r.val = 1 then ⟨2, by omega⟩
      else if r.val = 2 then ⟨4, by omega⟩
      else ⟨r.val + 2, by omega⟩ := by rfl

/-- Adjacent-swap run decomposition for `altWord` and `altSwapWord` at positions $(2, 3)$
for every $q \ge 2$ and $n \ge 6$, with $m = n$, $\tau = 2$, $m' = n - 2$, and $\tau' = 1$. -/
theorem altSwapRuns (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 6 ≤ n) :
    IsAdjacentSwapRuns (altWord q hq n) (altSwapWord q hq n)
      ⟨2, by omega⟩ ⟨3, by omega⟩ id (altSwapRunEnd n hn)
      ⟨2, by omega⟩ ⟨1, by omega⟩ := by
  have hswap := (isAdjacentSwap_of_swap (x := altWord q hq n) (x' := altSwapWord q hq n)
    (i₁ := ⟨2, by omega⟩) (i₂ := ⟨3, by omega⟩)
    (by dsimp)
    (by intro h; have := congrArg Fin.val h; simp at this)
    (by apply Fin.ext; simp)
    (by apply Fin.ext; simp)
    (fun k hk1 hk2 ↦ by
      have h1 : k.val ≠ 2 := fun h ↦ hk1 (Fin.ext h)
      have h2 : k.val ≠ 3 := fun h ↦ hk2 (Fin.ext h)
      simp [h1, h2])).1
  have hr1 : IsRunEndpoints (altWord q hq n) id :=
    isRunEndpoints_id fun k hk h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
  have hr2 : IsRunEndpoints (altSwapWord q hq n) (altSwapRunEnd n hn) := by
    rw [isRunEndpoints_iff_range]
    refine ⟨fun a b hab ↦ ?_, fun p ↦ ?_⟩
    · simp only [altSwapRunEnd_apply]; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
    · rw [mem_runEndpoints]
      constructor
      · rintro ⟨r, rfl⟩ h heq
        have hv := congrArg Fin.val heq
        simp only [altSwapRunEnd_apply] at h hv
        split_ifs at h hv <;> simp only [altSwapWord_apply] at hv <;>
          split_ifs at hv <;> dsimp at hv <;> omega
      · intro hp
        by_cases hp0 : p.val = 0
        · exact ⟨⟨0, by omega⟩, Fin.ext (by simp [altSwapRunEnd_apply]; omega)⟩
        · by_cases hp1 : p.val = 1
          · exfalso; refine hp (by omega) (Fin.ext ?_)
            simp only [altSwapWord_apply, hp1]; simp
          · by_cases hp2 : p.val = 2
            · exact ⟨⟨1, by omega⟩, Fin.ext (by simp [altSwapRunEnd_apply]; omega)⟩
            · by_cases hp3 : p.val = 3
              · exfalso; refine hp (by omega) (Fin.ext ?_)
                simp only [altSwapWord_apply, hp3]; simp
              · by_cases hp4 : p.val = 4
                · exact ⟨⟨2, by omega⟩, Fin.ext (by simp [altSwapRunEnd_apply]; omega)⟩
                · refine ⟨⟨p.val - 2, by omega⟩, Fin.ext ?_⟩
                  simp only [altSwapRunEnd_apply]; split_ifs <;> dsimp <;> omega
  refine isAdjacentSwapRuns_iff.mpr ⟨hswap, hr1, hr2, ?_, le_rfl, ?_, ?_⟩
  · intro _; exact Fin.lt_def.mpr (by dsimp; omega)
  · intro _; simp only [altSwapRunEnd_apply]; exact Fin.lt_def.mpr (by dsimp; omega)
  · simp only [altSwapRunEnd_apply]; exact Fin.le_iff_val_le_val.mpr (by dsimp; omega)

/-- Exact asymptotic bounds for the alternating pair `altWord` and `altSwapWord`:
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| = (q^2 - 1) n^2 - (3 q^2 + 7 q - 7) n + O_q(1)$
for all $q \ge 2$ and $n \ge 6$. -/
theorem altSeq_delSubBallInter_bounds (q : ℕ) (hq : 2 ≤ q) :
    ∃ C₁ C₂ : ℤ, ∀ n : ℕ, 6 ≤ n →
      ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 7 * (q : ℤ) - 7) * (n : ℤ) + C₁ ≤
          ((delSubBallInter 1 2 (altWord q hq n) (altSwapWord q hq n)).card : ℤ) ∧
        ((delSubBallInter 1 2 (altWord q hq n) (altSwapWord q hq n)).card : ℤ) ≤
          ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
            (3 * (q : ℤ) ^ 2 + 7 * (q : ℤ) - 7) * (n : ℤ) + C₂ := by
  refine ⟨-(99 * (q : ℤ) - 34), 4 * (q : ℤ) ^ 2 + 105 * (q : ℤ) - 74, fun n hn ↦ ?_⟩
  have hs := altSwapRuns q hq n hn
  have hσ₁ : sigma1 id (⟨2, by omega⟩ : Fin n) = 0 := by
    rw [sigma1_of_pos id (by dsimp; omega)]; dsimp
  have hσ₂ : sigma2 id (⟨2, by omega⟩ : Fin n) = 0 := by
    rw [sigma2_of_lt id (by dsimp; omega)]; dsimp
  have hb := delSubBallInter_bounds_interior hs (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega) hσ₁ hσ₂
  dsimp only at hb
  have heq1 : altWord q hq n ⟨1, by omega⟩ = altWord q hq n ⟨3, by omega⟩ := by
    apply Fin.ext; simp
  have heq2 : altWord q hq n ⟨4, by omega⟩ = altWord q hq n ⟨2, by omega⟩ := by
    apply Fin.ext; simp
  simp only [show (2 : ℕ) ≤ 2 by omega, show (2 : ℕ) + 3 < n by omega, ↓reduceIte,
    heq1, heq2] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- Refutation of the alternating-sequence tightness claim: for every $q \ge 2$ and every
additive constant $C \in \mathbb{Z}$, all sufficiently large $n$ satisfy
$|B^{\mathrm{DS}}_{1,2}(\bm x, \bm x')| < (q^2 - 1) n^2 - (3 q^2 + 5 q - 5) n - C$. -/
theorem not_altSeq_claim (q : ℕ) (hq : 2 ≤ q) :
    ∀ C : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((delSubBallInter 1 2 (altWord q hq n) (altSwapWord q hq n)).card : ℤ) <
        ((q : ℤ) ^ 2 - 1) * (n : ℤ) ^ 2 -
          (3 * (q : ℤ) ^ 2 + 5 * (q : ℤ) - 5) * (n : ℤ) - C := by
  obtain ⟨_, C₂, hbd⟩ := altSeq_delSubBallInter_bounds q hq
  intro C
  refine ⟨max 6 ((C + C₂).natAbs + 1), fun n hn ↦ ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hnC : (C + C₂).natAbs + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hup := (hbd n hn6).2
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hn_gt : C + C₂ < (n : ℤ) := by omega
  have hlin : C + C₂ < 2 * ((q : ℤ) - 1) * (n : ℤ) := by nlinarith
  linarith

/-- Exact counterexample to the $O_q(1)$ claim for $E^{j_{\tau-2}}_{j_{\tau-2}} \cap
(E^{i_1} \cup E^{i_2})$ when $\sigma_1 = 0$: on `altWord` and `altSwapWord` ($q \ge 2$,
$n \ge 6$), the intersection cardinality equals $(q - 1) n + q$. -/
theorem counterexample_claim_eight_two_two (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 6 ≤ n) :
    ((ePair (altWord q hq n) (altSwapWord q hq n) ⟨0, by omega⟩ ⟨0, by omega⟩ ∩
        (eSingle (altWord q hq n) (altSwapWord q hq n) ⟨2, by omega⟩ ∪
          eSingle (altWord q hq n) (altSwapWord q hq n) ⟨3, by omega⟩)).card : ℤ) =
      ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) := by
  have hs := altSwapRuns q hq n hn
  have hσ₁ : sigma1 id (⟨2, by omega⟩ : Fin n) = 0 := by
    rw [sigma1_of_pos id (by dsimp; omega)]; dsimp
  have hc := claim_eight_two_two_exact hs hσ₁ (by dsimp; omega)
  have heq : altWord q hq n (id ⟨2 - 1, by omega⟩) = altWord q hq n ⟨3, by omega⟩ := by
    apply Fin.ext; simp
  simpa [heq] using hc

/-- Unboundedness corollary of `counterexample_claim_eight_two_two`: no $n$-independent bound $C$
can upper-bound $|E^{j_{\tau-2}}_{j_{\tau-2}} \cap (E^{i_1} \cup E^{i_2})|$. -/
theorem not_claim_eight_two_two_const (q : ℕ) (hq : 2 ≤ q) (C : ℤ) :
    ∃ n : ℕ, ∃ hn : 6 ≤ n,
      C < ((ePair (altWord q hq n) (altSwapWord q hq n) ⟨0, by omega⟩ ⟨0, by omega⟩ ∩
        (eSingle (altWord q hq n) (altSwapWord q hq n) ⟨2, by omega⟩ ∪
          eSingle (altWord q hq n) (altSwapWord q hq n) ⟨3, by omega⟩)).card : ℤ) := by
  set n := max 6 (C.natAbs + 1)
  refine ⟨n, le_max_left _ _, ?_⟩
  rw [counterexample_claim_eight_two_two q hq n (le_max_left _ _)]
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hnC : C.natAbs + 1 ≤ n := le_max_right _ _
  have hn : C < (n : ℤ) := by omega
  nlinarith

/-- Symmetric exact counterexample to the $O_q(1)$ claim for $E^{j_{\tau+3}}_{j_{\tau+3}} \cap
(E^{i_1} \cup E^{i_2})$ when $\sigma_2 = 0$: on `altWord` and `altSwapWord` ($q \ge 2$,
$n \ge 6$), the intersection cardinality equals $(q - 1) n + q$. -/
theorem counterexample_claim_eight'_two_two (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 6 ≤ n) :
    ((ePair (altWord q hq n) (altSwapWord q hq n) ⟨5, by omega⟩ ⟨5, by omega⟩ ∩
        (eSingle (altWord q hq n) (altSwapWord q hq n) ⟨2, by omega⟩ ∪
          eSingle (altWord q hq n) (altSwapWord q hq n) ⟨3, by omega⟩)).card : ℤ) =
      ((q : ℤ) - 1) * (n : ℤ) + (q : ℤ) := by
  have hs := altSwapRuns q hq n hn
  have hσ₂ : sigma2 id (⟨2, by omega⟩ : Fin n) = 0 := by
    rw [sigma2_of_lt id (by dsimp; omega)]; dsimp
  have hc := claim_eight'_two_two_exact hs hσ₂ (by dsimp; omega)
  have heq : altWord q hq n (id ⟨2 + 2, by omega⟩) = altWord q hq n ⟨2, by omega⟩ := by
    apply Fin.ext; simp
  simpa [heq] using hc

/-- Unboundedness corollary of `counterexample_claim_eight'_two_two`: no $n$-independent bound
$C$ can upper-bound $|E^{j_{\tau+3}}_{j_{\tau+3}} \cap (E^{i_1} \cup E^{i_2})|$. -/
theorem not_claim_eight'_two_two_const (q : ℕ) (hq : 2 ≤ q) (C : ℤ) :
    ∃ n : ℕ, ∃ hn : 6 ≤ n,
      C < ((ePair (altWord q hq n) (altSwapWord q hq n) ⟨5, by omega⟩ ⟨5, by omega⟩ ∩
        (eSingle (altWord q hq n) (altSwapWord q hq n) ⟨2, by omega⟩ ∪
          eSingle (altWord q hq n) (altSwapWord q hq n) ⟨3, by omega⟩)).card : ℤ) := by
  set n := max 6 (C.natAbs + 1)
  refine ⟨n, le_max_left _ _, ?_⟩
  rw [counterexample_claim_eight'_two_two q hq n (le_max_left _ _)]
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hnC : C.natAbs + 1 ≤ n := le_max_right _ _
  have hn : C < (n : ℤ) := by omega
  nlinarith

/-- Counterexample to the distance-$3$ footnote claim and $O_q(1)$ intersection bound at
$\ell = \tau - 1$: on `altWord` and `altSwapWord` ($q \ge 2$, $n \ge 6$), the deleted words
$\bm x'_{[n]\setminus\{1\}}$ and $\bm x'_{[n]\setminus\{5\}}$ have Hamming distance $2$
(not $3$), and $|E^1_1 \cap E^1_5| \ge (n - 4)(q - 1)$. -/
theorem counterexample_claim_nine_footnote (q : ℕ) (hq : 2 ≤ q) (n : ℕ) (hn : 6 ≤ n) :
    hammingDist (TauCeti.deleteAt (altSwapWord q hq n) ⟨1, by omega⟩)
        (TauCeti.deleteAt (altSwapWord q hq n) ⟨5, by omega⟩) = 2 ∧
      (n - 4) * (q - 1) ≤
        (ePair (altWord q hq n) (altSwapWord q hq n) ⟨1, by omega⟩ ⟨1, by omega⟩ ∩
          ePair (altWord q hq n) (altSwapWord q hq n) ⟨1, by omega⟩ ⟨5, by omega⟩).card := by
  set x := altWord q hq n
  set x' := altSwapWord q hq n
  set u := TauCeti.deleteAt x ⟨1, by omega⟩
  set u₁' := TauCeti.deleteAt x' ⟨1, by omega⟩
  set u₅' := TauCeti.deleteAt x' ⟨5, by omega⟩
  have hu_at : ∀ r : Fin (n - 1),
      u r = if r.val = 0 then ⟨1, by omega⟩ else ⟨(r.val + 2) % 2, by omega⟩ := fun r ↦ by
    change TauCeti.deleteAt x ⟨1, by omega⟩ r = _
    rw [TauCeti.deleteAt_apply]
    by_cases hr : r.val < 1
    · have hi : Fin.deleteIdx (⟨1, by omega⟩ : Fin n) r = ⟨r.val, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_lt hr)
      rw [hi]; apply Fin.ext; simp only [x, altWord_apply]; split_ifs <;> dsimp <;> omega
    · have hi : Fin.deleteIdx (⟨1, by omega⟩ : Fin n) r = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_ge (by dsimp; omega))
      rw [hi]; apply Fin.ext; simp only [x, altWord_apply]
      split_ifs <;> first | rfl | (dsimp; omega)
  have hu1_at : ∀ r : Fin (n - 1),
      u₁' r = if r.val = 0 then ⟨1, by omega⟩
        else if r.val = 1 then ⟨0, by omega⟩
        else if r.val = 2 then ⟨1, by omega⟩
        else ⟨(r.val + 2) % 2, by omega⟩ := fun r ↦ by
    change TauCeti.deleteAt x' ⟨1, by omega⟩ r = _
    rw [TauCeti.deleteAt_apply]
    by_cases hr : r.val < 1
    · have hi : Fin.deleteIdx (⟨1, by omega⟩ : Fin n) r = ⟨r.val, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_lt hr)
      rw [hi]; apply Fin.ext; simp only [x', altSwapWord_apply]
      split_ifs <;> (try dsimp) <;> omega
    · have hi : Fin.deleteIdx (⟨1, by omega⟩ : Fin n) r = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_ge (by dsimp; omega))
      rw [hi]; apply Fin.ext; simp only [x', altSwapWord_apply]
      split_ifs <;> (try dsimp) <;> omega
  have hu5_at : ∀ r : Fin (n - 1),
      u₅' r = if r.val = 0 then ⟨1, by omega⟩
        else if r.val = 1 then ⟨0, by omega⟩
        else if r.val = 2 then ⟨0, by omega⟩
        else if r.val = 3 then ⟨1, by omega⟩
        else if r.val = 4 then ⟨1, by omega⟩
        else ⟨(r.val + 2) % 2, by omega⟩ := fun r ↦ by
    change TauCeti.deleteAt x' ⟨5, by omega⟩ r = _
    rw [TauCeti.deleteAt_apply]
    by_cases hr : r.val < 5
    · have hi : Fin.deleteIdx (⟨5, by omega⟩ : Fin n) r = ⟨r.val, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_lt hr)
      rw [hi]; apply Fin.ext; simp only [x', altSwapWord_apply]
      split_ifs <;> (try dsimp) <;> omega
    · have hi : Fin.deleteIdx (⟨5, by omega⟩ : Fin n) r = ⟨r.val + 1, by omega⟩ :=
        Fin.ext (Fin.deleteIdx_of_ge (by dsimp; omega))
      rw [hi]; apply Fin.ext; simp only [x', altSwapWord_apply]
      split_ifs <;> (try dsimp) <;> omega
  constructor
  · have hdiff : diffSupp u₁' u₅' = {⟨2, by omega⟩, ⟨4, by omega⟩} := by
      ext r
      simp only [mem_diffSupp, mem_insert, mem_singleton, hu1_at, hu5_at]
      constructor
      · intro hne; by_contra h; push Not at h
        have h2 : r.val ≠ 2 := fun t ↦ h.1 (Fin.ext t)
        have h4 : r.val ≠ 4 := fun t ↦ h.2 (Fin.ext t)
        apply hne; apply Fin.ext; split_ifs <;> first | rfl | (dsimp; omega)
      · rintro (rfl | rfl) <;> (intro h; have := congrArg Fin.val h; simp at this)
    rw [← card_diffSupp_eq_hammingDist, hdiff,
      card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  · let K : Finset (Fin (n - 1)) :=
      univ.filter (fun k ↦ k.val ≠ 1 ∧ k.val ≠ 2 ∧ k.val ≠ 4)
    let S : Finset (Σ _ : Fin (n - 1), Fin q) :=
      K.sigma (fun k ↦ univ.filter (fun c ↦ c ≠ u k))
    let f : (Σ _ : Fin (n - 1), Fin q) → (Fin (n - 1) → Fin q) := fun p r ↦
      if r = p.1 then p.2 else if r.val = 1 then ⟨0, by omega⟩ else u r
    have hK_card : K.card = n - 4 := by
      have hcomp : K = univ \ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} :
          Finset (Fin (n - 1))) := by
        ext k
        simp only [K, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton,
          Fin.ext_iff]
        tauto
      rw [hcomp, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have hc3 : ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} :
          Finset (Fin (n - 1))).card = 3 := by
        rw [card_insert_of_notMem, card_pair] <;> simp [Fin.ext_iff]
      omega
    have hS_card : S.card = (n - 4) * (q - 1) := by
      rw [card_sigma]
      have hfib : ∀ k ∈ K, (univ.filter (fun c : Fin q ↦ c ≠ u k)).card = q - 1 := fun k _ ↦ by
        have : univ.filter (fun c : Fin q ↦ c ≠ u k) = univ \ {u k} := by ext c; simp
        rw [this, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton]
      rw [sum_congr rfl hfib, sum_const, hK_card, smul_eq_mul]
    have hf_diff_u : ∀ p ∈ S, diffSupp (f p) u = {⟨1, by omega⟩, p.1} := by
      intro ⟨k, c⟩ hp
      simp only [S, K, mem_sigma, mem_filter, mem_univ, true_and] at hp
      obtain ⟨⟨hk1, _, _⟩, hcu⟩ := hp
      ext r
      simp only [mem_diffSupp, mem_insert, mem_singleton, f]
      by_cases hrk : r = k
      · subst hrk; simp [hcu]
      · by_cases hr1 : r.val = 1
        · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
            ite_eq_left_iff.mpr (fun h ↦ absurd hr1 h), hu_at]
          simp only [hr_eq, true_or, iff_true]
          intro h; have := congrArg Fin.val h; simp at this
        · simp [hrk, hr1, Fin.ext_iff]
    have hf_maps : ∀ p ∈ S,
        f p ∈ ePair x x' ⟨1, by omega⟩ ⟨1, by omega⟩ ∩
          ePair x x' ⟨1, by omega⟩ ⟨5, by omega⟩ := by
      intro ⟨k, c⟩ hp
      have hd_u : hammingDist u (f ⟨k, c⟩) ≤ 2 := by
        rw [hammingDist_comm, ← card_diffSupp_eq_hammingDist, hf_diff_u ⟨k, c⟩ hp]
        exact card_le_two
      have hd_u1 : hammingDist u₁' (f ⟨k, c⟩) ≤ 2 := by
        rw [hammingDist_comm, ← card_diffSupp_eq_hammingDist]
        refine (card_le_card (t := {⟨2, by omega⟩, k}) fun r hr ↦ ?_).trans card_le_two
        rw [mem_diffSupp] at hr; simp only [mem_insert, mem_singleton]
        by_contra h; push Not at h
        have hr2 : r.val ≠ 2 := fun t ↦ h.1 (Fin.ext t)
        have hrk : r ≠ k := h.2
        apply hr
        simp only [f, ite_eq_right_iff.mpr (fun t ↦ absurd t hrk), hu_at, hu1_at]
        apply Fin.ext; split_ifs <;> omega
      have hd_u5 : hammingDist u₅' (f ⟨k, c⟩) ≤ 2 := by
        rw [hammingDist_comm, ← card_diffSupp_eq_hammingDist]
        refine (card_le_card (t := {⟨4, by omega⟩, k}) fun r hr ↦ ?_).trans card_le_two
        rw [mem_diffSupp] at hr; simp only [mem_insert, mem_singleton]
        by_contra h; push Not at h
        have hr4 : r.val ≠ 4 := fun t ↦ h.1 (Fin.ext t)
        have hrk : r ≠ k := h.2
        apply hr
        simp only [f, ite_eq_right_iff.mpr (fun t ↦ absurd t hrk), hu_at, hu5_at]
        apply Fin.ext; split_ifs <;> (try dsimp) <;> omega
      rw [mem_inter, mem_ePair, mem_ePair]
      exact ⟨⟨hd_u, hd_u1⟩, ⟨hd_u, hd_u5⟩⟩
    have hf_inj : Set.InjOn f S := by
      intro ⟨k₁, c₁⟩ h1 ⟨k₂, c₂⟩ h2 heq
      have h1' : (⟨k₁, c₁⟩ : Σ _ : Fin (n - 1), Fin q) ∈ S := h1
      have h2' : (⟨k₂, c₂⟩ : Σ _ : Fin (n - 1), Fin q) ∈ S := h2
      have hd1 := hf_diff_u ⟨k₁, c₁⟩ h1'
      have hd2 := hf_diff_u ⟨k₂, c₂⟩ h2'
      rw [heq] at hd1
      have hpair : ({⟨1, by omega⟩, k₁} : Finset (Fin (n - 1))) = {⟨1, by omega⟩, k₂} :=
        hd1.symm.trans hd2
      simp only [S, K, mem_sigma, mem_filter, mem_univ, true_and] at h1'
      have hk12 : k₁ = k₂ := by
        have hmem : k₁ ∈ ({⟨1, by omega⟩, k₂} : Finset (Fin (n - 1))) := by
          rw [← hpair]; simp
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact absurd (congrArg Fin.val h) h1'.1.1
        · exact h
      subst hk12
      have hc12 : c₁ = c₂ := by have := congrFun heq k₁; simpa [f] using this
      subst hc12; rfl
    calc (n - 4) * (q - 1)
        = S.card := hS_card.symm
      _ ≤ (ePair x x' ⟨1, by omega⟩ ⟨1, by omega⟩ ∩
            ePair x x' ⟨1, by omega⟩ ⟨5, by omega⟩).card :=
          card_le_card_of_injOn f hf_maps hf_inj

/-- Refutation of both unadjusted equalities in Claim 4: for every $q \ge 2$ and every additive
constant $C \in \mathbb{Z}$, there exists $n \ge 6$ such that on `altWord` and `altSwapWord`,
both the left and right diagonal unions minus $E^{i_1} \cup E^{i_2}$ fall strictly below the
unadjusted formulas by more than $C$. -/
theorem counterexample_claim_four (q : ℕ) (hq : 2 ≤ q) (C : ℤ) :
    ∃ n : ℕ, ∃ hn : 6 ≤ n,
      let x := altWord q hq n
      let x' := altSwapWord q hq n
      let M := eSingle x x' ⟨2, by omega⟩ ∪ eSingle x x' ⟨3, by omega⟩
      ((leftDiagUnion x x' id ⟨2, by omega⟩ \ M).card : ℤ) <
          ((q : ℤ) - 1) * (2 * 2 - 2) * (n : ℤ) +
            ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * 3 - C ∧
        ((rightDiagUnion x x' id ⟨2, by omega⟩ \ M).card : ℤ) <
          ((q : ℤ) - 1) * (2 * ((n - 4 : ℕ) : ℤ) - 2) * (n : ℤ) +
            ((q : ℤ) ^ 2 - 8 * (q : ℤ) + 4) * (((n - 4 : ℕ) : ℤ) + 1) - C := by
  set n := max 6 ((C + 18 * (q : ℤ)).natAbs + 1)
  have hn : 6 ≤ n := le_max_left _ _
  refine ⟨n, hn, ?_⟩
  have hs := altSwapRuns q hq n hn
  have hσ₁ : sigma1 id (⟨2, by omega⟩ : Fin n) = 0 := by
    rw [sigma1_of_pos id (by dsimp; omega)]; dsimp
  have hσ₂ : sigma2 id (⟨2, by omega⟩ : Fin n) = 0 := by
    rw [sigma2_of_lt id (by dsimp; omega)]; dsimp
  have hL := (card_leftDiagUnion_sdiff_eSingle hs (by dsimp; omega)).2
  have hR := (card_rightDiagUnion_sdiff_eSingle hs (by dsimp; omega)).2
  dsimp only at hL hR ⊢
  have heq1 : altWord q hq n (id ⟨2 - 1, by omega⟩) = altWord q hq n ⟨3, by omega⟩ := by
    apply Fin.ext; simp
  have heq2 : altWord q hq n (id ⟨2 + 2, by omega⟩) = altWord q hq n ⟨2, by omega⟩ := by
    apply Fin.ext; simp
  simp only [hσ₁, hσ₂, show (2 : ℕ) ≤ 2 by omega, show (2 : ℕ) + 3 < n by omega, and_self,
    ↓reduceIte, show ¬ (0 < (0 : ℕ)) by omega, heq1, heq2] at hL hR
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hn_gt : C + 18 * (q : ℤ) < (n : ℤ) := by
    have : (C + 18 * (q : ℤ)).natAbs + 1 ≤ n := le_max_right _ _
    omega
  have hlin : C + 18 * (q : ℤ) < ((q : ℤ) - 1) * (n : ℤ) := by nlinarith
  have hsub : ((n - 2 - 2 : ℕ) : ℤ) = ((n - 4 : ℕ) : ℤ) := by omega
  rw [hsub] at hR
  norm_num at hL hR
  constructor <;> linarith

end Papers.arxiv_2601_07547
