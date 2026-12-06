module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther Notik, "Golomb rulers with real
   marks: the real and integer optima agree up to ten marks", arXiv:2611.22656,
   https://arxiv.org/abs/2611.22656v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_22656.BranchAndBound
public import Papers.arxiv_2611_22656.Cert5
public import Papers.arxiv_2611_22656.Cert6
public import Papers.arxiv_2611_22656.UniqCert5
public import Papers.arxiv_2611_22656.UniqCert6
public import Papers.arxiv_2611_22656.UniqCert7
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of Shortest Real $1$-Separated Rulers for $n \le 7$ (`sec:enumeration`)

This module formalizes the uniqueness characterization (`\label{thm:unique_le_7}`, Section
`\label{sec:enumeration}`) of Esther Notik, *Golomb rulers with real marks: the real and integer
optima agree up to ten marks* (`main.tex`, `arXiv:2611.22656v1`).
Using the verified branch-and-bound uniqueness certificates (`UniqCert5`, `UniqCert6`, `UniqCert7`)
together with the lower-bound certificates for smaller mark counts (`Cert5`, `Cert6`), it
characterizes every real $1$-separated ruler of optimal length $G_{\mathbb{Z}}(n)$ for
$n = 5, 6, 7$ as one of the optimal integer Golomb rulers or its mirror image.

## Main declarations

- **Optimal integer rulers for $n = 5, 6, 7$**: `uniqFiveRuler1`, `uniqFiveRuler2`,
  `uniqSixRuler1`, `uniqSixRuler2`, `uniqSixRuler3`, `uniqSixRuler4`, `uniqSevenRuler1`,
  `uniqSevenRuler2`, `uniqSevenRuler3`, `uniqSevenRuler4`, `uniqSevenRuler5`.
- **Uniqueness characterizations**: `unique_five_iff`, `unique_six_iff`, `unique_seven_iff`,
  `unique_le_seven`.

## Source correspondence

- Uniqueness of optimal rulers for $n = 5, 6, 7$: `unique_five_iff`, `unique_six_iff`,
  `unique_seven_iff`,
  `unique_le_seven`.

## Formalization Notes

None.
-/

public section

namespace Golomb

/-! ### Helper for constructing small optimal integer Golomb rulers -/

private def upperPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter (i < ·)).map fun j ↦ (i, j)

private lemma mem_upperPairs {n : ℕ} {i j : Fin n} (hij : i < j) :
    (i, j) ∈ upperPairs n := by
  simp only [upperPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨i, j, hij, rfl⟩

private lemma strictMono_of_step {n : ℕ} (f : Fin n → ℕ)
    (hstep : ∀ t : Fin (n - 1), f ⟨t.1, by omega⟩ < f ⟨t.1 + 1, by omega⟩) :
    StrictMono f := by
  intro i j hij
  have aux : ∀ k : ℕ, (hk : k < n) → i.1 < k → f i < f ⟨k, hk⟩ := by
    intro k hk hik
    induction k, hik using Nat.le_induction with
    | base => simpa using hstep ⟨i.1, by omega⟩
    | succ k hle ih => exact lt_trans (ih (by omega)) (hstep ⟨k, by omega⟩)
  simpa using aux j.1 j.isLt hij

private def mkIntGolombRuler {n : ℕ} (marks : Fin n → ℕ)
    (h0 : ∀ h : 0 < n, marks ⟨0, h⟩ = 0)
    (hstep : ∀ t : Fin (n - 1), marks ⟨t.1, by omega⟩ < marks ⟨t.1 + 1, by omega⟩)
    (hnodup : ((upperPairs n).map fun p ↦ marks p.2 - marks p.1).Nodup) :
    IntGolombRuler n where
  marks := marks
  zero_mark := h0
  strictMono := strictMono_of_step marks hstep
  diff_inj i j k l hij hkl hne := by
    obtain ⟨a, ha, haeq⟩ := List.mem_iff_getElem.mp (mem_upperPairs hij)
    obtain ⟨b, hb, hbeq⟩ := List.mem_iff_getElem.mp (mem_upperPairs hkl)
    have hab : a ≠ b := fun h ↦ by
      subst h
      exact hne (haeq.symm.trans hbeq)
    have ha' : a < ((upperPairs n).map fun p ↦ marks p.2 - marks p.1).length := by simpa using ha
    have hb' : b < ((upperPairs n).map fun p ↦ marks p.2 - marks p.1).length := by simpa using hb
    intro hdiff
    have heq : ((upperPairs n).map fun p ↦ marks p.2 - marks p.1)[a]'ha' =
        ((upperPairs n).map fun p ↦ marks p.2 - marks p.1)[b]'hb' := by
      simpa [haeq, hbeq] using hdiff
    exact hab (hnodup.getElem_inj_iff.mp heq)

/-! ### The eleven optimal integer Golomb rulers for $n = 5, 6, 7$ -/

/-- First optimal $5$-mark integer Golomb ruler $\{0, 1, 4, 9, 11\}$ (gaps `[1, 3, 5, 2]`). -/
def uniqFiveRuler1 : IntGolombRuler 5 :=
  mkIntGolombRuler ![0, 1, 4, 9, 11] (fun _ ↦ rfl) (by decide) (by decide)

/-- Second optimal $5$-mark integer Golomb ruler $\{0, 2, 7, 8, 11\}$ (gaps `[2, 5, 1, 3]`). -/
def uniqFiveRuler2 : IntGolombRuler 5 :=
  mkIntGolombRuler ![0, 2, 7, 8, 11] (fun _ ↦ rfl) (by decide) (by decide)

/-- First optimal $6$-mark integer Golomb ruler $\{0, 1, 4, 10, 12, 17\}$
(gaps `[1, 3, 6, 2, 5]`). -/
def uniqSixRuler1 : IntGolombRuler 6 :=
  mkIntGolombRuler ![0, 1, 4, 10, 12, 17] (fun _ ↦ rfl) (by decide) (by decide)

/-- Second optimal $6$-mark integer Golomb ruler $\{0, 1, 4, 10, 15, 17\}$
(gaps `[1, 3, 6, 5, 2]`). -/
def uniqSixRuler2 : IntGolombRuler 6 :=
  mkIntGolombRuler ![0, 1, 4, 10, 15, 17] (fun _ ↦ rfl) (by decide) (by decide)

/-- Third optimal $6$-mark integer Golomb ruler $\{0, 1, 8, 11, 13, 17\}$
(gaps `[1, 7, 3, 2, 4]`). -/
def uniqSixRuler3 : IntGolombRuler 6 :=
  mkIntGolombRuler ![0, 1, 8, 11, 13, 17] (fun _ ↦ rfl) (by decide) (by decide)

/-- Fourth optimal $6$-mark integer Golomb ruler $\{0, 1, 8, 12, 14, 17\}$
(gaps `[1, 7, 4, 2, 3]`). -/
def uniqSixRuler4 : IntGolombRuler 6 :=
  mkIntGolombRuler ![0, 1, 8, 12, 14, 17] (fun _ ↦ rfl) (by decide) (by decide)

/-- First optimal $7$-mark integer Golomb ruler $\{0, 1, 4, 10, 18, 23, 25\}$
(gaps `[1, 3, 6, 8, 5, 2]`). -/
def uniqSevenRuler1 : IntGolombRuler 7 :=
  mkIntGolombRuler ![0, 1, 4, 10, 18, 23, 25] (fun _ ↦ rfl) (by decide) (by decide)

/-- Second optimal $7$-mark integer Golomb ruler $\{0, 1, 7, 11, 20, 23, 25\}$
(gaps `[1, 6, 4, 9, 3, 2]`). -/
def uniqSevenRuler2 : IntGolombRuler 7 :=
  mkIntGolombRuler ![0, 1, 7, 11, 20, 23, 25] (fun _ ↦ rfl) (by decide) (by decide)

/-- Third optimal $7$-mark integer Golomb ruler $\{0, 1, 11, 16, 19, 23, 25\}$
(gaps `[1, 10, 5, 3, 4, 2]`). -/
def uniqSevenRuler3 : IntGolombRuler 7 :=
  mkIntGolombRuler ![0, 1, 11, 16, 19, 23, 25] (fun _ ↦ rfl) (by decide) (by decide)

/-- Fourth optimal $7$-mark integer Golomb ruler $\{0, 2, 3, 10, 16, 21, 25\}$
(gaps `[2, 1, 7, 6, 5, 4]`). -/
def uniqSevenRuler4 : IntGolombRuler 7 :=
  mkIntGolombRuler ![0, 2, 3, 10, 16, 21, 25] (fun _ ↦ rfl) (by decide) (by decide)

/-- Fifth optimal $7$-mark integer Golomb ruler $\{0, 2, 7, 13, 21, 22, 25\}$
(gaps `[2, 5, 6, 8, 1, 3]`). -/
def uniqSevenRuler5 : IntGolombRuler 7 :=
  mkIntGolombRuler ![0, 2, 7, 13, 21, 22, 25] (fun _ ↦ rfl) (by decide) (by decide)

/-! ### Mirror and gap-matching helpers -/

private lemma ofGaps_congr {n : ℕ} {g₁ g₂ : Fin (n - 1) → ℝ}
    {h₁ : IsFeasibleGap n g₁} {h₂ : IsFeasibleGap n g₂} (h : g₁ = g₂) :
    RealSeparatedRuler.ofGaps g₁ h₁ = RealSeparatedRuler.ofGaps g₂ h₂ := by
  subst h
  rfl

private lemma eq_of_gaps_eq {n : ℕ} {r₁ r₂ : RealSeparatedRuler n} (h : r₁.gaps = r₂.gaps) :
    r₁ = r₂ := by
  rw [← RealSeparatedRuler.ofGaps_gaps r₁, ← RealSeparatedRuler.ofGaps_gaps r₂]
  exact ofGaps_congr h

private lemma mirror_mirror {n : ℕ} (r : RealSeparatedRuler n) : r.mirror.mirror = r := by
  apply eq_of_gaps_eq
  ext t
  have ht := t.isLt
  have hn : 2 ≤ n := by omega
  rw [r.mirror.gaps_mirror t, r.gaps_mirror ⟨n - 2 - t.1, by omega⟩]
  have h : (⟨n - 2 - (n - 2 - t.1), by omega⟩ : Fin (n - 1)) = t := by
    ext
    dsimp only
    omega
  rw [h]

private lemma ruler_eq_of_gaps_eq {n : ℕ} (r : RealSeparatedRuler n) (x : IntGolombRuler n)
    (gL : List ℕ) (hg : ∀ t : Fin (n - 1), r.gaps t = (gL.getD t.1 0 : ℝ))
    (hmatch : ∀ i : Fin n, (gL.take i.1).sum = x.marks i) :
    r = x.toRealRuler := by
  ext i
  rw [marks_eq_of_gaps_eq_natList r gL hg i, hmatch i]
  rfl

private lemma ruler_eq_or_mirror_of_gaps {n : ℕ} (r : RealSeparatedRuler n)
    (x : IntGolombRuler n) (gL : List ℕ)
    (h : (∀ t : Fin (n - 1), r.gaps t = (gL.getD t.1 0 : ℝ)) ∨
         (∀ t : Fin (n - 1), r.mirror.gaps t = (gL.getD t.1 0 : ℝ)))
    (hmatch : ∀ i : Fin n, (gL.take i.1).sum = x.marks i) :
    r = x.toRealRuler ∨ r = x.toRealRuler.mirror := by
  rcases h with hg | hg
  · exact Or.inl (ruler_eq_of_gaps_eq r x gL hg hmatch)
  · right
    have hmir := ruler_eq_of_gaps_eq r.mirror x gL hg hmatch
    rw [← mirror_mirror r, hmir]

/-! ### Certified optima and sub-ruler bounds for $n = 5, 6, 7$ -/

private theorem uniqFiveRuler1_length : uniqFiveRuler1.length = 11 := rfl
private theorem uniqFiveRuler2_length : uniqFiveRuler2.length = 11 := rfl
private theorem uniqSixRuler1_length : uniqSixRuler1.length = 17 := rfl
private theorem uniqSixRuler2_length : uniqSixRuler2.length = 17 := rfl
private theorem uniqSixRuler3_length : uniqSixRuler3.length = 17 := rfl
private theorem uniqSixRuler4_length : uniqSixRuler4.length = 17 := rfl
private theorem uniqSevenRuler1_length : uniqSevenRuler1.length = 25 := rfl
private theorem uniqSevenRuler2_length : uniqSevenRuler2.length = 25 := rfl
private theorem uniqSevenRuler3_length : uniqSevenRuler3.length = 25 := rfl
private theorem uniqSevenRuler4_length : uniqSevenRuler4.length = 25 := rfl
private theorem uniqSevenRuler5_length : uniqSevenRuler5.length = 25 := rfl

private theorem uniqGoals5_eq : uniqGoals5 = [[1, 3, 5, 2], [2, 5, 1, 3]] := rfl

private theorem uniqGoals6_eq :
    uniqGoals6 = [[1, 3, 6, 2, 5], [1, 3, 6, 5, 2], [1, 7, 3, 2, 4], [1, 7, 4, 2, 3]] := rfl

private theorem uniqGoals7_eq :
    uniqGoals7 =
      [[1, 3, 6, 8, 5, 2], [1, 6, 4, 9, 3, 2], [1, 10, 5, 3, 4, 2],
       [2, 1, 7, 6, 5, 4], [2, 5, 6, 8, 1, 3]] := rfl

private lemma realGolombNum_five_ge : (11 : ℝ) ≤ realGolombNum 5 :=
  realGolombNum_ge_of_checkTree (by decide) validSubBounds_five fullCert5

private lemma intGolombNum_five_eq : intGolombNum 5 = 11 := by
  apply le_antisymm
  · simpa [uniqFiveRuler1_length] using intGolombNum_le_length uniqFiveRuler1
  · have hle : (11 : ℝ) ≤ (intGolombNum 5 : ℝ) :=
      le_trans realGolombNum_five_ge (realGolombNum_le_intGolombNum 5)
    exact_mod_cast hle

private lemma validSubBounds_six_local : ValidSubBounds 6 :=
  validSubBounds_six realGolombNum_five_ge

private lemma realGolombNum_six_ge : (17 : ℝ) ≤ realGolombNum 6 :=
  realGolombNum_ge_of_checkTree (by decide) validSubBounds_six_local fullCert6

private lemma intGolombNum_six_eq : intGolombNum 6 = 17 := by
  apply le_antisymm
  · simpa [uniqSixRuler1_length] using intGolombNum_le_length uniqSixRuler1
  · have hle : (17 : ℝ) ≤ (intGolombNum 6 : ℝ) :=
      le_trans realGolombNum_six_ge (realGolombNum_le_intGolombNum 6)
    exact_mod_cast hle

private lemma validSubBounds_seven_local : ValidSubBounds 7 :=
  validSubBounds_seven realGolombNum_five_ge realGolombNum_six_ge

private lemma seven_eq_of_le_25 (r : RealSeparatedRuler 7) (hr : r.length ≤ (25 : ℝ)) :
    r = uniqSevenRuler1.toRealRuler ∨ r = uniqSevenRuler1.toRealRuler.mirror ∨
    r = uniqSevenRuler2.toRealRuler ∨ r = uniqSevenRuler2.toRealRuler.mirror ∨
    r = uniqSevenRuler3.toRealRuler ∨ r = uniqSevenRuler3.toRealRuler.mirror ∨
    r = uniqSevenRuler4.toRealRuler ∨ r = uniqSevenRuler4.toRealRuler.mirror ∨
    r = uniqSevenRuler5.toRealRuler ∨ r = uniqSevenRuler5.toRealRuler.mirror := by
  obtain ⟨gL, hgL, hgaps⟩ := realSeparatedRuler_eq_or_mirror_of_checkUniqTree (by decide)
    validSubBounds_seven_local uniqCert7 r (by norm_num; exact hr)
  rw [uniqGoals7_eq] at hgL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hgL
  rcases hgL with rfl | rfl | rfl | rfl | rfl
  · rcases ruler_eq_or_mirror_of_gaps r uniqSevenRuler1 _ hgaps (by decide) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases ruler_eq_or_mirror_of_gaps r uniqSevenRuler2 _ hgaps (by decide) with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases ruler_eq_or_mirror_of_gaps r uniqSevenRuler3 _ hgaps (by decide) with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · rcases ruler_eq_or_mirror_of_gaps r uniqSevenRuler4 _ hgaps (by decide) with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · rcases ruler_eq_or_mirror_of_gaps r uniqSevenRuler5 _ hgaps (by decide) with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))

private lemma realGolombNum_seven_ge : (25 : ℝ) ≤ realGolombNum 7 := by
  refine le_realGolombNum fun r ↦ ?_
  by_cases hr : r.length ≤ (25 : ℝ)
  · have heq := seven_eq_of_le_25 r hr
    rcases heq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [uniqSevenRuler1_length, uniqSevenRuler2_length, uniqSevenRuler3_length,
        uniqSevenRuler4_length, uniqSevenRuler5_length]
  · exact le_of_lt (lt_of_not_ge hr)

private lemma intGolombNum_seven_eq : intGolombNum 7 = 25 := by
  apply le_antisymm
  · simpa [uniqSevenRuler1_length] using intGolombNum_le_length uniqSevenRuler1
  · have hle : (25 : ℝ) ≤ (intGolombNum 7 : ℝ) :=
      le_trans realGolombNum_seven_ge (realGolombNum_le_intGolombNum 7)
    exact_mod_cast hle

/-! ### Uniqueness characterizations for $n = 5, 6, 7$ (`thm:unique_le_7`) -/

/-- Exact characterization of shortest real $1$-separated rulers on $n = 5$ marks: a ruler has
length $G_{\mathbb{Z}}(5) = 11$ if and only if it is `{0, 1, 4, 9, 11}`, `{0, 2, 7, 8, 11}`, or a
mirror image of one of these two. -/
theorem unique_five_iff (r : RealSeparatedRuler 5) :
    r.length = (intGolombNum 5 : ℝ) ↔
      r = uniqFiveRuler1.toRealRuler ∨ r = uniqFiveRuler1.toRealRuler.mirror ∨
      r = uniqFiveRuler2.toRealRuler ∨ r = uniqFiveRuler2.toRealRuler.mirror := by
  rw [intGolombNum_five_eq]
  constructor
  · intro hr
    obtain ⟨gL, hgL, hgaps⟩ := realSeparatedRuler_eq_or_mirror_of_checkUniqTree (by decide)
      validSubBounds_five uniqCert5 r (by norm_num at hr ⊢; exact hr.le)
    rw [uniqGoals5_eq] at hgL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgL
    rcases hgL with rfl | rfl
    · rcases ruler_eq_or_mirror_of_gaps r uniqFiveRuler1 _ hgaps (by decide) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases ruler_eq_or_mirror_of_gaps r uniqFiveRuler2 _ hgaps (by decide) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · rintro (rfl | rfl | rfl | rfl) <;> simp [uniqFiveRuler1_length, uniqFiveRuler2_length]

/-- Exact characterization of shortest real $1$-separated rulers on $n = 6$ marks: a ruler has
length $G_{\mathbb{Z}}(6) = 17$ if and only if it is one of the four optimal $6$-mark integer
Golomb rulers or a mirror image thereof. -/
theorem unique_six_iff (r : RealSeparatedRuler 6) :
    r.length = (intGolombNum 6 : ℝ) ↔
      r = uniqSixRuler1.toRealRuler ∨ r = uniqSixRuler1.toRealRuler.mirror ∨
      r = uniqSixRuler2.toRealRuler ∨ r = uniqSixRuler2.toRealRuler.mirror ∨
      r = uniqSixRuler3.toRealRuler ∨ r = uniqSixRuler3.toRealRuler.mirror ∨
      r = uniqSixRuler4.toRealRuler ∨ r = uniqSixRuler4.toRealRuler.mirror := by
  rw [intGolombNum_six_eq]
  constructor
  · intro hr
    obtain ⟨gL, hgL, hgaps⟩ := realSeparatedRuler_eq_or_mirror_of_checkUniqTree (by decide)
      validSubBounds_six_local uniqCert6 r (by norm_num at hr ⊢; exact hr.le)
    rw [uniqGoals6_eq] at hgL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hgL
    rcases hgL with rfl | rfl | rfl | rfl
    · rcases ruler_eq_or_mirror_of_gaps r uniqSixRuler1 _ hgaps (by decide) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases ruler_eq_or_mirror_of_gaps r uniqSixRuler2 _ hgaps (by decide) with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases ruler_eq_or_mirror_of_gaps r uniqSixRuler3 _ hgaps (by decide) with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rcases ruler_eq_or_mirror_of_gaps r uniqSixRuler4 _ hgaps (by decide) with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [uniqSixRuler1_length, uniqSixRuler2_length, uniqSixRuler3_length, uniqSixRuler4_length]

/-- Exact characterization of shortest real $1$-separated rulers on $n = 7$ marks: a ruler has
length $G_{\mathbb{Z}}(7) = 25$ if and only if it is one of the five optimal $7$-mark integer
Golomb rulers or a mirror image thereof. -/
theorem unique_seven_iff (r : RealSeparatedRuler 7) :
    r.length = (intGolombNum 7 : ℝ) ↔
      r = uniqSevenRuler1.toRealRuler ∨ r = uniqSevenRuler1.toRealRuler.mirror ∨
      r = uniqSevenRuler2.toRealRuler ∨ r = uniqSevenRuler2.toRealRuler.mirror ∨
      r = uniqSevenRuler3.toRealRuler ∨ r = uniqSevenRuler3.toRealRuler.mirror ∨
      r = uniqSevenRuler4.toRealRuler ∨ r = uniqSevenRuler4.toRealRuler.mirror ∨
      r = uniqSevenRuler5.toRealRuler ∨ r = uniqSevenRuler5.toRealRuler.mirror := by
  rw [intGolombNum_seven_eq]
  constructor
  · intro hr
    exact seven_eq_of_le_25 r (by norm_num at hr ⊢; exact hr.le)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [uniqSevenRuler1_length, uniqSevenRuler2_length, uniqSevenRuler3_length,
        uniqSevenRuler4_length, uniqSevenRuler5_length]

/-- Uniqueness characterization: for $n = 5, 6, 7$, the real
$1$-separated rulers of length $G_{\mathbb{Z}}(n)$ are exactly the optimal integer Golomb rulers
and their mirror images. -/
theorem unique_le_seven :
    (∀ r : RealSeparatedRuler 5,
      r.length = (intGolombNum 5 : ℝ) ↔
        r = uniqFiveRuler1.toRealRuler ∨ r = uniqFiveRuler1.toRealRuler.mirror ∨
        r = uniqFiveRuler2.toRealRuler ∨ r = uniqFiveRuler2.toRealRuler.mirror) ∧
    (∀ r : RealSeparatedRuler 6,
      r.length = (intGolombNum 6 : ℝ) ↔
        r = uniqSixRuler1.toRealRuler ∨ r = uniqSixRuler1.toRealRuler.mirror ∨
        r = uniqSixRuler2.toRealRuler ∨ r = uniqSixRuler2.toRealRuler.mirror ∨
        r = uniqSixRuler3.toRealRuler ∨ r = uniqSixRuler3.toRealRuler.mirror ∨
        r = uniqSixRuler4.toRealRuler ∨ r = uniqSixRuler4.toRealRuler.mirror) ∧
    (∀ r : RealSeparatedRuler 7,
      r.length = (intGolombNum 7 : ℝ) ↔
        r = uniqSevenRuler1.toRealRuler ∨ r = uniqSevenRuler1.toRealRuler.mirror ∨
        r = uniqSevenRuler2.toRealRuler ∨ r = uniqSevenRuler2.toRealRuler.mirror ∨
        r = uniqSevenRuler3.toRealRuler ∨ r = uniqSevenRuler3.toRealRuler.mirror ∨
        r = uniqSevenRuler4.toRealRuler ∨ r = uniqSevenRuler4.toRealRuler.mirror ∨
        r = uniqSevenRuler5.toRealRuler ∨ r = uniqSevenRuler5.toRealRuler.mirror) :=
  ⟨unique_five_iff, unique_six_iff, unique_seven_iff⟩

end Golomb
