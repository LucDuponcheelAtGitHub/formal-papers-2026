module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Biondi, Mirco Tribastone, Max
   Tschaikowski, "Scaling Weisfeiler-Leman Expressiveness Analysis to Massive Graphs with GPUs",
   arXiv:2607.02603, https://arxiv.org/abs/2607.02603. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02603.Background
public import Papers.arxiv_2607_02603.RSC

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_02603.ModularRoots

/-!
# Counterexample to the Literal Overall `10⁻⁹` Error Bound in Theorem 1

This module constructs an explicit 8-vertex loopless directed weighted graph with positive
outdegree at every node satisfying all standing and local hypotheses of Theorem 1 (`thm:rsc`,
`main.tex:289-297`, `q = 64`, `n = 8 ≤ 2^32`, all row sums `≤ 2^32`, and Footnote 1), and proves
under standard Lean axioms that Algorithm 1 fails to return any stable coloring with probability
strictly greater than `10⁻⁹`.

## Main definitions

- `Papers.arxiv_2607_02603.counterexampleGraph`: 8-vertex loopless weighted graph consisting of
  the directed path `0 → 1 → ... → 6` of weight `2^32` feeding into the weight-`1` 2-cycle `6 ↔ 7`.

## Main results

- `Papers.arxiv_2607_02603.thm_rsc_literal_counterexample`: disproof of the literal overall
  `≤ 10⁻⁹` error probability claim in Theorem 1 (`main.tex:289-297, 880-882`).
-/

public section

namespace Papers.arxiv_2607_02603

open Cslib.SetPartition Cslib.Probability.PMF
open scoped Matrix

/-- Explicit 8-vertex loopless directed weighted graph with positive outdegree at every node:
edges `i → i + 1` of weight `2^32` for `i < 6`, and a symmetric 2-cycle `6 ↔ 7` of weight `1`.
Satisfies all hypotheses of Theorem 1 (`q = 64`, `n = 8 ≤ 2^32`, all row sums `≤ 2^32`) and
Footnote 1 (every node has an outgoing edge), yet Algorithm 1 fails to return any stable coloring
with probability `> 10⁻⁹`. -/
def counterexampleGraph : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of fun i j ↦
    if i.val < 6 ∧ j.val = i.val + 1 then 2 ^ 32
    else if (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then 1
    else 0

/-- Every vertex of `counterexampleGraph` has an outgoing edge (Footnote 1). -/
theorem counterexampleGraph_hasOutEdge (i : Fin 8) :
    ∃ j : Fin 8, counterexampleGraph i j ≠ 0 := by
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨6, by decide⟩

/-- `counterexampleGraph` has no self-loops. -/
theorem counterexampleGraph_loopless (i : Fin 8) : counterexampleGraph i i = 0 := by
  fin_cases i <;> decide

/-- Every row sum of `counterexampleGraph` is at most `2^32 = 2^(64/2)`. -/
theorem counterexampleGraph_rowSum_le (i : Fin 8) :
    ((∑ l : Fin 8, counterexampleGraph i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((64 : ℝ) / 2) := by
  have hnat : ∑ l : Fin 8, counterexampleGraph i l ≤ 2 ^ 32 := by
    fin_cases i <;> decide
  have hcast : ((∑ l : Fin 8, counterexampleGraph i l : ℕ) : ℝ) ≤ ((2 ^ 32 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  have hpow : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ ((64 : ℝ) / 2) := by
    have : ((64 : ℝ) / 2) = (32 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]
    norm_num
  exact hcast.trans hpow.le

/-- Colorings defining the 7 intermediate partitions `cePart 0, ..., cePart 6` reached by
Algorithm 1 on `counterexampleGraph`. -/
private def ceColor (s : Fin 7) (i : Fin 8) : ℕ :=
  if s.val = 0 then 0
  else if i.val ≤ 6 - s.val then 0
  else if i.val < 6 then i.val
  else 6

/-- The 7 partitions `cePart 0 = ⊤, ..., cePart 6 = H*` along the unique refinement chain of
`counterexampleGraph`. -/
private def cePart (s : Fin 7) : Setoid (Fin 8) :=
  Setoid.ker (ceColor s)

private theorem cePart_zero : cePart 0 = ⊤ := by
  ext i j
  change ceColor 0 i = ceColor 0 j ↔ True
  simp [ceColor]

private theorem cePart_iff_of_pos {s : Fin 7} (hs : 1 ≤ s.val) (i j : Fin 8) :
    cePart s i j ↔
      (i.val ≤ 6 - s.val ∧ j.val ≤ 6 - s.val) ∨
      (6 - s.val < i.val ∧ i.val < 6 ∧ i = j) ∨
      (6 ≤ i.val ∧ 6 ≤ j.val) := by
  change ceColor s i = ceColor s j ↔ _
  have hs_ne : s.val ≠ 0 := by omega
  have hce : ∀ u : Fin 8, ceColor s u =
      if u.val ≤ 6 - s.val then 0 else if u.val < 6 then u.val else 6 := by
    intro u
    unfold ceColor
    simp [hs_ne]
  have hs_lt : s.val < 7 := s.isLt
  have hi_lt : i.val < 8 := i.isLt
  have hj_lt : j.val < 8 := j.isLt
  by_cases hi : i.val ≤ 6 - s.val <;> by_cases hj : j.val ≤ 6 - s.val
  · have hci : ceColor s i = 0 := by simp [hce, hi]
    have hcj : ceColor s j = 0 := by simp [hce, hj]
    rw [hci, hcj]
    exact ⟨fun _ ↦ Or.inl ⟨hi, hj⟩, fun _ ↦ rfl⟩
  · have hci : ceColor s i = 0 := by simp [hce, hi]
    by_cases hj6 : j.val < 6
    · have hcj : ceColor s j = j.val := by simp [hce, hj, hj6]
      rw [hci, hcj]
      constructor
      · intro h; omega
      · rintro (⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _⟩) <;> omega
    · have hcj : ceColor s j = 6 := by simp [hce, hj, hj6]
      rw [hci, hcj]
      constructor
      · intro h; omega
      · rintro (⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _⟩) <;> omega
  · have hcj : ceColor s j = 0 := by simp [hce, hj]
    by_cases hi6 : i.val < 6
    · have hci : ceColor s i = i.val := by simp [hce, hi, hi6]
      rw [hci, hcj]
      constructor
      · intro h; omega
      · rintro (⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩) <;> omega
    · have hci : ceColor s i = 6 := by simp [hce, hi, hi6]
      rw [hci, hcj]
      constructor
      · intro h; omega
      · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩) <;> omega
  · by_cases hi6 : i.val < 6 <;> by_cases hj6 : j.val < 6
    · have hci : ceColor s i = i.val := by simp [hce, hi, hi6]
      have hcj : ceColor s j = j.val := by simp [hce, hj, hj6]
      rw [hci, hcj]
      constructor
      · intro h; exact Or.inr (Or.inl ⟨by omega, hi6, Fin.ext h⟩)
      · rintro (⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩)
        · omega
        · rfl
        · omega
    · have hci : ceColor s i = i.val := by simp [hce, hi, hi6]
      have hcj : ceColor s j = 6 := by simp [hce, hj, hj6]
      rw [hci, hcj]
      constructor
      · intro h; omega
      · rintro (⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩) <;> omega
    · have hci : ceColor s i = 6 := by simp [hce, hi, hi6]
      have hcj : ceColor s j = j.val := by simp [hce, hj, hj6]
      rw [hci, hcj]
      constructor
      · intro h; omega
      · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩) <;> omega
    · have hci : ceColor s i = 6 := by simp [hce, hi, hi6]
      have hcj : ceColor s j = 6 := by simp [hce, hj, hj6]
      rw [hci, hcj]
      exact ⟨fun _ ↦ Or.inr (Or.inr ⟨by omega, by omega⟩), fun _ ↦ rfl⟩

private theorem ce_blockWeight_eq (k : Fin 7) (i c : Fin 8) :
    blockWeight counterexampleGraph (cePart k) i (Quotient.mk (cePart k) c) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin 8 ↦ ceColor k c = ceColor k l),
        counterexampleGraph i l := by
  let : DecidableRel (cePart k).r := fun x y ↦
    inferInstanceAs (Decidable (ceColor k x = ceColor k y))
  rw [blockWeight_mk_eq_sum_filter]
  rfl

private theorem cePart_six_isStable : IsStableColoring counterexampleGraph (cePart 6) := by
  rw [isStableColoring_iff]
  intro i j hij b
  by_cases hEq : i = j
  · subst hEq; rfl
  · refine Quotient.inductionOn b fun c ↦ ?_
    rw [ce_blockWeight_eq, ce_blockWeight_eq]
    have hij' : ceColor 6 i = ceColor 6 j := hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hEq | simp [ceColor] at hij'
    all_goals fin_cases c <;> decide

private theorem cePart_not_isStable {s : Fin 7} (hs : s.val < 6) :
    ¬ IsStableColoring counterexampleGraph (cePart s) := by
  rw [isStableColoring_iff]
  intro hst
  have hcheck : ∀ (k : Fin 7) (i j c : Fin 8),
      IsStableColoring counterexampleGraph (cePart k) →
      ceColor k i = ceColor k j →
      (∑ l ∈ Finset.univ.filter (fun l : Fin 8 ↦ ceColor k c = ceColor k l),
          counterexampleGraph i l) =
      (∑ l ∈ Finset.univ.filter (fun l : Fin 8 ↦ ceColor k c = ceColor k l),
          counterexampleGraph j l) := by
    intro k i j c hk hij
    have h := (isStableColoring_iff counterexampleGraph (cePart k)).mp hk hij
      (Quotient.mk (cePart k) c)
    rwa [ce_blockWeight_eq, ce_blockWeight_eq] at h
  have hst' : IsStableColoring counterexampleGraph (cePart s) :=
    (isStableColoring_iff _ _).mpr hst
  fin_cases s <;> dsimp only at hst' hs
  · exact absurd (hcheck 0 0 6 0 hst' (by decide)) (by decide)
  · exact absurd (hcheck 1 0 5 6 hst' (by decide)) (by decide)
  · exact absurd (hcheck 2 0 4 5 hst' (by decide)) (by decide)
  · exact absurd (hcheck 3 0 3 4 hst' (by decide)) (by decide)
  · exact absurd (hcheck 4 0 2 3 hst' (by decide)) (by decide)
  · exact absurd (hcheck 5 0 1 2 hst' (by decide)) (by decide)
  · omega

/-- Evaluating `counterexampleGraph *ᵥ w` over `ZMod (2^64)`. -/
private theorem ce_mulVec_apply (w : Fin 8 → ZMod (2 ^ 64)) (i : Fin 8) :
    ((counterexampleGraph.map (Nat.cast : ℕ → ZMod (2 ^ 64))) *ᵥ w) i =
      if h : i.val < 6 then (2 ^ 32 : ZMod (2 ^ 64)) * w ⟨i.val + 1, by omega⟩
      else if i.val = 6 then w 7 else w 6 := by
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, counterexampleGraph] <;>
    norm_num

/-- In `ZMod (2^64)`, `(2^32 : ZMod (2^64)) * c = c ↔ c = 0`. -/
private theorem two_pow32_mul_eq_self_iff (c : ZMod (2 ^ 64)) :
    (2 ^ 32 : ZMod (2 ^ 64)) * c = c ↔ c = 0 := by
  constructor
  · intro h
    have hsub : ((2 ^ 32 - 1 : ℕ) : ZMod (2 ^ 64)) * c = 0 := by
      have : ((2 ^ 32 - 1 : ℕ) : ZMod (2 ^ 64)) = (2 ^ 32 : ZMod (2 ^ 64)) - 1 := by
        rw [Nat.cast_sub (by norm_num : 1 ≤ 2 ^ 32)]
        norm_num
      rw [this, sub_mul, one_mul, h, sub_self]
    have hcop : Nat.Coprime (2 ^ 32 - 1) (2 ^ 64) := by decide
    have hunit : IsUnit ((2 ^ 32 - 1 : ℕ) : ZMod (2 ^ 64)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop
    exact hunit.mul_right_eq_zero.mp hsub
  · rintro rfl; simp

/-- Step 0 transition on `counterexampleGraph`: stalls iff `v ⟦0⟧ = 0`, otherwise advances to
`cePart 1`. -/
private theorem ce_refineStep_zero (v : Quotient (cePart 0) ↪ ZMod (2 ^ 64)) :
    refineStep counterexampleGraph 64 (cePart 0) v =
      if v (Quotient.mk (cePart 0) 0) = 0 then cePart 0 else cePart 1 := by
  set c := v (Quotient.mk (cePart 0) 0)
  have hv_const : ∀ l : Fin 8, v (Quotient.mk (cePart 0) l) = c := fun l ↦
    congrArg v (Quotient.sound (show cePart 0 l 0 from rfl))
  have hz : ∀ i : Fin 8,
      ((counterexampleGraph.map (Nat.cast : ℕ → ZMod (2 ^ 64))) *ᵥ
        fun l ↦ v (Quotient.mk (cePart 0) l)) i =
        if i.val < 6 then (2 ^ 32 : ZMod (2 ^ 64)) * c else c := by
    intro i
    rw [ce_mulVec_apply]
    simp only [hv_const]
    split_ifs <;> rfl
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
    ext i j
    rw [refineStep_iff]
    simp only [hz, hc, mul_zero, ite_self, and_true]
  · simp only [hc, ↓reduceIte]
    have hne : (2 ^ 32 : ZMod (2 ^ 64)) * c ≠ c := fun h ↦
      hc ((two_pow32_mul_eq_self_iff c).mp h)
    ext i j
    rw [refineStep_iff]
    simp only [hz]
    change (ceColor 0 i = ceColor 0 j ∧ _) ↔ ceColor 1 i = ceColor 1 j
    fin_cases i <;> fin_cases j <;> simp [ceColor, hne, hne.symm]

/-- Steps `s = 1, 2, 3, 4, 5` transition on `counterexampleGraph`: stalls iff
`2^32 * v ⟦0⟧ = 2^32 * v ⟦7 - s⟧`, otherwise advances to `cePart (s + 1)`. -/
private theorem ce_refineStep_mid {s : Fin 7} (hs1 : 1 ≤ s.val) (hs5 : s.val ≤ 5)
    (v : Quotient (cePart s) ↪ ZMod (2 ^ 64)) :
    let nextBlk : Fin 8 := ⟨7 - s.val, by omega⟩
    let sNext : Fin 7 := ⟨s.val + 1, by omega⟩
    refineStep counterexampleGraph 64 (cePart s) v =
      if (2 ^ 32 : ZMod (2 ^ 64)) * v (Quotient.mk (cePart s) 0) =
         (2 ^ 32 : ZMod (2 ^ 64)) * v (Quotient.mk (cePart s) nextBlk)
      then cePart s else cePart sNext := by
  intro nextBlk sNext
  set c₀ := v (Quotient.mk (cePart s) 0)
  set c₁ := v (Quotient.mk (cePart s) nextBlk)
  have hnext_le : cePart sNext ≤ cePart s := by
    intro i j h
    rw [cePart_iff_of_pos hs1]
    rw [cePart_iff_of_pos (show 1 ≤ sNext.val by simp [sNext])] at h
    rcases h with ⟨hi, hj⟩ | ⟨hi, hi6, rfl⟩ | ⟨hi, hj⟩
    · exact Or.inl ⟨by simp [sNext] at hi; omega, by simp [sNext] at hj; omega⟩
    · by_cases hle : i.val ≤ 6 - s.val
      · exact Or.inl ⟨hle, hle⟩
      · exact Or.inr (Or.inl ⟨by omega, hi6, rfl⟩)
    · exact Or.inr (Or.inr ⟨hi, hj⟩)
  have hz_eq : ∀ i j : Fin 8, cePart s i j →
      (((counterexampleGraph.map (Nat.cast : ℕ → ZMod (2 ^ 64))) *ᵥ
        fun l ↦ v (Quotient.mk (cePart s) l)) i =
       ((counterexampleGraph.map (Nat.cast : ℕ → ZMod (2 ^ 64))) *ᵥ
        fun l ↦ v (Quotient.mk (cePart s) l)) j ↔
        ((2 ^ 32 : ZMod (2 ^ 64)) * c₀ = (2 ^ 32 : ZMod (2 ^ 64)) * c₁ ∨ cePart sNext i j)) := by
    intro i j hij
    rw [ce_mulVec_apply, ce_mulVec_apply]
    rw [cePart_iff_of_pos hs1] at hij
    rcases hij with ⟨hi, hj⟩ | ⟨_, _, rfl⟩ | ⟨hi6, hj6⟩
    · have hi6 : i.val < 6 := by omega
      have hj6 : j.val < 6 := by omega
      simp only [hi6, hj6, ↓reduceDIte]
      have hval : ∀ (u : Fin 8) (_hu : u.val ≤ 6 - s.val),
          v (Quotient.mk (cePart s) ⟨u.val + 1, by omega⟩) =
            if u.val < 6 - s.val then c₀ else c₁ := by
        intro u hu
        split_ifs with hlt
        · exact congrArg v (Quotient.sound ((cePart_iff_of_pos hs1 _ _).mpr
            (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
        · exact congrArg v (Quotient.sound (by
            have : (⟨u.val + 1, by omega⟩ : Fin 8) = nextBlk := Fin.ext (by simp [nextBlk]; omega)
            rw [this]))
      rw [hval i hi, hval j hj]
      have hnext_iff : cePart sNext i j ↔
          (i.val < 6 - s.val ∧ j.val < 6 - s.val) ∨ (i.val = 6 - s.val ∧ j.val = 6 - s.val) := by
        rw [cePart_iff_of_pos (show 1 ≤ sNext.val by simp [sNext])]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, _, rfl⟩ | ⟨h1, _⟩)
          · exact Or.inl ⟨by simp [sNext] at h1; omega, by simp [sNext] at h2; omega⟩
          · exact Or.inr ⟨by simp [sNext] at h1; omega, by simp [sNext] at h1; omega⟩
          · omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨by simp [sNext]; omega, by simp [sNext]; omega⟩
          · exact Or.inr (Or.inl ⟨by simp [sNext]; omega, hi6, Fin.ext (by omega)⟩)
      rw [hnext_iff]
      by_cases hil : i.val < 6 - s.val <;> by_cases hjl : j.val < 6 - s.val
      · simp [hil, hjl]
      · simp [hil, hjl, show i.val ≠ 6 - s.val by omega]
      · simp [hil, hjl, show j.val ≠ 6 - s.val by omega, eq_comm]
      · have hi_eq : i.val = 6 - s.val := by omega
        have hj_eq : j.val = 6 - s.val := by omega
        simp [hi_eq, hj_eq]
    · simp only [true_iff]
      exact Or.inr ((cePart sNext).refl i)
    · have hni : ¬ i.val < 6 := by omega
      have hnj : ¬ j.val < 6 := by omega
      have h7eq : v (Quotient.mk (cePart s) 7) = v (Quotient.mk (cePart s) 6) :=
        congrArg v (Quotient.sound ((cePart_iff_of_pos hs1 7 6).mpr
          (Or.inr (Or.inr ⟨by decide, by decide⟩))))
      have hnext67 : cePart sNext i j :=
        (cePart_iff_of_pos (show 1 ≤ sNext.val by simp [sNext]) i j).mpr
          (Or.inr (Or.inr ⟨hi6, hj6⟩))
      simp only [hni, hnj, ↓reduceDIte, hnext67, or_true, iff_true]
      split_ifs <;> simp [h7eq]
  by_cases hcol : (2 ^ 32 : ZMod (2 ^ 64)) * c₀ = (2 ^ 32 : ZMod (2 ^ 64)) * c₁
  · simp only [hcol, ↓reduceIte]
    ext i j
    rw [refineStep_iff]
    exact and_iff_left_iff_imp.mpr fun hij ↦ (hz_eq i j hij).mpr (Or.inl hcol)
  · simp only [hcol, ↓reduceIte]
    ext i j
    rw [refineStep_iff]
    constructor
    · rintro ⟨hij, hz⟩
      exact ((hz_eq i j hij).mp hz).resolve_left hcol
    · intro hnext
      exact ⟨hnext_le hnext, (hz_eq i j (hnext_le hnext)).mpr (Or.inr hnext)⟩

/-- Helper identity for descending factorials:
`a.descFactorial (b + 1) = a * (a - 1).descFactorial b`. -/
private theorem descFactorial_succ_left (a b : ℕ) :
    a.descFactorial (b + 1) = a * (a - 1).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ]
    have hsub : a - (b + 1) = a - 1 - b := by omega
    rw [hsub]
    ring

/-- Exact probability that a uniformly random embedding `v : ι ↪ ZMod r` (with `r = h * h`,
`h ≥ 2`) satisfies `h * v b₀ = h * v b₁` for two distinct indices `b₀ ≠ b₁` equals `1 / (h + 1)`.
Parameterized symbolically by `(r, h)` to avoid kernel reduction of large moduli such as `2^64`. -/
private theorem prob_mul_collision {ι : Type*} [Fintype ι] {r h : ℕ}
    (hh_ge2 : 2 ≤ h) (hhr : h * h = r) (hcard : Fintype.card ι ≤ r) {b₀ b₁ : ι} (hne : b₀ ≠ b₁)
    [Fintype (ι ↪ ZMod r)] [Nonempty (ι ↪ ZMod r)] :
    ((uniformOfFintype (ι ↪ ZMod r)).toOuterMeasure
      { v | (h : ZMod r) * v b₀ = (h : ZMod r) * v b₁ }).toReal =
      1 / ((h : ℝ) + 1) := by
  classical
  have hr_ge4 : 4 ≤ r := by nlinarith
  have : NeZero r := ⟨by omega⟩
  rw [toOuterMeasure_uniformOfFintype_toReal]
  set k : ℕ := Fintype.card ι with hk_def
  have hk2 : 2 ≤ k := by
    have : ({b₀, b₁} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
    rwa [Finset.card_pair hne] at this
  let Pair := { p : ZMod r × ZMod r // p.1 ≠ p.2 }
  let proj : (ι ↪ ZMod r) → Pair := fun v ↦ ⟨(v b₀, v b₁), fun h ↦ hne (v.injective h)⟩
  let badPair : Pair → Prop := fun p ↦ (h : ZMod r) * p.1.1 = (h : ZMod r) * p.1.2
  have hfiber : ∀ p : Pair,
      (Finset.univ.filter fun v : ι ↪ ZMod r ↦ proj v = p).card =
        (r - 2).descFactorial (k - 2) := by
    intro p
    let Rest := { x : ι // x ≠ b₀ ∧ x ≠ b₁ }
    let Target := { y : ZMod r // y ≠ p.1.1 ∧ y ≠ p.1.2 }
    let e : { v : ι ↪ ZMod r // proj v = p } ≃ (Rest ↪ Target) :=
      { toFun := fun v ↦
          { toFun := fun x ↦ ⟨v.1 x.1,
              fun h ↦ x.2.1 (v.1.injective (h.trans (congrArg (Prod.fst ∘ Subtype.val) v.2).symm)),
              fun h ↦ x.2.2 (v.1.injective (h.trans (congrArg (Prod.snd ∘ Subtype.val) v.2).symm))⟩
            inj' := fun x₁ x₂ h ↦ Subtype.ext (v.1.injective (congrArg Subtype.val h)) }
        invFun := fun g ↦
          ⟨{ toFun := fun x ↦
              if h0 : x = b₀ then p.1.1
              else if h1 : x = b₁ then p.1.2
              else (g ⟨x, h0, h1⟩).1
             inj' := fun x₁ x₂ h ↦ by
              dsimp only at h
              split_ifs at h with h10 h20 h21 h11 h20' h21'
              · exact h10.trans h20.symm
              · exact absurd h p.2
              · exact absurd h.symm (g ⟨x₂, h20, h21⟩).2.1
              · exact absurd h.symm p.2
              · exact h11.trans h21'.symm
              · exact absurd h.symm (g ⟨x₂, h20', h21'⟩).2.2
              · exact absurd h (g ⟨x₁, h10, h11⟩).2.1
              · exact absurd h (g ⟨x₁, h10, h11⟩).2.2
              · exact congrArg Subtype.val (g.injective (Subtype.ext h)) },
            by
              ext
              · simp [proj]
              · simp [proj, hne.symm]⟩
        left_inv := fun v ↦ by
          ext x
          simp only [Function.Embedding.coeFn_mk]
          have h0 : v.1 b₀ = p.1.1 := congrArg (Prod.fst ∘ Subtype.val) v.2
          have h1 : v.1 b₁ = p.1.2 := congrArg (Prod.snd ∘ Subtype.val) v.2
          split_ifs with hx0 hx1
          · rw [hx0, h0]
          · rw [hx1, h1]
          · rfl
        right_inv := fun g ↦ by
          ext x
          simp [x.2.1, x.2.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq]
    have hRest : Fintype.card Rest = k - 2 := by
      have hsub : Finset.univ.filter (fun x : ι ↦ x ≠ b₀ ∧ x ≠ b₁) =
          (Finset.univ : Finset ι) \ {b₀, b₁} := by
        ext x; simp
      rw [Fintype.card_subtype, hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_pair hne]
    have hTarget : Fintype.card Target = r - 2 := by
      have hsub : Finset.univ.filter (fun y : ZMod r ↦ y ≠ p.1.1 ∧ y ≠ p.1.2) =
          (Finset.univ : Finset (ZMod r)) \ {p.1.1, p.1.2} := by
        ext y; simp
      rw [Fintype.card_subtype, hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        ZMod.card, Finset.card_pair p.2]
    rw [hRest, hTarget]
  have hbad_card :
      (Finset.univ.filter fun v : ι ↪ ZMod r ↦
        (h : ZMod r) * v b₀ = (h : ZMod r) * v b₁).card =
      (Finset.univ.filter badPair).card * (r - 2).descFactorial (k - 2) := by
    have hmap : Finset.univ.filter (fun v : ι ↪ ZMod r ↦
        (h : ZMod r) * v b₀ = (h : ZMod r) * v b₁) =
        (Finset.univ.filter badPair).biUnion fun p ↦ Finset.univ.filter fun v ↦ proj v = p := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, badPair]
      constructor
      · intro hv; exact ⟨proj v, hv, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact hp
    rw [hmap, Finset.card_biUnion]
    · simp_rw [hfiber, Finset.sum_const, smul_eq_mul]
    · intro p₁ _ p₂ _ hne_p
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne_p ?_
      exact (Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2
  have hbadPair_card : (Finset.univ.filter badPair).card = r * (h - 1) := by
    let NonzeroKer := { d : ZMod r // d ≠ 0 ∧ (h : ZMod r) * d = 0 }
    let e : { p : Pair // badPair p } ≃ ZMod r × NonzeroKer :=
      { toFun := fun p ↦ (p.1.1.1, ⟨p.1.1.1 - p.1.1.2, sub_ne_zero.mpr p.1.2, by
          rw [mul_sub, p.2, sub_self]⟩)
        invFun := fun ⟨c₀, d⟩ ↦ ⟨⟨(c₀, c₀ - d.1), fun h0 ↦ d.2.1 (by
          have h' := congrArg (fun x ↦ c₀ - x) h0
          simpa using h'.symm)⟩, by
          change (h : ZMod r) * c₀ = (h : ZMod r) * (c₀ - d.1)
          rw [mul_sub, d.2.2, sub_zero]⟩
        left_inv := fun p ↦ by ext <;> simp
        right_inv := fun ⟨c₀, d⟩ ↦ by ext <;> simp }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, ZMod.card]
    congr 1
    have hdvd : h ∣ r := ⟨h, hhr.symm⟩
    have hker := card_ker_mulLeft_zmod (r := r) (g := h) hdvd
    have hker_eq : Fintype.card (AddMonoidHom.mulLeft (h : ZMod r)).ker =
        Fintype.card NonzeroKer + 1 := by
      let e' : (AddMonoidHom.mulLeft (h : ZMod r)).ker ≃ Option NonzeroKer :=
        { toFun := fun x ↦ if h0 : x.1 = 0 then none else some ⟨x.1, h0, x.2⟩
          invFun := fun o ↦ match o with
            | none => ⟨0, by simp⟩
            | some d => ⟨d.1, d.2.2⟩
          left_inv := fun x ↦ by
            dsimp only
            split_ifs with h0
            · ext; exact h0.symm
            · rfl
          right_inv := fun o ↦ by
            cases o with
            | none => simp
            | some d => simp [d.2.1] }
      rw [Fintype.card_congr e', Fintype.card_option]
    omega
  have htot_card : Fintype.card (ι ↪ ZMod r) =
      r * (r - 1) * (r - 2).descFactorial (k - 2) := by
    rw [Fintype.card_embedding_eq, ZMod.card, ← hk_def]
    have hk_eq : k = (k - 2) + 1 + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [descFactorial_succ_left, descFactorial_succ_left]
    have hr2 : r - 1 - 1 = r - 2 := by omega
    rw [hr2]
    ring
  have hfac_pos : (0 : ℝ) < ((r - 2).descFactorial (k - 2) : ℝ) := by
    have hle : k - 2 ≤ r - 2 := by omega
    have hpos : 0 < (r - 2).descFactorial (k - 2) := Nat.descFactorial_pos.mpr hle
    exact_mod_cast hpos
  have hfilt_eq :
      (Finset.univ.filter fun x : ι ↪ ZMod r ↦
        x ∈ { v : ι ↪ ZMod r | (h : ZMod r) * v b₀ = (h : ZMod r) * v b₁ }).card =
      r * (h - 1) * (r - 2).descFactorial (k - 2) := by
    rw [← hbadPair_card, ← hbad_card]
    congr 1
  rw [hfilt_eq, htot_card]
  push_cast
  have hr_val : (r : ℝ) = (h : ℝ) * (h : ℝ) := by exact_mod_cast hhr.symm
  have hsub1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hsub2 : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  have hh_ne : (h : ℝ) ≠ 0 := by positivity
  have hh_sub_ne : (h : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge2
    linarith
  have hh_add_ne : (h : ℝ) + 1 ≠ 0 := by positivity
  rw [hsub1, hsub2, hr_val]
  have hden : (h : ℝ) * (h : ℝ) - 1 = ((h : ℝ) - 1) * ((h : ℝ) + 1) := by ring
  rw [hden]
  field_simp [hfac_pos.ne', hh_ne, hh_sub_ne, hh_add_ne]

/-- Polymorphic `Finite`-based bind identity avoiding `Fintype` instance reduction on large
concrete types such as `ZMod (2 ^ 64)`. -/
private theorem toOuterMeasure_bind_eq_compl_mul {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → PMF β) (S : Set β) (E : Set α) [DecidablePred (· ∈ E)] (c : ℝ)
    (h : ∀ a, ((f a).toOuterMeasure S).toReal = (if a ∈ E then (0 : ℝ) else 1) * c) :
    ((p.bind f).toOuterMeasure S).toReal = (p.toOuterMeasure Eᶜ).toReal * c := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  rw [toOuterMeasure_bind_toReal]
  simp_rw [h, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  rw [toOuterMeasure_toReal_eq_sum_ite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Set.mem_compl_iff]
  split_ifs <;> rfl

/-- Polymorphic `Finite`-based bind upper bound avoiding `Fintype` instance reduction on large
concrete types. -/
private theorem toOuterMeasure_bind_le_of_forall {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → PMF β) (S : Set β) (c : ℝ)
    (h : ∀ a, ((f a).toOuterMeasure S).toReal ≤ c) :
    ((p.bind f).toOuterMeasure S).toReal ≤ c := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  rw [toOuterMeasure_bind_toReal]
  exact sum_mul_le _ _ c h

/-- Exact half-modulus collision probability under `uniformBlockEmb H q hcard` when `q = 2 * m`. -/
private theorem uniformBlockEmb_half_collision_prob {V : Type*} [Fintype V] (H : Setoid V)
    {m q : ℕ} (hm : 1 ≤ m) (hq : q = 2 * m) (hcard : Fintype.card V ≤ 2 ^ q)
    {b₀ b₁ : Quotient H} (hne : b₀ ≠ b₁) :
    ((uniformBlockEmb H q hcard).toOuterMeasure
      { v | (2 ^ m : ZMod (2 ^ q)) * v b₀ = (2 ^ m : ZMod (2 ^ q)) * v b₁ }).toReal =
      1 / ((2 ^ m : ℝ) + 1) := by
  subst hq
  classical
  have : NeZero (2 ^ (2 * m)) := ⟨by positivity⟩
  have : Nonempty (Quotient H ↪ ZMod (2 ^ (2 * m))) := nonempty_embedding_zmod H (2 * m) hcard
  have hcard_q : Fintype.card (Quotient H) ≤ 2 ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card]
    exact (blocks_le_card H).trans (by simpa only [Nat.card_eq_fintype_card] using hcard)
  have hh_ge2 : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hhr : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  rw [uniformBlockEmb_eq_uniformOfFintype]
  have hres := prob_mul_collision (r := 2 ^ (2 * m)) (h := 2 ^ m) hh_ge2 hhr hcard_q hne
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hres

/-- Counterexample to the literal overall error probability bound `≤ 10⁻⁹` in Theorem 1 (`thm:rsc`,
`main.tex:289-297`): on `counterexampleGraph` with `q = 64` and initial partition `⊤`, all
standing and local hypotheses of Theorem 1 (including Footnote 1) hold, yet Algorithm 1 fails to
return any stable coloring (and in particular fails to return the coarsest stable coloring) with
probability strictly greater than `10⁻⁹`. -/
theorem thm_rsc_literal_counterexample :
    ∃ (n q : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (hcard : Fintype.card (Fin n) ≤ 2 ^ q),
      64 ≤ q ∧
      (Fintype.card (Fin n) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2) ∧
      (∀ i : Fin n, ((∑ l : Fin n, A i l : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((q : ℝ) / 2)) ∧
      (∀ i : Fin n, ∃ j : Fin n, A i j ≠ 0) ∧
      (∀ i : Fin n, A i i = 0) ∧
      (10 : ℝ) ^ (-9 : ℤ) <
        ((rscPMF A q hcard ⊤).toOuterMeasure { H | ¬ IsStableColoring A H }).toReal ∧
      (10 : ℝ) ^ (-9 : ℤ) <
        ((rscPMF A q hcard ⊤).toOuterMeasure
          { H | H ≠ coarsestStableColoring A }).toReal := by
  classical
  have hcard : Fintype.card (Fin 8) ≤ 2 ^ 64 := by norm_num
  have hn : (Fintype.card (Fin 8) : ℝ) ≤ (2 : ℝ) ^ ((64 : ℝ) / 2) := by
    have : ((64 : ℝ) / 2) = (32 : ℕ) := by norm_num
    rw [this, Real.rpow_natCast]
    norm_num
  let Stable : Set (Setoid (Fin 8)) := { H | IsStableColoring counterexampleGraph H }
  have hprob6 : ((rscPMF counterexampleGraph 64 hcard (cePart 6)).toOuterMeasure Stable).toReal =
      1 := by
    rw [rscPMF_of_isStableColoring counterexampleGraph 64 hcard cePart_six_isStable,
      PMF.toOuterMeasure_pure_apply]
    simp [Stable, cePart_six_isStable]
  have hstep_mid : ∀ (s : Fin 7) (hs1 : 1 ≤ s.val) (hs5 : s.val ≤ 5),
      ((rscPMF counterexampleGraph 64 hcard (cePart s)).toOuterMeasure Stable).toReal =
        ((2 ^ 32 : ℝ) / ((2 ^ 32 : ℝ) + 1)) *
          ((rscPMF counterexampleGraph 64 hcard
            (cePart ⟨s.val + 1, by omega⟩)).toOuterMeasure Stable).toReal := by
    intro s hs1 hs5
    have : NeZero (2 ^ 64) := ⟨by positivity⟩
    let nextBlk : Fin 8 := ⟨7 - s.val, by omega⟩
    let sNext : Fin 7 := ⟨s.val + 1, by omega⟩
    have hnot : cePart s ∉ Stable := cePart_not_isStable (by omega)
    have hne_blk : Quotient.mk (cePart s) 0 ≠ Quotient.mk (cePart s) nextBlk := by
      intro h
      have h' := (cePart_iff_of_pos hs1 0 nextBlk).mp (Quotient.exact h)
      rcases h' with ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _⟩
      · simp [nextBlk] at h2; omega
      · simp at h1
      · simp at h1
    have hne_part : cePart sNext ≠ cePart s := by
      intro h
      have h0 : cePart s 0 ⟨6 - s.val, by omega⟩ :=
        (cePart_iff_of_pos hs1 _ _).mpr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
      have h1 : cePart sNext 0 ⟨6 - s.val, by omega⟩ := h.symm ▸ h0
      rw [cePart_iff_of_pos (show 1 ≤ sNext.val by simp [sNext])] at h1
      rcases h1 with ⟨_, h2⟩ | ⟨h1', _, _⟩ | ⟨h1', _⟩
      · simp [sNext] at h2; omega
      · simp [sNext] at h1'
      · simp at h1'
    let colEv : Set (Quotient (cePart s) ↪ ZMod (2 ^ 64)) :=
      { v | (2 ^ 32 : ZMod (2 ^ 64)) * v (Quotient.mk (cePart s) 0) =
            (2 ^ 32 : ZMod (2 ^ 64)) * v (Quotient.mk (cePart s) nextBlk) }
    set pNext : ℝ :=
      ((rscPMF counterexampleGraph 64 hcard (cePart sNext)).toOuterMeasure Stable).toReal
    have hterm : ∀ v : Quotient (cePart s) ↪ ZMod (2 ^ 64),
        ((if refineStep counterexampleGraph 64 (cePart s) v = cePart s
          then PMF.pure (cePart s)
          else rscPMF counterexampleGraph 64 hcard
            (refineStep counterexampleGraph 64 (cePart s) v)).toOuterMeasure Stable).toReal =
        (if v ∈ colEv then (0 : ℝ) else 1) * pNext := by
      intro v
      have hmid := ce_refineStep_mid hs1 hs5 v
      change refineStep counterexampleGraph 64 (cePart s) v =
        if v ∈ colEv then cePart s else cePart sNext at hmid
      rw [hmid]
      by_cases hcol : v ∈ colEv
      · simp [hcol, hnot]
      · simp [hcol, hne_part, pNext]
    rw [rscPMF_eq, toOuterMeasure_bind_eq_compl_mul _ _ Stable colEv pNext hterm]
    congr 1
    have hcoll' : ((uniformBlockEmb (cePart s) 64 hcard).toOuterMeasure colEv).toReal =
        1 / ((2 ^ 32 : ℝ) + 1) :=
      uniformBlockEmb_half_collision_prob (cePart s) (m := 32) (by norm_num) (by norm_num)
        hcard hne_blk
    have hcompl := toOuterMeasure_toReal_add_compl (uniformBlockEmb (cePart s) 64 hcard) colEv
    have hpos : (0 : ℝ) < (2 ^ 32 : ℝ) + 1 := by positivity
    linarith [show 1 - 1 / ((2 ^ 32 : ℝ) + 1) = (2 ^ 32 : ℝ) / ((2 ^ 32 : ℝ) + 1) by
      field_simp [hpos.ne']; ring]
  have hprob1 : ((rscPMF counterexampleGraph 64 hcard (cePart 1)).toOuterMeasure Stable).toReal =
      ((2 ^ 32 : ℝ) / ((2 ^ 32 : ℝ) + 1)) ^ 5 := by
    have h5 := hstep_mid 5 (by decide) (by decide)
    have h4 := hstep_mid 4 (by decide) (by decide)
    have h3 := hstep_mid 3 (by decide) (by decide)
    have h2 := hstep_mid 2 (by decide) (by decide)
    have h1 := hstep_mid 1 (by decide) (by decide)
    change _ = _ * ((rscPMF counterexampleGraph 64 hcard (cePart 6)).toOuterMeasure Stable).toReal
      at h5
    change _ = _ * ((rscPMF counterexampleGraph 64 hcard (cePart 5)).toOuterMeasure Stable).toReal
      at h4
    change _ = _ * ((rscPMF counterexampleGraph 64 hcard (cePart 4)).toOuterMeasure Stable).toReal
      at h3
    change _ = _ * ((rscPMF counterexampleGraph 64 hcard (cePart 3)).toOuterMeasure Stable).toReal
      at h2
    change _ = _ * ((rscPMF counterexampleGraph 64 hcard (cePart 2)).toOuterMeasure Stable).toReal
      at h1
    rw [h1, h2, h3, h4, h5, hprob6]
    ring
  have hprob0_le :
      ((rscPMF counterexampleGraph 64 hcard ⊤).toOuterMeasure Stable).toReal ≤
        ((2 ^ 32 : ℝ) / ((2 ^ 32 : ℝ) + 1)) ^ 5 := by
    rw [← cePart_zero]
    have : NeZero (2 ^ 64) := ⟨by positivity⟩
    rw [rscPMF_eq]
    have hnot0 : cePart 0 ∉ Stable := cePart_not_isStable (by decide)
    have hne10 : cePart 1 ≠ cePart 0 := by
      intro h
      have h0 : cePart 0 0 6 := by change ceColor 0 0 = ceColor 0 6; decide
      have h1 : cePart 1 0 6 := h.symm ▸ h0
      have h1' : ceColor 1 0 = ceColor 1 6 := h1
      exact absurd h1' (by decide)
    refine toOuterMeasure_bind_le_of_forall _ _ Stable _ fun v ↦ ?_
    rw [ce_refineStep_zero v]
    by_cases hc : v (Quotient.mk (cePart 0) 0) = 0
    · simp only [hc, ↓reduceIte, PMF.toOuterMeasure_pure_apply, hnot0, ENNReal.toReal_zero]
      positivity
    · simp only [hc, ↓reduceIte, hne10, hprob1, le_refl]
  have herr_gt :
      (10 : ℝ) ^ (-9 : ℤ) <
        ((rscPMF counterexampleGraph 64 hcard ⊤).toOuterMeasure { H | ¬ IsStableColoring
          counterexampleGraph H }).toReal := by
    have hcompl := toOuterMeasure_toReal_add_compl (rscPMF counterexampleGraph 64 hcard ⊤) Stable
    have hcompl_eq : Stableᶜ = { H | ¬ IsStableColoring counterexampleGraph H } := rfl
    rw [hcompl_eq] at hcompl
    have hnum : (10 : ℝ) ^ (-9 : ℤ) < 1 - ((2 ^ 32 : ℝ) / ((2 ^ 32 : ℝ) + 1)) ^ 5 := by
      norm_num
    have hge : 1 - ((2 ^ 32 : ℝ) / ((2 ^ 32 : ℝ) + 1)) ^ 5 ≤
        ((rscPMF counterexampleGraph 64 hcard ⊤).toOuterMeasure
          { H | ¬ IsStableColoring counterexampleGraph H }).toReal := by
      linarith only [hprob0_le, hcompl]
    exact hnum.trans_le hge
  have herr_coarsest_gt :
      (10 : ℝ) ^ (-9 : ℤ) <
        ((rscPMF counterexampleGraph 64 hcard ⊤).toOuterMeasure
          { H | H ≠ coarsestStableColoring counterexampleGraph }).toReal := by
    have hsub : { H | ¬ IsStableColoring counterexampleGraph H } ⊆
        { H | H ≠ coarsestStableColoring counterexampleGraph } := by
      intro H hH heq
      exact hH (heq ▸ isStableColoring_coarsestStableColoring counterexampleGraph)
    have hmono : ((rscPMF counterexampleGraph 64 hcard ⊤).toOuterMeasure
        { H | ¬ IsStableColoring counterexampleGraph H }).toReal ≤
      ((rscPMF counterexampleGraph 64 hcard ⊤).toOuterMeasure
        { H | H ≠ coarsestStableColoring counterexampleGraph }).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((rscPMF counterexampleGraph 64 hcard ⊤).toOuterMeasure.mono hsub)
    exact herr_gt.trans_le hmono
  exact ⟨8, 64, counterexampleGraph, hcard, le_rfl, hn, counterexampleGraph_rowSum_le,
    counterexampleGraph_hasOutEdge, counterexampleGraph_loopless, herr_gt, herr_coarsest_gt⟩

end Papers.arxiv_2607_02603
