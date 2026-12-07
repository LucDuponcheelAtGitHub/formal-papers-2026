module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miryam Mi-Ying Huang, Chung-Wei Lee, Max
   Raffel, Er-Cheng Tang, "Attribute-based Undetectable Watermarking for Generative AI Models",
   arXiv:2608.03174v1, https://arxiv.org/abs/2608.03174. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Tactic.PolyTime
import Mathlib.Basic.ENNReal.Real

/-!
# Relative Hamming Distance for Attribute-Based Watermarking

Formalizes the relative Hamming distance $\mathsf{dist}(u, v)$ and set distance
$\mathsf{dist}(u, S)$ from Section 2 (`main.tex:406`) of Huang–Lee–Raffel–Tang
(`arXiv:2608.03174v1`), connecting them to Mathlib's `hammingDist` and providing
polynomial-time Boolean decision procedures for rational distance thresholds.

## Main definitions

* `Papers.arxiv_2608_03174.countDiff`: coordinate-wise disagreement count on equal-length lists.
* `Papers.arxiv_2608_03174.relHammingDist`: relative Hamming distance in `ℝ≥0∞`, returning `⊤`
  when the two strings have different lengths.
* `Papers.arxiv_2608_03174.relHammingDistSet`: infimum relative Hamming distance to a finite set
  (list) of strings in `ℝ≥0∞`.
* `Papers.arxiv_2608_03174.relHammingDistLtBool`, `relHammingDistSetLtBool`: decidable Boolean
  threshold checks for positive rational thresholds `δ : ℚ`.

## Main results

* `Papers.arxiv_2608_03174.countDiff_eq_hammingDist`: exact agreement with Mathlib `hammingDist`.
* `Papers.arxiv_2608_03174.relHammingDistSet_lt_iff`: `dist(u, S) < δ ↔ ∃ v ∈ S, dist(u, v) < δ`.
* `Papers.arxiv_2608_03174.relHammingDistLtBool_eq_true_iff`: exact equivalence with
  `relHammingDist u v < ENNReal.ofReal (δ : ℝ)`.
* `Papers.arxiv_2608_03174.computableInPolyTime_relHammingDistLtBool`,
  `Papers.arxiv_2608_03174.computableInPolyTime_relHammingDistSetLtBool`: polynomial-time
  certificates for threshold checks over any encoded alphabet.
-/

public section

namespace Papers.arxiv_2608_03174

open Turing.MultiTapeTM
open scoped ENNReal

/-- Count of positions where `u` and `v` disagree over their zipped prefix. -/
@[expose] def countDiff {α : Type*} [DecidableEq α] (u v : List α) : ℕ :=
  ((u.zip v).filter fun p => decide (p.1 ≠ p.2)).length

theorem countDiff_nil_left {α : Type*} [DecidableEq α] (v : List α) : countDiff [] v = 0 := by
  simp [countDiff]

theorem countDiff_nil_right {α : Type*} [DecidableEq α] (u : List α) : countDiff u [] = 0 := by
  simp [countDiff]

theorem countDiff_cons_cons {α : Type*} [DecidableEq α] (a b : α) (us vs : List α) :
    countDiff (a :: us) (b :: vs) = (if a ≠ b then 1 else 0) + countDiff us vs := by
  unfold countDiff
  by_cases hab : a = b <;> simp [hab, Nat.add_comm]

/-- Agreement of `countDiff` with Mathlib's `hammingDist` on equal-length lists. -/
theorem countDiff_eq_hammingDist {α : Type*} [DecidableEq α] {u v : List α}
    (h : u.length = v.length) :
    countDiff u v =
      hammingDist (fun i : Fin u.length => u[i]) (fun i : Fin u.length => v[i.cast h]) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [countDiff, hammingDist]
    | cons _ _ => cases h
  | cons a us ih =>
    cases v with
    | nil => cases h
    | cons b vs =>
      have hlen : us.length = vs.length := by simpa using h
      have hih := ih hlen
      have hcard :
          (Finset.univ.filter fun i : Fin (us.length + 1) =>
            (a :: us)[i] ≠ (b :: vs)[i.cast h]).card =
          (if a ≠ b then 1 else 0) +
          (Finset.univ.filter fun i : Fin us.length => us[i] ≠ vs[i.cast hlen]).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
          Fin.getElem_fin, Fin.val_cast]
        by_cases hab : a = b <;> simp [hab]
      have hstep : countDiff (a :: us) (b :: vs) = (if a ≠ b then 1 else 0) + countDiff us vs := by
        unfold countDiff
        by_cases hab : a = b <;> simp [hab, Nat.add_comm]
      rw [hstep, hih, hammingDist, hammingDist]
      exact hcard.symm

/-- Relative Hamming distance `dist(u, v)` in `ℝ≥0∞` (`main.tex:406`):
`|{i | u_i ≠ v_i}| / |u|` when `u.length = v.length` (and `0` when both are empty),
and `⊤` (`∞`) when `u.length ≠ v.length`. -/
@[expose] noncomputable def relHammingDist {α : Type*} [DecidableEq α] (u v : List α) : ℝ≥0∞ :=
  if h : u.length = v.length then
    if u.length = 0 then 0
    else (hammingDist (fun i : Fin u.length => u[i])
      (fun i : Fin u.length => v[i.cast h]) : ℝ≥0∞) / (u.length : ℝ≥0∞)
  else ⊤

theorem relHammingDist_self {α : Type*} [DecidableEq α] (u : List α) :
    relHammingDist u u = 0 := by
  unfold relHammingDist
  simp [hammingDist_self]

theorem relHammingDist_of_length_ne {α : Type*} [DecidableEq α] {u v : List α}
    (h : u.length ≠ v.length) : relHammingDist u v = ⊤ := by
  simp [relHammingDist, h]

theorem relHammingDist_eq_countDiff_div {α : Type*} [DecidableEq α] {u v : List α}
    (h : u.length = v.length) (hpos : 0 < u.length) :
    relHammingDist u v = (countDiff u v : ℝ≥0∞) / (u.length : ℝ≥0∞) := by
  unfold relHammingDist
  rw [dite_eq_left h, ite_eq_right (Nat.ne_of_gt hpos), countDiff_eq_hammingDist h]

theorem relHammingDist_comm {α : Type*} [DecidableEq α] (u v : List α) :
    relHammingDist u v = relHammingDist v u := by
  by_cases h : u.length = v.length
  · by_cases h0 : u.length = 0
    · have hv0 : v.length = 0 := by omega
      unfold relHammingDist
      rw [dite_eq_left h, ite_eq_left h0, dite_eq_left h.symm, ite_eq_left hv0]
    · have hpos : 0 < u.length := Nat.pos_of_ne_zero h0
      rw [relHammingDist_eq_countDiff_div h hpos,
        relHammingDist_eq_countDiff_div h.symm (h ▸ hpos), h]
      congr 2
      rw [countDiff_eq_hammingDist h, countDiff_eq_hammingDist h.symm]
      symm
      rw [hammingDist_comm]
      refine Finset.card_bij (fun i _ => i.cast h.symm) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [Fin.getElem_fin] using hi
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj
        refine ⟨j.cast h, ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa [Fin.getElem_fin] using hj
  · rw [relHammingDist_of_length_ne h, relHammingDist_of_length_ne (Ne.symm h)]

/-- Relative Hamming distance from `u` to a finite set represented by a list `S`
(`main.tex:406`). -/
@[expose] noncomputable def relHammingDistSet {α : Type*} [DecidableEq α]
    (u : List α) (S : List (List α)) : ℝ≥0∞ :=
  ⨅ v ∈ S, relHammingDist u v

theorem relHammingDistSet_lt_iff {α : Type*} [DecidableEq α] {u : List α}
    {S : List (List α)} {δ : ℝ≥0∞} :
    relHammingDistSet u S < δ ↔ ∃ v ∈ S, relHammingDist u v < δ := by
  simp [relHammingDistSet, iInf_lt_iff]

theorem relHammingDistSet_nil {α : Type*} [DecidableEq α] (u : List α) :
    relHammingDistSet u [] = ⊤ := by
  simp [relHammingDistSet]

theorem relHammingDistSet_cons {α : Type*} [DecidableEq α] (u v : List α) (S : List (List α)) :
    relHammingDistSet u (v :: S) = min (relHammingDist u v) (relHammingDistSet u S) := by
  simp [relHammingDistSet, iInf_or, iInf_inf_eq]

/-- Decidable Boolean check for `relHammingDist u v < δ` with positive rational threshold `δ`. -/
@[expose] def relHammingDistLtBool {α : Type*} [DecidableEq α] (u v : List α) (δ : ℚ) : Bool :=
  (u.length == v.length) &&
    ((u.length == 0) || decide (δ.den * countDiff u v < δ.num.toNat * u.length))

theorem relHammingDistLtBool_eq_true_iff_countDiff {α : Type*} [DecidableEq α]
    (u v : List α) (δ : ℚ) :
    relHammingDistLtBool u v δ = true ↔
      u.length = v.length ∧ (u.length = 0 ∨ δ.den * countDiff u v < δ.num.toNat * u.length) := by
  simp [relHammingDistLtBool]

theorem relHammingDistLtBool_eq_true_iff {α : Type*} [DecidableEq α]
    (u v : List α) {δ : ℚ} (hδ : 0 < δ) :
    relHammingDistLtBool u v δ = true ↔ relHammingDist u v < ENNReal.ofReal (δ : ℝ) := by
  have hnum_pos : 0 < δ.num := Rat.num_pos.mpr hδ
  have hden_pos : 0 < δ.den := δ.pos
  have hδ_eq : ENNReal.ofReal (δ : ℝ) = (δ.num.toNat : ℝ≥0∞) / (δ.den : ℝ≥0∞) := by
    have hnum_cast : ((δ.num.toNat : ℕ) : ℝ) = (δ.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
    rw [Rat.cast_def, ← hnum_cast, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hden_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  unfold relHammingDistLtBool
  by_cases hlen : u.length = v.length
  · by_cases h0 : u.length = 0
    · rw [relHammingDist, dite_eq_left hlen, ite_eq_left h0, hδ_eq]
      rw [beq_iff_eq.mpr hlen, beq_iff_eq.mpr h0]
      simp only [Bool.true_or, Bool.and_true, true_iff]
      have hnum_nat_pos : 0 < δ.num.toNat := Int.lt_toNat.mpr hnum_pos
      exact ENNReal.div_pos (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnum_nat_pos))
        (ENNReal.natCast_ne_top _)
    · have hpos : 0 < u.length := Nat.pos_of_ne_zero h0
      rw [relHammingDist_eq_countDiff_div hlen hpos, hδ_eq]
      have h0b : (u.length == 0) = false := beq_false_of_ne h0
      rw [beq_iff_eq.mpr hlen, h0b]
      simp only [Bool.false_or, Bool.true_and, decide_eq_true_eq]
      have hL : ((countDiff u v : ℝ≥0∞) / (u.length : ℝ≥0∞)) =
          ENNReal.ofReal ((countDiff u v : ℝ) / (u.length : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hpos),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      have hR : ((δ.num.toNat : ℝ≥0∞) / (δ.den : ℝ≥0∞)) =
          ENNReal.ofReal ((δ.num.toNat : ℝ) / (δ.den : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hden_pos),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [hL, hR, ENNReal.ofReal_lt_ofReal_iff (div_pos (Nat.cast_pos.mpr
        (Int.lt_toNat.mpr hnum_pos)) (Nat.cast_pos.mpr hden_pos))]
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr hden_pos)]
      rw [mul_comm (countDiff u v : ℝ)]
      exact_mod_cast Iff.rfl
  · simp [hlen, relHammingDist_of_length_ne hlen]

/-- Decidable Boolean check for `relHammingDistSet u S < δ`. -/
@[expose] def relHammingDistSetLtBool {α : Type*} [DecidableEq α]
    (u : List α) (S : List (List α)) (δ : ℚ) : Bool :=
  S.any fun v => relHammingDistLtBool u v δ

theorem relHammingDistSetLtBool_eq_true_iff {α : Type*} [DecidableEq α]
    (u : List α) (S : List (List α)) {δ : ℚ} (hδ : 0 < δ) :
    relHammingDistSetLtBool u S δ = true ↔ relHammingDistSet u S < ENNReal.ofReal (δ : ℝ) := by
  simp only [relHammingDistSetLtBool, List.any_eq_true, relHammingDistSet_lt_iff]
  exact exists_congr fun v => and_congr_right fun _ => relHammingDistLtBool_eq_true_iff u v hδ

/-- Polynomial-time computability of `countDiff` over any encoded alphabet. -/
theorem computableInPolyTime_countDiff {α : Type} [DecidableEq α] (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => countDiff p.1 p.2)
      (encPair (encList encA) (encList encA)) encUnary := by
  have hzip : ComputableInPolyTime (fun p : List α × List α => p.1.zip p.2)
      (encPair (encList encA) (encList encA)) (encList (encPair encA encA)) :=
    ComputableInPolyTime.zip encA encA
  have hpred : ComputableInPolyTime (fun p : α × α => decide (p.1 ≠ p.2))
      (encPair encA encA) encBool :=
    ComputableInPolyTime.decide_ne (by polytime) (by polytime)
  have hfilter : ComputableInPolyTime
      (fun p : List α × List α => (p.1.zip p.2).filter fun q => decide (q.1 ≠ q.2))
      (encPair (encList encA) (encList encA)) (encList (encPair encA encA)) :=
    (ComputableInPolyTime.filter hpred).comp hzip
  have hlen : ComputableInPolyTime
      (fun l : List (α × α) => l.length) (encList (encPair encA encA)) encUnary := by
    polytime
  exact hlen.comp hfilter

/-- Polynomial-time computability of `relHammingDistLtBool` for a fixed rational threshold `δ`. -/
theorem computableInPolyTime_relHammingDistLtBool {α : Type} [DecidableEq α]
    (encA : α ↪ List Bool) (δ : ℚ) :
    ComputableInPolyTime (fun p : List α × List α => relHammingDistLtBool p.1 p.2 δ)
      (encPair (encList encA) (encList encA)) encBool := by
  have hcd := computableInPolyTime_countDiff encA
  have hlen1 : ComputableInPolyTime (fun p : List α × List α => p.1.length)
      (encPair (encList encA) (encList encA)) encUnary := by polytime
  have hmulL : ComputableInPolyTime (fun p : List α × List α => δ.den * countDiff p.1 p.2)
      (encPair (encList encA) (encList encA)) encUnary :=
    ComputableInPolyTime.unary_mul.comp ((by polytime : ComputableInPolyTime
      (fun _ : List α × List α => δ.den) _ encUnary).prod hcd)
  have hmulR : ComputableInPolyTime (fun p : List α × List α => δ.num.toNat * p.1.length)
      (encPair (encList encA) (encList encA)) encUnary :=
    ComputableInPolyTime.unary_mul.comp ((by polytime : ComputableInPolyTime
      (fun _ : List α × List α => δ.num.toNat) _ encUnary).prod hlen1)
  have heq : (fun p : List α × List α => relHammingDistLtBool p.1 p.2 δ) =
      fun p => (p.1.length == p.2.length) &&
        ((p.1.length == 0) || decide (δ.den * countDiff p.1 p.2 < δ.num.toNat * p.1.length)) := rfl
  rw [heq]
  polytime

/-- Polynomial-time computability of `relHammingDistSetLtBool` for a fixed rational `δ`. -/
theorem computableInPolyTime_relHammingDistSetLtBool {α : Type} [DecidableEq α]
    (encA : α ↪ List Bool) (δ : ℚ) :
    ComputableInPolyTime (fun p : List α × List (List α) => relHammingDistSetLtBool p.1 p.2 δ)
      (encPair (encList encA) (encList (encList encA))) encBool := by
  have htest := computableInPolyTime_relHammingDistLtBool encA δ
  exact ComputableInPolyTime.anyWith htest (by polytime) (by polytime)

end Papers.arxiv_2608_03174
