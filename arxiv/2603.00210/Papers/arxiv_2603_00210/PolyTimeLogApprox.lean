module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshul Majumdar, "Universal NP-Hardness of
   Clustering under General Utilities", arXiv:2603.00210 (v1), https://arxiv.org/abs/2603.00210.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.GraphClusteringHardness

/-!
# Polynomial-Time Rational Approximation of `log (N / (2 π))`

Helper module supporting `SphericalTwoGMMMLEFull` in `CaseStudiesPrototypeGMM`: computes an
explicit rational approximation `approxNegLogTwoPiSigmaSq N L` to `log N - log (2 π)` in
polynomial time on multi-tape Turing machines (`L` in unary, `N` in binary), with certified
error bound `≤ 8 * (1 / 2) ^ (2 * L)`. -/

public section

namespace Papers.arxiv_2603_00210

open Finset PaperLib.Computability.Complexity Turing.MultiTapeTM ComputableInPolyTime

private lemma sum_map_range_rat_la (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- `L`-term partial sum of the Gregory–Leibniz series for `arctan q`. -/
@[expose]
def approxArctan (q : ℚ) (L : ℕ) : ℚ :=
  ((List.range L).map fun j ↦ (-1 : ℚ) ^ j * q ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)).sum

/-- `L`-term rational approximation of `2 * π = 8 * (arctan (1 / 2) + arctan (1 / 3))`. -/
@[expose]
def approxTwoPi (L : ℕ) : ℚ :=
  8 * (approxArctan (1 / 2) L + approxArctan (1 / 3) L)

/-- `L`-term partial sum of `log r = 2 ∑_{j ≥ 0} ((r - 1) / (r + 1))^{2j + 1} / (2j + 1)`. -/
@[expose]
def approxLogUnit (r : ℚ) (L : ℕ) : ℚ :=
  2 * ((List.range L).map fun j ↦
    ((r - 1) / (r + 1)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)).sum

/-- Rational approximation of `log m` (`m ≥ 1`) via binary scaling `m = 2^k * r` with
`1 ≤ r < 2`. -/
@[expose]
def approxLogNat (m L : ℕ) : ℚ :=
  let k := m.size - 1
  (k : ℚ) * approxLogUnit 2 (L + k) + approxLogUnit ((m : ℚ) / ((2 ^ k : ℕ) : ℚ)) L

/-- Rational approximation of `- log (2 * π * (1 / N)) = log N - log (2 * π)`. -/
@[expose]
def approxNegLogTwoPiSigmaSq (N L : ℕ) : ℚ :=
  approxLogNat N L - (2 * approxLogUnit 2 (L + 2) + approxLogUnit (approxTwoPi L / 4) L)

private theorem computableInPolyTime_approxArctan :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ approxArctan p.1 p.2)
      (encPair encRat encUnary) encRat := by
  let E := encPair encRat encUnary
  have hq : ComputableInPolyTime (fun p : ℚ × ℕ ↦ p.1) E encRat := fst _ _
  have hL : ComputableInPolyTime (fun p : ℚ × ℕ ↦ p.2) E encUnary := snd _ _
  have hterm : ComputableInPolyTime
      (fun r : (ℚ × ℕ) × ℕ ↦
        (-1 : ℚ) ^ r.2 * r.1.1 ^ (2 * r.2 + 1) / ((2 * r.2 + 1 : ℕ) : ℚ))
      (encPair E encUnary) encRat := by
    have hj : ComputableInPolyTime (fun r : (ℚ × ℕ) × ℕ ↦ r.2) (encPair E encUnary) encUnary :=
      snd _ _
    have hexp : ComputableInPolyTime (fun r : (ℚ × ℕ) × ℕ ↦ 2 * r.2 + 1)
        (encPair E encUnary) encUnary :=
      unary_add' (unary_mul' (const 2) hj) (const 1)
    have hsgn := rat_pow' (const (-1 : ℚ)) hj
    have hpow := rat_pow' (hq.comp (fst _ _)) hexp
    have hden := rat_natCast.comp (unary_to_binary.comp hexp)
    exact rat_div' (rat_mul' hsgn hpow) hden
  unfold approxArctan
  exact computableInPolyTime_rat_listSum' (mapWithInput (ComputableInPolyTime.range.comp hL) hterm)

private theorem computableInPolyTime_approxTwoPi :
    ComputableInPolyTime approxTwoPi encUnary encRat := by
  have hpair1 : ComputableInPolyTime (fun L : ℕ ↦ ((1 / 2 : ℚ), L))
      encUnary (encPair encRat encUnary) := (const (1 / 2 : ℚ)).prod id'
  have hpair2 : ComputableInPolyTime (fun L : ℕ ↦ ((1 / 3 : ℚ), L))
      encUnary (encPair encRat encUnary) := (const (1 / 3 : ℚ)).prod id'
  have h1 := computableInPolyTime_approxArctan.comp hpair1
  have h2 := computableInPolyTime_approxArctan.comp hpair2
  exact (rat_mul' (const 8) (rat_add' h1 h2)).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_approxLogUnit :
    ComputableInPolyTime (fun p : ℚ × ℕ ↦ approxLogUnit p.1 p.2)
      (encPair encRat encUnary) encRat := by
  let E := encPair encRat encUnary
  have hr : ComputableInPolyTime (fun p : ℚ × ℕ ↦ p.1) E encRat := fst _ _
  have hL : ComputableInPolyTime (fun p : ℚ × ℕ ↦ p.2) E encUnary := snd _ _
  have hterm : ComputableInPolyTime
      (fun u : (ℚ × ℕ) × ℕ ↦
        ((u.1.1 - 1) / (u.1.1 + 1)) ^ (2 * u.2 + 1) / ((2 * u.2 + 1 : ℕ) : ℚ))
      (encPair E encUnary) encRat := by
    have hur := hr.comp (fst E encUnary)
    have hy := rat_div' (rat_sub' hur (const 1)) (rat_add' hur (const 1))
    have hj : ComputableInPolyTime (fun u : (ℚ × ℕ) × ℕ ↦ u.2) (encPair E encUnary) encUnary :=
      snd _ _
    have hexp := unary_add' (unary_mul' (const 2) hj) (const 1)
    have hpow := rat_pow' hy hexp
    have hden := rat_natCast.comp (unary_to_binary.comp hexp)
    exact rat_div' hpow hden
  unfold approxLogUnit
  exact rat_mul' (const 2)
    (computableInPolyTime_rat_listSum' (mapWithInput (ComputableInPolyTime.range.comp hL) hterm))

private theorem computableInPolyTime_approxLogNat :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ approxLogNat p.1 p.2)
      (encPair encNat encUnary) encRat := by
  let E := encPair encNat encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) E encNat := fst _ _
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) E encUnary := snd _ _
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1.size - 1) E encUnary :=
    unary_sub' (binary_size.comp hm) (const 1)
  have hkq : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ((p.1.size - 1 : ℕ) : ℚ)) E encRat :=
    rat_natCast.comp (unary_to_binary.comp hk)
  have hpow2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 ^ (p.1.size - 1)) E encNat :=
    binary_two_pow.comp hk
  have harg2 : ComputableInPolyTime (fun p : ℕ × ℕ ↦ (p.1 : ℚ) / ((2 ^ (p.1.size - 1) : ℕ) : ℚ))
      E encRat :=
    rat_div' (rat_natCast.comp hm) (rat_natCast.comp hpow2)
  have ht1 := rat_mul' hkq
    (computableInPolyTime_approxLogUnit.comp ((const (2 : ℚ)).prod (unary_add' hL hk)))
  have ht2 := computableInPolyTime_approxLogUnit.comp (harg2.prod hL)
  unfold approxLogNat
  exact rat_add' ht1 ht2

theorem computableInPolyTime_approxNegLogTwoPiSigmaSq :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ approxNegLogTwoPiSigmaSq p.1 p.2)
      (encPair encNat encUnary) encRat := by
  let E := encPair encNat encUnary
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) E encUnary := snd _ _
  have htwoPi : ComputableInPolyTime (fun p : ℕ × ℕ ↦ approxTwoPi p.2 / 4) E encRat :=
    rat_div' (computableInPolyTime_approxTwoPi.comp hL) (const 4)
  have hlog2 := rat_mul' (const (2 : ℚ))
    (computableInPolyTime_approxLogUnit.comp ((const (2 : ℚ)).prod (unary_add' hL (const 2))))
  have hlogp := computableInPolyTime_approxLogUnit.comp (htwoPi.prod hL)
  unfold approxNegLogTwoPiSigmaSq
  exact rat_sub' computableInPolyTime_approxLogNat (rat_add' hlog2 hlogp)

private lemma abs_approxArctan_sub_le {q : ℚ} (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2) (L : ℕ) :
    |((approxArctan q L : ℚ) : ℝ) - Real.arctan (q : ℝ)| ≤
      (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (2 * L + 1) := by
  have hqr0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hqrhalf : (q : ℝ) ≤ (1 / 2 : ℝ) := by
    have h := Rat.cast_le (K := ℝ).mpr hqhalf
    norm_num at h
    exact h
  have hnorm : ‖(q : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hqr0]
    linarith
  have hsum := Real.hasSum_arctan hnorm
  set f : ℕ → ℝ := fun n ↦ (-1) ^ n * (q : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)
  have htail : Real.arctan (q : ℝ) - ∑ j ∈ Finset.range L, f j = ∑' j, f (j + L) := by
    have hsplit := hsum.summable.sum_add_tsum_nat_add L
    rw [hsum.tsum_eq] at hsplit
    linarith
  have happrox_r : ((approxArctan q L : ℚ) : ℝ) = ∑ j ∈ Finset.range L, f j := by
    unfold approxArctan
    rw [sum_map_range_rat_la]
    push_cast
    refine sum_congr rfl fun j _ ↦ ?_
    simp [f]
  rw [happrox_r, abs_sub_comm, htail]
  have hbound : ∀ j : ℕ, ‖f (j + L)‖ ≤ (1 / 2 : ℝ) ^ (2 * L + 1) * (1 / 4 : ℝ) ^ j := by
    intro j
    rw [Real.norm_eq_abs]
    dsimp [f]
    have hden_pos : (1 : ℝ) ≤ ((2 * (j + L) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 2 * (j + L) + 1)
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hqr0 _),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * (j + L) + 1 : ℕ) : ℝ))]
    calc
      (q : ℝ) ^ (2 * (j + L) + 1) / ((2 * (j + L) + 1 : ℕ) : ℝ)
          ≤ (q : ℝ) ^ (2 * (j + L) + 1) / 1 :=
            div_le_div_of_nonneg_left (pow_nonneg hqr0 _) one_pos hden_pos
      _ = (q : ℝ) ^ (2 * (j + L) + 1) := div_one _
      _ ≤ (1 / 2 : ℝ) ^ (2 * (j + L) + 1) := by gcongr
      _ = (1 / 2 : ℝ) ^ (2 * L + 1) * (1 / 4 : ℝ) ^ j := by
          have hexp : 2 * (j + L) + 1 = (2 * L + 1) + 2 * j := by ring
          rw [hexp, pow_add, pow_mul (1 / 2 : ℝ) 2 j]
          norm_num
  have hgeo_sum : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (2 * L + 1) * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle_sum : ‖∑' j, f (j + L)‖ ≤ ∑' j, (1 / 2 : ℝ) ^ (2 * L + 1) * (1 / 4 : ℝ) ^ j :=
    tsum_of_norm_bounded hgeo_sum.hasSum hbound
  rw [Real.norm_eq_abs] at hle_sum
  have hgeo_val : (∑' j : ℕ, (1 / 2 : ℝ) ^ (2 * L + 1) * (1 / 4 : ℝ) ^ j) =
      (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (2 * L + 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  linarith

private lemma abs_approxTwoPi_sub_le (L : ℕ) :
    |((approxTwoPi L : ℚ) : ℝ) - 2 * Real.pi| ≤ 11 * (1 / 2 : ℝ) ^ (2 * L) := by
  have hpi : 2 * Real.pi = 8 * (Real.arctan ((1 / 2 : ℚ) : ℝ) + Real.arctan ((1 / 3 : ℚ) : ℝ)) := by
    have h : Real.arctan (1 / 2 : ℝ) + Real.arctan (1 / 3 : ℝ) = Real.pi / 4 := by
      simpa only [one_div] using Real.arctan_inv_2_add_arctan_inv_3
    push_cast
    linarith
  have hpow : (1 / 2 : ℝ) ^ (2 * L + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (2 * L) := by
    rw [pow_succ']
  have h1 := abs_approxArctan_sub_le (q := 1 / 2) (by norm_num) (by norm_num) L
  have h2 := abs_approxArctan_sub_le (q := 1 / 3) (by norm_num) (by norm_num) L
  rw [hpow] at h1 h2
  unfold approxTwoPi
  push_cast
  rw [hpi]
  have htri : |8 * (((approxArctan (1 / 2) L : ℚ) : ℝ) + ((approxArctan (1 / 3) L : ℚ) : ℝ)) -
      8 * (Real.arctan ((1 / 2 : ℚ) : ℝ) + Real.arctan ((1 / 3 : ℚ) : ℝ))| ≤
      8 * (|((approxArctan (1 / 2) L : ℚ) : ℝ) - Real.arctan ((1 / 2 : ℚ) : ℝ)| +
        |((approxArctan (1 / 3) L : ℚ) : ℝ) - Real.arctan ((1 / 3 : ℚ) : ℝ)|) := by
    have heq : 8 * (((approxArctan (1 / 2) L : ℚ) : ℝ) + ((approxArctan (1 / 3) L : ℚ) : ℝ)) -
        8 * (Real.arctan ((1 / 2 : ℚ) : ℝ) + Real.arctan ((1 / 3 : ℚ) : ℝ)) =
        8 * ((((approxArctan (1 / 2) L : ℚ) : ℝ) - Real.arctan ((1 / 2 : ℚ) : ℝ)) +
          (((approxArctan (1 / 3) L : ℚ) : ℝ) - Real.arctan ((1 / 3 : ℚ) : ℝ))) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    gcongr
    exact abs_add_le _ _
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * L) := by positivity
  linarith [htri, h1, h2, hnn]

private lemma abs_approxLogUnit_sub_le {r : ℚ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (L : ℕ) :
    |((approxLogUnit r L : ℚ) : ℝ) - Real.log (r : ℝ)| ≤ (1 / 2 : ℝ) ^ (2 * L) := by
  have hrr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrr2 : (r : ℝ) ≤ 2 := by exact_mod_cast hr2
  set a : ℝ := (r : ℝ) - 1
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hsum := Real.hasSum_log_one_add ha0
  have ha_eq : 1 + a = (r : ℝ) := by ring
  rw [ha_eq] at hsum
  set y : ℝ := a / (a + 2)
  have hy_eq : y = ((r : ℝ) - 1) / ((r : ℝ) + 1) := by dsimp [y, a]; ring
  have hy0 : 0 ≤ y := div_nonneg ha0 (by linarith)
  have hy3 : y ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  set f : ℕ → ℝ := fun j ↦ 2 * (1 / ((2 * j + 1 : ℕ) : ℝ)) * y ^ (2 * j + 1)
  have hsum' : HasSum f (Real.log (r : ℝ)) := by
    convert hsum using 2 with j
    dsimp only [f, y]
    push_cast
    rfl
  have happrox_r : ((approxLogUnit r L : ℚ) : ℝ) = ∑ j ∈ Finset.range L, f j := by
    unfold approxLogUnit
    rw [sum_map_range_rat_la]
    push_cast
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]
    rw [← hy_eq]
    push_cast
    ring
  have htail : Real.log (r : ℝ) - ∑ j ∈ Finset.range L, f j = ∑' j, f (j + L) := by
    have hsplit := hsum'.summable.sum_add_tsum_nat_add L
    rw [hsum'.tsum_eq] at hsplit
    linarith
  have hbound : ∀ j : ℕ, ‖f (j + L)‖ ≤ 2 * (1 / 3 : ℝ) ^ (2 * L + 1) * (1 / 9 : ℝ) ^ j := by
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · have hden_pos : (1 : ℝ) ≤ ((2 * (j + L) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (j + L) + 1)
      calc
        2 * (1 / ((2 * (j + L) + 1 : ℕ) : ℝ)) * y ^ (2 * (j + L) + 1)
            ≤ 2 * 1 * y ^ (2 * (j + L) + 1) := by
              gcongr
              exact div_le_one_of_le₀ hden_pos (by positivity)
        _ ≤ 2 * (1 / 3 : ℝ) ^ (2 * (j + L) + 1) := by rw [mul_one]; gcongr
        _ = 2 * (1 / 3 : ℝ) ^ (2 * L + 1) * (1 / 9 : ℝ) ^ j := by
            have hexp : 2 * (j + L) + 1 = (2 * L + 1) + 2 * j := by ring
            rw [hexp, pow_add, pow_mul (1 / 3 : ℝ) 2 j, ← mul_assoc]
            congr 2
            norm_num
    · dsimp [f]
      positivity
  have hgeo_sum : Summable (fun j : ℕ ↦ 2 * (1 / 3 : ℝ) ^ (2 * L + 1) * (1 / 9 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle_sum : ‖∑' j, f (j + L)‖ ≤ ∑' j, 2 * (1 / 3 : ℝ) ^ (2 * L + 1) * (1 / 9 : ℝ) ^ j :=
    tsum_of_norm_bounded hgeo_sum.hasSum hbound
  rw [Real.norm_eq_abs] at hle_sum
  have hgeo_val : (∑' j : ℕ, 2 * (1 / 3 : ℝ) ^ (2 * L + 1) * (1 / 9 : ℝ) ^ j) =
      (3 / 4 : ℝ) * (1 / 3 : ℝ) ^ (2 * L) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ']
    ring
  have hpow_le : (1 / 3 : ℝ) ^ (2 * L) ≤ (1 / 2 : ℝ) ^ (2 * L) := by gcongr; norm_num
  have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (2 * L) := by positivity
  rw [happrox_r, abs_sub_comm, htail]
  linarith [hle_sum, hgeo_val, hpow_le, hnn]

private lemma nat_le_four_pow (k : ℕ) : (k : ℝ) ≤ (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 4 (by norm_num)
    rw [pow_succ]
    linarith

private lemma abs_approxLogNat_sub_le {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    |((approxLogNat m L : ℚ) : ℝ) - Real.log (m : ℝ)| ≤ 2 * (1 / 2 : ℝ) ^ (2 * L) := by
  set k := m.size - 1
  have hm_pos : 0 < m := hm
  have hsz_pos : 1 ≤ m.size := Nat.size_pos.mpr hm_pos
  have hk_lt : k < m.size := by omega
  have hlt_pow : m < 2 ^ (k + 1) := by
    have hk1 : m.size ≤ k + 1 := by omega
    exact (Nat.size_le.mp hk1)
  have hle_pow : 2 ^ k ≤ m := by
    have hk_le : ¬ (m.size ≤ k) := by omega
    by_contra hlt
    exact hk_le (Nat.size_le.mpr (Nat.lt_of_not_ge hlt))
  have hr1 : (1 : ℚ) ≤ (m : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hle_pow
  have hr2 : (m : ℚ) / ((2 ^ k : ℕ) : ℚ) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : m ≤ 2 * 2 ^ k := by rw [mul_comm, ← pow_succ]; exact hlt_pow.le
    exact_mod_cast this
  have hlog2 := abs_approxLogUnit_sub_le (r := 2) (by norm_num) (by norm_num) (L + k)
  have hlogr := abs_approxLogUnit_sub_le hr1 hr2 L
  have hlog_id : Real.log (m : ℝ) = (k : ℝ) * Real.log 2 +
      Real.log ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
    rw [Real.log_div (by positivity) (by positivity)]
    push_cast
    rw [Real.log_pow]
    ring
  have hk_bound : (k : ℝ) * (1 / 2 : ℝ) ^ (2 * (L + k)) ≤ (1 / 2 : ℝ) ^ (2 * L) := by
    have hexp : (1 / 2 : ℝ) ^ (2 * (L + k)) = (1 / 2 : ℝ) ^ (2 * L) * (1 / 4 : ℝ) ^ k := by
      rw [mul_add, pow_add, pow_mul (1 / 2 : ℝ) 2 k]
      norm_num
    rw [hexp]
    have h4 : (k : ℝ) * (1 / 4 : ℝ) ^ k ≤ 1 := by
      have hk4 := nat_le_four_pow k
      calc
        (k : ℝ) * (1 / 4 : ℝ) ^ k ≤ (4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (2 * L)]
  have happrox_eq : approxLogNat m L =
      (k : ℚ) * approxLogUnit 2 (L + k) + approxLogUnit ((m : ℚ) / ((2 ^ k : ℕ) : ℚ)) L := rfl
  rw [happrox_eq, hlog_id]
  push_cast
  have htri : |(k : ℝ) * ((approxLogUnit 2 (L + k) : ℚ) : ℝ) +
      ((approxLogUnit ((m : ℚ) / ((2 ^ k : ℕ) : ℚ)) L : ℚ) : ℝ) -
      ((k : ℝ) * Real.log 2 + Real.log ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)))| ≤
      (k : ℝ) * |((approxLogUnit 2 (L + k) : ℚ) : ℝ) - Real.log 2| +
      |((approxLogUnit ((m : ℚ) / ((2 ^ k : ℕ) : ℚ)) L : ℚ) : ℝ) -
        Real.log ((m : ℝ) / ((2 ^ k : ℕ) : ℝ))| := by
    have heq : (k : ℝ) * ((approxLogUnit 2 (L + k) : ℚ) : ℝ) +
        ((approxLogUnit ((m : ℚ) / ((2 ^ k : ℕ) : ℚ)) L : ℚ) : ℝ) -
        ((k : ℝ) * Real.log 2 + Real.log ((m : ℝ) / ((2 ^ k : ℕ) : ℝ))) =
        (k : ℝ) * (((approxLogUnit 2 (L + k) : ℚ) : ℝ) - Real.log 2) +
        (((approxLogUnit ((m : ℚ) / ((2 ^ k : ℕ) : ℚ)) L : ℚ) : ℝ) -
          Real.log ((m : ℝ) / ((2 ^ k : ℕ) : ℝ))) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  have hmul : (k : ℝ) * |((approxLogUnit 2 (L + k) : ℚ) : ℝ) - Real.log 2| ≤
      (k : ℝ) * (1 / 2 : ℝ) ^ (2 * (L + k)) := by
    gcongr
    simpa using hlog2
  have hlogr' : |((approxLogUnit ((m : ℚ) / ((2 ^ k : ℕ) : ℚ)) L : ℚ) : ℝ) -
      Real.log ((m : ℝ) / ((2 ^ k : ℕ) : ℝ))| ≤ (1 / 2 : ℝ) ^ (2 * L) := by
    simpa using hlogr
  push_cast at htri hlogr'
  linarith

private lemma abs_log_sub_log_le {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| := by
  wlog huv : v ≤ u
  · rw [abs_sub_comm (Real.log u), abs_sub_comm u v]
    exact this hv hu (le_of_not_ge huv)
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hnn_log : 0 ≤ Real.log u - Real.log v := sub_nonneg.mpr (Real.log_le_log hv0 huv)
  have hnn_uv : 0 ≤ u - v := sub_nonneg.mpr huv
  rw [abs_of_nonneg hnn_log, abs_of_nonneg hnn_uv, ← Real.log_div hu0.ne' hv0.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
  have hdiv : u / v - 1 = (u - v) / v := by field_simp
  rw [hdiv] at hlog
  exact hlog.trans (div_le_self hnn_uv hv)

theorem abs_approxNegLogTwoPiSigmaSq_sub_le {N L : ℕ} (hN : 1 ≤ N) (hL : 10 ≤ L) :
    |((approxNegLogTwoPiSigmaSq N L : ℚ) : ℝ) -
      (Real.log (N : ℝ) - Real.log (2 * Real.pi))| ≤ 8 * (1 / 2 : ℝ) ^ (2 * L) := by
  have hpi_err := abs_approxTwoPi_sub_le L
  have hpow_L : (1 / 2 : ℝ) ^ (2 * L) ≤ (1 / 2 : ℝ) ^ 20 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hsmall : 11 * (1 / 2 : ℝ) ^ (2 * L) ≤ 1 / 100 := by
    have : (1 / 2 : ℝ) ^ 20 ≤ 1 / 1000000 := by norm_num
    linarith
  have hp_gt : (4 : ℝ) ≤ (approxTwoPi L : ℝ) := by
    rw [abs_sub_le_iff] at hpi_err
    linarith
  have hp_lt : (approxTwoPi L : ℝ) ≤ 8 := by
    rw [abs_sub_le_iff] at hpi_err
    linarith
  have hq1 : (1 : ℚ) ≤ approxTwoPi L / 4 := by
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (approxTwoPi L : ℝ) / 4)
  have hq2 : approxTwoPi L / 4 ≤ 2 := by
    exact_mod_cast (by linarith : (approxTwoPi L : ℝ) / 4 ≤ 2)
  have hlogN := abs_approxLogNat_sub_le hN L
  have hlog2 := abs_approxLogUnit_sub_le (r := 2) (by norm_num) (by norm_num) (L + 2)
  have hlog2_le : (1 / 2 : ℝ) ^ (2 * (L + 2)) ≤ (1 / 2 : ℝ) ^ (2 * L) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hlogp := abs_approxLogUnit_sub_le hq1 hq2 L
  have hlog_lip : |Real.log (((approxTwoPi L / 4 : ℚ) : ℝ)) - Real.log (2 * Real.pi / 4)| ≤
      |((approxTwoPi L / 4 : ℚ) : ℝ) - 2 * Real.pi / 4| :=
    abs_log_sub_log_le (by exact_mod_cast hq1) (by linarith)
  have hdiv_err : |((approxTwoPi L / 4 : ℚ) : ℝ) - 2 * Real.pi / 4| ≤
      (11 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * L) := by
    have heq : ((approxTwoPi L / 4 : ℚ) : ℝ) - 2 * Real.pi / 4 =
        (((approxTwoPi L : ℚ) : ℝ) - 2 * Real.pi) / 4 := by push_cast; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h2pi_id : Real.log (2 * Real.pi) = 2 * Real.log 2 + Real.log (2 * Real.pi / 4) := by
    rw [Real.log_div (by positivity) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow]
    push_cast
    ring
  unfold approxNegLogTwoPiSigmaSq
  push_cast
  rw [h2pi_id]
  have heq_diff :
      ((approxLogNat N L : ℚ) : ℝ) -
        (2 * ((approxLogUnit 2 (L + 2) : ℚ) : ℝ) +
          ((approxLogUnit (approxTwoPi L / 4) L : ℚ) : ℝ)) -
        (Real.log (N : ℝ) - (2 * Real.log 2 + Real.log (2 * Real.pi / 4))) =
      (((approxLogNat N L : ℚ) : ℝ) - Real.log (N : ℝ)) -
        2 * (((approxLogUnit 2 (L + 2) : ℚ) : ℝ) - Real.log 2) -
        (((approxLogUnit (approxTwoPi L / 4) L : ℚ) : ℝ) -
          Real.log (((approxTwoPi L / 4 : ℚ) : ℝ))) -
        (Real.log (((approxTwoPi L / 4 : ℚ) : ℝ)) - Real.log (2 * Real.pi / 4)) := by ring
  rw [heq_diff]
  have htri1 : ∀ a b c d : ℝ, |a - b - c - d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    calc
      |a - b - c - d| ≤ |a - b - c| + |d| := abs_sub _ _
      _ ≤ (|a - b| + |c|) + |d| := by gcongr; exact abs_sub _ _
      _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_sub _ _
  have hmain := htri1
    (((approxLogNat N L : ℚ) : ℝ) - Real.log (N : ℝ))
    (2 * (((approxLogUnit 2 (L + 2) : ℚ) : ℝ) - Real.log 2))
    (((approxLogUnit (approxTwoPi L / 4) L : ℚ) : ℝ) - Real.log (((approxTwoPi L / 4 : ℚ) : ℝ)))
    (Real.log (((approxTwoPi L / 4 : ℚ) : ℝ)) - Real.log (2 * Real.pi / 4))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hmain
  have hlog2' : |((approxLogUnit 2 (L + 2) : ℚ) : ℝ) - Real.log 2| ≤ (1 / 2 : ℝ) ^ (2 * L) := by
    have : ((approxLogUnit 2 (L + 2) : ℚ) : ℝ) - Real.log 2 =
        ((approxLogUnit 2 (L + 2) : ℚ) : ℝ) - Real.log ((2 : ℚ) : ℝ) := by norm_num
    rw [this]
    exact hlog2.trans hlog2_le
  have hlogp' : |((approxLogUnit (approxTwoPi L / 4) L : ℚ) : ℝ) -
      Real.log (((approxTwoPi L / 4 : ℚ) : ℝ))| ≤ (1 / 2 : ℝ) ^ (2 * L) := hlogp
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * L) := by positivity
  linarith [hmain, hlogN, hlog2', hlogp', hlog_lip, hdiv_err, hnn]

end Papers.arxiv_2603_00210
