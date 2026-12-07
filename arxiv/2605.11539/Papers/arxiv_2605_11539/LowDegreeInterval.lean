module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Gourab Ray, Yinon Spinka, "A
   noisy min-max game on trees", arXiv:2605.11539v1, https://arxiv.org/abs/2605.11539. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.Interval
public import PaperLib.NumericalAnalysis.IntervalArithmetic.RealInterval
public import Papers.arxiv_2605_11539.ConjugationContraction

import Mathlib.Tactic

/-!
# Interval-Arithmetic Conjugation Proof for Low Degrees ($3 \le d \le 15$)

This module formalizes the outward-rounded interval-arithmetic verification of contraction for
$3 \le d \le 15$ from Section 5.1, Section 5.2, and Appendix A of Angel, Ray, and Spinka
(`arXiv:2605.11539v1`) in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_11539.scaleS`, `Papers.arxiv_2605_11539.NatBox5`,
  `Papers.arxiv_2605_11539.zInit`, `Papers.arxiv_2605_11539.zStep`,
  `Papers.arxiv_2605_11539.zIter`, `Papers.arxiv_2605_11539.zIterReal`,
  `Papers.arxiv_2605_11539.zIterExtReal`: outward-rounded scaled integer interval arithmetic
  implementing the central $5$-coordinate box iteration $z_{2n}$ and its $\mathbb{Z}$-extension
  $Z_{2n}$ bridged to `ScaledInterval` and `NumericalAnalysis.RealInterval`.
* `Papers.arxiv_2605_11539.dPsiApproxInterval`,
  `Papers.arxiv_2605_11539.intervalMatrixMul`,
  `Papers.arxiv_2605_11539.intervalMatrixInfNorm`,
  `Papers.arxiv_2605_11539.matrixPairMax`, `Papers.arxiv_2605_11539.tailErr`:
  exact interval-matrix enclosure ${\mathsf D}^{[\,]}_{2n,\mathrm{approx}}$, interval matrix
  multiplication, and maximum absolute row-sum norm.
* `Papers.arxiv_2605_11539.fact_conjugation_existence`: verified trapping $Z_{2N+2} \subseteq
  Z_{2N}$ and conjugation bounds (both the literal interval-matrix inequality and the sharp
  repaired operator-norm contraction bound) for every $3 \le d \le 15$.
* `Papers.arxiv_2605_11539.cl_conjugation_existence`,
  `Papers.arxiv_2605_11539.prop_derivative`: existence of the convex trapping CDF box $U$ and
  conjugating bounded linear equivalence $E$ on $\ell_\infty(2\mathbb{Z})$ for every
  $3 \le d \le 15$.
* `Papers.arxiv_2605_11539.tendsto_gameCdf_and_law_of_three_le_of_le_fifteen`,
  `Papers.arxiv_2605_11539.tendsto_probMeasureReal_gameCdf_of_three_le_of_le_fifteen`,
  `Papers.arxiv_2605_11539.tendsto_gameLaw_of_three_le_of_le_fifteen`: uniform CDF convergence
  and weak convergence of the game value laws in `ProbabilityMeasure ℝ` for every $3 \le d \le 15$.

## Source correspondence

* Section 5.1, Proposition 5.1 (`prop:derivative`, `minmax_tree.tex`, lines 902–909):
  `prop_derivative`, `tendsto_gameLaw_of_three_le_of_le_fifteen`.
* Section 5.1, Claim 5.5 (`cl:conjugation_existence`, `minmax_tree.tex`, lines 1036–1041):
  `cl_conjugation_existence`.
* Section 5.2 & Appendix A, Equations (12)–(14) and Fact 5.6 (`fact:conjugation_existence`,
  `minmax_tree.tex`, lines 1055–1238 and 1350–1393): `zIter`, `zIterReal`, `zIterExtReal`,
  `dPsiApproxInterval`, `intervalMatrixMul`, `intervalMatrixInfNorm`,
  `fact_conjugation_existence`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction

namespace Papers.arxiv_2605_11539

/-! ### 1. Scaled Natural-Number Outward-Rounded Arithmetic -/

/-- Fixed integer denominator $S = 10^6$ for outward-rounded scaled interval arithmetic. -/
def scaleS : ℕ := 1000000

theorem scaleS_def : scaleS = 1000000 := by rfl

theorem scaleS_pos : 0 < scaleS := by decide

private lemma scaleS_real_pos : (0 : ℝ) < (scaleS : ℝ) := by exact_mod_cast scaleS_pos

/-- Rounded-down scaled multiplication `⌊a * b / S⌋`. -/
def mulDn (a b : ℕ) : ℕ := (a * b) / scaleS

/-- Rounded-up scaled multiplication `⌈a * b / S⌉`. -/
def mulUp (a b : ℕ) : ℕ := (a * b + scaleS - 1) / scaleS

/-- Rounded-down scaled power approximating `(a / S) ^ k * S`. -/
def powDn (a : ℕ) : ℕ → ℕ
  | 0 => scaleS
  | k + 1 => mulDn (powDn a k) a

/-- Rounded-up scaled power approximating `(a / S) ^ k * S`. -/
def powUp (a : ℕ) : ℕ → ℕ
  | 0 => scaleS
  | k + 1 => mulUp (powUp a k) a

private lemma nat_div_le_real_div (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hb)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)

private lemma real_div_le_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)]
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have := Nat.div_add_mod (a + b - 1) b; have := Nat.mod_lt (a + b - 1) hb; lia
  exact_mod_cast h1

private lemma real_div_two_le_ceil (a : ℕ) : (a : ℝ) / 2 ≤ (((a + 1) / 2 : ℕ) : ℝ) := by
  simpa [show a + 2 - 1 = a + 1 by lia] using real_div_le_ceil_div a 2 (by decide)

private lemma real_div_four_le_ceil (a : ℕ) : (a : ℝ) / 4 ≤ (((a + 3) / 4 : ℕ) : ℝ) := by
  simpa [show a + 4 - 1 = a + 3 by lia] using real_div_le_ceil_div a 4 (by decide)

private lemma mulDn_le_scaleS {a b : ℕ} (ha : a ≤ scaleS) (hb : b ≤ scaleS) :
    mulDn a b ≤ scaleS :=
  Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using Nat.mul_le_mul ha hb)

private lemma mulUp_le_scaleS {a b : ℕ} (ha : a ≤ scaleS) (hb : b ≤ scaleS) :
    mulUp a b ≤ scaleS := by
  dsimp only [mulUp]
  have h1 : a * b + scaleS - 1 = a * b + (scaleS - 1) := Nat.add_sub_assoc scaleS_pos _
  have h2 : a * b + (scaleS - 1) < scaleS.succ * scaleS := by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul ha hb) (Nat.sub_lt scaleS_pos zero_lt_one)
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul scaleS_pos).mpr (h1 ▸ h2))

private lemma mulDn_le_mulUp (a b : ℕ) : mulDn a b ≤ mulUp a b := by
  dsimp only [mulDn, mulUp]; rw [Nat.add_sub_assoc scaleS_pos]
  exact Nat.div_le_div_right (Nat.le_add_right _ _)

private lemma mulDn_sound (a b : ℕ) :
    ((mulDn a b : ℕ) : ℝ) / scaleS ≤ ((a : ℝ) / scaleS) * ((b : ℝ) / scaleS) :=
  (div_le_div_of_nonneg_right (nat_div_le_real_div (a * b) scaleS scaleS_pos)
    scaleS_real_pos.le).trans_eq (by push_cast; ring)

private lemma mulUp_sound (a b : ℕ) :
    ((a : ℝ) / scaleS) * ((b : ℝ) / scaleS) ≤ ((mulUp a b : ℕ) : ℝ) / scaleS :=
  (show ((a : ℝ) / scaleS) * ((b : ℝ) / scaleS) = (((a * b : ℕ) : ℝ) / scaleS) / scaleS by
    push_cast; ring).trans_le
    (div_le_div_of_nonneg_right (real_div_le_ceil_div (a * b) scaleS scaleS_pos)
      scaleS_real_pos.le)

private lemma powDn_le_scaleS {a : ℕ} (ha : a ≤ scaleS) : ∀ k, powDn a k ≤ scaleS
  | 0 => le_rfl
  | k + 1 => mulDn_le_scaleS (powDn_le_scaleS ha k) ha

private lemma powUp_le_scaleS {a : ℕ} (ha : a ≤ scaleS) : ∀ k, powUp a k ≤ scaleS
  | 0 => le_rfl
  | k + 1 => mulUp_le_scaleS (powUp_le_scaleS ha k) ha

private lemma powDn_le_powUp {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) : ∀ k, powDn a₁ k ≤ powUp a₂ k
  | 0 => le_rfl
  | k + 1 => (Nat.div_le_div_right (Nat.mul_le_mul (powDn_le_powUp ha k) ha)).trans
      (mulDn_le_mulUp _ _)

private lemma powDn_sound (a : ℕ) : ∀ k, ((powDn a k : ℕ) : ℝ) / scaleS ≤ ((a : ℝ) / scaleS) ^ k
  | 0 => by simp [powDn, div_self scaleS_real_pos.ne']
  | k + 1 => by
      rw [powDn, pow_succ]
      exact (mulDn_sound _ _).trans (mul_le_mul_of_nonneg_right (powDn_sound a k) (by positivity))

private lemma powUp_sound (a : ℕ) : ∀ k, ((a : ℝ) / scaleS) ^ k ≤ ((powUp a k : ℕ) : ℝ) / scaleS
  | 0 => by simp [powUp, div_self scaleS_real_pos.ne']
  | k + 1 => by
      rw [powUp, pow_succ]
      exact (mul_le_mul_of_nonneg_right (powUp_sound a k) (by positivity)).trans (mulUp_sound _ _)

/-- Lower scaled bound for the one-round operator `roundStepG d` at scaled inputs. -/
def gLo (d x y z : ℕ) : ℕ :=
  let p1 := powUp (scaleS - (x + y) / 2) d
  let p2 := powUp (scaleS - (y + z) / 2) d
  powDn (scaleS - (p1 + p2 + 1) / 2) d

/-- Upper scaled bound for the one-round operator `roundStepG d` at scaled inputs. -/
def gHi (d x y z : ℕ) : ℕ :=
  let p1 := powDn (scaleS - (x + y + 1) / 2) d
  let p2 := powDn (scaleS - (y + z + 1) / 2) d
  powUp (scaleS - (p1 + p2) / 2) d

private lemma gHi_le_scaleS (d : ℕ) {x y z : ℕ} : gHi d x y z ≤ scaleS :=
  powUp_le_scaleS (Nat.sub_le _ _) d

private lemma gLo_le_gHi (d : ℕ) {x₁ x₂ y₁ y₂ z₁ z₂ : ℕ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂) : gLo d x₁ y₁ z₁ ≤ gHi d x₂ y₂ z₂ := by
  dsimp only [gLo, gHi]
  have hp1 := powDn_le_powUp (Nat.sub_le_sub_left (Nat.div_le_div_right (c := 2) (by lia :
    x₁ + y₁ ≤ x₂ + y₂ + 1)) scaleS) d
  have hp2 := powDn_le_powUp (Nat.sub_le_sub_left (Nat.div_le_div_right (c := 2) (by lia :
    y₁ + z₁ ≤ y₂ + z₂ + 1)) scaleS) d
  exact powDn_le_powUp (Nat.sub_le_sub_left (Nat.div_le_div_right (c := 2) (by lia)) scaleS) d

private lemma scaled_sub_cast {a : ℕ} (ha : a ≤ scaleS) :
    ((scaleS - a : ℕ) : ℝ) / scaleS = 1 - (a : ℝ) / scaleS := by
  rw [Nat.cast_sub ha, sub_div, div_self scaleS_real_pos.ne']

private lemma scaled_mem_Icc {a : ℕ} (ha : a ≤ scaleS) : ((a : ℝ) / scaleS) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one scaleS_real_pos).mpr (by exact_mod_cast ha)⟩

private lemma avg_dn_le {a b : ℕ} :
    (((a + b) / 2 : ℕ) : ℝ) / scaleS ≤ ((a : ℝ) / scaleS + (b : ℝ) / scaleS) / 2 :=
  (div_le_div_of_nonneg_right (nat_div_le_real_div (a + b) 2 (by decide))
    scaleS_real_pos.le).trans_eq (by push_cast; ring)

private lemma avg_le_up {a b : ℕ} :
    ((a : ℝ) / scaleS + (b : ℝ) / scaleS) / 2 ≤ (((a + b + 1) / 2 : ℕ) : ℝ) / scaleS :=
  (show ((a : ℝ) / scaleS + (b : ℝ) / scaleS) / 2 = (((a + b : ℕ) : ℝ) / 2) / scaleS by
    push_cast; ring).trans_le
    (div_le_div_of_nonneg_right (real_div_two_le_ceil (a + b)) scaleS_real_pos.le)

private lemma one_sub_avg_pow_le_powUp (k : ℕ) {a b : ℕ} (ha : a ≤ scaleS) (hb : b ≤ scaleS) :
    (1 - ((a : ℝ) / scaleS + (b : ℝ) / scaleS) / 2) ^ k ≤
      ((powUp (scaleS - (a + b) / 2) k : ℕ) : ℝ) / scaleS := by
  have hle : (a + b) / 2 ≤ scaleS := Nat.div_le_of_le_mul (by lia)
  refine (pow_le_pow_left₀ (by linarith [(scaled_mem_Icc ha).2, (scaled_mem_Icc hb).2])
    (show _ ≤ 1 - (((a + b) / 2 : ℕ) : ℝ) / scaleS by linarith [avg_dn_le (a := a) (b := b)])
    k).trans ?_
  rw [← scaled_sub_cast hle]; exact powUp_sound _ k

private lemma powDn_le_one_sub_avg_pow (d : ℕ) {a b : ℕ} (ha : a ≤ scaleS) (hb : b ≤ scaleS) :
    ((powDn (scaleS - (a + b + 1) / 2) d : ℕ) : ℝ) / scaleS ≤
      (1 - ((a : ℝ) / scaleS + (b : ℝ) / scaleS) / 2) ^ d := by
  have hle : (a + b + 1) / 2 ≤ scaleS :=
    (Nat.div_le_div_right (by lia : a + b + 1 ≤ 2 * scaleS + 1)).trans (by lia)
  refine (powDn_sound _ d).trans ?_
  rw [scaled_sub_cast hle]
  exact pow_le_pow_left₀ (by linarith [(scaled_mem_Icc hle).2])
    (by linarith [avg_le_up (a := a) (b := b)]) d

private lemma gLo_le_innerH (d : ℕ) {x₀ y₀ z₀ : ℕ}
    (hx₀ : x₀ ≤ scaleS) (hy₀ : y₀ ≤ scaleS) (hz₀ : z₀ ≤ scaleS) :
    ((scaleS - (powUp (scaleS - (x₀ + y₀) / 2) d +
      powUp (scaleS - (y₀ + z₀) / 2) d + 1) / 2 : ℕ) : ℝ) / scaleS ≤
      innerH d ((x₀ : ℝ) / scaleS) ((y₀ : ℝ) / scaleS) ((z₀ : ℝ) / scaleS) := by
  have hp1_le := powUp_le_scaleS (Nat.sub_le scaleS ((x₀ + y₀) / 2)) d
  have hp2_le := powUp_le_scaleS (Nat.sub_le scaleS ((y₀ + z₀) / 2)) d
  have havg_le :
      (powUp (scaleS - (x₀ + y₀) / 2) d + powUp (scaleS - (y₀ + z₀) / 2) d + 1) / 2 ≤ scaleS :=
    (Nat.div_le_div_right (by lia : _ ≤ 2 * scaleS + 1)).trans (by lia)
  rw [scaled_sub_cast havg_le, innerH_def]
  linarith [one_sub_avg_pow_le_powUp d hx₀ hy₀, one_sub_avg_pow_le_powUp d hy₀ hz₀,
    avg_le_up (a := powUp (scaleS - (x₀ + y₀) / 2) d) (b := powUp (scaleS - (y₀ + z₀) / 2) d)]

private lemma innerH_le_gHi_inner (d : ℕ) {x₁ y₁ z₁ : ℕ}
    (hx₁ : x₁ ≤ scaleS) (hy₁ : y₁ ≤ scaleS) (hz₁ : z₁ ≤ scaleS) :
    innerH d ((x₁ : ℝ) / scaleS) ((y₁ : ℝ) / scaleS) ((z₁ : ℝ) / scaleS) ≤
      ((scaleS - (powDn (scaleS - (x₁ + y₁ + 1) / 2) d +
        powDn (scaleS - (y₁ + z₁ + 1) / 2) d) / 2 : ℕ) : ℝ) / scaleS := by
  have hp1_le := powDn_le_scaleS (Nat.sub_le scaleS ((x₁ + y₁ + 1) / 2)) d
  have hp2_le := powDn_le_scaleS (Nat.sub_le scaleS ((y₁ + z₁ + 1) / 2)) d
  have havg_le :
      (powDn (scaleS - (x₁ + y₁ + 1) / 2) d + powDn (scaleS - (y₁ + z₁ + 1) / 2) d) / 2 ≤
        scaleS := Nat.div_le_of_le_mul (by lia)
  rw [scaled_sub_cast havg_le, innerH_def]
  linarith [powDn_le_one_sub_avg_pow d hx₁ hy₁, powDn_le_one_sub_avg_pow d hy₁ hz₁,
    avg_dn_le (a := powDn (scaleS - (x₁ + y₁ + 1) / 2) d)
      (b := powDn (scaleS - (y₁ + z₁ + 1) / 2) d)]

/-- Soundness of the lower scaled bound `gLo`: if `(x₀, y₀, z₀) / S ≤ (x, y, z)` in `[0, 1]^3`,
then `gLo d x₀ y₀ z₀ / S ≤ roundStepG d x y z`. -/
theorem gLo_le_roundStepG (d : ℕ) {x₀ y₀ z₀ : ℕ}
    (hx₀ : x₀ ≤ scaleS) (hy₀ : y₀ ≤ scaleS) (hz₀ : z₀ ≤ scaleS)
    {x y z : ℝ} (hxI : x ∈ Icc (0 : ℝ) 1) (hyI : y ∈ Icc (0 : ℝ) 1) (hzI : z ∈ Icc (0 : ℝ) 1)
    (hx : (x₀ : ℝ) / scaleS ≤ x) (hy : (y₀ : ℝ) / scaleS ≤ y) (hz : (z₀ : ℝ) / scaleS ≤ z) :
    ((gLo d x₀ y₀ z₀ : ℕ) : ℝ) / scaleS ≤ roundStepG d x y z := by
  refine ((powDn_sound _ d).trans (pow_le_pow_left₀ (by positivity)
    (gLo_le_innerH d hx₀ hy₀ hz₀) d)).trans ?_
  rw [← roundStepG_eq_innerH_pow]
  exact roundStepG_mono d (scaled_mem_Icc hx₀) (scaled_mem_Icc hy₀) (scaled_mem_Icc hz₀)
    hxI hyI hzI hx hy hz

/-- Soundness of the upper scaled bound `gHi`: if `(x, y, z) ≤ (x₁, y₁, z₁) / S` in `[0, 1]^3`,
then `roundStepG d x y z ≤ gHi d x₁ y₁ z₁ / S`. -/
theorem roundStepG_le_gHi (d : ℕ) {x₁ y₁ z₁ : ℕ}
    (hx₁ : x₁ ≤ scaleS) (hy₁ : y₁ ≤ scaleS) (hz₁ : z₁ ≤ scaleS)
    {x y z : ℝ} (hxI : x ∈ Icc (0 : ℝ) 1) (hyI : y ∈ Icc (0 : ℝ) 1) (hzI : z ∈ Icc (0 : ℝ) 1)
    (hx : x ≤ (x₁ : ℝ) / scaleS) (hy : y ≤ (y₁ : ℝ) / scaleS) (hz : z ≤ (z₁ : ℝ) / scaleS) :
    roundStepG d x y z ≤ ((gHi d x₁ y₁ z₁ : ℕ) : ℝ) / scaleS := by
  refine (roundStepG_mono d hxI hyI hzI (scaled_mem_Icc hx₁) (scaled_mem_Icc hy₁)
    (scaled_mem_Icc hz₁) hx hy hz).trans ?_
  rw [gHi, roundStepG_eq_innerH_pow]
  exact (pow_le_pow_left₀
    (innerH_mem_Icc d (scaled_mem_Icc hx₁) (scaled_mem_Icc hy₁) (scaled_mem_Icc hz₁)).1
    (innerH_le_gHi_inner d hx₁ hy₁ hz₁) d).trans (powUp_sound _ d)

/-! ### 2. Five-Coordinate Scaled Box Iteration and CDF Trapping -/

/-- Five scaled closed intervals `[loᵢ / scaleS, hiᵢ / scaleS]` at the central even coordinates
`{-4, -2, 0, 2, 4}` (indexed by `Fin 5`). -/
structure NatBox5 where
  /-- Scaled lower endpoint at coordinate `-4` (index `0`). -/
  lo0 : ℕ
  /-- Scaled upper endpoint at coordinate `-4` (index `0`). -/
  hi0 : ℕ
  /-- Scaled lower endpoint at coordinate `-2` (index `1`). -/
  lo1 : ℕ
  /-- Scaled upper endpoint at coordinate `-2` (index `1`). -/
  hi1 : ℕ
  /-- Scaled lower endpoint at coordinate `0` (index `2`). -/
  lo2 : ℕ
  /-- Scaled upper endpoint at coordinate `0` (index `2`). -/
  hi2 : ℕ
  /-- Scaled lower endpoint at coordinate `2` (index `3`). -/
  lo3 : ℕ
  /-- Scaled upper endpoint at coordinate `2` (index `3`). -/
  hi3 : ℕ
  /-- Scaled lower endpoint at coordinate `4` (index `4`). -/
  lo4 : ℕ
  /-- Scaled upper endpoint at coordinate `4` (index `4`). -/
  hi4 : ℕ
  deriving DecidableEq

/-- Lower scaled endpoint of the `i`-th coordinate of `b : NatBox5`. -/
def NatBox5.lo (b : NatBox5) : Fin 5 → ℕ
  | ⟨0, _⟩ => b.lo0 | ⟨1, _⟩ => b.lo1 | ⟨2, _⟩ => b.lo2 | ⟨3, _⟩ => b.lo3 | ⟨4, _⟩ => b.lo4

/-- Upper scaled endpoint of the `i`-th coordinate of `b : NatBox5`. -/
def NatBox5.hi (b : NatBox5) : Fin 5 → ℕ
  | ⟨0, _⟩ => b.hi0 | ⟨1, _⟩ => b.hi1 | ⟨2, _⟩ => b.hi2 | ⟨3, _⟩ => b.hi3 | ⟨4, _⟩ => b.hi4

private def NatBox5.extLoN (b : NatBox5) : ℕ → ℕ
  | 0 => 0 | 1 => b.lo0 | 2 => b.lo1 | 3 => b.lo2 | 4 => b.lo3 | _ => b.lo4

private def NatBox5.extHiN (b : NatBox5) : ℕ → ℕ
  | 0 => b.hi0 | 1 => b.hi0 | 2 => b.hi1 | 3 => b.hi2 | 4 => b.hi3 | 5 => b.hi4 | _ => scaleS

/-- Validity predicate for `NatBox5`: each scaled interval satisfies `lo i ≤ hi i ≤ scaleS`. -/
def NatBox5.Valid (b : NatBox5) : Prop :=
  ∀ i : Fin 5, b.lo i ≤ b.hi i ∧ b.hi i ≤ scaleS

private lemma NatBox5.extN_valid {b : NatBox5} (hb : b.Valid) :
    ∀ n : ℕ, b.extLoN n ≤ b.extHiN n ∧ b.extHiN n ≤ scaleS
  | 0 => ⟨Nat.zero_le _, (hb 0).2⟩
  | 1 => hb 0 | 2 => hb 1 | 3 => hb 2 | 4 => hb 3 | 5 => hb 4
  | _ + 6 => ⟨(hb 4).1.trans (hb 4).2, le_rfl⟩

/-- Convert the `i`-th coordinate of `NatBox5` to a canonical `ScaledInterval`. -/
def NatBox5.toScaled (b : NatBox5) (i : Fin 5) : ScaledInterval :=
  ⟨(b.lo i : ℤ), (b.hi i : ℤ)⟩

/-- Convert the `i`-th coordinate of a valid `NatBox5` to a canonical `RealInterval`. -/
noncomputable def NatBox5.toReal (b : NatBox5) (hb : b.Valid) (i : Fin 5) :
    NumericalAnalysis.RealInterval :=
  NumericalAnalysis.RealInterval.ofScaledInterval scaleS_pos (b.toScaled i)
    (Int.ofNat_le.mpr (hb i).1)

@[simp]
theorem NatBox5.toReal_lo (b : NatBox5) (hb : b.Valid) (i : Fin 5) :
    (b.toReal hb i).lo = (b.lo i : ℝ) / scaleS := by
  rw [NatBox5.toReal,
    NumericalAnalysis.RealInterval.ofScaledInterval_lo scaleS_pos (b.toScaled i)
      (Int.ofNat_le.mpr (hb i).1)]
  simp [NatBox5.toScaled]

@[simp]
theorem NatBox5.toReal_hi (b : NatBox5) (hb : b.Valid) (i : Fin 5) :
    (b.toReal hb i).hi = (b.hi i : ℝ) / scaleS := by
  rw [NatBox5.toReal,
    NumericalAnalysis.RealInterval.ofScaledInterval_hi scaleS_pos (b.toScaled i)
      (Int.ofNat_le.mpr (hb i).1)]
  simp [NatBox5.toScaled]

/-- Every coordinate interval of a valid `NatBox5` is contained in `[0, 1]`. -/
theorem NatBox5.toReal_sub_Icc (b : NatBox5) (hb : b.Valid) (i : Fin 5) :
    0 ≤ (b.toReal hb i).lo ∧ (b.toReal hb i).hi ≤ 1 := by
  rw [NatBox5.toReal_lo, NatBox5.toReal_hi]
  exact ⟨by positivity, (scaled_mem_Icc (hb i).2).2⟩

/-- Initial interval box `([0, 0], [0, 0], [1, 1], [1, 1], [1, 1])` enclosing `gameCdf d 0`. -/
def zInit : NatBox5 :=
  ⟨0, 0, 0, 0, scaleS, scaleS, scaleS, scaleS, scaleS, scaleS⟩

/-- One outward-rounded interval iteration step on `NatBox5`. -/
def zStep (d : ℕ) : NatBox5 → NatBox5
  | ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4⟩ =>
    ⟨gLo d 0 a0 a1, gHi d b0 b0 b1, gLo d a0 a1 a2, gHi d b0 b1 b2,
     gLo d a1 a2 a3, gHi d b1 b2 b3, gLo d a2 a3 a4, gHi d b2 b3 b4,
     gLo d a3 a4 a4, gHi d b3 b4 scaleS⟩

private lemma zStep_lo (d : ℕ) (b : NatBox5) (i : Fin 5) :
    (zStep d b).lo i = gLo d (b.extLoN i.val) (b.extLoN (i.val + 1)) (b.extLoN (i.val + 2)) := by
  fin_cases i <;> rfl

private lemma zStep_hi (d : ℕ) (b : NatBox5) (i : Fin 5) :
    (zStep d b).hi i = gHi d (b.extHiN i.val) (b.extHiN (i.val + 1)) (b.extHiN (i.val + 2)) := by
  fin_cases i <;> rfl

/-- Iterated outward-rounded interval box after `n` rounds. -/
def zIter (d : ℕ) : ℕ → NatBox5
  | 0 => zInit
  | n + 1 => zStep d (zIter d n)

/-- `zInit` is a valid scaled box in `[0, scaleS]`. -/
theorem zInit_valid : zInit.Valid := fun i ↦ by
  fin_cases i <;> simp [zInit, NatBox5.lo, NatBox5.hi]

/-- `zStep d` preserves validity of scaled boxes. -/
theorem zStep_valid (d : ℕ) {b : NatBox5} (hb : b.Valid) : (zStep d b).Valid := fun i ↦ by
  rw [zStep_lo, zStep_hi]
  exact ⟨gLo_le_gHi d (b.extN_valid hb _).1 (b.extN_valid hb _).1 (b.extN_valid hb _).1,
    gHi_le_scaleS d⟩

/-- `zIter d n` is valid for every `d` and `n`. -/
theorem zIter_valid (d : ℕ) : ∀ n, (zIter d n).Valid
  | 0 => zInit_valid
  | n + 1 => zStep_valid d (zIter_valid d n)

/-- Real-interval realization of the central box `zIter d n`. -/
noncomputable def zIterReal (d n : ℕ) (i : Fin 5) : NumericalAnalysis.RealInterval :=
  (zIter d n).toReal (zIter_valid d n) i

theorem zIterReal_sub_Icc (d n : ℕ) (i : Fin 5) :
    0 ≤ (zIterReal d n i).lo ∧ (zIterReal d n i).hi ≤ 1 :=
  NatBox5.toReal_sub_Icc (zIter d n) (zIter_valid d n) i

/-- Natural extension of five central intervals `I : Fin 5 → RealInterval` in `[0, 1]` to all
even-indexed coordinates `k : ℤ`: `[0, (I 0).hi]` for `k < -2` and `[(I 4).lo, 1]` for `k > 2`. -/
noncomputable def extendBoxReal (I : Fin 5 → NumericalAnalysis.RealInterval)
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) (k : ℤ) : NumericalAnalysis.RealInterval :=
  if hk : -2 ≤ k ∧ k ≤ 2 then I ⟨(k + 2).toNat, by lia⟩
  else if k < -2 then ⟨0, (I 0).hi, (hI 0).1.trans (I 0).le⟩
  else ⟨(I 4).lo, 1, (I 4).le.trans (hI 4).2⟩

@[simp]
theorem extendBoxReal_centerIdx (I : Fin 5 → NumericalAnalysis.RealInterval)
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) (i : Fin 5) :
    extendBoxReal I hI (centerIdx i) = I i := by
  unfold extendBoxReal
  split_ifs with hmem
  · congr 1; apply Fin.ext; simp [centerIdx_def]
  all_goals exact absurd (by rw [centerIdx_def]; lia) hmem

theorem extendBoxReal_of_lt (I : Fin 5 → NumericalAnalysis.RealInterval)
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) {k : ℤ} (hk : k < -2) :
    extendBoxReal I hI k = ⟨0, (I 0).hi, (hI 0).1.trans (I 0).le⟩ := by
  unfold extendBoxReal; split_ifs <;> first | rfl | lia

theorem extendBoxReal_of_gt (I : Fin 5 → NumericalAnalysis.RealInterval)
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) {k : ℤ} (hk : 2 < k) :
    extendBoxReal I hI k = ⟨(I 4).lo, 1, (I 4).le.trans (hI 4).2⟩ := by
  unfold extendBoxReal; split_ifs <;> first | rfl | lia

private lemma extendBoxReal_toReal_shift (b : NatBox5) (hb : b.Valid) (n : ℕ) (hn : n ≤ 6) :
    (extendBoxReal (b.toReal hb) (NatBox5.toReal_sub_Icc b hb) ((n : ℤ) - 3)).lo =
      (b.extLoN n : ℝ) / scaleS ∧
    (extendBoxReal (b.toReal hb) (NatBox5.toReal_sub_Icc b hb) ((n : ℤ) - 3)).hi =
      (b.extHiN n : ℝ) / scaleS := by
  rcases eq_or_ne n 0 with rfl | h0
  · rw [show ((0 : ℕ) : ℤ) - 3 = -3 by norm_num, extendBoxReal_of_lt _ _ (by lia)]
    simp [NatBox5.extLoN, NatBox5.extHiN, NatBox5.hi]
  · rcases eq_or_ne n 6 with rfl | h6
    · rw [show ((6 : ℕ) : ℤ) - 3 = 3 by norm_num, extendBoxReal_of_gt _ _ (by lia)]
      simp [NatBox5.extLoN, NatBox5.extHiN, NatBox5.lo, div_self scaleS_real_pos.ne']
    · let i : Fin 5 := ⟨n - 1, by lia⟩
      have hn' : n = i.val + 1 := by simp [i]; lia
      have hci : ((n : ℤ) - 3) = centerIdx i := by rw [centerIdx_def]; simp [i]; lia
      rw [hci, extendBoxReal_centerIdx, hn']
      have hlo : ∀ j : Fin 5, b.extLoN (j.val + 1) = b.lo j := fun j ↦ by fin_cases j <;> rfl
      have hhi : ∀ j : Fin 5, b.extHiN (j.val + 1) = b.hi j := fun j ↦ by fin_cases j <;> rfl
      simp [hlo i, hhi i]

/-- Every interval in `extendBoxReal I hI` lies inside `[0, 1]`. -/
theorem extendBoxReal_sub_Icc (I : Fin 5 → NumericalAnalysis.RealInterval)
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) (k : ℤ) :
    0 ≤ (extendBoxReal I hI k).lo ∧ (extendBoxReal I hI k).hi ≤ 1 := by
  by_cases hlt : k < -2
  · rw [extendBoxReal_of_lt I hI hlt]; exact ⟨le_rfl, (hI 0).2⟩
  · by_cases hgt : 2 < k
    · rw [extendBoxReal_of_gt I hI hgt]; exact ⟨(hI 4).1, le_rfl⟩
    · let i : Fin 5 := ⟨(k + 2).toNat, by lia⟩
      rw [show k = centerIdx i by simp [centerIdx_def, i]; lia, extendBoxReal_centerIdx]
      exact hI i

/-- Any monotone `[0, 1]`-valued sequence in `cdfBoxSet I` satisfies `x k ∈ extendBoxReal I hI k`
at every coordinate `k : ℤ`. -/
theorem mem_extendBoxReal_of_mem_cdfBoxSet {I : Fin 5 → NumericalAnalysis.RealInterval}
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) {x : ℤ →ᵇ ℝ} (hx : x ∈ cdfBoxSet I) (k : ℤ) :
    (extendBoxReal I hI k).mem (x k) := by
  have hx' := (mem_cdfBoxSet_iff I x).mp hx
  by_cases hlt : k < -2
  · rw [extendBoxReal_of_lt I hI hlt, NumericalAnalysis.RealInterval.mem_def]
    have h0 := (NumericalAnalysis.RealInterval.mem_def _ _).mp (hx'.2.2 0)
    exact ⟨(hx'.2.1 k).1, (hx'.1 (by rw [centerIdx_def]; lia : k ≤ centerIdx 0)).trans h0.2⟩
  · by_cases hgt : 2 < k
    · rw [extendBoxReal_of_gt I hI hgt, NumericalAnalysis.RealInterval.mem_def]
      have h4 := (NumericalAnalysis.RealInterval.mem_def _ _).mp (hx'.2.2 4)
      exact ⟨h4.1.trans (hx'.1 (by rw [centerIdx_def]; lia : centerIdx 4 ≤ k)), (hx'.2.1 k).2⟩
    · let i : Fin 5 := ⟨(k + 2).toNat, by lia⟩
      rw [show k = centerIdx i by simp [centerIdx_def, i]; lia, extendBoxReal_centerIdx]
      exact hx'.2.2 i

/-- Full $\mathbb{Z}$-indexed interval box `Z_{2n}` extending `zIterReal d n`. -/
noncomputable def zIterExtReal (d n : ℕ) (k : ℤ) : NumericalAnalysis.RealInterval :=
  extendBoxReal (zIterReal d n) (zIterReal_sub_Icc d n) k

@[simp]
theorem zIterExtReal_centerIdx (d n : ℕ) (i : Fin 5) :
    zIterExtReal d n (centerIdx i) = zIterReal d n i :=
  extendBoxReal_centerIdx _ _ i

/-- Boolean containment test `z' ⊆ z` coordinatewise on all five intervals. -/
def zContained (z' z : NatBox5) : Bool :=
  decide (z.lo0 ≤ z'.lo0 ∧ z'.hi0 ≤ z.hi0 ∧ z.lo1 ≤ z'.lo1 ∧ z'.hi1 ≤ z.hi1 ∧
          z.lo2 ≤ z'.lo2 ∧ z'.hi2 ≤ z.hi2 ∧ z.lo3 ≤ z'.lo3 ∧ z'.hi3 ≤ z.hi3 ∧
          z.lo4 ≤ z'.lo4 ∧ z'.hi4 ≤ z.hi4)

theorem zContained_iff (z' z : NatBox5) :
    zContained z' z = true ↔ ∀ i : Fin 5, z.lo i ≤ z'.lo i ∧ z'.hi i ≤ z.hi i := by
  simp only [zContained, decide_eq_true_eq]
  refine ⟨fun ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h⟩ i ↦ ?_, fun h ↦
    ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2, (h 3).1, (h 3).2, (h 4).1, (h 4).2⟩⟩
  fin_cases i <;> simp [NatBox5.lo, NatBox5.hi, *]

/-- One-step soundness of `zStep d`: applying `psiEven d` maps `cdfBoxSet (b.toReal hb)` into
`cdfBoxSet ((zStep d b).toReal _)`. -/
theorem psiEven_mem_cdfBoxSet_zStep (d : ℕ) {b : NatBox5} (hb : b.Valid) {x : ℤ →ᵇ ℝ}
    (hx : x ∈ cdfBoxSet (b.toReal hb)) :
    psiEven d x ∈ cdfBoxSet ((zStep d b).toReal (zStep_valid d hb)) := by
  have hx' := (mem_cdfBoxSet_iff _ x).mp hx
  refine (mem_cdfBoxSet_iff _ _).mpr ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · rw [psiEven_apply, psiEven_apply]
    exact roundStepG_mono d (hx'.2.1 _) (hx'.2.1 _) (hx'.2.1 _)
      (hx'.2.1 _) (hx'.2.1 _) (hx'.2.1 _) (hx'.1 (by lia)) (hx'.1 hk) (hx'.1 (by lia))
  · rw [psiEven_apply]; exact roundStepG_mem_Icc d (hx'.2.1 _) (hx'.2.1 _) (hx'.2.1 _)
  · rw [NumericalAnalysis.RealInterval.mem_def, NatBox5.toReal_lo, NatBox5.toReal_hi,
      zStep_lo, zStep_hi, psiEven_apply]
    have hmem : ∀ n ≤ 6, ((b.extLoN n : ℝ) / scaleS) ≤ x ((n : ℤ) - 3) ∧
        x ((n : ℤ) - 3) ≤ ((b.extHiN n : ℝ) / scaleS) := fun n hn ↦ by
      have hm := (NumericalAnalysis.RealInterval.mem_def _ _).mp
        (mem_extendBoxReal_of_mem_cdfBoxSet (NatBox5.toReal_sub_Icc b hb) hx ((n : ℤ) - 3))
      have hs := extendBoxReal_toReal_shift b hb n hn; rwa [hs.1, hs.2] at hm
    have hm1 := hmem i.val (by lia); have hm2 := hmem (i.val + 1) (by lia)
    have hm3 := hmem (i.val + 2) (by lia)
    rw [show ((i.val : ℤ) - 3) = centerIdx i - 1 by rw [centerIdx_def]; ring] at hm1
    rw [show (((i.val + 1 : ℕ) : ℤ) - 3) = centerIdx i by rw [centerIdx_def]; push_cast; ring]
      at hm2
    rw [show (((i.val + 2 : ℕ) : ℤ) - 3) = centerIdx i + 1 by rw [centerIdx_def]; push_cast; ring]
      at hm3
    have hlo : ∀ n, b.extLoN n ≤ scaleS := fun n ↦ (b.extN_valid hb n).1.trans (b.extN_valid hb n).2
    exact ⟨gLo_le_roundStepG d (hlo _) (hlo _) (hlo _)
        (hx'.2.1 _) (hx'.2.1 _) (hx'.2.1 _) hm1.1 hm2.1 hm3.1,
      roundStepG_le_gHi d (b.extN_valid hb _).2 (b.extN_valid hb _).2 (b.extN_valid hb _).2
        (hx'.2.1 _) (hx'.2.1 _) (hx'.2.1 _) hm1.2 hm2.2 hm3.2⟩

/-- For every `d ≥ 1` and every `n : ℕ`, the game CDF sequence `evenSeqOfCdf (gameCdf d n) _` lies
inside the iterated interval box `cdfBoxSet (zIterReal d n)`. -/
theorem gameCdf_mem_zIter {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n) ∈ cdfBoxSet (zIterReal d n) := by
  induction n with
  | zero =>
    refine (mem_cdfBoxSet_iff _ _).mpr
      ⟨evenSeqOfCdf_monotone _, evenSeqOfCdf_mem_Icc _, fun i ↦ ?_⟩
    rw [NumericalAnalysis.RealInterval.mem_def, zIterReal, NatBox5.toReal_lo, NatBox5.toReal_hi,
      evenSeqOfCdf_apply, gameCdf_zero, zeroIntCdf_apply]
    fin_cases i <;> simp [zIter, zInit, NatBox5.lo, NatBox5.hi, centerIdx_def,
      div_self scaleS_real_pos.ne']
  | succ n ih =>
    rw [← psiEven_evenSeqOfCdf_gameCdf hd n]
    exact psiEven_mem_cdfBoxSet_zStep d (zIter_valid d n) ih

/-- Box containment on the central 5 coordinates implies full $\mathbb{Z}$-coordinatewise
interval inclusion `Z_{2N+2}(k) ⊆ Z_{2N}(k)`. -/
theorem zIterExtReal_subset_of_zContained {d N : ℕ}
    (hsub : zContained (zIter d (N + 1)) (zIter d N) = true) (k : ℤ) :
    (zIterExtReal d N k).lo ≤ (zIterExtReal d (N + 1) k).lo ∧
      (zIterExtReal d (N + 1) k).hi ≤ (zIterExtReal d N k).hi := by
  have hc := (zContained_iff _ _).mp hsub
  have hreal : ∀ i : Fin 5, (zIterReal d N i).lo ≤ (zIterReal d (N + 1) i).lo ∧
      (zIterReal d (N + 1) i).hi ≤ (zIterReal d N i).hi := fun i ↦ by
    simp only [zIterReal, NatBox5.toReal_lo, NatBox5.toReal_hi]
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast (hc i).1) scaleS_real_pos.le,
      div_le_div_of_nonneg_right (by exact_mod_cast (hc i).2) scaleS_real_pos.le⟩
  by_cases hlt : k < -2
  · simp only [zIterExtReal, extendBoxReal_of_lt _ _ hlt]; exact ⟨le_rfl, (hreal 0).2⟩
  · by_cases hgt : 2 < k
    · simp only [zIterExtReal, extendBoxReal_of_gt _ _ hgt]; exact ⟨(hreal 4).1, le_rfl⟩
    · let i : Fin 5 := ⟨(k + 2).toNat, by lia⟩
      rw [show k = centerIdx i by simp [centerIdx_def, i]; lia,
        zIterExtReal_centerIdx, zIterExtReal_centerIdx]
      exact hreal i

/-- Trapping invariance: if `zIter d (N + 1) ⊆ zIter d N`, then `evenSeqOfCdf (gameCdf d n) _`
remains in `cdfBoxSet (zIterReal d N)` for all `n ≥ N`. -/
theorem gameCdf_mem_zIter_of_ge {d N : ℕ} (hd : 1 ≤ d)
    (hsub : zContained (zIter d (N + 1)) (zIter d N) = true) :
    ∀ n, N ≤ n →
      evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n) ∈ cdfBoxSet (zIterReal d N) := by
  have hinv : ∀ x ∈ cdfBoxSet (zIterReal d N), psiEven d x ∈ cdfBoxSet (zIterReal d N) := by
    intro x hx
    have hx' := (mem_cdfBoxSet_iff _ _).mp (psiEven_mem_cdfBoxSet_zStep d (zIter_valid d N) hx)
    refine (mem_cdfBoxSet_iff _ _).mpr ⟨hx'.1, hx'.2.1, fun i ↦ ?_⟩
    have hle := zIterExtReal_subset_of_zContained hsub (centerIdx i)
    rw [zIterExtReal_centerIdx, zIterExtReal_centerIdx] at hle
    exact NumericalAnalysis.RealInterval.mem_of_le hle.1 hle.2 (hx'.2.2 i)
  intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
  induction k with
  | zero => simpa using gameCdf_mem_zIter hd N
  | succ k ih =>
    rw [show N + (k + 1) = (N + k) + 1 by lia, ← psiEven_evenSeqOfCdf_gameCdf hd (N + k)]
    exact hinv _ ih

/-! ### 3. Interval Derivative Matrix, Interval Matrix Norm, and Diagonal Weights -/

/-- Exact real interval enclosure for $\partial_x g$ over three subintervals of `[0, 1]`. -/
noncomputable def dRoundStepGXInterval (d : ℕ) {I₁ I₂ I₃ : NumericalAnalysis.RealInterval}
    (h₁ : 0 ≤ I₁.lo ∧ I₁.hi ≤ 1) (h₂ : 0 ≤ I₂.lo ∧ I₂.hi ≤ 1) (h₃ : 0 ≤ I₃.lo ∧ I₃.hi ≤ 1) :
    NumericalAnalysis.RealInterval :=
  ⟨((d : ℝ) ^ 2 / 4) * innerH d I₁.lo I₂.lo I₃.lo ^ (d - 1) * factorJ d I₁.hi I₂.hi,
   ((d : ℝ) ^ 2 / 4) * innerH d I₁.hi I₂.hi I₃.hi ^ (d - 1) * factorJ d I₁.lo I₂.lo,
   (dRoundStepG_x_mem_realInterval d h₁ h₂ h₃ I₁.mem_lo I₂.mem_lo I₃.mem_lo).1.trans
     (dRoundStepG_x_mem_realInterval d h₁ h₂ h₃ I₁.mem_lo I₂.mem_lo I₃.mem_lo).2⟩

/-- Exact real interval enclosure for $\partial_y g$ over three subintervals of `[0, 1]`. -/
noncomputable def dRoundStepGYInterval (d : ℕ) {I₁ I₂ I₃ : NumericalAnalysis.RealInterval}
    (h₁ : 0 ≤ I₁.lo ∧ I₁.hi ≤ 1) (h₂ : 0 ≤ I₂.lo ∧ I₂.hi ≤ 1) (h₃ : 0 ≤ I₃.lo ∧ I₃.hi ≤ 1) :
    NumericalAnalysis.RealInterval :=
  ⟨((d : ℝ) ^ 2 / 4) * innerH d I₁.lo I₂.lo I₃.lo ^ (d - 1) *
      (factorJ d I₁.hi I₂.hi + factorJ d I₂.hi I₃.hi),
   ((d : ℝ) ^ 2 / 4) * innerH d I₁.hi I₂.hi I₃.hi ^ (d - 1) *
      (factorJ d I₁.lo I₂.lo + factorJ d I₂.lo I₃.lo),
   (dRoundStepG_y_mem_realInterval d h₁ h₂ h₃ I₁.mem_lo I₂.mem_lo I₃.mem_lo).1.trans
     (dRoundStepG_y_mem_realInterval d h₁ h₂ h₃ I₁.mem_lo I₂.mem_lo I₃.mem_lo).2⟩

/-- Exact real interval enclosure for $\partial_z g$ over three subintervals of `[0, 1]`. -/
noncomputable def dRoundStepGZInterval (d : ℕ) {I₁ I₂ I₃ : NumericalAnalysis.RealInterval}
    (h₁ : 0 ≤ I₁.lo ∧ I₁.hi ≤ 1) (h₂ : 0 ≤ I₂.lo ∧ I₂.hi ≤ 1) (h₃ : 0 ≤ I₃.lo ∧ I₃.hi ≤ 1) :
    NumericalAnalysis.RealInterval :=
  ⟨((d : ℝ) ^ 2 / 4) * innerH d I₁.lo I₂.lo I₃.lo ^ (d - 1) * factorJ d I₂.hi I₃.hi,
   ((d : ℝ) ^ 2 / 4) * innerH d I₁.hi I₂.hi I₃.hi ^ (d - 1) * factorJ d I₂.lo I₃.lo,
   (dRoundStepG_z_mem_realInterval d h₁ h₂ h₃ I₁.mem_lo I₂.mem_lo I₃.mem_lo).1.trans
     (dRoundStepG_z_mem_realInterval d h₁ h₂ h₃ I₁.mem_lo I₂.mem_lo I₃.mem_lo).2⟩

/-- Exact $5 \times 5$ interval matrix enclosing the central derivative submatrix
`dPsiApprox5 d x` uniformly over `x ∈ cdfBoxSet I`. -/
noncomputable def dPsiApproxInterval (d : ℕ) (I : Fin 5 → NumericalAnalysis.RealInterval)
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) :
    Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval :=
  fun i j ↦
    let k := centerIdx i
    let m := centerIdx j
    let h1 := extendBoxReal_sub_Icc I hI (k - 1)
    let h2 := extendBoxReal_sub_Icc I hI k
    let h3 := extendBoxReal_sub_Icc I hI (k + 1)
    if m = k - 1 then dRoundStepGXInterval d h1 h2 h3
    else if m = k then dRoundStepGYInterval d h1 h2 h3
    else if m = k + 1 then dRoundStepGZInterval d h1 h2 h3
    else NumericalAnalysis.RealInterval.singleton 0

theorem dPsiApproxInterval_lo_nonneg (d : ℕ) (I : Fin 5 → NumericalAnalysis.RealInterval)
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) (i j : Fin 5) :
    0 ≤ (dPsiApproxInterval d I hI i j).lo := by
  unfold dPsiApproxInterval
  dsimp only
  have h1 := extendBoxReal_sub_Icc I hI (centerIdx i - 1)
  have h2 := extendBoxReal_sub_Icc I hI (centerIdx i)
  have h3 := extendBoxReal_sub_Icc I hI (centerIdx i + 1)
  have hH := innerH_mem_Icc d ⟨h1.1, (extendBoxReal I hI _).le.trans h1.2⟩
    ⟨h2.1, (extendBoxReal I hI _).le.trans h2.2⟩ ⟨h3.1, (extendBoxReal I hI _).le.trans h3.2⟩
  have hJ1 := factorJ_mem_Icc d ⟨h1.1.trans (extendBoxReal I hI _).le, h1.2⟩
    ⟨h2.1.trans (extendBoxReal I hI _).le, h2.2⟩
  have hJ2 := factorJ_mem_Icc d ⟨h2.1.trans (extendBoxReal I hI _).le, h2.2⟩
    ⟨h3.1.trans (extendBoxReal I hI _).le, h3.2⟩
  split_ifs
  · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hH.1 _)) hJ1.1
  · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hH.1 _)) (add_nonneg hJ1.1 hJ2.1)
  · exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hH.1 _)) hJ2.1
  · simp

/-- Every entry of `dPsiApprox5 d x` for `x ∈ cdfBoxSet I` lies in the corresponding interval of
`dPsiApproxInterval d I hI`. -/
theorem dPsiApprox5_mem_dPsiApproxInterval (d : ℕ) {I : Fin 5 → NumericalAnalysis.RealInterval}
    (hI : ∀ i, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) {x : ℤ →ᵇ ℝ} (hx : x ∈ cdfBoxSet I) (i j : Fin 5) :
    (dPsiApproxInterval d I hI i j).mem (dPsiApprox5 d x i j) := by
  unfold dPsiApproxInterval
  rw [dPsiApprox5_def]
  dsimp only
  have h1 := extendBoxReal_sub_Icc I hI (centerIdx i - 1)
  have h2 := extendBoxReal_sub_Icc I hI (centerIdx i)
  have h3 := extendBoxReal_sub_Icc I hI (centerIdx i + 1)
  have hm1 := mem_extendBoxReal_of_mem_cdfBoxSet hI hx (centerIdx i - 1)
  have hm2 := mem_extendBoxReal_of_mem_cdfBoxSet hI hx (centerIdx i)
  have hm3 := mem_extendBoxReal_of_mem_cdfBoxSet hI hx (centerIdx i + 1)
  split_ifs
  · exact (NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mpr
      (dRoundStepG_x_mem_realInterval d h1 h2 h3 hm1 hm2 hm3)
  · exact (NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mpr
      (dRoundStepG_y_mem_realInterval d h1 h2 h3 hm1 hm2 hm3)
  · exact (NumericalAnalysis.RealInterval.mem_Icc_iff _ _).mpr
      (dRoundStepG_z_mem_realInterval d h1 h2 h3 hm1 hm2 hm3)
  · exact (NumericalAnalysis.RealInterval.mem_singleton 0 0).mpr rfl

/-- Exact interval sum of five real intervals. -/
noncomputable def intervalSum5 (f : Fin 5 → NumericalAnalysis.RealInterval) :
    NumericalAnalysis.RealInterval :=
  ⟨∑ j : Fin 5, (f j).lo, ∑ j : Fin 5, (f j).hi, Finset.sum_le_sum fun j _ ↦ (f j).le⟩

@[simp]
theorem intervalSum5_lo (f : Fin 5 → NumericalAnalysis.RealInterval) :
    (intervalSum5 f).lo = ∑ j : Fin 5, (f j).lo := by rfl

@[simp]
theorem intervalSum5_hi (f : Fin 5 → NumericalAnalysis.RealInterval) :
    (intervalSum5 f).hi = ∑ j : Fin 5, (f j).hi := by rfl

theorem mem_intervalSum5 {f : Fin 5 → NumericalAnalysis.RealInterval} {v : Fin 5 → ℝ}
    (hv : ∀ j : Fin 5, (f j).mem (v j)) : (intervalSum5 f).mem (∑ j : Fin 5, v j) := by
  rw [NumericalAnalysis.RealInterval.mem_def, intervalSum5_lo, intervalSum5_hi]
  exact ⟨Finset.sum_le_sum fun j _ ↦ ((NumericalAnalysis.RealInterval.mem_def _ _).mp (hv j)).1,
    Finset.sum_le_sum fun j _ ↦ ((NumericalAnalysis.RealInterval.mem_def _ _).mp (hv j)).2⟩

/-- Interval matrix multiplication on $5 \times 5$ matrices of `RealInterval`. -/
noncomputable def intervalMatrixMul
    (A B : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval) :
    Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval :=
  fun i j ↦ intervalSum5 fun k ↦ (A i k).mul (B k j)

theorem intervalMatrixMul_def (A B : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval)
    (i j : Fin 5) :
    intervalMatrixMul A B i j = intervalSum5 fun k ↦ (A i k).mul (B k j) := by rfl

/-- Embed a real $5 \times 5$ matrix as a matrix of degenerate singleton intervals. -/
def realMatrixToInterval (A : Matrix (Fin 5) (Fin 5) ℝ) :
    Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval :=
  fun i j ↦ NumericalAnalysis.RealInterval.singleton (A i j)

@[simp]
theorem realMatrixToInterval_apply (A : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    realMatrixToInterval A i j = NumericalAnalysis.RealInterval.singleton (A i j) := by rfl

/-- Soundness of $5 \times 5$ interval matrix multiplication. -/
theorem mem_intervalMatrixMul {A B : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval}
    {A' B' : Matrix (Fin 5) (Fin 5) ℝ}
    (hA : ∀ i j, (A i j).mem (A' i j)) (hB : ∀ i j, (B i j).mem (B' i j)) (i j : Fin 5) :
    (intervalMatrixMul A B i j).mem ((A' * B') i j) := by
  rw [intervalMatrixMul_def, Matrix.mul_apply]
  exact mem_intervalSum5 fun k ↦ NumericalAnalysis.RealInterval.mem_mul (hA i k) (hB k j)

/-- Maximum absolute row-sum norm of a $5 \times 5$ interval matrix:
`sup_i ∑_j max{|A_{ij}.lo|, |A_{ij}.hi|}`. -/
noncomputable def intervalMatrixInfNorm
    (A : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i : Fin 5 ↦ ∑ j : Fin 5, (A i j).abs.hi)

theorem intervalMatrixInfNorm_def (A : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval) :
    intervalMatrixInfNorm A =
      Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i : Fin 5 ↦ ∑ j : Fin 5, (A i j).abs.hi) := by
  rfl

/-- If an interval matrix `A_iv` encloses a real matrix `A` entrywise, then
`matrixInfNorm A ≤ intervalMatrixInfNorm A_iv`. -/
theorem matrixInfNorm_le_intervalMatrixInfNorm
    {A_iv : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval}
    {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : ∀ i j, (A_iv i j).mem (A i j)) :
    matrixInfNorm A ≤ intervalMatrixInfNorm A_iv := by
  rw [matrixInfNorm_def, intervalMatrixInfNorm_def]
  refine Finset.sup'_le _ _ fun i _ ↦ (Finset.sum_le_sum fun j _ ↦
    NumericalAnalysis.RealInterval.abs_le_of_mem (hA i j)).trans
      (Finset.le_sup' (fun r : Fin 5 ↦ ∑ j : Fin 5, (A_iv r j).abs.hi) (Finset.mem_univ i))

/-- Maximum entrywise absolute value across a $5 \times 5$ matrix pair `(E, Einv)`. -/
noncomputable def matrixPairMax (E Einv : Matrix (Fin 5) (Fin 5) ℝ) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
    (fun p : Fin 5 × Fin 5 ↦ max |E p.1 p.2| |Einv p.1 p.2|)

theorem matrixPairMax_def (E Einv : Matrix (Fin 5) (Fin 5) ℝ) :
    matrixPairMax E Einv =
      Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
        (fun p : Fin 5 × Fin 5 ↦ max |E p.1 p.2| |Einv p.1 p.2|) := by rfl

/-- Combined outer tail derivative error $\varepsilon_{a,b} = d^2 (1 - a)^{d - 1} +
d^2 (1 - (1 - b)^d)^{d - 1}$. -/
noncomputable def tailErr (d : ℕ) (a b : ℝ) : ℝ :=
  (d : ℝ) ^ 2 * (1 - a) ^ (d - 1) + (d : ℝ) ^ 2 * (1 - (1 - b) ^ d) ^ (d - 1)

theorem tailErr_def (d : ℕ) (a b : ℝ) :
    tailErr d a b =
      (d : ℝ) ^ 2 * (1 - a) ^ (d - 1) + (d : ℝ) ^ 2 * (1 - (1 - b) ^ d) ^ (d - 1) := by rfl

/-! ### 4. Scaled Integer Derivative Bounds and Certificate Verification -/

private structure WeightCert where
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  n4 : ℕ
  den : ℕ
  emax : ℕ
  deriving DecidableEq

private def WeightCert.num (w : WeightCert) : Fin 5 → ℕ
  | ⟨0, _⟩ => w.n0 | ⟨1, _⟩ => w.n1 | ⟨2, _⟩ => w.n2 | ⟨3, _⟩ => w.n3 | ⟨4, _⟩ => w.n4

private noncomputable def WeightCert.toMatrix (w : WeightCert) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun i : Fin 5 ↦ (w.num i : ℝ) / (w.den : ℝ)

private noncomputable def WeightCert.toInvMatrix (w : WeightCert) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun i : Fin 5 ↦ (w.den : ℝ) / (w.num i : ℝ)

private def WeightCert.checkValid (w : WeightCert) : Bool :=
  decide (0 < w.den ∧ 0 < w.n0 ∧ w.n0 ≤ w.emax * w.den ∧ w.den ≤ w.emax * w.n0 ∧
    0 < w.n1 ∧ w.n1 ≤ w.emax * w.den ∧ w.den ≤ w.emax * w.n1 ∧
    0 < w.n2 ∧ w.n2 ≤ w.emax * w.den ∧ w.den ≤ w.emax * w.n2 ∧
    0 < w.n3 ∧ w.n3 ≤ w.emax * w.den ∧ w.den ≤ w.emax * w.n3 ∧
    0 < w.n4 ∧ w.n4 ≤ w.emax * w.den ∧ w.den ≤ w.emax * w.n4)

private lemma WeightCert.valid_of_checkValid {w : WeightCert} (hw : w.checkValid = true) :
    0 < w.den ∧ ∀ i : Fin 5,
      0 < w.num i ∧ w.num i ≤ w.emax * w.den ∧ w.den ≤ w.emax * w.num i := by
  simp only [WeightCert.checkValid, decide_eq_true_eq] at hw
  rcases hw with ⟨hden, h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c,
    h3a, h3b, h3c, h4a, h4b, h4c⟩
  refine ⟨hden, fun i ↦ ?_⟩; fin_cases i <;> exact ⟨‹_›, ‹_›, ‹_›⟩

private lemma WeightCert.toMatrix_mul_inv {w : WeightCert} (hw : w.checkValid = true) :
    w.toMatrix * w.toInvMatrix = 1 := by
  obtain ⟨hden, hnum⟩ := WeightCert.valid_of_checkValid hw
  rw [WeightCert.toMatrix, WeightCert.toInvMatrix, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  have : (w.den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have : (w.num i : ℝ) ≠ 0 := by exact_mod_cast (hnum i).1.ne'
  field_simp

private lemma WeightCert.toInvMatrix_mul {w : WeightCert} (hw : w.checkValid = true) :
    w.toInvMatrix * w.toMatrix = 1 := by
  have h := WeightCert.toMatrix_mul_inv hw
  rw [WeightCert.toMatrix, WeightCert.toInvMatrix, Matrix.diagonal_mul_diagonal] at h ⊢
  simpa [mul_comm] using h

private lemma WeightCert.matrixPairMax_le {w : WeightCert} (hw : w.checkValid = true) :
    matrixPairMax w.toMatrix w.toInvMatrix ≤ (w.emax : ℝ) := by
  obtain ⟨hden, hnum⟩ := WeightCert.valid_of_checkValid hw
  have hden_pos : (0 : ℝ) < w.den := by exact_mod_cast hden
  rw [matrixPairMax_def]
  refine Finset.sup'_le _ _ fun ⟨i, j⟩ _ ↦ ?_
  simp only [WeightCert.toMatrix, WeightCert.toInvMatrix, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    have hni_pos : (0 : ℝ) < w.num i := by exact_mod_cast (hnum i).1
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_le ((div_le_iff₀ hden_pos).mpr (by exact_mod_cast (hnum i).2.1))
      ((div_le_iff₀ hni_pos).mpr (by exact_mod_cast (hnum i).2.2))
  · simp

private lemma WeightCert.max_row_sum_eq {w : WeightCert} (hw : w.checkValid = true) (i : Fin 5) :
    max (1 : ℝ) (∑ j : Fin 5, |w.toMatrix i j|) = ((max w.den (w.num i) : ℕ) : ℝ) / w.den := by
  obtain ⟨hden, _⟩ := WeightCert.valid_of_checkValid hw
  have hden_pos : (0 : ℝ) < w.den := by exact_mod_cast hden
  have hsum : ∑ j : Fin 5, |w.toMatrix i j| = (w.num i : ℝ) / w.den := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [WeightCert.toMatrix, Ne.symm hj])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [WeightCert.toMatrix, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (w.num i : ℝ) / w.den)]
  rw [hsum]
  rcases le_total w.den (w.num i) with h | h
  · rw [max_eq_right h, max_eq_right ((one_le_div hden_pos).mpr (by exact_mod_cast h))]
  · rw [max_eq_left h, max_eq_left ((div_le_one hden_pos).mpr (by exact_mod_cast h)),
      div_self hden_pos.ne']

private lemma singleton_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (I : NumericalAnalysis.RealInterval) :
    ((NumericalAnalysis.RealInterval.singleton c).mul I).lo = c * I.lo ∧
      ((NumericalAnalysis.RealInterval.singleton c).mul I).hi = c * I.hi := by
  have hle := mul_le_mul_of_nonneg_left I.le hc
  simp [NumericalAnalysis.RealInterval.mul_lo, NumericalAnalysis.RealInterval.mul_hi,
    min_eq_left hle, max_eq_right hle]

private lemma mul_singleton_of_nonneg (I : NumericalAnalysis.RealInterval) {c : ℝ} (hc : 0 ≤ c) :
    (I.mul (NumericalAnalysis.RealInterval.singleton c)).lo = I.lo * c ∧
      (I.mul (NumericalAnalysis.RealInterval.singleton c)).hi = I.hi * c := by
  have hle := mul_le_mul_of_nonneg_right I.le hc
  simp [NumericalAnalysis.RealInterval.mul_lo, NumericalAnalysis.RealInterval.mul_hi,
    min_eq_left hle, max_eq_right hle]

private lemma intervalMatrixMul_diag_left {f : Fin 5 → ℝ} (hf : ∀ i, 0 ≤ f i)
    (D : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval) (i j : Fin 5) :
    (intervalMatrixMul (realMatrixToInterval (Matrix.diagonal f)) D i j).lo = f i * (D i j).lo ∧
      (intervalMatrixMul (realMatrixToInterval (Matrix.diagonal f)) D i j).hi =
        f i * (D i j).hi := by
  rw [intervalMatrixMul_def, intervalSum5_lo, intervalSum5_hi]
  have h0 := fun l ↦ singleton_mul_of_nonneg (le_rfl : (0 : ℝ) ≤ 0) (D l j)
  constructor <;> rw [Finset.sum_eq_single i (fun l _ hli ↦ by
    simp only [realMatrixToInterval_apply, Matrix.diagonal_apply_ne _ (Ne.symm hli)]
    simp [(h0 l).1, (h0 l).2]) (fun h ↦ absurd (Finset.mem_univ i) h)] <;>
    simp only [realMatrixToInterval_apply, Matrix.diagonal_apply_eq]
  exacts [(singleton_mul_of_nonneg (hf i) (D i j)).1, (singleton_mul_of_nonneg (hf i) (D i j)).2]

private lemma intervalMatrixMul_diag_right
    (D : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval) {f : Fin 5 → ℝ}
    (hf : ∀ j, 0 ≤ f j) (i j : Fin 5) :
    (intervalMatrixMul D (realMatrixToInterval (Matrix.diagonal f)) i j).lo = (D i j).lo * f j ∧
      (intervalMatrixMul D (realMatrixToInterval (Matrix.diagonal f)) i j).hi =
        (D i j).hi * f j := by
  rw [intervalMatrixMul_def, intervalSum5_lo, intervalSum5_hi]
  have h0 := fun k ↦ mul_singleton_of_nonneg (D i k) (le_rfl : (0 : ℝ) ≤ 0)
  constructor <;> rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
    simp only [realMatrixToInterval_apply, Matrix.diagonal_apply_ne _ hkj]
    simp [(h0 k).1, (h0 k).2]) (fun h ↦ absurd (Finset.mem_univ j) h)] <;>
    simp only [realMatrixToInterval_apply, Matrix.diagonal_apply_eq]
  exacts [(mul_singleton_of_nonneg (D i j) (hf j)).1, (mul_singleton_of_nonneg (D i j) (hf j)).2]

private lemma conj_interval_abs_hi_eq {w : WeightCert} (hw : w.checkValid = true)
    {D : Matrix (Fin 5) (Fin 5) NumericalAnalysis.RealInterval}
    (hD : ∀ i j, 0 ≤ (D i j).lo) (i j : Fin 5) :
    (intervalMatrixMul
      (intervalMatrixMul (realMatrixToInterval w.toInvMatrix) D)
      (realMatrixToInterval w.toMatrix) i j).abs.hi =
      ((w.num j : ℝ) / (w.num i : ℝ)) * (D i j).hi := by
  obtain ⟨hden, _⟩ := WeightCert.valid_of_checkValid hw
  have hden' : (w.den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  have hL := intervalMatrixMul_diag_left (fun r : Fin 5 ↦ by positivity :
    ∀ r, 0 ≤ (w.den : ℝ) / w.num r) D i j
  have hR := intervalMatrixMul_diag_right (intervalMatrixMul (realMatrixToInterval w.toInvMatrix) D)
    (fun r : Fin 5 ↦ by positivity : ∀ r, 0 ≤ (w.num r : ℝ) / w.den) i j
  have hM := fun {x : ℝ} ↦ show ((w.den : ℝ) / w.num i) * x * ((w.num j : ℝ) / w.den) =
    ((w.num j : ℝ) / w.num i) * x by field_simp
  rw [NumericalAnalysis.RealInterval.abs_hi]
  dsimp only [WeightCert.toMatrix, WeightCert.toInvMatrix] at hL hR ⊢
  rw [hR.1, hR.2, hL.1, hL.2, hM, hM]
  exact max_eq_right (by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ (w.num j : ℝ) / w.num i) (hD i j)
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ (w.num j : ℝ) / w.num i)
      ((hD i j).trans (D i j).le)
    linarith)

private def hHi (d xhi yhi zhi : ℕ) : ℕ :=
  scaleS - (powDn (scaleS - (xhi + yhi + 1) / 2) d + powDn (scaleS - (yhi + zhi + 1) / 2) d) / 2

private def dgXUp (d xlo xhi ylo yhi zhi : ℕ) : ℕ :=
  (d * d * mulUp (powUp (hHi d xhi yhi zhi) (d - 1))
    (powUp (scaleS - (xlo + ylo) / 2) (d - 1)) + 3) / 4

private def dgYUp (d xlo xhi ylo yhi zlo zhi : ℕ) : ℕ :=
  (d * d * mulUp (powUp (hHi d xhi yhi zhi) (d - 1))
    (powUp (scaleS - (xlo + ylo) / 2) (d - 1) + powUp (scaleS - (ylo + zlo) / 2) (d - 1)) + 3) / 4

private def dgZUp (d xhi ylo yhi zlo zhi : ℕ) : ℕ :=
  (d * d * mulUp (powUp (hHi d xhi yhi zhi) (d - 1))
    (powUp (scaleS - (ylo + zlo) / 2) (d - 1)) + 3) / 4

private def botErrUp (d aLo : ℕ) : ℕ := d * d * powUp (scaleS - aLo) (d - 1)

private def topErrUp (d bHi : ℕ) : ℕ := d * d * powUp (scaleS - powDn (scaleS - bHi) d) (d - 1)

private lemma innerH_pow_le_hHi (d : ℕ) {xhi yhi zhi : ℕ}
    (hx : xhi ≤ scaleS) (hy : yhi ≤ scaleS) (hz : zhi ≤ scaleS) :
    innerH d ((xhi : ℝ) / scaleS) ((yhi : ℝ) / scaleS) ((zhi : ℝ) / scaleS) ^ (d - 1) ≤
      ((powUp (hHi d xhi yhi zhi) (d - 1) : ℕ) : ℝ) / scaleS :=
  (pow_le_pow_left₀ (innerH_mem_Icc d (scaled_mem_Icc hx) (scaled_mem_Icc hy)
    (scaled_mem_Icc hz)).1 (innerH_le_gHi_inner d hx hy hz) (d - 1)).trans (powUp_sound _ _)

private lemma dg_prod_bound (d hPow jSum : ℕ) {H J : ℝ} (hJ_nn : 0 ≤ J)
    (hH : H ≤ (hPow : ℝ) / scaleS) (hJ : J ≤ (jSum : ℝ) / scaleS) :
    ((d : ℝ) ^ 2 / 4) * H * J ≤ (((d * d * mulUp hPow jSum + 3) / 4 : ℕ) : ℝ) / scaleS := by
  have hprod : H * J ≤ ((mulUp hPow jSum : ℕ) : ℝ) / scaleS :=
    (mul_le_mul hH hJ hJ_nn (by positivity)).trans (mulUp_sound _ _)
  calc
    ((d : ℝ) ^ 2 / 4) * H * J ≤ ((d : ℝ) ^ 2 / 4) * (((mulUp hPow jSum : ℕ) : ℝ) / scaleS) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (((d * d * mulUp hPow jSum : ℕ) : ℝ) / 4) / scaleS := by push_cast; ring
    _ ≤ (((d * d * mulUp hPow jSum + 3) / 4 : ℕ) : ℝ) / scaleS :=
        div_le_div_of_nonneg_right (real_div_four_le_ceil _) scaleS_real_pos.le

private lemma dRoundStepG_x_hi_le_dgXUp (d : ℕ) {xlo xhi ylo yhi zhi : ℕ}
    (hx : xlo ≤ scaleS) (hx' : xhi ≤ scaleS) (hy : ylo ≤ scaleS)
    (hy' : yhi ≤ scaleS) (hz' : zhi ≤ scaleS) :
    ((d : ℝ) ^ 2 / 4) *
        innerH d ((xhi : ℝ) / scaleS) ((yhi : ℝ) / scaleS) ((zhi : ℝ) / scaleS) ^ (d - 1) *
        factorJ d ((xlo : ℝ) / scaleS) ((ylo : ℝ) / scaleS) ≤
      ((dgXUp d xlo xhi ylo yhi zhi : ℕ) : ℝ) / scaleS :=
  dg_prod_bound d _ _ (factorJ_mem_Icc d (scaled_mem_Icc hx) (scaled_mem_Icc hy)).1
    (innerH_pow_le_hHi d hx' hy' hz') (by rw [factorJ_def]; exact one_sub_avg_pow_le_powUp _ hx hy)

private lemma dRoundStepG_z_hi_le_dgZUp (d : ℕ) {xhi ylo yhi zlo zhi : ℕ}
    (hx' : xhi ≤ scaleS) (hy : ylo ≤ scaleS) (hy' : yhi ≤ scaleS)
    (hz : zlo ≤ scaleS) (hz' : zhi ≤ scaleS) :
    ((d : ℝ) ^ 2 / 4) *
        innerH d ((xhi : ℝ) / scaleS) ((yhi : ℝ) / scaleS) ((zhi : ℝ) / scaleS) ^ (d - 1) *
        factorJ d ((ylo : ℝ) / scaleS) ((zlo : ℝ) / scaleS) ≤
      ((dgZUp d xhi ylo yhi zlo zhi : ℕ) : ℝ) / scaleS :=
  dg_prod_bound d _ _ (factorJ_mem_Icc d (scaled_mem_Icc hy) (scaled_mem_Icc hz)).1
    (innerH_pow_le_hHi d hx' hy' hz') (by rw [factorJ_def]; exact one_sub_avg_pow_le_powUp _ hy hz)

private lemma dRoundStepG_y_hi_le_dgYUp (d : ℕ) {xlo xhi ylo yhi zlo zhi : ℕ}
    (hx : xlo ≤ scaleS) (hx' : xhi ≤ scaleS) (hy : ylo ≤ scaleS)
    (hy' : yhi ≤ scaleS) (hz : zlo ≤ scaleS) (hz' : zhi ≤ scaleS) :
    ((d : ℝ) ^ 2 / 4) *
        innerH d ((xhi : ℝ) / scaleS) ((yhi : ℝ) / scaleS) ((zhi : ℝ) / scaleS) ^ (d - 1) *
        (factorJ d ((xlo : ℝ) / scaleS) ((ylo : ℝ) / scaleS) +
          factorJ d ((ylo : ℝ) / scaleS) ((zlo : ℝ) / scaleS)) ≤
      ((dgYUp d xlo xhi ylo yhi zlo zhi : ℕ) : ℝ) / scaleS := by
  refine dg_prod_bound d _ _
    (add_nonneg (factorJ_mem_Icc d (scaled_mem_Icc hx) (scaled_mem_Icc hy)).1
      (factorJ_mem_Icc d (scaled_mem_Icc hy) (scaled_mem_Icc hz)).1)
    (innerH_pow_le_hHi d hx' hy' hz') ?_
  rw [factorJ_def, factorJ_def]
  exact (add_le_add (one_sub_avg_pow_le_powUp _ hx hy)
    (one_sub_avg_pow_le_powUp _ hy hz)).trans_eq (by push_cast; ring)

private lemma botErr_le_botErrUp (d : ℕ) {aLo : ℕ} (ha : aLo ≤ scaleS) :
    (d : ℝ) ^ 2 * (1 - (aLo : ℝ) / scaleS) ^ (d - 1) ≤ ((botErrUp d aLo : ℕ) : ℝ) / scaleS := by
  rw [botErrUp, ← scaled_sub_cast ha]
  exact (mul_le_mul_of_nonneg_left (powUp_sound _ _) (by positivity)).trans_eq (by push_cast; ring)

private lemma topErr_le_topErrUp (d : ℕ) {bHi : ℕ} (hb : bHi ≤ scaleS) :
    (d : ℝ) ^ 2 * (1 - (1 - (bHi : ℝ) / scaleS) ^ d) ^ (d - 1) ≤
      ((topErrUp d bHi : ℕ) : ℝ) / scaleS := by
  have hp_le := powDn_le_scaleS (Nat.sub_le scaleS bHi) d
  have hp : ((powDn (scaleS - bHi) d : ℕ) : ℝ) / scaleS ≤ (1 - (bHi : ℝ) / scaleS) ^ d := by
    rw [← scaled_sub_cast hb]; exact powDn_sound _ d
  have hm := scaled_mem_Icc hb
  have h1 : 0 ≤ 1 - (1 - (bHi : ℝ) / scaleS) ^ d :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith [hm.2]) (by linarith [hm.1]))
  rw [topErrUp]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1
    (show _ ≤ 1 - ((powDn (scaleS - bHi) d : ℕ) : ℝ) / scaleS by linarith) _)
    (by positivity)).trans ?_
  rw [← scaled_sub_cast hp_le]
  exact (mul_le_mul_of_nonneg_left (powUp_sound _ _) (by positivity)).trans_eq (by push_cast; ring)

private def dApproxUp (d : ℕ) (b : NatBox5) (i j : Fin 5) : ℕ :=
  if j.val + 1 = i.val then
    dgXUp d (b.extLoN i.val) (b.extHiN i.val) (b.extLoN (i.val + 1)) (b.extHiN (i.val + 1))
      (b.extHiN (i.val + 2))
  else if j.val = i.val then
    dgYUp d (b.extLoN i.val) (b.extHiN i.val) (b.extLoN (i.val + 1)) (b.extHiN (i.val + 1))
      (b.extLoN (i.val + 2)) (b.extHiN (i.val + 2))
  else if j.val = i.val + 1 then
    dgZUp d (b.extHiN i.val) (b.extLoN (i.val + 1)) (b.extHiN (i.val + 1))
      (b.extLoN (i.val + 2)) (b.extHiN (i.val + 2))
  else 0

private lemma dPsiApproxInterval_hi_le_dApproxUp (d : ℕ) {b : NatBox5} (hb : b.Valid)
    (i j : Fin 5) :
    (dPsiApproxInterval d (b.toReal hb) (NatBox5.toReal_sub_Icc b hb) i j).hi ≤
      ((dApproxUp d b i j : ℕ) : ℝ) / scaleS := by
  unfold dPsiApproxInterval dApproxUp; dsimp only
  have hs1 := extendBoxReal_toReal_shift b hb i.val (by lia)
  have hs2 := extendBoxReal_toReal_shift b hb (i.val + 1) (by lia)
  have hs3 := extendBoxReal_toReal_shift b hb (i.val + 2) (by lia)
  rw [show (i.val : ℤ) - 3 = centerIdx i - 1 by rw [centerIdx_def]; ring] at hs1
  rw [show ((i.val + 1 : ℕ) : ℤ) - 3 = centerIdx i by rw [centerIdx_def]; push_cast; ring] at hs2
  rw [show ((i.val + 2 : ℕ) : ℤ) - 3 = centerIdx i + 1 by rw [centerIdx_def]; push_cast; ring]
    at hs3
  have hv := b.extN_valid hb
  have hlo : ∀ n, b.extLoN n ≤ scaleS := fun n ↦ (hv n).1.trans (hv n).2
  have hiff1 : centerIdx j = centerIdx i - 1 ↔ j.val + 1 = i.val := by
    rw [centerIdx_def, centerIdx_def]; lia
  have hiff2 : centerIdx j = centerIdx i ↔ j.val = i.val := by
    rw [centerIdx_def, centerIdx_def]; lia
  have hiff3 : centerIdx j = centerIdx i + 1 ↔ j.val = i.val + 1 := by
    rw [centerIdx_def, centerIdx_def]; lia
  simp only [hiff1, hiff2, hiff3]
  split_ifs
  · dsimp only [dRoundStepGXInterval]; rw [hs1.1, hs1.2, hs2.1, hs2.2, hs3.2]
    exact dRoundStepG_x_hi_le_dgXUp d (hlo _) (hv _).2 (hlo _) (hv _).2 (hv _).2
  · dsimp only [dRoundStepGYInterval]; rw [hs1.1, hs1.2, hs2.1, hs2.2, hs3.1, hs3.2]
    exact dRoundStepG_y_hi_le_dgYUp d (hlo _) (hv _).2 (hlo _) (hv _).2 (hlo _) (hv _).2
  · dsimp only [dRoundStepGZInterval]; rw [hs1.2, hs2.1, hs2.2, hs3.1, hs3.2]
    exact dRoundStepG_z_hi_le_dgZUp d (hv _).2 (hlo _) (hv _).2 (hlo _) (hv _).2
  · simp

private def rowNum (d : ℕ) (b : NatBox5) (w : WeightCert) (i : Fin 5) : ℕ :=
  w.n0 * dApproxUp d b i 0 + w.n1 * dApproxUp d b i 1 +
    w.n2 * dApproxUp d b i 2 + w.n3 * dApproxUp d b i 3 + w.n4 * dApproxUp d b i 4

private lemma rowNum_eq_sum (d : ℕ) (b : NatBox5) (w : WeightCert) (i : Fin 5) :
    rowNum d b w i = ∑ j : Fin 5, w.num j * dApproxUp d b i j := by
  simp [rowNum, Fin.sum_univ_five, WeightCert.num]

private def checkRow (d : ℕ) (b : NatBox5) (w : WeightCert) (dx0 dz4 epsE : ℕ) (i : Fin 5) :
    Bool :=
  decide (rowNum d b w i + 5 * w.emax * epsE * w.num i < w.num i * scaleS ∧
    rowNum d b w i + (if i = 0 then w.den * dx0 else 0) +
      (if i = 4 then w.den * dz4 else 0) < w.num i * scaleS)

private def checkCertBox (d N : ℕ) (w : WeightCert) (b : NatBox5) : Bool :=
  let dx0 := dgXUp d 0 b.hi0 b.lo0 b.hi0 b.hi1
  let dz4 := dgZUp d b.hi3 b.lo4 b.hi4 b.lo4 scaleS
  let topE := topErrUp d b.hi0
  let botE := botErrUp d b.lo4
  let epsE := botE + topE
  decide (1 ≤ N ∧ w.checkValid = true ∧ zContained (zStep d b) b = true ∧
    checkRow d b w dx0 dz4 epsE 0 = true ∧ checkRow d b w dx0 dz4 epsE 1 = true ∧
    checkRow d b w dx0 dz4 epsE 2 = true ∧ checkRow d b w dx0 dz4 epsE 3 = true ∧
    checkRow d b w dx0 dz4 epsE 4 = true ∧
    max w.den w.n0 * topE < w.den * scaleS ∧
    max w.den w.n4 * botE < w.den * scaleS)

private def checkCert (d N : ℕ) (w : WeightCert) : Bool :=
  checkCertBox d N w (zIter d N)

private lemma nat_ratio_lt_one {a b : ℕ} (hb : 0 < b) (h : a < b) : (a : ℝ) / (b : ℝ) < 1 :=
  (div_lt_one (by exact_mod_cast hb)).mpr (by exact_mod_cast h)

private lemma soundness_of_checkCert {d N : ℕ} {w : WeightCert} (hcert : checkCert d N w = true) :
    let E := w.toMatrix
    let Einv := w.toInvMatrix
    ∃ (h1 : E * Einv = 1) (h2 : Einv * E = 1),
      1 ≤ N ∧
      zContained (zIter d (N + 1)) (zIter d N) = true ∧
      intervalMatrixInfNorm
          (intervalMatrixMul
            (intervalMatrixMul (realMatrixToInterval Einv)
              (dPsiApproxInterval d (zIterReal d N) (zIterReal_sub_Icc d N)))
            (realMatrixToInterval E)) +
        5 * matrixPairMax E Einv *
          tailErr d (zIterReal d N 4).lo (zIterReal d N 0).hi < 1 ∧
      ∃ c ∈ Ioo (0 : ℝ) 1, ∀ x ∈ cdfBoxSet (zIterReal d N),
        ‖((extendMatrix5Equiv E Einv h1 h2).symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L
            dPsiOp d x ∘L
            (extendMatrix5Equiv E Einv h1 h2 : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤ c := by
  simp only [checkCert, checkCertBox, decide_eq_true_eq] at hcert
  rcases hcert with ⟨hN, hw, hsub, hr0, hr1, hr2, hr3, hr4, htop, hbot⟩
  set b := zIter d N
  set D := dPsiApproxInterval d (zIterReal d N) (zIterReal_sub_Icc d N)
  set epsN := botErrUp d b.lo4 + topErrUp d b.hi0
  set dx0 := dgXUp d 0 b.hi0 b.lo0 b.hi0 b.hi1
  set dz4 := dgZUp d b.hi3 b.lo4 b.hi4 b.lo4 scaleS
  have hb := zIter_valid d N
  obtain ⟨hden, hnum⟩ := WeightCert.valid_of_checkValid hw
  have hden_pos : (0 : ℝ) < w.den := by exact_mod_cast hden
  have hrows : ∀ i : Fin 5,
      rowNum d b w i + 5 * w.emax * epsN * w.num i < w.num i * scaleS ∧
      rowNum d b w i + (if i = 0 then w.den * dx0 else 0) +
        (if i = 4 then w.den * dz4 else 0) < w.num i * scaleS := fun i ↦ by
    fin_cases i
    exacts [by simpa [checkRow] using hr0, by simpa [checkRow] using hr1,
      by simpa [checkRow] using hr2, by simpa [checkRow] using hr3, by simpa [checkRow] using hr4]
  have h1 := WeightCert.toMatrix_mul_inv hw
  have h2 := WeightCert.toInvMatrix_mul hw
  have hD_nn := dPsiApproxInterval_lo_nonneg d (zIterReal d N) (zIterReal_sub_Icc d N)
  have hrow_le : ∀ i : Fin 5,
      (∑ j : Fin 5, ((w.num j : ℝ) / w.num i) * (D i j).hi) ≤
      (rowNum d b w i : ℝ) / ((w.num i : ℝ) * scaleS) := fun i ↦ by
    have hni_pos : (0 : ℝ) < w.num i := by exact_mod_cast (hnum i).1
    calc
      _ ≤ ∑ j : Fin 5, ((w.num j : ℝ) / w.num i) * ((dApproxUp d b i j : ℝ) / scaleS) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (dPsiApproxInterval_hi_le_dApproxUp d hb i j) (by positivity)
      _ = (∑ j : Fin 5, (w.num j : ℝ) * (dApproxUp d b i j : ℝ)) / ((w.num i : ℝ) * scaleS) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by field_simp
      _ = (rowNum d b w i : ℝ) / ((w.num i : ℝ) * scaleS) := by rw [rowNum_eq_sum]; push_cast; rfl
  refine ⟨h1, h2, hN, hsub, ?_, ?_⟩
  · have heps : tailErr d (zIterReal d N 4).lo (zIterReal d N 0).hi ≤ (epsN : ℝ) / scaleS := by
      rw [tailErr_def, zIterReal, zIterReal, NatBox5.toReal_lo, NatBox5.toReal_hi]
      dsimp only [epsN]; push_cast; rw [add_div]
      exact add_le_add (botErr_le_botErrUp d ((hb 4).1.trans (hb 4).2))
        (topErr_le_topErrUp d (hb 0).2)
    have hE_nn : 0 ≤ tailErr d (zIterReal d N 4).lo (zIterReal d N 0).hi := by
      have hm4 := zIterReal_sub_Icc d N 4; have hm0 := zIterReal_sub_Icc d N 0
      rw [tailErr_def]
      exact add_nonneg
        (mul_nonneg (by positivity) (pow_nonneg (by linarith [(zIterReal d N 4).le, hm4.2]) _))
        (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith [hm0.2])
          (by linarith [hm0.1, (zIterReal d N 0).le]))) _))
    have herr_le :
        5 * matrixPairMax w.toMatrix w.toInvMatrix *
            tailErr d (zIterReal d N 4).lo (zIterReal d N 0).hi ≤
          5 * (w.emax : ℝ) * ((epsN : ℝ) / scaleS) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (WeightCert.matrixPairMax_le hw) (by norm_num))
        heps hE_nn (by positivity)
    rw [intervalMatrixInfNorm_def]
    have hsup :
        Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i : Fin 5 ↦ ∑ j : Fin 5,
            (intervalMatrixMul (intervalMatrixMul (realMatrixToInterval w.toInvMatrix) D)
              (realMatrixToInterval w.toMatrix) i j).abs.hi) <
          1 - 5 * (w.emax : ℝ) * ((epsN : ℝ) / scaleS) := by
      refine (Finset.sup'_lt_iff (H := ⟨0, Finset.mem_univ _⟩)).mpr fun i _ ↦ ?_
      have hconj : ∀ j : Fin 5,
          (intervalMatrixMul (intervalMatrixMul (realMatrixToInterval w.toInvMatrix) D)
            (realMatrixToInterval w.toMatrix) i j).abs.hi =
            ((w.num j : ℝ) / w.num i) * (D i j).hi :=
        fun j ↦ conj_interval_abs_hi_eq hw hD_nn i j
      simp_rw [hconj]
      have hni_pos : (0 : ℝ) < w.num i := by exact_mod_cast (hnum i).1
      have hs : (0 : ℝ) < scaleS := scaleS_real_pos
      have hsum :
          (∑ j : Fin 5, ((w.num j : ℝ) / w.num i) * (D i j).hi) +
            5 * (w.emax : ℝ) * ((epsN : ℝ) / scaleS) < 1 :=
        (add_le_add (hrow_le i) le_rfl).trans_lt <|
          (show _ = ((rowNum d b w i + 5 * w.emax * epsN * w.num i : ℕ) : ℝ) /
              ((w.num i * scaleS : ℕ) : ℝ) by push_cast; field_simp).trans_lt
            (nat_ratio_lt_one (Nat.mul_pos (hnum i).1 scaleS_pos) (hrows i).1)
      linarith
    linarith
  · let midB : Fin 5 → ℝ := fun i ↦
      ((rowNum d b w i + (if i = 0 then w.den * dx0 else 0) +
        (if i = 4 then w.den * dz4 else 0) : ℕ) : ℝ) / ((w.num i * scaleS : ℕ) : ℝ)
    set Btop : ℝ := ((max w.den w.n0 * topErrUp d b.hi0 : ℕ) : ℝ) / ((w.den * scaleS : ℕ) : ℝ)
    set Bbot : ℝ := ((max w.den w.n4 * botErrUp d b.lo4 : ℕ) : ℝ) / ((w.den * scaleS : ℕ) : ℝ)
    set B : ℝ := max (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ midB) (max Btop Bbot)
    have hB_lt : B < 1 :=
      max_lt ((Finset.sup'_lt_iff (H := ⟨0, Finset.mem_univ _⟩)).mpr fun i _ ↦
        nat_ratio_lt_one (Nat.mul_pos (hnum i).1 scaleS_pos) (hrows i).2)
        (max_lt (nat_ratio_lt_one (Nat.mul_pos hden scaleS_pos) htop)
          (nat_ratio_lt_one (Nat.mul_pos hden scaleS_pos) hbot))
    have hB_nn : 0 ≤ B := le_trans (by dsimp [Btop]; positivity)
      ((le_max_left Btop Bbot).trans (le_max_right _ _))
    refine ⟨(B + 1) / 2, ⟨by linarith, by linarith⟩, fun x hx ↦ ?_⟩
    refine (norm_conj_extendMatrix5Equiv_dPsiOp_le_of_mem_cdfBoxSet d w.toMatrix
      w.toInvMatrix h1 h2 hx (zIterReal_sub_Icc d N 0).2).trans
      (le_trans ?_ (show B ≤ (B + 1) / 2 by linarith))
    have hD_mem := dPsiApprox5_mem_dPsiApproxInterval d (zIterReal_sub_Icc d N) hx
    have hx_conj : ∀ i j : Fin 5,
        |(w.toInvMatrix * dPsiApprox5 d x * w.toMatrix) i j| ≤
          ((w.num j : ℝ) / w.num i) * (D i j).hi := fun i j ↦ by
      have hval : (w.toInvMatrix * dPsiApprox5 d x * w.toMatrix) i j =
          ((w.num j : ℝ) / w.num i) * dPsiApprox5 d x i j := by
        simp only [Matrix.mul_apply, WeightCert.toMatrix, WeightCert.toInvMatrix,
          Matrix.diagonal_apply]
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
            (fun h ↦ absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single i (fun l _ hli ↦ by simp [Ne.symm hli])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]; have hden' : (w.den : ℝ) ≠ 0 := hden_pos.ne'; field_simp
      have hmem := (NumericalAnalysis.RealInterval.mem_def _ _).mp (hD_mem i j)
      rw [hval, abs_of_nonneg (mul_nonneg (by positivity) ((hD_nn i j).trans hmem.1))]
      exact mul_le_mul_of_nonneg_left hmem.2 (by positivity)
    have hzr : zIterReal d N = b.toReal hb := rfl
    have hv := b.extN_valid hb
    have hlo : ∀ n, b.extLoN n ≤ scaleS := fun n ↦ (hv n).1.trans (hv n).2
    have hdx0_le : dRoundStepGX d (x (-3)) (x (-2)) (x (-1)) ≤ (dx0 : ℝ) / scaleS := by
      have hbox := dRoundStepG_x_mem_realInterval d
        (extendBoxReal_sub_Icc _ (zIterReal_sub_Icc d N) (-3))
        (extendBoxReal_sub_Icc _ (zIterReal_sub_Icc d N) (-2))
        (extendBoxReal_sub_Icc _ (zIterReal_sub_Icc d N) (-1))
        (mem_extendBoxReal_of_mem_cdfBoxSet (zIterReal_sub_Icc d N) hx (-3))
        (mem_extendBoxReal_of_mem_cdfBoxSet (zIterReal_sub_Icc d N) hx (-2))
        (mem_extendBoxReal_of_mem_cdfBoxSet (zIterReal_sub_Icc d N) hx (-1))
      have hs0 := extendBoxReal_toReal_shift b hb 0 (by decide)
      have hs1 := extendBoxReal_toReal_shift b hb 1 (by decide)
      have hs2 := extendBoxReal_toReal_shift b hb 2 (by decide)
      norm_num at hs0 hs1 hs2
      refine hbox.2.trans ?_; simp only [hzr, hs0.1, hs0.2, hs1.1, hs1.2, hs2.2]
      exact dRoundStepG_x_hi_le_dgXUp d (hlo 0) (hv 0).2 (hlo 1) (hv 1).2 (hv 2).2
    have hdz4_le : dRoundStepGZ d (x 1) (x 2) (x 3) ≤ (dz4 : ℝ) / scaleS := by
      have hbox := dRoundStepG_z_mem_realInterval d
        (extendBoxReal_sub_Icc _ (zIterReal_sub_Icc d N) 1)
        (extendBoxReal_sub_Icc _ (zIterReal_sub_Icc d N) 2)
        (extendBoxReal_sub_Icc _ (zIterReal_sub_Icc d N) 3)
        (mem_extendBoxReal_of_mem_cdfBoxSet (zIterReal_sub_Icc d N) hx 1)
        (mem_extendBoxReal_of_mem_cdfBoxSet (zIterReal_sub_Icc d N) hx 2)
        (mem_extendBoxReal_of_mem_cdfBoxSet (zIterReal_sub_Icc d N) hx 3)
      have hs4 := extendBoxReal_toReal_shift b hb 4 (by decide)
      have hs5 := extendBoxReal_toReal_shift b hb 5 (by decide)
      have hs6 := extendBoxReal_toReal_shift b hb 6 (by decide)
      norm_num at hs4 hs5 hs6
      refine hbox.2.trans ?_; simp only [hzr, hs4.2, hs5.1, hs5.2, hs6.1, hs6.2]
      exact dRoundStepG_z_hi_le_dgZUp d (hv 4).2 (hlo 5) (hv 5).2 (hlo 6) (hv 6).2
    have hdiag_bd : ∀ (i j : Fin 5) {v : ℝ} {u : ℕ}, v ≤ (u : ℝ) / scaleS →
        |w.toInvMatrix i j| * v ≤
          ((if i = j then w.den * u else 0 : ℕ) : ℝ) / ((w.num i : ℝ) * scaleS) := by
      intro i j v u hv; by_cases hij : i = j
      · subst hij
        simp only [WeightCert.toInvMatrix, Matrix.diagonal_apply_eq, ↓reduceIte,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (w.den : ℝ) / w.num i)]
        exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (by push_cast; ring_nf; rfl)
      · simp [WeightCert.toInvMatrix, hij]
    refine max_le (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
    · have hni_pos : (0 : ℝ) < w.num i := by exact_mod_cast (hnum i).1
      have hs : (0 : ℝ) < scaleS := scaleS_real_pos
      refine ((add_le_add (add_le_add ((Finset.sum_le_sum fun j _ ↦ hx_conj i j).trans
        (hrow_le i)) (hdiag_bd i 0 hdx0_le)) (hdiag_bd i 4 hdz4_le)).trans_eq ?_).trans
        ((Finset.le_sup' midB (Finset.mem_univ i)).trans (le_max_left _ _))
      dsimp [midB]; push_cast; field_simp
    · rw [WeightCert.max_row_sum_eq hw 0, zIterReal, NatBox5.toReal_hi]
      exact (mul_le_mul_of_nonneg_left (topErr_le_topErrUp d (hb 0).2) (by positivity)).trans
        ((show _ = Btop by dsimp [Btop, b]; simp [NatBox5.hi, WeightCert.num]; field_simp).le.trans
          ((le_max_left Btop Bbot).trans (le_max_right _ _)))
    · rw [WeightCert.max_row_sum_eq hw 4, zIterReal, NatBox5.toReal_lo]
      exact (mul_le_mul_of_nonneg_left (botErr_le_botErrUp d ((hb 4).1.trans (hb 4).2))
        (by positivity)).trans
        ((show _ = Bbot by dsimp [Bbot, b]; simp [NatBox5.lo, WeightCert.num]; field_simp).le.trans
          ((le_max_right Btop Bbot).trans (le_max_right _ _)))

/-! ### 5. Kernel-Verified Certificates for $3 \le d \le 15$ and Main Theorems -/

private def certN : ℕ → ℕ
  | 3 => 206 | 4 => 47 | 5 => 19 | 6 => 11 | 7 => 7 | 8 => 5 | 9 => 5 | _ => 4

private def certWeight : ℕ → WeightCert
  | 3 => ⟨5, 77, 100, 4, 5, 20, 5⟩
  | 4 => ⟨1, 11, 20, 1, 1, 5, 5⟩
  | _ => ⟨1, 1, 1, 1, 1, 1, 1⟩

private theorem checkCert_of_three_le_of_le_fifteen {d : ℕ} (hd3 : 3 ≤ d) (hd15 : d ≤ 15) :
    checkCert d (certN d) (certWeight d) = true := by
  interval_cases d <;> decide +kernel

/-- Existence of a trapping interval box and conjugating $5 \times 5$ matrix for every degree
$3 \le d \le 15$: the iterated box satisfies $Z_{2N+2}(k) \subseteq Z_{2N}(k)$ for every $k \in
\mathbb{Z}$, the literal interval-matrix bound $c_{**} < 1$ holds, and the sharp repaired
conjugated operator norm is uniformly bounded by a constant $c \in (0, 1)$ on `cdfBoxSet`. -/
theorem fact_conjugation_existence {d : ℕ} (hd3 : 3 ≤ d) (hd15 : d ≤ 15) :
    ∃ (N : ℕ) (E Einv : Matrix (Fin 5) (Fin 5) ℝ)
      (h1 : E * Einv = 1) (h2 : Einv * E = 1),
      1 ≤ N ∧
      (∀ k : ℤ, (zIterExtReal d N k).lo ≤ (zIterExtReal d (N + 1) k).lo ∧
        (zIterExtReal d (N + 1) k).hi ≤ (zIterExtReal d N k).hi) ∧
      intervalMatrixInfNorm
          (intervalMatrixMul
            (intervalMatrixMul (realMatrixToInterval Einv)
              (dPsiApproxInterval d (zIterReal d N) (zIterReal_sub_Icc d N)))
            (realMatrixToInterval E)) +
        5 * matrixPairMax E Einv *
          tailErr d (zIterReal d N 4).lo (zIterReal d N 0).hi < 1 ∧
      ∃ c ∈ Ioo (0 : ℝ) 1, ∀ x ∈ cdfBoxSet (zIterReal d N),
        ‖((extendMatrix5Equiv E Einv h1 h2).symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L
            dPsiOp d x ∘L
            (extendMatrix5Equiv E Einv h1 h2 : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤ c := by
  obtain ⟨h1, h2, hN, hsub, hlit, hrep⟩ :=
    soundness_of_checkCert (checkCert_of_three_le_of_le_fifteen hd3 hd15)
  exact ⟨certN d, (certWeight d).toMatrix, (certWeight d).toInvMatrix, h1, h2, hN,
    zIterExtReal_subset_of_zContained hsub, hlit, hrep⟩

/-- Existence of five central intervals in `[0, 1]` and an invertible $5 \times 5$ matrix such
that the game CDF sequence eventually remains in `cdfBoxSet I`, the supremum of the conjugated
central submatrix norm plus the outer tail error is strictly less than $1$, and the conjugated
Fréchet derivative operator norm is uniformly bounded by `c ∈ (0, 1)` on `cdfBoxSet I`. -/
theorem cl_conjugation_existence {d : ℕ} (hd3 : 3 ≤ d) (hd15 : d ≤ 15) :
    ∃ (I : Fin 5 → NumericalAnalysis.RealInterval)
      (E Einv : Matrix (Fin 5) (Fin 5) ℝ)
      (h1 : E * Einv = 1) (h2 : Einv * E = 1)
      (N : ℕ) (c : ℝ),
      (∀ i : Fin 5, 0 ≤ (I i).lo ∧ (I i).hi ≤ 1) ∧
      1 ≤ N ∧
      c ∈ Ioo (0 : ℝ) 1 ∧
      (∀ n, N ≤ n → evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n) ∈ cdfBoxSet I) ∧
      sSup ((fun x ↦ matrixInfNorm (Einv * dPsiApprox5 d x * E)) '' cdfBoxSet I) +
        5 * matrixPairMax E Einv * tailErr d (I 4).lo (I 0).hi < 1 ∧
      (∀ x ∈ cdfBoxSet I,
        ‖(extendMatrix5Equiv Einv E h2 h1 : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L
            dPsiOp d x ∘L
            ((extendMatrix5Equiv Einv E h2 h1).symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤ c) := by
  obtain ⟨h1, h2, hN, hsub, hlit, c, hc, hrep⟩ :=
    soundness_of_checkCert (checkCert_of_three_le_of_le_fifteen hd3 hd15)
  set N := certN d
  set E := (certWeight d).toMatrix
  set Einv := (certWeight d).toInvMatrix
  set I := zIterReal d N
  have hmem : ∀ n, N ≤ n → evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n) ∈ cdfBoxSet I :=
    gameCdf_mem_zIter_of_ge (by lia) hsub
  have hne : ((fun x ↦ matrixInfNorm (Einv * dPsiApprox5 d x * E)) '' cdfBoxSet I).Nonempty :=
    ⟨_, ⟨evenSeqOfCdf (gameCdf d N) (isIntCdf_gameCdf d N), hmem N le_rfl, rfl⟩⟩
  have hsup_le :
      sSup ((fun x ↦ matrixInfNorm (Einv * dPsiApprox5 d x * E)) '' cdfBoxSet I) ≤
        intervalMatrixInfNorm
          (intervalMatrixMul
            (intervalMatrixMul (realMatrixToInterval Einv)
              (dPsiApproxInterval d I (zIterReal_sub_Icc d N)))
            (realMatrixToInterval E)) := by
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    refine matrixInfNorm_le_intervalMatrixInfNorm fun i j ↦ mem_intervalMatrixMul
      (mem_intervalMatrixMul (fun _ _ ↦ (NumericalAnalysis.RealInterval.mem_singleton _ _).mpr rfl)
        (dPsiApprox5_mem_dPsiApproxInterval d (zIterReal_sub_Icc d N) hx))
      (fun _ _ ↦ (NumericalAnalysis.RealInterval.mem_singleton _ _).mpr rfl) i j
  refine ⟨I, E, Einv, h1, h2, N, c, zIterReal_sub_Icc d N, hN, hc, hmem, by linarith,
    fun x hx ↦ ?_⟩
  simpa [coe_extendMatrix5Equiv, coe_extendMatrix5Equiv_symm] using hrep x hx

/-- Uniform contraction of the conjugated Fréchet derivative on a convex trapping set for every
degree $3 \le d \le 15$: there exist $c_* \in (0, 1)$, an invertible bounded linear operator
$E : \ell_\infty(2\mathbb{Z}) \simeq_L \ell_\infty(2\mathbb{Z})$, a convex subset
$U \subseteq [0, 1]^{2\mathbb{Z}}$, and $N \ge 1$ such that $F_{2n} \in U$ for all $n \ge N$ and
$\|E \circ D\Psi|_x \circ E^{-1}\| \le c_*$ for all $x \in U$. -/
theorem prop_derivative {d : ℕ} (hd3 : 3 ≤ d) (hd15 : d ≤ 15) :
    ∃ (c : ℝ) (E : (ℤ →ᵇ ℝ) ≃L[ℝ] (ℤ →ᵇ ℝ)) (U : Set (ℤ →ᵇ ℝ)) (N : ℕ),
      c ∈ Ioo (0 : ℝ) 1 ∧
      1 ≤ N ∧
      Convex ℝ U ∧
      (∀ x ∈ U, ∀ k : ℤ, x k ∈ Icc (0 : ℝ) 1) ∧
      (∀ n, N ≤ n → evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n) ∈ U) ∧
      (∀ x ∈ U,
        ‖(E : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ)) ∘L dPsiOp d x ∘L
            (E.symm : (ℤ →ᵇ ℝ) →L[ℝ] (ℤ →ᵇ ℝ))‖ ≤ c) := by
  obtain ⟨I, E, Einv, h1, h2, N, c, _, hN, hc, hmem, _, hderiv⟩ :=
    cl_conjugation_existence hd3 hd15
  exact ⟨c, extendMatrix5Equiv Einv E h2 h1, cdfBoxSet I, N, hc, hN, convex_cdfBoxSet I,
    fun x hx ↦ ((mem_cdfBoxSet_iff I x).mp hx).2.1, hmem, hderiv⟩

/-- Uniform convergence of the even-grid game CDFs and weak convergence of their laws for every
degree $3 \le d \le 15$. -/
theorem tendsto_gameCdf_and_law_of_three_le_of_le_fifteen {d : ℕ}
    (hd3 : 3 ≤ d) (hd15 : d ≤ 15) :
    ∃ (F_lim : ℤ → ℝ) (hF_lim : IsEvenIntCdf F_lim),
      Tendsto (fun n ↦ evenSeqOfCdf (gameCdf d n) (isIntCdf_gameCdf d n)) atTop
        (𝓝 (evenSeqOfCdf F_lim hF_lim.isIntCdf)) ∧
      Tendsto (fun n ↦ probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)) atTop
        (𝓝 (probMeasureRealOfIntCdf F_lim hF_lim.isIntCdf)) := by
  obtain ⟨c, E, U, N, hc, _, hU, _, hmem, hderiv⟩ := prop_derivative hd3 hd15
  exact tendsto_gameCdf_and_law_of_contraction (by lia) hc E hU hmem hderiv

/-- Weak convergence of `probMeasureRealOfIntCdf (gameCdf d n) _` in `ProbabilityMeasure ℝ` for
every degree $3 \le d \le 15$. -/
theorem tendsto_probMeasureReal_gameCdf_of_three_le_of_le_fifteen {d : ℕ}
    (hd3 : 3 ≤ d) (hd15 : d ≤ 15) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦ probMeasureRealOfIntCdf (gameCdf d n) (isIntCdf_gameCdf d n)) atTop
        (𝓝 μ) := by
  obtain ⟨F_lim, hF_lim, _, hweak⟩ :=
    tendsto_gameCdf_and_law_of_three_le_of_le_fifteen hd3 hd15
  exact ⟨probMeasureRealOfIntCdf F_lim hF_lim.isIntCdf, hweak⟩

/-- Weak convergence of the pushforward game value laws `(cookieMeasure d).map (gameValue n)` in
`ProbabilityMeasure ℝ` for every degree $3 \le d \le 15$. -/
theorem tendsto_gameLaw_of_three_le_of_le_fifteen {d : ℕ} (hd3 : 3 ≤ d) (hd15 : d ≤ 15) :
    ∃ μ : ProbabilityMeasure ℝ,
      Tendsto (fun n ↦
        @Measure.toProbabilityMeasure ℝ _
          (Measure.map (fun ω : CookieSpace d ↦ (gameValue n ω : ℝ)) (cookieMeasure d))
          ((Measure.isProbabilityMeasure_map_iff
            ((Measurable.of_discrete (f := (Int.cast : ℤ → ℝ))).comp
              (measurable_gameValue n)).aemeasurable).mpr inferInstance))
        atTop (𝓝 μ) := by
  obtain ⟨c, E, U, N, hc, _, hU, _, hmem, hderiv⟩ := prop_derivative hd3 hd15
  exact tendsto_gameLaw_of_contraction (by lia) hc E hU hmem hderiv

end Papers.arxiv_2605_11539
