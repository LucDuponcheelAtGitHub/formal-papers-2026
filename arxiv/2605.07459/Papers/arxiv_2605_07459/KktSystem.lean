module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Alipasha
   Montaseri, Ali Shafiee, "On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty
   Sets", arXiv:2605.07459, https://arxiv.org/abs/2605.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07459.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas

/-!
# Appendix C.3: Polynomial KKT and Bellman System for $L_p$ Robust Markov Chains

This module formalizes Lemmas `lem:uncertainty_poly`, `lem:kkt_poly`, and `lem:unique_system` from
Appendix C.3 (`appendix/appendix_theorem3.tex`, lines 360–458) of `arXiv:2605.07459`:

* `LpUncertaintyPolyConstraints` and `lem_uncertainty_poly`:
  for any `p ≥ 1` and `δ ≥ 0`, `τ_s ∈ lpBallSet p succ pHat δ` iff there exist real auxiliary
  distance-bound variables `y_s` satisfying linear absolute-value bounds and `∑ y_{s, t}^p ≤ δ^p`.
* `AdversaryKktMultipliers`, `StateKktPolySystem`, and `lem_kkt_poly`:
  for `p > 1`, `pHat ∈ simplexOnSucc succ`, and `δ ≥ 0`, an adversary distribution `τ_s` maximizes
  `q ⬝ᵥ v` over `lpBallSet p succ pHat δ` iff `(τ_s, y_s, m)` satisfies the state KKT polynomial
  system (using linear equality `τ_s - pHat = 0` when `δ = 0`, and full KKT primal, dual,
  complementary-slackness, and Lagrangian stationarity equations when `δ > 0`).
* `CombinedSystemSigma` and `lem_unique_system`:
  for `p > 1` and `γ ∈ (0, 1)`, combining the Bellman equations with `StateKktPolySystem` across
  all states uniquely characterizes the optimal value vector `v*` and optimal adversary policies
  `τ*`.
-/

public section

universe u

namespace Papers.arxiv_2605_07459

open Finset Matrix PaperLib PaperLib.MarkovDecision

/-! ### Elementary Algebraic Convexity and Quadratic Remainder Helpers for $u^p$ and $|x|^p$ -/

private lemma pow_le_of_le_one {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) {n m : ℕ} (hnm : n ≤ m) :
    u ^ m ≤ u ^ n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, pow_succ]
    calc
      u ^ (n + k) * u ≤ u ^ (n + k) * 1 :=
        mul_le_mul_of_nonneg_left hu1 (pow_nonneg hu0 _)
      _ = u ^ (n + k) := mul_one _
      _ ≤ u ^ n := ih (Nat.le_add_right n k)

/-- First-order convexity inequality `a^p - b^p ≥ p b^{p-1} (a - b)` for `a, b ≥ 0`, `p ≥ 1`. -/
private lemma pow_sub_pow_ge_mul_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} (hp : 1 ≤ p) :
    (p : ℝ) * b ^ (p - 1) * (a - b) ≤ a ^ p - b ^ p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  induction k with
  | zero =>
    norm_num
  | succ m ih =>
    have hm1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
    have hprev := ih hm1
    have hdiff_nn : 0 ≤ a ^ (1 + m) - b ^ (1 + m) - ((1 + m : ℕ) : ℝ) * b ^ m * (a - b) := by
      have hsub : 1 + m - 1 = m := by omega
      rw [hsub] at hprev
      linarith
    have hsq_nn : 0 ≤ ((1 + m : ℕ) : ℝ) * b ^ m * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb m)) (sq_nonneg _)
    have hid :
        (a ^ (1 + (m + 1)) - b ^ (1 + (m + 1))) -
          ((1 + (m + 1) : ℕ) : ℝ) * b ^ (1 + m) * (a - b) =
        a * (a ^ (1 + m) - b ^ (1 + m) - ((1 + m : ℕ) : ℝ) * b ^ m * (a - b)) +
          ((1 + m : ℕ) : ℝ) * b ^ m * (a - b) ^ 2 := by
      have hp1 : 1 + (m + 1) = (1 + m) + 1 := by omega
      have hbm : b ^ (1 + m) = b ^ m * b := by rw [Nat.add_comm 1 m, pow_succ]
      rw [hp1, pow_succ a (1 + m), pow_succ b (1 + m), hbm]
      push_cast
      ring
    have hsum_nn : 0 ≤ a * (a ^ (1 + m) - b ^ (1 + m) - ((1 + m : ℕ) : ℝ) * b ^ m * (a - b)) +
        ((1 + m : ℕ) : ℝ) * b ^ m * (a - b) ^ 2 :=
      add_nonneg (mul_nonneg ha hdiff_nn) hsq_nn
    have hsub2 : 1 + (m + 1) - 1 = 1 + m := by omega
    rw [hsub2]
    linarith

/-- Derivative `p * sign(x) * |x|^{p - 1}` of `x ↦ |x|^p` for `p ≥ 2`. -/
private noncomputable def phiDeriv (p : ℕ) (x : ℝ) : ℝ :=
  (p : ℝ) * (if 0 ≤ x then 1 else -1) * |x| ^ (p - 1)

private lemma phiDeriv_mul_neg_self {p : ℕ} (hp : 1 ≤ p) (x : ℝ) :
    phiDeriv p x * (-x) = -(p : ℝ) * |x| ^ p := by
  unfold phiDeriv
  have hexp : (p - 1) + 1 = p := Nat.sub_add_cancel hp
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, abs_of_nonneg hx]
    calc
      (p : ℝ) * 1 * x ^ (p - 1) * (-x) = -(p : ℝ) * (x ^ (p - 1) * x) := by ring
      _ = -(p : ℝ) * x ^ ((p - 1) + 1) := by rw [← pow_succ]
      _ = -(p : ℝ) * x ^ p := by rw [hexp]
  · have hlt : x < 0 := not_le.mp hx
    rw [ite_eq_right hx, abs_of_neg hlt]
    calc
      (p : ℝ) * (-1) * (-x) ^ (p - 1) * (-x) = -(p : ℝ) * ((-x) ^ (p - 1) * (-x)) := by ring
      _ = -(p : ℝ) * (-x) ^ ((p - 1) + 1) := by rw [← pow_succ]
      _ = -(p : ℝ) * (-x) ^ p := by rw [hexp]

private def quadCoeff : ℕ → ℝ
  | 0 => 0
  | m + 1 => 2 * quadCoeff m + (m : ℝ) * (2 : ℝ) ^ m

private lemma quadCoeff_nonneg (m : ℕ) : 0 ≤ quadCoeff m := by
  induction m with
  | zero => simp [quadCoeff]
  | succ k ih =>
    simp only [quadCoeff]
    positivity

private lemma pow_add_remainder_le {m : ℕ} (hm : 1 ≤ m) {a s : ℝ} (ha : |a| ≤ 1) (hs : |s| ≤ 1) :
    |(a + s) ^ m - a ^ m - (m : ℝ) * a ^ (m - 1) * s| ≤ quadCoeff m * s ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero =>
    simp [quadCoeff]
  | succ r ih =>
    have hr1 : 1 ≤ 1 + r := Nat.le_add_right 1 r
    have hprev := ih hr1
    have hsub1 : 1 + r - 1 = r := by omega
    rw [hsub1] at hprev
    have hp1 : 1 + (r + 1) = (1 + r) + 1 := by omega
    have hsub2 : (1 + r) + 1 - 1 = 1 + r := by omega
    rw [hp1, hsub2]
    have hid :
        (a + s) ^ ((1 + r) + 1) - a ^ ((1 + r) + 1) -
          (((1 + r) + 1 : ℕ) : ℝ) * a ^ (1 + r) * s =
        (a + s) * ((a + s) ^ (1 + r) - a ^ (1 + r) - ((1 + r : ℕ) : ℝ) * a ^ r * s) +
          ((1 + r : ℕ) : ℝ) * a ^ r * s ^ 2 := by
      have har : a ^ (1 + r) = a ^ r * a := by rw [Nat.add_comm 1 r, pow_succ]
      rw [pow_succ (a + s) (1 + r), pow_succ a (1 + r), har]
      push_cast
      ring
    rw [hid]
    have has_le : |a + s| ≤ 2 := by
      have htri := abs_add_le a s
      linarith
    have har_r : |a ^ r| ≤ (2 : ℝ) ^ (1 + r) := by
      rw [abs_pow]
      calc
        |a| ^ r ≤ 1 ^ r := pow_le_pow_left₀ (abs_nonneg a) ha r
        _ = 1 := one_pow r
        _ ≤ (2 : ℝ) ^ (1 + r) := one_le_pow₀ (by norm_num)
    calc
      |(a + s) * ((a + s) ^ (1 + r) - a ^ (1 + r) - ((1 + r : ℕ) : ℝ) * a ^ r * s) +
          ((1 + r : ℕ) : ℝ) * a ^ r * s ^ 2|
        ≤ |(a + s) * ((a + s) ^ (1 + r) - a ^ (1 + r) - ((1 + r : ℕ) : ℝ) * a ^ r * s)| +
            |((1 + r : ℕ) : ℝ) * a ^ r * s ^ 2| := abs_add_le _ _
      _ = |a + s| * |(a + s) ^ (1 + r) - a ^ (1 + r) - ((1 + r : ℕ) : ℝ) * a ^ r * s| +
            ((1 + r : ℕ) : ℝ) * |a ^ r| * s ^ 2 := by
          congr 1
          · exact abs_mul ..
          · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (sq_nonneg s)]
      _ ≤ 2 * (quadCoeff (1 + r) * s ^ 2) +
            ((1 + r : ℕ) : ℝ) * (2 : ℝ) ^ (1 + r) * s ^ 2 := by
          refine add_le_add (mul_le_mul has_le hprev (abs_nonneg _) (by norm_num)) ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left har_r (Nat.cast_nonneg _)) (sq_nonneg s)
      _ = quadCoeff ((1 + r) + 1) * s ^ 2 := by
          simp only [quadCoeff]
          ring

private def quadBound (p : ℕ) : ℝ :=
  quadCoeff p + 1 + (p : ℝ)

private lemma quadBound_pos (p : ℕ) : 0 < quadBound p := by
  unfold quadBound
  have hq := quadCoeff_nonneg p
  positivity

/-- Uniform quadratic upper bound for `|x + t|^p` on `|x| ≤ 1, |t| ≤ 1` when `p ≥ 2`. -/
private lemma abs_add_pow_le_quadratic {p : ℕ} (hp : 2 ≤ p) {x t : ℝ}
    (hx_le : |x| ≤ 1) (ht_le : |t| ≤ 1) :
    |x + t| ^ p ≤ |x| ^ p + phiDeriv p x * t + quadBound p * t ^ 2 := by
  have hp1 : 1 ≤ p := by omega
  have hpm1 : 1 ≤ p - 1 := by omega
  have hqc_nn := quadCoeff_nonneg p
  by_cases hx : 0 ≤ x
  · by_cases hxt : 0 ≤ x + t
    · rw [abs_of_nonneg hxt, abs_of_nonneg hx]
      have hphi : phiDeriv p x = (p : ℝ) * x ^ (p - 1) := by
        unfold phiDeriv
        rw [ite_eq_left hx, abs_of_nonneg hx, mul_one]
      rw [hphi]
      have hrem := (le_abs_self _).trans (pow_add_remainder_le hp1 hx_le ht_le)
      unfold quadBound
      nlinarith [sq_nonneg t]
    · have hxt_lt : x + t < 0 := not_le.mp hxt
      have habs_x_le : |x| ≤ |t| := by
        rw [abs_of_nonneg hx, abs_of_neg (by linarith : t < 0)]; linarith
      have habs_xt_le : |x + t| ≤ |t| := by
        rw [abs_of_neg hxt_lt, abs_of_neg (by linarith : t < 0)]; linarith
      have h1 : |x + t| ^ p ≤ t ^ 2 := by
        calc
          |x + t| ^ p ≤ |t| ^ p := pow_le_pow_left₀ (abs_nonneg _) habs_xt_le p
          _ ≤ |t| ^ 2 := pow_le_of_le_one (abs_nonneg t) ht_le hp
          _ = t ^ 2 := sq_abs t
      have h2 : -(phiDeriv p x * t) ≤ (p : ℝ) * t ^ 2 := by
        calc
          -(phiDeriv p x * t) ≤ |phiDeriv p x * t| := neg_le_abs _
          _ = (p : ℝ) * |x| ^ (p - 1) * |t| := by
              unfold phiDeriv
              rw [ite_eq_left hx, mul_one, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                abs_pow, abs_abs]
          _ ≤ (p : ℝ) * |t| ^ 1 * |t| := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
                (abs_nonneg t)
              exact (pow_le_pow_left₀ (abs_nonneg x) habs_x_le (p - 1)).trans
                (pow_le_of_le_one (abs_nonneg t) ht_le hpm1)
          _ = (p : ℝ) * t ^ 2 := by rw [pow_one, mul_assoc, ← sq, sq_abs]
      have h3 : 0 ≤ |x| ^ p := pow_nonneg (abs_nonneg x) p
      unfold quadBound
      nlinarith [sq_nonneg t]
  · have hx_lt : x < 0 := not_le.mp hx
    by_cases hxt : 0 ≤ x + t
    · have habs_x_le : |x| ≤ |t| := by
        rw [abs_of_neg hx_lt, abs_of_nonneg (by linarith : 0 ≤ t)]; linarith
      have habs_xt_le : |x + t| ≤ |t| := by
        rw [abs_of_nonneg hxt, abs_of_nonneg (by linarith : 0 ≤ t)]; linarith
      have h1 : |x + t| ^ p ≤ t ^ 2 := by
        calc
          |x + t| ^ p ≤ |t| ^ p := pow_le_pow_left₀ (abs_nonneg _) habs_xt_le p
          _ ≤ |t| ^ 2 := pow_le_of_le_one (abs_nonneg t) ht_le hp
          _ = t ^ 2 := sq_abs t
      have h2 : -(phiDeriv p x * t) ≤ (p : ℝ) * t ^ 2 := by
        calc
          -(phiDeriv p x * t) ≤ |phiDeriv p x * t| := neg_le_abs _
          _ = (p : ℝ) * |x| ^ (p - 1) * |t| := by
              unfold phiDeriv
              rw [ite_eq_right hx, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                abs_neg, abs_one, mul_one, abs_pow, abs_abs]
          _ ≤ (p : ℝ) * |t| ^ 1 * |t| := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
                (abs_nonneg t)
              exact (pow_le_pow_left₀ (abs_nonneg x) habs_x_le (p - 1)).trans
                (pow_le_of_le_one (abs_nonneg t) ht_le hpm1)
          _ = (p : ℝ) * t ^ 2 := by rw [pow_one, mul_assoc, ← sq, sq_abs]
      have h3 : 0 ≤ |x| ^ p := pow_nonneg (abs_nonneg x) p
      unfold quadBound
      nlinarith [sq_nonneg t]
    · have hxt_lt : x + t < 0 := not_le.mp hxt
      have hneg_sum : -(x + t) = (-x) + (-t) := by ring
      rw [abs_of_neg hxt_lt, hneg_sum, abs_of_neg hx_lt]
      have hphi : phiDeriv p x * t = (p : ℝ) * (-x) ^ (p - 1) * (-t) := by
        unfold phiDeriv
        rw [ite_eq_right hx, abs_of_neg hx_lt]
        ring
      rw [hphi]
      have hrem := (le_abs_self _).trans
        (pow_add_remainder_le (a := -x) (s := -t) hp1 (by rwa [abs_neg]) (by rwa [abs_neg]))
      rw [neg_sq] at hrem
      unfold quadBound
      nlinarith [sq_nonneg t]

/-! ### Lemma `lem:uncertainty_poly` (`appendix_theorem3.tex`, lines 362–382) -/

/-- Polynomial constraints expressing `τ_s ∈ lpBallSet p succ pHat δ` via real auxiliary
variables `y_s` (`appendix_theorem3.tex`, lines 369–380). -/
@[expose]
def LpUncertaintyPolyConstraints {S : Type u} (p : ℕ) (succ : Finset S)
    (pHat : S → ℝ) (δ : ℝ) (τ_s y_s : S → ℝ) : Prop :=
  (∑ t ∈ succ, τ_s t) - 1 = 0 ∧
    (∀ t, t ∉ succ → τ_s t = 0) ∧
    (∀ t, -τ_s t ≤ 0) ∧
    (∀ t, τ_s t - pHat t - y_s t ≤ 0) ∧
    (∀ t, pHat t - τ_s t - y_s t ≤ 0) ∧
    (∑ t ∈ succ, y_s t ^ p) - δ ^ p ≤ 0

/-- Explicit conjunction equivalence for `LpUncertaintyPolyConstraints`. -/
theorem lpUncertaintyPolyConstraints_iff {S : Type u} (p : ℕ) (succ : Finset S)
    (pHat : S → ℝ) (δ : ℝ) (τ_s y_s : S → ℝ) :
    LpUncertaintyPolyConstraints p succ pHat δ τ_s y_s ↔
      (∑ t ∈ succ, τ_s t) - 1 = 0 ∧
        (∀ t, t ∉ succ → τ_s t = 0) ∧
        (∀ t, -τ_s t ≤ 0) ∧
        (∀ t, τ_s t - pHat t - y_s t ≤ 0) ∧
        (∀ t, pHat t - τ_s t - y_s t ≤ 0) ∧
        (∑ t ∈ succ, y_s t ^ p) - δ ^ p ≤ 0 :=
  Iff.rfl

/-- **Lemma (`lem:uncertainty_poly`)** (`appendix_theorem3.tex`, lines 362–382):
for any `p ≥ 1` and `δ ≥ 0`, `τ_s` belongs to the $L_p$ uncertainty set `lpBallSet p succ pHat δ`
if and only if there exist real auxiliary variables `y_s` satisfying the polynomial system
`LpUncertaintyPolyConstraints p succ pHat δ τ_s y_s`. -/
theorem lem_uncertainty_poly {S : Type u} [Fintype S] {p : ℕ} (hp : 1 ≤ p)
    (succ : Finset S) (pHat : S → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (τ_s : S → ℝ) :
    τ_s ∈ lpBallSet p succ pHat δ ↔
      ∃ y_s : S → ℝ, LpUncertaintyPolyConstraints p succ pHat δ τ_s y_s := by
  rw [mem_lpBallSet_iff_sum_pow_le hp hδ]
  constructor
  · rintro ⟨hsimp, hsum_le⟩
    refine ⟨fun t ↦ |τ_s t - pHat t|, ?_, hsimp.2, ?_, ?_, ?_, ?_⟩
    · linarith [mem_simplexOnSucc_sum hsimp]
    · intro t; linarith [hsimp.1.1 t]
    · intro t; linarith [le_abs_self (τ_s t - pHat t)]
    · intro t
      have hneg : pHat t - τ_s t ≤ |τ_s t - pHat t| := by
        simpa only [neg_sub] using neg_le_abs (τ_s t - pHat t)
      linarith
    · linarith
  · rintro ⟨y_s, hsum1, hsupp, hnn, hup, hlo, hlp⟩
    have hprob : IsProbDist τ_s := by
      refine ⟨fun t ↦ by linarith [hnn t], ?_⟩
      rw [← sum_subset (subset_univ succ) fun t _ ht ↦ hsupp t ht]
      linarith
    refine ⟨⟨hprob, hsupp⟩, ?_⟩
    have habs_le : ∀ t ∈ succ, |τ_s t - pHat t| ≤ y_s t := fun t _ ↦
      abs_le.mpr ⟨by linarith [hlo t], by linarith [hup t]⟩
    have hpow_le : ∑ t ∈ succ, |τ_s t - pHat t| ^ p ≤ ∑ t ∈ succ, y_s t ^ p :=
      sum_le_sum fun t ht ↦ pow_le_pow_left₀ (abs_nonneg _) (habs_le t ht) p
    linarith

/-! ### Lemma `lem:kkt_poly` (`appendix_theorem3.tex`, lines 386–429) -/

/-- KKT dual variables `(μ_nn, μ_up, μ_lo, μ_lp, ν)` for the adversary's inner maximization
problem at a single state (`appendix_theorem3.tex`, lines 394–407, 424–428). -/
@[ext]
structure AdversaryKktMultipliers (S : Type u) where
  /-- Nonnegative multipliers for `-τ_{s, t} ≤ 0`. -/
  muNn : S → ℝ
  /-- Nonnegative multipliers for `τ_{s, t} - pHat_{s, t} - y_{s, t} ≤ 0`. -/
  muUp : S → ℝ
  /-- Nonnegative multipliers for `pHat_{s, t} - τ_{s, t} - y_{s, t} ≤ 0`. -/
  muLo : S → ℝ
  /-- Nonnegative multiplier for `(∑_{t ∈ succ} y_{s, t}^p) - δ_s^p ≤ 0`. -/
  muLp : ℝ
  /-- Multiplier for `(∑_{t ∈ succ} τ_{s, t}) - 1 = 0`. -/
  nu : ℝ

/-- Polynomial system characterizing an adversary-optimal transition distribution `τ_s` at a
single state (`appendix_theorem3.tex`, lines 394–429):
* When `δ = 0` (Case 2), linear equality `∀ t, τ_s t - pHat t = 0` (`appendix_theorem3.tex:422`).
* When `δ ≠ 0` (Case 1, `δ > 0`), primal feasibility, dual nonnegativity, complementary slackness,
  and Lagrangian stationarity over `succ`. -/
@[expose]
def StateKktPolySystem {S : Type u} (p : ℕ) (succ : Finset S)
    (pHat : S → ℝ) (δ : ℝ) (v τ_s y_s : S → ℝ) (m : AdversaryKktMultipliers S) : Prop :=
  if δ = 0 then
    ∀ t, τ_s t - pHat t = 0
  else
    LpUncertaintyPolyConstraints p succ pHat δ τ_s y_s ∧
      (∀ t ∈ succ, -m.muNn t ≤ 0 ∧ -m.muUp t ≤ 0 ∧ -m.muLo t ≤ 0) ∧
      -m.muLp ≤ 0 ∧
      (∀ t ∈ succ, m.muNn t * (-τ_s t) = 0) ∧
      (∀ t ∈ succ, m.muUp t * (τ_s t - pHat t - y_s t) = 0) ∧
      (∀ t ∈ succ, m.muLo t * (pHat t - τ_s t - y_s t) = 0) ∧
      m.muLp * ((∑ t ∈ succ, y_s t ^ p) - δ ^ p) = 0 ∧
      (∀ t ∈ succ, -v t - m.muNn t + m.muUp t - m.muLo t + m.nu = 0) ∧
      (∀ t ∈ succ, -m.muUp t - m.muLo t + m.muLp * (p : ℝ) * y_s t ^ (p - 1) = 0)

/-- Zero-radius (`δ = 0`) specialization of `StateKktPolySystem`. -/
theorem stateKktPolySystem_of_eq_zero {S : Type u} (p : ℕ) (succ : Finset S)
    (pHat : S → ℝ) {δ : ℝ} (hδ : δ = 0) (v τ_s y_s : S → ℝ)
    (m : AdversaryKktMultipliers S) :
    StateKktPolySystem p succ pHat δ v τ_s y_s m ↔ ∀ t, τ_s t - pHat t = 0 := by
  simp [StateKktPolySystem, hδ]

/-- Positive-radius (`δ ≠ 0`) specialization of `StateKktPolySystem`. -/
theorem stateKktPolySystem_of_ne_zero {S : Type u} (p : ℕ) (succ : Finset S)
    (pHat : S → ℝ) {δ : ℝ} (hδ : δ ≠ 0) (v τ_s y_s : S → ℝ)
    (m : AdversaryKktMultipliers S) :
    StateKktPolySystem p succ pHat δ v τ_s y_s m ↔
      LpUncertaintyPolyConstraints p succ pHat δ τ_s y_s ∧
        (∀ t ∈ succ, -m.muNn t ≤ 0 ∧ -m.muUp t ≤ 0 ∧ -m.muLo t ≤ 0) ∧
        -m.muLp ≤ 0 ∧
        (∀ t ∈ succ, m.muNn t * (-τ_s t) = 0) ∧
        (∀ t ∈ succ, m.muUp t * (τ_s t - pHat t - y_s t) = 0) ∧
        (∀ t ∈ succ, m.muLo t * (pHat t - τ_s t - y_s t) = 0) ∧
        m.muLp * ((∑ t ∈ succ, y_s t ^ p) - δ ^ p) = 0 ∧
        (∀ t ∈ succ, -v t - m.muNn t + m.muUp t - m.muLo t + m.nu = 0) ∧
        (∀ t ∈ succ, -m.muUp t - m.muLo t + m.muLp * (p : ℝ) * y_s t ^ (p - 1) = 0) := by
  simp [StateKktPolySystem, hδ]

private lemma dotProduct_eq_sum_succ {S : Type u} [Fintype S] {succ : Finset S} {q : S → ℝ}
    (hq : ∀ t, t ∉ succ → q t = 0) (v : S → ℝ) :
    q ⬝ᵥ v = ∑ t ∈ succ, q t * v t := by
  change ∑ t : S, q t * v t = _
  exact (sum_subset (subset_univ succ) fun t _ ht ↦ by rw [hq t ht, zero_mul]).symm

/-- **Lemma (`lem:kkt_poly`)** (`appendix_theorem3.tex`, lines 386–429):
for any integer `p > 1`, nominal distribution `pHat ∈ simplexOnSucc succ`, radius `δ ≥ 0`, and
value vector `v : S → ℝ`, a distribution `τ_s` belongs to `lpBallSet p succ pHat δ` and maximizes
`q ⬝ᵥ v` over `q ∈ lpBallSet p succ pHat δ` if and only if there exist real auxiliary variables
`y_s` and KKT multipliers `m` satisfying `StateKktPolySystem p succ pHat δ v τ_s y_s m`. -/
theorem lem_kkt_poly {S : Type u} [Fintype S] {p : ℕ} (hp : 1 < p)
    {succ : Finset S} {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) (v τ_s : S → ℝ) :
    (τ_s ∈ lpBallSet p succ pHat δ ∧ ∀ q ∈ lpBallSet p succ pHat δ, q ⬝ᵥ v ≤ τ_s ⬝ᵥ v) ↔
      ∃ (y_s : S → ℝ) (m : AdversaryKktMultipliers S),
        StateKktPolySystem p succ pHat δ v τ_s y_s m := by
  classical
  have hp1 : 1 ≤ p := hp.le
  have hp2 : 2 ≤ p := hp
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · -- Case 2 (`δ = 0`, `appendix_theorem3.tex`, line 422)
    simp only [StateKktPolySystem, eq_self, ↓reduceIte]
    have hmem0 : ∀ q : S → ℝ, q ∈ lpBallSet p succ pHat 0 ↔ q = pHat := by
      intro q
      rw [mem_lpBallSet_iff_sum_pow_le hp1 le_rfl, zero_pow (by omega)]
      constructor
      · rintro ⟨hq_simp, hsum0⟩
        ext t
        by_cases ht : t ∈ succ
        · have ht0 := (sum_eq_zero_iff_of_nonneg fun u _ ↦ pow_nonneg (abs_nonneg _) p).mp
            (le_antisymm hsum0 (sum_nonneg fun u _ ↦ pow_nonneg (abs_nonneg _) p)) t ht
          exact sub_eq_zero.mp (abs_eq_zero.mp (eq_zero_of_pow_eq_zero ht0))
        · rw [hq_simp.2 t ht, hpHat.2 t ht]
      · rintro rfl
        refine ⟨hpHat, le_of_eq ?_⟩
        exact sum_eq_zero fun t _ ↦ by rw [sub_self, abs_zero, zero_pow (by omega : p ≠ 0)]
    constructor
    · rintro ⟨hτ_mem, -⟩
      have hτ_eq := (hmem0 τ_s).mp hτ_mem
      exact ⟨0, ⟨0, 0, 0, 0, 0⟩, fun t ↦ by rw [hτ_eq, sub_self]⟩
    · rintro ⟨_, _, heq⟩
      have hτ_eq : τ_s = pHat := funext fun t ↦ sub_eq_zero.mp (heq t)
      refine ⟨(hmem0 τ_s).mpr hτ_eq, fun q hq ↦ ?_⟩
      rw [(hmem0 q).mp hq, hτ_eq]
  · -- Case 1 (`δ > 0`, `appendix_theorem3.tex`, lines 412–421, 424–429)
    simp only [StateKktPolySystem, hδ_pos.ne', ↓reduceIte]
    constructor
    · -- Necessity of KKT conditions under Slater's point `(pHat, 0)`
      rintro ⟨hτ_mem, hτ_max⟩
      rw [mem_lpBallSet_iff_sum_pow_le hp1 hδ_pos.le] at hτ_mem
      obtain ⟨hτ_simp, hτ_sum_le⟩ := hτ_mem
      let y_s : S → ℝ := fun t ↦ |τ_s t - pHat t|
      have hprim : LpUncertaintyPolyConstraints p succ pHat δ τ_s y_s := by
        refine ⟨by linarith [mem_simplexOnSucc_sum hτ_simp], hτ_simp.2,
          fun t ↦ by linarith [hτ_simp.1.1 t],
          fun t ↦ by dsimp only [y_s]; linarith [le_abs_self (τ_s t - pHat t)],
          fun t ↦ ?_, by dsimp only [y_s]; linarith⟩
        dsimp only [y_s]
        have hneg : pHat t - τ_s t ≤ |τ_s t - pHat t| := by
          simpa only [neg_sub] using neg_le_abs (τ_s t - pHat t)
        linarith
      have hτ_sum1 : ∑ t ∈ succ, τ_s t = 1 := mem_simplexOnSucc_sum hτ_simp
      have hpHat_sum1 : ∑ t ∈ succ, pHat t = 1 := mem_simplexOnSucc_sum hpHat
      rcases lt_or_eq_of_le hτ_sum_le with hstrict | hactive
      · -- Subcase 1a: inactive $L_p$ ball (`∑_{t ∈ succ} y_s^p < δ^p`)
        have hex_pos : ∃ t₀ ∈ succ, 0 < τ_s t₀ := by
          by_contra hall
          push Not at hall
          have h0 : ∑ t ∈ succ, τ_s t = 0 :=
            sum_eq_zero fun t ht ↦ le_antisymm (hall t ht) (hτ_simp.1.1 t)
          linarith
        obtain ⟨t₀, ht₀_in, ht₀_pos⟩ := hex_pos
        have hv_dom : ∀ t₀' ∈ succ, 0 < τ_s t₀' → ∀ t₁ ∈ succ, v t₁ ≤ v t₀' := by
          intro t₀' ht₀'_in ht₀'_pos t₁ ht₁_in
          by_cases heq_t : t₁ = t₀'
          · rw [heq_t]
          · by_contra hlt_v
            push Not at hlt_v
            set gap : ℝ := δ ^ p - ∑ t ∈ succ, |τ_s t - pHat t| ^ p
            have hgap_pos : 0 < gap := sub_pos.mpr hstrict
            set B : ℝ := quadBound p + (p : ℝ)
            have hB_pos : 0 < B := by dsimp only [B]; linarith [quadBound_pos p]
            set ε : ℝ := min (min (τ_s t₀' / 2) (1 / 2)) (gap / (4 * B))
            have hε_pos : 0 < ε := by dsimp only [ε]; positivity
            have hε_le_τ : ε ≤ τ_s t₀' / 2 := (min_le_left _ _).trans (min_le_left _ _)
            have hε_le_half : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
            have hε_le_gap : ε ≤ gap / (4 * B) := min_le_right _ _
            let q : S → ℝ := fun t ↦
              if t = t₀' then τ_s t₀' - ε else if t = t₁ then τ_s t₁ + ε else τ_s t
            have hq_simp : q ∈ simplexOnSucc succ := by
              refine ⟨⟨fun t ↦ ?_, ?_⟩, fun t ht ↦ ?_⟩
              · dsimp only [q]
                split_ifs with h01 h11
                · linarith
                · linarith [hτ_simp.1.1 t₁]
                · exact hτ_simp.1.1 t
              · have hq_sum : ∑ t : S, q t = ∑ t : S, τ_s t := by
                  have hsub_s : ({t₀', t₁} : Finset S) ⊆ univ := subset_univ _
                  rw [← sum_sdiff hsub_s, ← sum_sdiff hsub_s]
                  have hsdiff_eq : ∑ t ∈ univ \ {t₀', t₁}, q t = ∑ t ∈ univ \ {t₀', t₁}, τ_s t := by
                    refine sum_congr rfl fun t ht ↦ ?_
                    simp only [mem_sdiff, mem_singleton, mem_insert, not_or] at ht
                    dsimp only [q]
                    rw [ite_eq_right ht.2.1, ite_eq_right ht.2.2]
                  rw [hsdiff_eq, sum_pair (Ne.symm heq_t), sum_pair (Ne.symm heq_t)]
                  dsimp only [q]
                  rw [ite_eq_left rfl, ite_eq_right heq_t, ite_eq_left rfl]
                  ring
                rw [hq_sum, hτ_simp.1.2]
              · have hne0 : t ≠ t₀' := fun h ↦ ht (h ▸ ht₀'_in)
                have hne1 : t ≠ t₁ := fun h ↦ ht (h ▸ ht₁_in)
                dsimp only [q]
                rw [ite_eq_right hne0, ite_eq_right hne1, hτ_simp.2 t ht]
            have hpert_le : ∀ t ∈ succ, |q t - pHat t| ^ p - |τ_s t - pHat t| ^ p ≤
                (if t = t₀' ∨ t = t₁ then ε * B else 0) := by
              intro t _
              dsimp only [q]
              have hx_le1 : |τ_s t - pHat t| ≤ 1 := by
                rw [abs_le]
                have hτ_le1 : τ_s t ≤ 1 := by
                  have := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr (mem_univ t))
                    fun u _ _ ↦ hτ_simp.1.1 u
                  simpa [hτ_simp.1.2] using this
                have hp_le1 : pHat t ≤ 1 := by
                  have := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr (mem_univ t))
                    fun u _ _ ↦ hpHat.1.1 u
                  simpa [hpHat.1.2] using this
                exact ⟨by linarith [hτ_simp.1.1 t], by linarith [hpHat.1.1 t]⟩
              have hphi_bound : ∀ s_step : ℝ, |s_step| = ε →
                  |(τ_s t - pHat t) + s_step| ^ p - |τ_s t - pHat t| ^ p ≤ ε * B := by
                intro s_step hs_abs
                have hs_le1 : |s_step| ≤ 1 := by linarith
                have hq_b := abs_add_pow_le_quadratic hp2 hx_le1 hs_le1
                have hphi_le : phiDeriv p (τ_s t - pHat t) * s_step ≤ (p : ℝ) * ε := by
                  calc
                    phiDeriv p (τ_s t - pHat t) * s_step
                      ≤ |phiDeriv p (τ_s t - pHat t) * s_step| := le_abs_self _
                    _ = (p : ℝ) * |τ_s t - pHat t| ^ (p - 1) * ε := by
                        unfold phiDeriv
                        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hs_abs,
                          abs_pow, abs_abs]
                        split_ifs <;> simp
                    _ ≤ (p : ℝ) * 1 ^ (p - 1) * ε := by
                        refine mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left
                            (pow_le_pow_left₀ (abs_nonneg _) hx_le1 (p - 1))
                            (Nat.cast_nonneg _)) hε_pos.le
                    _ = (p : ℝ) * ε := by rw [one_pow, mul_one]
                have hsq_le : s_step ^ 2 ≤ ε := by
                  calc
                    s_step ^ 2 = |s_step| * |s_step| := by rw [← sq, sq_abs]
                    _ = ε * ε := by rw [hs_abs]
                    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
                    _ = ε := mul_one ε
                have hqb_le : quadBound p * s_step ^ 2 ≤ quadBound p * ε :=
                  mul_le_mul_of_nonneg_left hsq_le (quadBound_pos p).le
                dsimp only [B]
                linarith
              by_cases h0 : t = t₀'
              · rw [ite_eq_left h0, ite_eq_left (Or.inl h0)]
                have heq_sub : τ_s t₀' - ε - pHat t₀' = (τ_s t₀' - pHat t₀') + (-ε) := by ring
                rw [h0] at hphi_bound ⊢
                rw [heq_sub]
                exact hphi_bound (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
              · rw [ite_eq_right h0]
                by_cases h1 : t = t₁
                · rw [ite_eq_left h1, ite_eq_left (Or.inr h1)]
                  have heq_sub : τ_s t₁ + ε - pHat t₁ = (τ_s t₁ - pHat t₁) + ε := by ring
                  rw [h1] at hphi_bound ⊢
                  rw [heq_sub]
                  exact hphi_bound ε (abs_of_pos hε_pos)
                · rw [ite_eq_right h1, ite_eq_right (not_or.mpr ⟨h0, h1⟩), sub_self]
            have hq_ball : q ∈ lpBallSet p succ pHat δ := by
              rw [mem_lpBallSet_iff_sum_pow_le hp1 hδ_pos.le]
              refine ⟨hq_simp, ?_⟩
              have hsum_diff :
                  (∑ t ∈ succ, |q t - pHat t| ^ p) - (∑ t ∈ succ, |τ_s t - pHat t| ^ p) ≤
                    2 * (ε * B) := by
                rw [← sum_sub_distrib]
                calc
                  ∑ t ∈ succ, (|q t - pHat t| ^ p - |τ_s t - pHat t| ^ p)
                    ≤ ∑ t ∈ succ, (if t = t₀' ∨ t = t₁ then ε * B else 0) :=
                      sum_le_sum hpert_le
                  _ = ((succ.filter fun t ↦ t = t₀' ∨ t = t₁).card : ℝ) * (ε * B) := by
                      rw [← sum_filter, sum_const, nsmul_eq_mul]
                  _ ≤ 2 * (ε * B) := by
                      have hsub_pair :
                          (succ.filter fun t ↦ t = t₀' ∨ t = t₁) ⊆ {t₀', t₁} := by
                        intro t ht
                        rcases (mem_filter.mp ht).2 with rfl | rfl <;> simp
                      have hcard : ((succ.filter fun t ↦ t = t₀' ∨ t = t₁).card : ℝ) ≤ 2 := by
                        exact_mod_cast (card_le_card hsub_pair).trans (card_insert_le t₀' {t₁})
                      exact mul_le_mul_of_nonneg_right hcard (by positivity)
              have h2εB : 2 * (ε * B) ≤ gap / 2 := by
                have := (mul_le_mul_of_nonneg_right hε_le_gap hB_pos.le)
                have hcancel : gap / (4 * B) * B = gap / 4 := by
                  field_simp [hB_pos.ne']
                rw [hcancel] at this
                linarith
              dsimp only [gap] at h2εB
              linarith
            have hq_dot : q ⬝ᵥ v = τ_s ⬝ᵥ v + ε * (v t₁ - v t₀') := by
              change ∑ t : S, q t * v t = (∑ t : S, τ_s t * v t) + ε * (v t₁ - v t₀')
              have hsub_s : ({t₀', t₁} : Finset S) ⊆ univ := subset_univ _
              rw [← sum_sdiff hsub_s, ← sum_sdiff hsub_s]
              have hsdiff_eq :
                  ∑ t ∈ univ \ {t₀', t₁}, q t * v t = ∑ t ∈ univ \ {t₀', t₁}, τ_s t * v t := by
                refine sum_congr rfl fun t ht ↦ ?_
                simp only [mem_sdiff, mem_singleton, mem_insert, not_or] at ht
                dsimp only [q]
                rw [ite_eq_right ht.2.1, ite_eq_right ht.2.2]
              rw [hsdiff_eq, sum_pair (Ne.symm heq_t), sum_pair (Ne.symm heq_t)]
              dsimp only [q]
              rw [ite_eq_left rfl, ite_eq_right heq_t, ite_eq_left rfl]
              ring
            have hmax_le := hτ_max q hq_ball
            rw [hq_dot] at hmax_le
            have hpos_gain : 0 < ε * (v t₁ - v t₀') := mul_pos hε_pos (sub_pos.mpr hlt_v)
            linarith
        let m : AdversaryKktMultipliers S :=
          { muNn := fun t ↦ if t ∈ succ then v t₀ - v t else 0
            muUp := 0
            muLo := 0
            muLp := 0
            nu := v t₀ }
        refine ⟨y_s, m, hprim, ?_, by simp [m], ?_, ?_, ?_, by simp [m], ?_, ?_⟩
        · intro t ht
          dsimp only [m, Pi.zero_apply]
          rw [ite_eq_left ht]
          exact ⟨by linarith [hv_dom t₀ ht₀_in ht₀_pos t ht], by norm_num, by norm_num⟩
        · intro t ht
          dsimp only [m]
          rw [ite_eq_left ht]
          rcases eq_or_lt_of_le (hτ_simp.1.1 t) with hτ0 | hτ_pos
          · rw [← hτ0, neg_zero, mul_zero]
          · have hge := hv_dom t ht hτ_pos t₀ ht₀_in
            have hle := hv_dom t₀ ht₀_in ht₀_pos t ht
            have heq_v : v t₀ - v t = 0 := by linarith
            rw [heq_v, zero_mul]
        · intro t _; simp [m]
        · intro t _; simp [m]
        · intro t ht
          dsimp only [m, Pi.zero_apply]
          rw [ite_eq_left ht]
          ring
        · intro t _; simp [m]
      · -- Subcase 1b: active $L_p$ sphere (`∑_{t ∈ succ} y_s^p = δ^p`), via Farkas' lemma
        let κ := {t : S // t ∈ succ}
        let ι := Unit ⊕ Bool ⊕ κ ⊕ Unit
        let A : Matrix ι κ ℝ := Matrix.of fun r t ↦
          match r with
          | .inl () => -v t.1
          | .inr (.inl true) => 1
          | .inr (.inl false) => -1
          | .inr (.inr (.inl u)) => if u = t then (if τ_s t.1 = 0 then -1 else 0) else 0
          | .inr (.inr (.inr ())) => phiDeriv p (τ_s t.1 - pHat t.1)
        let b : ι → ℝ := fun r ↦
          match r with
          | .inl () => -1
          | .inr _ => 0
        have hinfeas : ¬∃ d : κ → ℝ, A *ᵥ d ≤ b := by
          rintro ⟨d, hd⟩
          have hd_obj : 1 ≤ ∑ t : κ, v t.1 * d t := by
            have h0 := hd (.inl ())
            change (∑ t : κ, (-v t.1) * d t) ≤ -1 at h0
            have hneg : ∑ t : κ, (-v t.1) * d t = -(∑ t : κ, v t.1 * d t) := by
              simp_rw [neg_mul, sum_neg_distrib]
            linarith
          have hd_sum_le : ∑ t : κ, d t ≤ 0 := by
            have h1 := hd (.inr (.inl true))
            simpa [A, b, mulVec, dotProduct] using h1
          have hd_sum_ge : 0 ≤ ∑ t : κ, d t := by
            have h2 := hd (.inr (.inl false))
            change (∑ t : κ, (-1 : ℝ) * d t) ≤ 0 at h2
            have hneg : ∑ t : κ, (-1 : ℝ) * d t = -(∑ t : κ, d t) := by
              simp_rw [neg_one_mul, sum_neg_distrib]
            linarith
          have hd_sum0 : ∑ t : κ, d t = 0 := le_antisymm hd_sum_le hd_sum_ge
          have hd_nn : ∀ t : κ, τ_s t.1 = 0 → 0 ≤ d t := by
            intro t ht0
            have hrow := hd (.inr (.inr (.inl t)))
            change (∑ v_k : κ,
              (if t = v_k then (if τ_s v_k.1 = 0 then (-1 : ℝ) else 0) else 0) * d v_k) ≤ 0
              at hrow
            simp only [ite_mul, zero_mul, sum_ite_eq univ t, mem_univ, ↓reduceIte, ht0] at hrow
            linarith
          have hd_lp : ∑ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * d t ≤ 0 := by
            simpa [A, b, mulVec, dotProduct] using hd (.inr (.inr (.inr ())))
          -- Mix `d` with Slater direction `sDir t = pHat t - τ_s t`
          let sDir : κ → ℝ := fun t ↦ pHat t.1 - τ_s t.1
          have hs_sum0 : ∑ t : κ, sDir t = 0 := by
            dsimp only [sDir]
            rw [sum_sub_distrib, sum_coe_sort succ pHat, sum_coe_sort succ τ_s,
              hpHat_sum1, hτ_sum1, sub_self]
          have hs_lp : ∑ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * sDir t =
              -(p : ℝ) * δ ^ p := by
            have hterm : ∀ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * sDir t =
                -(p : ℝ) * |τ_s t.1 - pHat t.1| ^ p := by
              intro t
              have hneg : sDir t = -(τ_s t.1 - pHat t.1) := by dsimp only [sDir]; ring
              rw [hneg, phiDeriv_mul_neg_self hp1]
            simp_rw [hterm, ← mul_sum]
            rw [sum_coe_sort succ (fun t ↦ |τ_s t - pHat t| ^ p), hactive]
          set Vs : ℝ := |∑ t : κ, v t.1 * sDir t|
          set θ : ℝ := 1 / (2 * (Vs + 1))
          have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
          let d' : κ → ℝ := fun t ↦ d t + θ * sDir t
          have hd'_sum0 : ∑ t : κ, d' t = 0 := by
            dsimp only [d']
            rw [sum_add_distrib, ← mul_sum, hd_sum0, hs_sum0, mul_zero, add_zero]
          have hd'_nn : ∀ t : κ, τ_s t.1 = 0 → 0 ≤ d' t := by
            intro t ht0
            dsimp only [d', sDir]
            rw [ht0, sub_zero]
            exact add_nonneg (hd_nn t ht0) (mul_nonneg hθ_pos.le (hpHat.1.1 t.1))
          have hd'_obj : 1 / 2 ≤ ∑ t : κ, v t.1 * d' t := by
            have hexp : ∑ t : κ, v t.1 * d' t =
                (∑ t : κ, v t.1 * d t) + θ * (∑ t : κ, v t.1 * sDir t) := by
              dsimp only [d']
              simp_rw [mul_add, sum_add_distrib]
              congr 1
              rw [mul_sum]
              exact sum_congr rfl fun t _ ↦ by ring
            have hθVs : θ * Vs ≤ 1 / 2 := by
              dsimp only [θ]
              rw [one_div_mul_eq_div]
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith [abs_nonneg (∑ t : κ, v t.1 * sDir t)]
            have hge_neg : -(θ * Vs) ≤ θ * (∑ t : κ, v t.1 * sDir t) := by
              have := neg_le_abs (∑ t : κ, v t.1 * sDir t)
              have hm := mul_le_mul_of_nonneg_left this hθ_pos.le
              dsimp only [Vs]
              linarith
            linarith
          have hd'_lp : ∑ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * d' t ≤
              -(θ * (p : ℝ) * δ ^ p) := by
            have hexp : ∑ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * d' t =
                (∑ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * d t) +
                  θ * (∑ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * sDir t) := by
              dsimp only [d']
              simp_rw [mul_add, sum_add_distrib]
              congr 1
              rw [mul_sum]
              exact sum_congr rfl fun t _ ↦ by ring
            rw [hexp, hs_lp]
            linarith
          -- Extend `d'` by `0` outside `succ` and take a small step `ε > 0`
          let D : S → ℝ := fun t ↦ if ht : t ∈ succ then d' ⟨t, ht⟩ else 0
          set M_D : ℝ := 1 + ∑ t ∈ succ, |D t|
          have hMD_pos : 0 < M_D := by
            dsimp only [M_D]
            have : 0 ≤ ∑ t ∈ succ, |D t| := sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith
          have hD_le_MD : ∀ t ∈ succ, |D t| ≤ M_D := by
            intro t ht
            have hle := single_le_sum (fun u _ ↦ abs_nonneg (D u)) ht
            dsimp only [M_D]; linarith
          let posSupp := succ.filter fun t ↦ 0 < τ_s t
          have hposSupp_ne : posSupp.Nonempty := by
            by_contra hemp
            rw [not_nonempty_iff_eq_empty] at hemp
            have h0 : ∑ t ∈ succ, τ_s t = 0 := by
              refine sum_eq_zero fun t ht ↦ ?_
              have hnot : ¬(0 < τ_s t) := fun hpos ↦ by
                have : t ∈ posSupp := mem_filter.mpr ⟨ht, hpos⟩
                rw [hemp] at this; exact notMem_empty t this
              exact le_antisymm (not_lt.mp hnot) (hτ_simp.1.1 t)
            linarith
          set τ_min : ℝ := posSupp.inf' hposSupp_ne τ_s
          have hτ_min_pos : 0 < τ_min :=
            (lt_inf'_iff hposSupp_ne).mpr fun t ht ↦ (mem_filter.mp ht).2
          set Q_D : ℝ := 1 + quadBound p * ∑ t ∈ succ, (D t) ^ 2
          have hQD_pos : 0 < Q_D := by
            dsimp only [Q_D]
            have : 0 ≤ quadBound p * ∑ t ∈ succ, (D t) ^ 2 :=
              mul_nonneg (quadBound_pos p).le (sum_nonneg fun _ _ ↦ sq_nonneg _)
            linarith
          set slope : ℝ := θ * (p : ℝ) * δ ^ p
          have hslope_pos : 0 < slope := by dsimp only [slope]; positivity
          set ε : ℝ := min (min (τ_min / M_D) (1 / M_D)) (slope / (2 * Q_D))
          have hε_pos : 0 < ε := by dsimp only [ε]; positivity
          have hε_τ : ε ≤ τ_min / M_D := (min_le_left _ _).trans (min_le_left _ _)
          have hε_one : ε ≤ 1 / M_D := (min_le_left _ _).trans (min_le_right _ _)
          have hε_quad : ε ≤ slope / (2 * Q_D) := min_le_right _ _
          let q : S → ℝ := fun t ↦ τ_s t + ε * D t
          have hq_simp : q ∈ simplexOnSucc succ := by
            refine ⟨⟨fun t ↦ ?_, ?_⟩, fun t ht ↦ ?_⟩
            · by_cases ht : t ∈ succ
              · rcases eq_or_lt_of_le (hτ_simp.1.1 t) with hτ0 | hτ_pos
                · dsimp only [q, D]
                  rw [dite_eq_left ht, ← hτ0, zero_add]
                  exact mul_nonneg hε_pos.le (hd'_nn ⟨t, ht⟩ hτ0.symm)
                · have ht_ps : t ∈ posSupp := mem_filter.mpr ⟨ht, hτ_pos⟩
                  have hmin_le : τ_min ≤ τ_s t := inf'_le τ_s ht_ps
                  have hεD_le : ε * |D t| ≤ τ_min := by
                    calc
                      ε * |D t| ≤ (τ_min / M_D) * M_D :=
                        mul_le_mul hε_τ (hD_le_MD t ht) (abs_nonneg _) (by positivity)
                      _ = τ_min := div_mul_cancel₀ τ_min hMD_pos.ne'
                  have hneg_le : -(ε * |D t|) ≤ ε * D t := by
                    have := neg_le_abs (D t)
                    have hm := mul_le_mul_of_nonneg_left this hε_pos.le
                    linarith
                  dsimp only [q]
                  linarith
              · dsimp only [q, D]
                rw [hτ_simp.2 t ht, dite_eq_right ht, mul_zero, add_zero]
            · have hq_out : ∀ t, t ∉ succ → q t = 0 := by
                intro t ht
                dsimp only [q, D]
                rw [hτ_simp.2 t ht, dite_eq_right ht, mul_zero, add_zero]
              rw [← sum_subset (subset_univ succ) fun t _ ht ↦ hq_out t ht]
              dsimp only [q]
              rw [sum_add_distrib, ← mul_sum, hτ_sum1]
              have hsum_D : ∑ t ∈ succ, D t = ∑ t : κ, d' t := by
                rw [← sum_coe_sort succ D]
                refine sum_congr rfl fun t _ ↦ dite_eq_left t.2
              rw [hsum_D, hd'_sum0, mul_zero, add_zero]
            · dsimp only [q, D]
              rw [hτ_simp.2 t ht, dite_eq_right ht, mul_zero, add_zero]
          have hq_ball : q ∈ lpBallSet p succ pHat δ := by
            rw [mem_lpBallSet_iff_sum_pow_le hp1 hδ_pos.le]
            refine ⟨hq_simp, ?_⟩
            have hterm_le : ∀ t ∈ succ,
                |q t - pHat t| ^ p ≤ |τ_s t - pHat t| ^ p +
                  ε * (phiDeriv p (τ_s t - pHat t) * D t) +
                  ε ^ 2 * (quadBound p * (D t) ^ 2) := by
              intro t ht
              have hx_le1 : |τ_s t - pHat t| ≤ 1 := by
                rw [abs_le]
                have hτ_le1 : τ_s t ≤ 1 := by
                  have := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr (mem_univ t))
                    fun u _ _ ↦ hτ_simp.1.1 u
                  simpa [hτ_simp.1.2] using this
                have hp_le1 : pHat t ≤ 1 := by
                  have := sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr (mem_univ t))
                    fun u _ _ ↦ hpHat.1.1 u
                  simpa [hpHat.1.2] using this
                exact ⟨by linarith [hτ_simp.1.1 t], by linarith [hpHat.1.1 t]⟩
              have hstep_le1 : |ε * D t| ≤ 1 := by
                rw [abs_mul, abs_of_pos hε_pos]
                calc
                  ε * |D t| ≤ (1 / M_D) * M_D :=
                    mul_le_mul hε_one (hD_le_MD t ht) (abs_nonneg _) (by positivity)
                  _ = 1 := one_div_mul_cancel hMD_pos.ne'
              have heq_q : q t - pHat t = (τ_s t - pHat t) + ε * D t := by
                dsimp only [q]; ring
              rw [heq_q]
              have hqb := abs_add_pow_le_quadratic hp2 hx_le1 hstep_le1
              linarith [show phiDeriv p (τ_s t - pHat t) * (ε * D t) =
                  ε * (phiDeriv p (τ_s t - pHat t) * D t) by ring,
                show quadBound p * (ε * D t) ^ 2 = ε ^ 2 * (quadBound p * (D t) ^ 2) by ring]
            have hsum_le := sum_le_sum hterm_le
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum_le
            have hlin_sum : ∑ t ∈ succ, phiDeriv p (τ_s t - pHat t) * D t =
                ∑ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * d' t := by
              rw [← sum_coe_sort succ (fun t ↦ phiDeriv p (τ_s t - pHat t) * D t)]
              refine sum_congr rfl fun t _ ↦ by dsimp only [D]; rw [dite_eq_left t.2]
            rw [hactive, hlin_sum] at hsum_le
            have hlin_bound : ε * (∑ t : κ, phiDeriv p (τ_s t.1 - pHat t.1) * d' t) ≤
                -(ε * slope) := by
              have hm := mul_le_mul_of_nonneg_left hd'_lp hε_pos.le
              dsimp only [slope]; linarith
            have hquad_bound : ε ^ 2 * (quadBound p * ∑ t ∈ succ, (D t) ^ 2) ≤
                ε * (slope / 2) := by
              have hle_QD : quadBound p * ∑ t ∈ succ, (D t) ^ 2 ≤ Q_D := by
                dsimp only [Q_D]; linarith
              have h1 : ε * Q_D ≤ slope / 2 := by
                have hm := mul_le_mul_of_nonneg_right hε_quad hQD_pos.le
                have hcancel : slope / (2 * Q_D) * Q_D = slope / 2 := by
                  field_simp [hQD_pos.ne']
                linarith
              calc
                ε ^ 2 * (quadBound p * ∑ t ∈ succ, (D t) ^ 2)
                  ≤ ε ^ 2 * Q_D := mul_le_mul_of_nonneg_left hle_QD (sq_nonneg ε)
                _ = ε * (ε * Q_D) := by ring
                _ ≤ ε * (slope / 2) := mul_le_mul_of_nonneg_left h1 hε_pos.le
            have hpos_prod : 0 < ε * slope := mul_pos hε_pos hslope_pos
            linarith
          have hq_dot : q ⬝ᵥ v = τ_s ⬝ᵥ v + ε * (∑ t : κ, v t.1 * d' t) := by
            rw [dotProduct_eq_sum_succ hq_simp.2, dotProduct_eq_sum_succ hτ_simp.2]
            dsimp only [q]
            simp_rw [add_mul, sum_add_distrib]
            congr 1
            rw [← sum_coe_sort succ (fun t ↦ ε * D t * v t)]
            simp_rw [mul_assoc, ← mul_sum]
            refine congrArg (ε * ·) (sum_congr rfl fun t _ ↦ ?_)
            dsimp only [D]
            rw [dite_eq_left t.2, mul_comm]
          have hmax_le := hτ_max q hq_ball
          rw [hq_dot] at hmax_le
          have hgain : ε / 2 ≤ ε * (∑ t : κ, v t.1 * d' t) := by
            have hm := mul_le_mul_of_nonneg_left hd'_obj hε_pos.le
            linarith
          linarith
        -- Apply Farkas' lemma (`Matrix.not_exists_mulVec_le_iff`)
        obtain ⟨w, hw_nn, hwA, hwb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hinfeas
        have hsum_unit : ∀ g : Unit → ℝ, (∑ u : Unit, g u) = g () := fun g ↦ by
          have huniv : (univ : Finset Unit) = {()} := by ext u; cases u; simp
          rw [huniv, sum_singleton]
        have hw0_pos : 0 < w (.inl ()) := by
          have hb_dot : w ⬝ᵥ b = -w (.inl ()) := by
            change (∑ r : ι, w r * b r) = -w (.inl ())
            rw [Fintype.sum_sum_type, hsum_unit, Fintype.sum_sum_type, Fintype.sum_sum_type]
            simp [b]
          linarith
        set w₀ : ℝ := w (.inl ())
        let muLp_val : ℝ := w (.inr (.inr (.inr ()))) / w₀
        have hmuLp_nn : 0 ≤ muLp_val := div_nonneg (hw_nn _) hw0_pos.le
        let g : S → ℝ := fun t ↦ muLp_val * (p : ℝ) * y_s t ^ (p - 1)
        have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ by
          dsimp only [g, y_s]
          exact mul_nonneg (mul_nonneg hmuLp_nn (Nat.cast_nonneg _))
            (pow_nonneg (abs_nonneg _) (p - 1))
        let m : AdversaryKktMultipliers S :=
          { muNn := fun t ↦
              if ht : t ∈ succ then
                if τ_s t = 0 then w (.inr (.inr (.inl ⟨t, ht⟩))) / w₀ else 0
              else 0
            muUp := fun t ↦ if 0 ≤ τ_s t - pHat t then g t else 0
            muLo := fun t ↦ if 0 ≤ τ_s t - pHat t then 0 else g t
            muLp := muLp_val
            nu := (w (.inr (.inl true)) - w (.inr (.inl false))) / w₀ }
        refine ⟨y_s, m, hprim, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          dsimp only [m]
          rw [dite_eq_left ht]
          refine ⟨?_, ?_, ?_⟩
          · split_ifs
            · exact neg_nonpos.mpr (div_nonneg (hw_nn _) hw0_pos.le)
            · simp
          · split_ifs
            · exact neg_nonpos.mpr (hg_nn t)
            · simp
          · split_ifs
            · simp
            · exact neg_nonpos.mpr (hg_nn t)
        · exact neg_nonpos.mpr hmuLp_nn
        · intro t ht
          dsimp only [m]
          rw [dite_eq_left ht]
          split_ifs with h0
          · rw [h0, neg_zero, mul_zero]
          · rw [zero_mul]
        · intro t _
          dsimp only [m, y_s]
          split_ifs with h0
          · rw [abs_of_nonneg h0, sub_self, mul_zero]
          · rw [zero_mul]
        · intro t _
          dsimp only [m, y_s]
          split_ifs with h0
          · rw [zero_mul]
          · have hlt : τ_s t - pHat t < 0 := not_le.mp h0
            rw [abs_of_neg hlt]
            ring
        · dsimp only [m, y_s]
          rw [hactive, sub_self, mul_zero]
        · intro t ht
          have hcol := congr_fun hwA ⟨t, ht⟩
          change (∑ r : ι, w r * A r ⟨t, ht⟩) = 0 at hcol
          rw [Fintype.sum_sum_type, hsum_unit, Fintype.sum_sum_type,
            Fintype.sum_bool, Fintype.sum_sum_type, hsum_unit] at hcol
          have hmid :
              ∑ u : κ, w (.inr (.inr (.inl u))) * A (.inr (.inr (.inl u))) ⟨t, ht⟩ =
                w (.inr (.inr (.inl ⟨t, ht⟩))) * (if τ_s t = 0 then -1 else 0) := by
            let tk : κ := ⟨t, ht⟩
            change ∑ u : κ, w (.inr (.inr (.inl u))) *
                (if u = tk then (if τ_s t = 0 then -1 else 0) else 0) =
              w (.inr (.inr (.inl tk))) * (if τ_s t = 0 then -1 else 0)
            simp_rw [mul_ite, mul_zero, sum_ite_eq' univ tk, ite_eq_left (mem_univ tk)]
          rw [hmid] at hcol
          dsimp only [A, of_apply] at hcol
          have hdiv := congrArg (· / w₀) hcol
          rw [zero_div] at hdiv
          dsimp only [m]
          rw [dite_eq_left ht]
          have hup_sub_lo :
              (if 0 ≤ τ_s t - pHat t then g t else 0) -
                (if 0 ≤ τ_s t - pHat t then 0 else g t) =
              muLp_val * phiDeriv p (τ_s t - pHat t) := by
            dsimp only [g, phiDeriv, y_s]
            split_ifs <;> ring
          have hnn_term :
              (if τ_s t = 0 then w (.inr (.inr (.inl ⟨t, ht⟩))) / w₀ else 0) =
                -(w (.inr (.inr (.inl ⟨t, ht⟩))) * (if τ_s t = 0 then -1 else 0)) / w₀ := by
            split_ifs <;> ring
          have hw0_eq : w (.inl ()) = w₀ := rfl
          have hexpand :
              (w (.inl ()) * -v t +
                ((w (.inr (.inl true)) * 1 + w (.inr (.inl false)) * -1) +
                  (w (.inr (.inr (.inl ⟨t, ht⟩))) * (if τ_s t = 0 then -1 else 0) +
                    w (.inr (.inr (.inr ()))) * phiDeriv p (τ_s t - pHat t)))) / w₀ =
              -v t - (if τ_s t = 0 then w (.inr (.inr (.inl ⟨t, ht⟩))) / w₀ else 0) +
                muLp_val * phiDeriv p (τ_s t - pHat t) +
                (w (.inr (.inl true)) - w (.inr (.inl false))) / w₀ := by
            dsimp only [muLp_val]
            rw [hw0_eq, hnn_term]
            field_simp [hw0_pos.ne']
            ring
          linarith [hdiv, hexpand, hup_sub_lo]
        · intro t _
          dsimp only [m, g]
          split_ifs <;> ring
    · -- Sufficiency of KKT conditions
      rintro ⟨y_s, m, hprim, hdual_t, hdual_lp, hcs_nn, hcs_up, hcs_lo, hcs_lp, hstat_τ, hstat_y⟩
      have hτ_ball : τ_s ∈ lpBallSet p succ pHat δ :=
        (lem_uncertainty_poly hp1 succ pHat hδ_pos.le τ_s).mpr ⟨y_s, hprim⟩
      refine ⟨hτ_ball, fun q hq ↦ ?_⟩
      rw [mem_lpBallSet_iff_sum_pow_le hp1 hδ_pos.le] at hq
      obtain ⟨hq_simp, hq_sum_le⟩ := hq
      rw [dotProduct_eq_sum_succ hq_simp.2, dotProduct_eq_sum_succ hprim.2.1, ← sub_nonpos,
        ← sum_sub_distrib]
      have hterm_decomp : ∀ t ∈ succ,
          q t * v t - τ_s t * v t ≤
            m.nu * (q t - τ_s t) +
              m.muLp * (p : ℝ) * y_s t ^ (p - 1) * (|q t - pHat t| - y_s t) := by
        intro t ht
        obtain ⟨hnn_le, hup_le, hlo_le⟩ := hdual_t t ht
        have hmuNn_nn : 0 ≤ m.muNn t := by linarith
        have hmuUp_nn : 0 ≤ m.muUp t := by linarith
        have hmuLo_nn : 0 ≤ m.muLo t := by linarith
        set z : ℝ := |q t - pHat t|
        have h1 : m.muNn t * (-q t) ≤ m.muNn t * (-τ_s t) := by
          rw [hcs_nn t ht]
          exact mul_nonpos_of_nonneg_of_nonpos hmuNn_nn (neg_nonpos.mpr (hq_simp.1.1 t))
        have h2 : m.muUp t * (q t - pHat t - z) ≤ m.muUp t * (τ_s t - pHat t - y_s t) := by
          rw [hcs_up t ht]
          refine mul_nonpos_of_nonneg_of_nonpos hmuUp_nn ?_
          dsimp only [z]; linarith [le_abs_self (q t - pHat t)]
        have h3 : m.muLo t * (pHat t - q t - z) ≤ m.muLo t * (pHat t - τ_s t - y_s t) := by
          rw [hcs_lo t ht]
          refine mul_nonpos_of_nonneg_of_nonpos hmuLo_nn ?_
          dsimp only [z]
          have := neg_le_abs (q t - pHat t)
          linarith
        have hv_eq := hstat_τ t ht
        have hy_eq := hstat_y t ht
        have halg :
            q t * v t - τ_s t * v t =
              -(q t - τ_s t) * (-v t - m.muNn t + m.muUp t - m.muLo t + m.nu) +
              m.nu * (q t - τ_s t) +
              (m.muNn t * (-q t) - m.muNn t * (-τ_s t)) +
              (m.muUp t * (q t - pHat t - z) - m.muUp t * (τ_s t - pHat t - y_s t)) +
              (m.muLo t * (pHat t - q t - z) - m.muLo t * (pHat t - τ_s t - y_s t)) -
              (-m.muUp t - m.muLo t + m.muLp * (p : ℝ) * y_s t ^ (p - 1)) * (z - y_s t) +
              m.muLp * (p : ℝ) * y_s t ^ (p - 1) * (z - y_s t) := by ring
        rw [halg, hv_eq, hy_eq]
        linarith
      have hsum_step := sum_le_sum hterm_decomp
      rw [sum_add_distrib, ← mul_sum] at hsum_step
      have hsum_diff0 : ∑ t ∈ succ, (q t - τ_s t) = 0 := by
        rw [sum_sub_distrib, mem_simplexOnSucc_sum hq_simp]
        linarith [hprim.1]
      rw [hsum_diff0, mul_zero, zero_add] at hsum_step
      have hmuLp_nn : 0 ≤ m.muLp := by linarith
      have hconv_term : ∀ t ∈ succ,
          m.muLp * (p : ℝ) * y_s t ^ (p - 1) * (|q t - pHat t| - y_s t) ≤
            m.muLp * (|q t - pHat t| ^ p - y_s t ^ p) := by
        intro t _
        have hy_nn : 0 ≤ y_s t := by
          have hup_t := hprim.2.2.2.1 t
          have hlo_t := hprim.2.2.2.2.1 t
          linarith
        have hp_conv := pow_sub_pow_ge_mul_sub (abs_nonneg (q t - pHat t)) hy_nn hp1
        have hm := mul_le_mul_of_nonneg_left hp_conv hmuLp_nn
        linarith [show m.muLp * ((p : ℝ) * y_s t ^ (p - 1) * (|q t - pHat t| - y_s t)) =
          m.muLp * (p : ℝ) * y_s t ^ (p - 1) * (|q t - pHat t| - y_s t) by ring]
      have hconv_sum := sum_le_sum hconv_term
      rw [← mul_sum, sum_sub_distrib] at hconv_sum
      have hlp_le0 : m.muLp * ((∑ t ∈ succ, |q t - pHat t| ^ p) - (∑ t ∈ succ, y_s t ^ p)) ≤ 0 := by
        have hq_lp_le0 : m.muLp * ((∑ t ∈ succ, |q t - pHat t| ^ p) - δ ^ p) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hmuLp_nn (by linarith)
        linarith [hcs_lp]
      linarith

/-! ### Lemma `lem:unique_system` (`appendix_theorem3.tex`, lines 433–457) -/

/-- Combined Bellman and KKT polynomial system `Σ` across all states (`appendix_theorem3.tex`,
lines 433–439). -/
@[expose]
def CombinedSystemSigma {S : Type u} [Fintype S] (p : ℕ) (γ : ℝ)
    (cost : S → ℝ) (succ : S → Finset S) (pHat : S → S → ℝ) (δ : S → ℝ)
    (v : S → ℝ) (τ y : S → S → ℝ) (m : S → AdversaryKktMultipliers S) : Prop :=
  (∀ s : S, v s - cost s - γ * (∑ t : S, τ s t * v t) = 0) ∧
    (∀ s : S, StateKktPolySystem p (succ s) (pHat s) (δ s) v (τ s) (y s) (m s))

/-- Explicit conjunction equivalence for `CombinedSystemSigma`. -/
theorem combinedSystemSigma_iff {S : Type u} [Fintype S] (p : ℕ) (γ : ℝ)
    (cost : S → ℝ) (succ : S → Finset S) (pHat : S → S → ℝ) (δ : S → ℝ)
    (v : S → ℝ) (τ y : S → S → ℝ) (m : S → AdversaryKktMultipliers S) :
    CombinedSystemSigma p γ cost succ pHat δ v τ y m ↔
      (∀ s : S, v s - cost s - γ * (∑ t : S, τ s t * v t) = 0) ∧
        (∀ s : S, StateKktPolySystem p (succ s) (pHat s) (δ s) v (τ s) (y s) (m s)) :=
  Iff.rfl

/-- **Lemma (`lem:unique_system`)** (`appendix_theorem3.tex`, lines 433–457):
for any integer `p > 1`, discount factor `γ ∈ (0, 1)`, and $L_p$-ball RMC `M`, a tuple
`(v, τ, y, m)` solves `CombinedSystemSigma` if and only if `v` is the unique optimal value vector
`M.optimalValue` and `τ` is an optimal adversary policy (`M.IsOptimalAdversaryPolicy`), in the
sense that `(∃ y m, CombinedSystemSigma ... v τ y m) ↔ v = v* ∧ IsOptimalAdversaryPolicy τ`. -/
theorem lem_unique_system {S : Type u} [Fintype S] [DecidableEq S] {p : ℕ} (hp : 1 < p)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (M : RMC S) (pHat : S → S → ℝ) (δ : S → ℝ)
    (hpHat : ∀ s, pHat s ∈ simplexOnSucc (M.succ s)) (hδ : ∀ s, 0 ≤ δ s)
    (hM_unc : ∀ s, M.uncertainty s = lpBallSet p (M.succ s) (pHat s) (δ s))
    (v : S → ℝ) (τ : S → S → ℝ) :
    (∃ (y : S → S → ℝ) (m : S → AdversaryKktMultipliers S),
        CombinedSystemSigma p γ M.cost M.succ pHat δ v τ y m) ↔
      (v = M.optimalValue hγ₀.le hγ₁ ∧ M.IsOptimalAdversaryPolicy hγ₀.le hγ₁ τ) := by
  constructor
  · rintro ⟨y, m, hbell, hkkt⟩
    have hopt_s : ∀ s : S,
        τ s ∈ M.uncertainty s ∧ ∀ q ∈ M.uncertainty s, q ⬝ᵥ v ≤ τ s ⬝ᵥ v := by
      intro s
      rw [hM_unc s]
      exact (lem_kkt_poly hp (hpHat s) (hδ s) v (τ s)).mpr ⟨y s, m s, hkkt s⟩
    have hfeas : M.IsFeasiblePolicy τ := fun s ↦ (hopt_s s).1
    have hwce : ∀ s : S, τ s ⬝ᵥ v = worstCaseExpect (M.uncertainty s) v := fun s ↦
      le_antisymm (dotProduct_le_worstCaseExpect (M.uncertainty_compact s) (hopt_s s).1 v)
        (worstCaseExpect_le_of_forall_le (M.uncertainty_nonempty s) (hopt_s s).2)
    have hfp : M.bellmanOp γ v = v := by
      ext s
      change M.cost s + γ * worstCaseExpect (M.uncertainty s) v = v s
      rw [← hwce s]
      have hb := hbell s
      change v s - M.cost s - γ * (τ s ⬝ᵥ v) = 0 at hb
      linarith
    have hv_eq : v = M.optimalValue hγ₀.le hγ₁ :=
      (M.toRobustMarkovChain.existsUnique_fixedPt_bellmanOp hγ₀.le hγ₁).unique hfp
        (M.toRobustMarkovChain.bellmanOp_optimalValue hγ₀.le hγ₁)
    have hpol_eq : M.policyValue γ τ = v := by
      let P : Matrix S S ℝ := Matrix.of τ
      have hP : IsRowStochastic P := fun s ↦ M.uncertainty_prob s (τ s) (hfeas s)
      have hmul_eq : (1 - γ • P) *ᵥ M.policyValue γ τ = (1 - γ • P) *ᵥ v := by
        ext s
        have hpv := M.toRobustMarkovChain.policyValue_apply_eq hγ₀.le hγ₁ hfeas s
        have hbv := hbell s
        change M.policyValue γ τ s = M.cost s + γ * (P *ᵥ M.policyValue γ τ) s at hpv
        change v s - M.cost s - γ * (P *ᵥ v) s = 0 at hbv
        simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      exact le_antisymm
        (hP.le_of_one_sub_smul_mulVec_le hγ₀.le hγ₁ hmul_eq.le)
        (hP.le_of_one_sub_smul_mulVec_le hγ₀.le hγ₁ hmul_eq.ge)
    exact ⟨hv_eq, hfeas, hpol_eq.trans hv_eq⟩
  · rintro ⟨rfl, hfeas, hpol_opt⟩
    set vStar := M.optimalValue hγ₀.le hγ₁
    have hbell_s : ∀ s : S, vStar s - M.cost s - γ * (∑ t : S, τ s t * vStar t) = 0 := by
      intro s
      have hpv := M.toRobustMarkovChain.policyValue_apply_eq hγ₀.le hγ₁ hfeas s
      change M.policyValue γ τ s = M.cost s + γ * (∑ t : S, τ s t * M.policyValue γ τ t) at hpv
      rw [hpol_opt] at hpv
      linarith
    have hkkt_ex : ∀ s : S, ∃ (y_s : S → ℝ) (m_s : AdversaryKktMultipliers S),
        StateKktPolySystem p (M.succ s) (pHat s) (δ s) vStar (τ s) y_s m_s := by
      intro s
      apply (lem_kkt_poly hp (hpHat s) (hδ s) vStar (τ s)).mp
      rw [← hM_unc s]
      refine ⟨hfeas s, fun q hq ↦ ?_⟩
      have hpv := M.toRobustMarkovChain.policyValue_apply_eq hγ₀.le hγ₁ hfeas s
      change M.policyValue γ τ s = M.cost s + γ * (τ s ⬝ᵥ M.policyValue γ τ) at hpv
      rw [hpol_opt] at hpv
      have hfp := congr_fun (M.toRobustMarkovChain.bellmanOp_optimalValue hγ₀.le hγ₁) s
      change M.cost s + γ * worstCaseExpect (M.uncertainty s) vStar = vStar s at hfp
      have hmax : τ s ⬝ᵥ vStar = worstCaseExpect (M.uncertainty s) vStar := by nlinarith
      rw [hmax]
      exact dotProduct_le_worstCaseExpect (M.uncertainty_compact s) hq vStar
    choose y m hym using hkkt_ex
    exact ⟨y, m, hbell_s, hym⟩

end Papers.arxiv_2605_07459
