module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "On common values of $F_n$
   and Nathanson's totient function $\Phi(m)$", arXiv:2606.24908 (v1),
   https://arxiv.org/abs/2606.24908v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions

/-!
# Dujella–Pethő Reduction Lemma (`arXiv:2606.24908`, Section 2)

This module defines the distance to the nearest integer `distInt` ($\|\cdot\|$), the
Dujella–Pethő reduction parameter `dujellaPethoEps` ($\epsilon = \|\mu q\| - M \|\gamma q\|$),
interval enclosure bounds for `distInt`, and proves **Lemma 2.2** (`dujellaPetho_reduction`) of
Sagar Mandal, *On common values of $F_n$ and Nathanson's totient function $\Phi(m)$*
(`arXiv:2606.24908v1`).
-/

public section

namespace Papers.arxiv_2606_24908

/-- Distance from a real number $x$ to the nearest integer: $\|x\| = |x - \mathrm{round}(x)|$. -/
@[expose] noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- Unfolding characterization of `distInt`. -/
theorem distInt_def (x : ℝ) : distInt x = |x - (round x : ℝ)| :=
  rfl

/-- `distInt x` is at most $|x - z|$ for every integer $z$. -/
theorem distInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distInt x ≤ |x - (z : ℝ)| :=
  round_le x z

/-- `distInt x` is attained by some integer $k$. -/
theorem exists_int_distInt_eq (x : ℝ) : ∃ k : ℤ, distInt x = |x - (k : ℝ)| :=
  ⟨round x, rfl⟩

/-- The Dujella–Pethő reduction parameter $\epsilon = \|\mu q\| - M \|\gamma q\|$. -/
@[expose] noncomputable def dujellaPethoEps (M : ℕ) (γ μ : ℝ) (q : ℕ) : ℝ :=
  distInt (μ * (q : ℝ)) - (M : ℝ) * distInt (γ * (q : ℝ))

/-- Unfolding characterization of `dujellaPethoEps`. -/
theorem dujellaPethoEps_def (M : ℕ) (γ μ : ℝ) (q : ℕ) :
    dujellaPethoEps M γ μ q = distInt (μ * (q : ℝ)) - (M : ℝ) * distInt (γ * (q : ℝ)) :=
  rfl

/-- Upper bound on `distInt x` when an integer $m$ lies inside the enclosing interval
$[l, u]$ containing $x$. -/
theorem distInt_le_of_mem_Icc {x l u : ℝ} {m : ℤ}
    (hl : l ≤ x) (hu : x ≤ u) (hml : l ≤ m) (hmu : (m : ℝ) ≤ u) :
    distInt x ≤ u - l := by
  refine (distInt_le_abs_sub_int x m).trans ?_
  rw [abs_le]
  constructor <;> linarith

/-- Lower bound on `distInt x` when $x$ lies in $[l, u]$ strictly between consecutive integers
$m$ and $m + 1$. -/
theorem le_distInt_of_Icc {x l u : ℝ} {m : ℤ}
    (hl : l ≤ x) (hu : x ≤ u) (hml : (m : ℝ) < l) (hmu : u < (m : ℝ) + 1) :
    min (l - m) ((m : ℝ) + 1 - u) ≤ distInt x := by
  obtain ⟨k, hk⟩ := exists_int_distInt_eq x
  rw [hk]
  rcases le_or_gt k m with hle | hgt
  · have hcast : (k : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hle
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have hsucc : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    rw [abs_of_nonpos (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-- **Lemma 2.2 (`\label{Lem1}`, Dujella–Pethő reduction lemma)**:
Let $M$ be a positive integer, let $p/q = \gamma.\mathrm{convergent}\, s$ be a convergent of the
continued fraction expansion of the irrational number $\gamma$ such that $q > 6M$, and let
$A, B, \mu$ be real numbers with $A > 0$ and $B > 1$. Let
$\epsilon := \|\mu q\| - M \|\gamma q\| = \mathrm{dujellaPethoEps}\, M\, \gamma\, \mu\, q$.
If $\epsilon > 0$, then there exists no solution to the inequality
$$0 < |u\gamma - v + \mu| < A B^{-w}$$
in positive integers $u, v, w$ with $u \le M$ and $w \ge \frac{\log(Aq/\epsilon)}{\log B}$. -/
theorem dujellaPetho_reduction
    {M : ℕ} (_hM : 0 < M) {q : ℕ} (hq : 6 * M < q)
    {γ : ℝ} (_hγ : Irrational γ) {s : ℕ} (_hden : (γ.convergent s).den = q)
    {A B μ : ℝ} (hA : 0 < A) (hB : 1 < B)
    (hε : 0 < dujellaPethoEps M γ μ q)
    {u v w : ℕ} (_hu_pos : 0 < u) (_hv_pos : 0 < v) (_hw_pos : 0 < w)
    (hu : u ≤ M)
    (hw : Real.log (A * (q : ℝ) / dujellaPethoEps M γ μ q) / Real.log B ≤ (w : ℝ)) :
    ¬ (0 < |(u : ℝ) * γ - (v : ℝ) + μ| ∧
      |(u : ℝ) * γ - (v : ℝ) + μ| < A * B ^ (-(w : ℝ))) := by
  rintro ⟨_, hlt⟩
  set ε : ℝ := dujellaPethoEps M γ μ q
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB_pos : 0 < B := zero_lt_one.trans hB
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB
  set p₁ : ℤ := round (γ * (q : ℝ))
  let k : ℤ := (v : ℤ) * (q : ℤ) - (u : ℤ) * p₁
  have hdecomp :
      μ * (q : ℝ) - (k : ℝ) =
        (q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ) - (u : ℝ) * (γ * (q : ℝ) - (p₁ : ℝ)) := by
    simp only [k, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    ring
  have htri :
      distInt (μ * (q : ℝ)) ≤
        (q : ℝ) * |(u : ℝ) * γ - (v : ℝ) + μ| + (u : ℝ) * distInt (γ * (q : ℝ)) := by
    calc distInt (μ * (q : ℝ))
        ≤ |μ * (q : ℝ) - (k : ℝ)| := distInt_le_abs_sub_int _ k
      _ = |(q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ) - (u : ℝ) * (γ * (q : ℝ) - (p₁ : ℝ))| := by
          rw [hdecomp]
      _ ≤ |(q : ℝ) * ((u : ℝ) * γ - (v : ℝ) + μ)| + |(u : ℝ) * (γ * (q : ℝ) - (p₁ : ℝ))| :=
          abs_sub _ _
      _ = (q : ℝ) * |(u : ℝ) * γ - (v : ℝ) + μ| + (u : ℝ) * distInt (γ * (q : ℝ)) := by
          rw [abs_mul, abs_of_pos hq_pos, abs_mul, Nat.abs_cast, distInt_def]
  have hu_mul : (u : ℝ) * distInt (γ * (q : ℝ)) ≤ (M : ℝ) * distInt (γ * (q : ℝ)) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (abs_nonneg _)
  have hε_le : ε ≤ (q : ℝ) * |(u : ℝ) * γ - (v : ℝ) + μ| := by
    dsimp [ε]
    rw [dujellaPethoEps_def]
    linarith
  have hε_lt : ε < A * (q : ℝ) * B ^ (-(w : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left hlt hq_pos
    linarith
  have hw_mul : Real.log (A * (q : ℝ) / ε) ≤ (w : ℝ) * Real.log B := by
    rwa [div_le_iff₀ hlogB_pos] at hw
  have hAqε_pos : 0 < A * (q : ℝ) / ε := div_pos (mul_pos hA hq_pos) hε
  have hexp_le : A * (q : ℝ) / ε ≤ B ^ (w : ℝ) := by
    calc A * (q : ℝ) / ε
        = Real.exp (Real.log (A * (q : ℝ) / ε)) := (Real.exp_log hAqε_pos).symm
      _ ≤ Real.exp ((w : ℝ) * Real.log B) := Real.exp_le_exp.mpr hw_mul
      _ = B ^ (w : ℝ) := by rw [Real.rpow_def_of_pos hB_pos, mul_comm]
  have hBw_pos : 0 < B ^ (w : ℝ) := Real.rpow_pos_of_pos hB_pos _
  have hAq_le : A * (q : ℝ) * B ^ (-(w : ℝ)) ≤ ε := by
    rw [Real.rpow_neg hB_pos.le, ← div_eq_mul_inv, div_le_iff₀ hBw_pos]
    have h1 := (div_le_iff₀ hε).mp hexp_le
    linarith
  linarith

end Papers.arxiv_2606_24908
