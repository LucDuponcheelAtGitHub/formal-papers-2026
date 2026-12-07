module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.Capacity
public import Papers.arxiv_2609_25457.Shell
public import Papers.arxiv_2609_25457.Survivors

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2609_25457.PrimeEstimates

/-!
# Window Bounds and Dimension-Uniform Survivor Estimates

Auxiliary estimates for Section 7.1 of Francesco Cellarosi, *Density of large holes among
power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), establishing the dimension
growth constant $c_8(r)$, elementary window size and logarithm bounds, CRT block counting,
boundary-layer volume ratio bounds, Euler-product tail bounds, and intermediate-prime covering
bounds, under standard Lean axioms.

## Main declarations

- `c8Const`, `c8Const_def`, `c8Const_pos`, `c8Const_le_one`: the dimension growth constant
  $c_8(r) = 1 / (16 (8r)^r)$.
- `windowCount_bounds`, `abs_log_windowCount_sub_le`: elementary lattice-window size sandwich
  $(R / d)^d \le N_{d,q}(R) \le (2R + 1)^d$ (`eq:dimension-window-size`) and logarithmic error.
- `abs_uncoveredCount_sub_euler_le`, `boundary_ratio_le`, `abs_prod_primesUpTo_sub_inv_zetaReal_le`,
  `intermediate_primes_cover_bound`: dimension-uniform CRT survivor and prime-tail estimates.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{thm:dimension}` (`\label{eq:dimension-window-size}`, lines 3620–3870): `c8Const`,
  `windowCount_bounds`, `abs_log_windowCount_sub_le`, `abs_uncoveredCount_sub_euler_le`,
  `boundary_ratio_le`, `abs_prod_primesUpTo_sub_inv_zetaReal_le`,
  `intermediate_primes_cover_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal Topology

/-! ### Dimension growth constant and elementary window bounds -/

section WindowBounds

/-- The dimension growth constant $c_8(r) := \frac{1}{16(8r)^r}$ from Theorem 7.1. -/
noncomputable def c8Const (r : ℕ) : ℝ := 1 / (16 * (8 * (r : ℝ)) ^ r)

theorem c8Const_def (r : ℕ) : c8Const r = 1 / (16 * (8 * (r : ℝ)) ^ r) := by rfl

theorem c8Const_pos {r : ℕ} (hr : 1 ≤ r) : 0 < c8Const r := by
  rw [c8Const_def]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  positivity

theorem c8Const_le_one {r : ℕ} (hr : 1 ≤ r) : c8Const r ≤ 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [c8Const_def, div_le_one (by positivity)]
  have h1 : (1 : ℝ) ≤ (8 * (r : ℝ)) ^ r := one_le_pow₀ (by linarith)
  linarith

/-- Lower bound $16 d \le y(R)^r$ under the dimension restriction $d \le c_8(r) (\log R)^r$. -/
theorem sixteen_mul_dim_le_shellY_pow {d r : ℕ} (hr : 1 ≤ r) {R : ℝ}
    (hdR : (d : ℝ) ≤ c8Const r * (Real.log R) ^ r) :
    16 * (d : ℝ) ≤ (shellY r R) ^ r := by
  rw [c8Const_def] at hdR
  rw [shellY_def, div_pow]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hden : (0 : ℝ) < (8 * (r : ℝ)) ^ r := by positivity
  rw [le_div_iff₀ hden]
  have hmul := mul_le_mul_of_nonneg_left hdR (by positivity : (0 : ℝ) ≤ 16 * (8 * (r : ℝ)) ^ r)
  have hne : (16 * (8 * (r : ℝ)) ^ r) ≠ 0 := by positivity
  calc 16 * (d : ℝ) * (8 * (r : ℝ)) ^ r
      = (16 * (8 * (r : ℝ)) ^ r) * (d : ℝ) := by ring
    _ ≤ (16 * (8 * (r : ℝ)) ^ r) * (1 / (16 * (8 * (r : ℝ)) ^ r) * (Real.log R) ^ r) := hmul
    _ = (Real.log R) ^ r := by field_simp [hne]

/-- Elementary window size bounds (`eq:dimension-window-size`):
$(R / d)^d \le N_{d,q}(R) \le (2R + 1)^d$ for $d \ge 1$, $1 \le q \le \infty$, and $R \ge 0$. -/
theorem windowCount_bounds {d : ℕ} (hd : 1 ≤ d) {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) :
    (R / (d : ℝ)) ^ d ≤ (windowCount d q R : ℝ) ∧
      (windowCount d q R : ℝ) ≤ (2 * R + 1) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  constructor
  · let k : ℕ := ⌊R / (d : ℝ)⌋₊
    have hsub : boxFinset d k ⊆ windowFinset d q R := by
      intro n hn
      rw [mem_boxFinset_iff_natAbs] at hn
      rw [mem_windowFinset_iff hq]
      have h1 : lqNorm d q (fun i ↦ (n i : ℝ)) ≤ lqNorm d 1 (fun i ↦ (n i : ℝ)) :=
        lqNorm_antitone le_rfl hq _
      rw [lqNorm_one] at h1
      have hsum : ∑ i : Fin d, |(n i : ℝ)| ≤ (d : ℝ) * (k : ℝ) := by
        calc ∑ i : Fin d, |(n i : ℝ)|
            ≤ ∑ _i : Fin d, (k : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              exact_mod_cast hn i
          _ = (d : ℝ) * (k : ℝ) := by simp
      have hk_le : (k : ℝ) ≤ R / (d : ℝ) := Nat.floor_le (div_nonneg hR hd_pos.le)
      calc lqNorm d q (fun i ↦ (n i : ℝ))
          ≤ (d : ℝ) * (k : ℝ) := h1.trans hsum
        _ ≤ (d : ℝ) * (R / (d : ℝ)) := mul_le_mul_of_nonneg_left hk_le hd_pos.le
        _ = R := mul_div_cancel₀ R hd_pos.ne'
    have hcard : (2 * k + 1) ^ d ≤ windowCount d q R := by
      rw [windowCount_def, ← card_boxFinset d k]
      exact Finset.card_le_card hsub
    have hbase : R / (d : ℝ) ≤ (2 * (k : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (R / (d : ℝ))
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    calc (R / (d : ℝ)) ^ d
        ≤ (2 * (k : ℝ) + 1) ^ d := pow_le_pow_left₀ (div_nonneg hR hd_pos.le) hbase d
      _ = (((2 * k + 1) ^ d : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (windowCount d q R : ℝ) := by exact_mod_cast hcard
  · have hsub : windowFinset d q R ⊆ boxFinset d ⌊R⌋₊ := by
      intro n hn
      rw [mem_windowFinset_iff hq] at hn
      rw [mem_boxFinset_iff_natAbs]
      intro i
      have htop : lqNorm d ⊤ (fun j ↦ (n j : ℝ)) ≤ R :=
        (lqNorm_top_le_lqNorm hq _).trans hn
      rw [lqNorm_top] at htop
      have habs : |(n i : ℝ)| ≤ R := (le_ciSup (Set.finite_range _).bddAbove i).trans htop
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at habs
      exact (Nat.le_floor_iff hR).mpr habs
    have hcard : windowCount d q R ≤ (2 * ⌊R⌋₊ + 1) ^ d := by
      rw [windowCount_def, ← card_boxFinset d ⌊R⌋₊]
      exact Finset.card_le_card hsub
    have hfl : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
    calc (windowCount d q R : ℝ)
        ≤ (((2 * ⌊R⌋₊ + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (2 * (⌊R⌋₊ : ℝ) + 1) ^ d := by push_cast; rfl
      _ ≤ (2 * R + 1) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d

/-- Uniform approximation $|\log N_{d,q}(R) - d \log R| \le d (r \log\log R + 2)$. -/
theorem abs_log_windowCount_sub_le {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ} (hRe : Real.exp 1 ≤ R)
    (hdR : (d : ℝ) ≤ c8Const r * (Real.log R) ^ r) :
    |Real.log (windowCount d q R : ℝ) - (d : ℝ) * Real.log R| ≤
      (d : ℝ) * ((r : ℝ) * Real.log (Real.log R) + 2) := by
  have hR_pos : 0 < R := (Real.exp_pos 1).trans_le hRe
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hT_ge1 : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hRe
  have hN := windowCount_bounds hd hq hR_pos.le
  have hN_pos : (0 : ℝ) < (windowCount d q R : ℝ) :=
    lt_of_lt_of_le (pow_pos (div_pos hR_pos hd_pos) d) hN.1
  have hlo : (d : ℝ) * Real.log (R / (d : ℝ)) ≤ Real.log (windowCount d q R : ℝ) := by
    have := Real.log_le_log (pow_pos (div_pos hR_pos hd_pos) d) hN.1
    rwa [Real.log_pow] at this
  have hhi : Real.log (windowCount d q R : ℝ) ≤ (d : ℝ) * Real.log (2 * R + 1) := by
    have := Real.log_le_log hN_pos hN.2
    rwa [Real.log_pow] at this
  have hlogd : Real.log (d : ℝ) ≤ (r : ℝ) * Real.log (Real.log R) := by
    have hd_le : (d : ℝ) ≤ (Real.log R) ^ r :=
      hdR.trans (mul_le_of_le_one_left (pow_nonneg (by linarith) r) (c8Const_le_one hr))
    have := Real.log_le_log hd_pos hd_le
    rwa [Real.log_pow] at this
  have hlog_add : Real.log (2 * R + 1) ≤ Real.log R + 2 := by
    have hR1 : 1 ≤ R := (Real.one_le_exp zero_le_one).trans hRe
    have h3 : 2 * R + 1 ≤ 3 * R := by linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have h := Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith only [h]
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by norm_num) h3e
    calc Real.log (2 * R + 1) ≤ Real.log (3 * R) := Real.log_le_log (by positivity) h3
      _ = Real.log 3 + Real.log R := Real.log_mul (by norm_num) hR_pos.ne'
      _ ≤ Real.log R + 2 := by linarith
  have hlog_div : Real.log (R / (d : ℝ)) = Real.log R - Real.log (d : ℝ) :=
    Real.log_div hR_pos.ne' hd_pos.ne'
  rw [hlog_div] at hlo
  have hlogT_nn : 0 ≤ Real.log (Real.log R) := Real.log_nonneg hT_ge1
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hdrT_nn : 0 ≤ (d : ℝ) * ((r : ℝ) * Real.log (Real.log R)) := by positivity
  rw [abs_le]
  constructor
  · nlinarith only [hlo, hlogd, hd_pos]
  · nlinarith only [hhi, hlog_add, hd_pos, hdrT_nn]

end WindowBounds

/-! ### CRT block counting, boundary layer, and prime tails -/

section UniformSurvivors

/-- Elementary mean-value inequality $b^d - a^d \le (b - a) d b^{d-1}$ for $0 \le a \le b$. -/
theorem pow_sub_pow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ d : ℕ, 1 ≤ d → b ^ d - a ^ d ≤ (b - a) * (d : ℝ) * b ^ (d - 1)
  | 0, hd => absurd hd (by omega)
  | 1, _ => by simp
  | d + 2, _ => by
    have ih := pow_sub_pow_le ha hab (d + 1) (by omega)
    have hb : 0 ≤ b := ha.trans hab
    have hsplit : b ^ (d + 2) - a ^ (d + 2) =
        (b - a) * b ^ (d + 1) + a * (b ^ (d + 1) - a ^ (d + 1)) := by ring
    rw [hsplit]
    have hstep : a * (b ^ (d + 1) - a ^ (d + 1)) ≤
        b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := by
      calc a * (b ^ (d + 1) - a ^ (d + 1))
          ≤ b * (b ^ (d + 1) - a ^ (d + 1)) :=
            mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _))
        _ ≤ b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := mul_le_mul_of_nonneg_left ih hb
    calc (b - a) * b ^ (d + 1) + a * (b ^ (d + 1) - a ^ (d + 1))
        ≤ (b - a) * b ^ (d + 1) + b * ((b - a) * ((d + 1 : ℕ) : ℝ) * b ^ d) := by linarith
      _ = (b - a) * ((d + 2 : ℕ) : ℝ) * b ^ (d + 1) := by push_cast; ring

/-- Modulus product bound $\prod_{p \le y(R)} p^r \le R^{1/4}$ for $R \ge R_2(r)$. -/
theorem prod_primesUpTo_shellY_le {r : ℕ} (hr : 1 ≤ r) {R : ℝ} (hR : shellR2 r ≤ R) :
    ((∏ p ∈ primesUpTo ⌊shellY r R⌋₊, (p : ℕ) ^ r : ℕ) : ℝ) ≤ R ^ (1 / 4 : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hR_pos : 0 < R := (shellR2_pos r).trans_le hR
  have hy_nn : 0 ≤ shellY r R := by
    rw [shellY_def]
    have hlog : 16 * (r : ℝ) ≤ Real.log R := by
      rw [← Real.log_exp (16 * (r : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (by simpa [shellR2_def] using hR)
    have hlog_nn : 0 ≤ Real.log R := by linarith
    positivity
  have hM_pos : (0 : ℝ) < ((∏ p ∈ primesUpTo ⌊shellY r R⌋₊, (p : ℕ) ^ r : ℕ) : ℝ) := by
    exact_mod_cast prod_primeSet_pos r (primesUpTo ⌊shellY r R⌋₊)
  have hprod_eq : (∏ p ∈ primesUpTo ⌊shellY r R⌋₊, (p : ℕ) ^ r : ℕ) =
      (∏ p ∈ Nat.primesLE ⌊shellY r R⌋₊, p) ^ r := by
    rw [Finset.prod_pow]
    congr 1
    refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨mem_primesUpTo_iff.mp hp, p.prop⟩
    · intro p₁ _ p₂ _ h; exact Subtype.ext h
    · intro n hn
      exact ⟨⟨n, (Nat.mem_primesLE.mp hn).2⟩,
        mem_primesUpTo_iff.mpr (Nat.mem_primesLE.mp hn).1, rfl⟩
    · intro _ _; rfl
  have hlog_eq : Real.log ((∏ p ∈ primesUpTo ⌊shellY r R⌋₊, (p : ℕ) ^ r : ℕ) : ℝ) =
      (r : ℝ) * Chebyshev.theta (shellY r R) := by
    rw [hprod_eq, Nat.cast_pow, Real.log_pow, Chebyshev.theta_eq_sum_primesLE, Nat.cast_prod,
      Real.log_prod fun p hp ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero]
  rw [← Real.log_le_log_iff hM_pos (Real.rpow_pos_of_pos hR_pos _), hlog_eq,
    Real.log_rpow hR_pos]
  have hth := theta_le_two_mul hy_nn
  have heq : (r : ℝ) * (2 * shellY r R) = 1 / 4 * Real.log R := by
    rw [shellY_def]; field_simp [hr_pos.ne']; ring
  calc (r : ℝ) * Chebyshev.theta (shellY r R)
      ≤ (r : ℝ) * (2 * shellY r R) := mul_le_mul_of_nonneg_left hth hr_pos.le
    _ = 1 / 4 * Real.log R := heq

private def crtBlock (d M : ℕ) (a : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.image (fun t : Fin d → Fin M ↦ fun i ↦ (M : ℤ) * a i + (t i : ℤ))

private lemma card_crtBlock (d M : ℕ) (a : Fin d → ℤ) : (crtBlock d M a).card = M ^ d := by
  rw [crtBlock, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h; funext i; apply Fin.ext
    have hi : ((t₁ i : ℕ) : ℤ) = ((t₂ i : ℕ) : ℤ) := add_left_cancel (congrFun h i)
    exact_mod_cast hi

private lemma disjoint_crtBlock {d M : ℕ} {a₁ a₂ : Fin d → ℤ} (hne : a₁ ≠ a₂) :
    Disjoint (crtBlock d M a₁) (crtBlock d M a₂) := by
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rcases Finset.mem_image.mp hn₁ with ⟨t₁, _, rfl⟩
  rcases Finset.mem_image.mp hn₂ with ⟨t₂, _, hEq⟩
  apply hne; funext i
  have hi := congrFun hEq i
  have ht1 : (0 : ℤ) ≤ (t₁ i : ℤ) ∧ (t₁ i : ℤ) < (M : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast (t₁ i).isLt⟩
  have ht2 : (0 : ℤ) ≤ (t₂ i : ℤ) ∧ (t₂ i : ℤ) < (M : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast (t₂ i).isLt⟩
  have hdiv : ((M : ℤ) * a₂ i + (t₂ i : ℤ)) / (M : ℤ) =
      ((M : ℤ) * a₁ i + (t₁ i : ℤ)) / (M : ℤ) := congrArg (· / (M : ℤ)) hi
  have hM_pos : (0 : ℤ) < (M : ℤ) := by omega
  rw [Int.mul_add_ediv_left _ _ hM_pos.ne', Int.mul_add_ediv_left _ _ hM_pos.ne',
    Int.ediv_eq_zero_of_lt ht2.1 ht2.2, Int.ediv_eq_zero_of_lt ht1.1 ht1.2,
    add_zero, add_zero] at hdiv
  exact hdiv.symm

private lemma mem_crtBlock_ediv {d M : ℕ} (hM : 0 < M) (n : Fin d → ℤ) :
    n ∈ crtBlock d M (fun i ↦ n i / (M : ℤ)) := by
  have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine Finset.mem_image.mpr ⟨fun i ↦ ⟨(n i % (M : ℤ)).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
  · have hlt := Int.emod_lt_of_pos (n i) hM_pos
    have hnn := Int.emod_nonneg (n i) hM_pos.ne'
    omega
  · funext i
    have hnn := Int.emod_nonneg (n i) hM_pos.ne'
    have hto : ((n i % (M : ℤ)).toNat : ℤ) = n i % (M : ℤ) := Int.toNat_of_nonneg hnn
    rw [hto, Int.mul_ediv_add_emod]

private lemma card_crtBlock_uncovered {d r : ℕ} (S : Finset Nat.Primes) (a : Fin d → ℤ)
    (v : ModelSpace d r) :
    let M : ℕ := ∏ p ∈ S, (p : ℕ) ^ r
    (((crtBlock d M a).filter fun n ↦
        ∀ p ∈ S, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p).card : ℝ) =
      (M : ℝ) ^ d * ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ))) := by
  intro M
  have hM_pos : 0 < M := prod_primeSet_pos r S
  have : NeZero M := ⟨hM_pos.ne'⟩
  have (p : Nat.Primes) : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.prop.ne_zero⟩
  have (p : S) : NeZero ((p.1 : ℕ) ^ r) := ⟨pow_ne_zero r p.1.prop.ne_zero⟩
  let e₁ : (Fin d → Fin M) ≃ (Fin d → ZMod M) :=
    { toFun := fun t j ↦ ((t j : ℕ) : ZMod M)
      invFun := fun z j ↦ ⟨(z j).val, ZMod.val_lt (z j)⟩
      left_inv := fun t ↦ by
        funext j; apply Fin.ext
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (t j).isLt]
      right_inv := fun z ↦ by
        funext j; exact ZMod.natCast_zmod_val (z j) }
  let e : (Fin d → Fin M) ≃ (∀ p : S, PrimeCoord d r p.1) := e₁.trans (crtPrimeSetEquiv d r S)
  have he_apply : ∀ (t : Fin d → Fin M) (p : S) (i : Fin d),
      e t p i = (((M : ℤ) * a i + (t i : ℤ) : ℤ) : ZMod ((p.1 : ℕ) ^ r)) := by
    intro t p i
    let x : Fin d → ℤ := fun j ↦ (M : ℤ) * a j + (t j : ℤ)
    have hx_mod : (fun j : Fin d ↦ (x j : ZMod M)) = e₁ t := by
      funext j
      simp [x, e₁]
    have hcrt := crtPrimeSetEquiv_intCast (d := d) (r := r) (S := S) x p i
    change crtPrimeSetEquiv d r S (e₁ t) p i = (x i : ZMod ((p.1 : ℕ) ^ r))
    rw [← hx_mod]
    exact hcrt
  have hcard_eq : ((crtBlock d M a).filter fun n ↦
      ∀ p ∈ S, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p).card =
      Fintype.card {w : ∀ p : S, PrimeCoord d r p.1 // ∀ p : S, w p ≠ v p.1} := by
    let g : (Fin d → Fin M) → (Fin d → ℤ) := fun t i ↦ (M : ℤ) * a i + (t i : ℤ)
    have hg_inj : Function.Injective g := fun t₁ t₂ h ↦ by
      funext i; apply Fin.ext
      have hi : ((t₁ i : ℕ) : ℤ) = ((t₂ i : ℕ) : ℤ) := add_left_cancel (congrFun h i)
      exact_mod_cast hi
    have hfilt : (crtBlock d M a).filter (fun n ↦
        ∀ p ∈ S, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p) =
        (Finset.univ.filter fun t : Fin d → Fin M ↦ ∀ p : S, e t p ≠ v p.1).image g := by
      ext n
      simp only [Finset.mem_filter, crtBlock, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨t, rfl⟩, hn⟩
        refine ⟨t, fun p ↦ ?_, rfl⟩
        have hfun : e t p = fun i : Fin d ↦ (g t i : ZMod ((p.1 : ℕ) ^ r)) :=
          funext (he_apply t p)
        rw [hfun]
        exact hn p.1 p.2
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, rfl⟩, fun p hp ↦ ?_⟩
        have hfun : e t ⟨p, hp⟩ = fun i : Fin d ↦ (g t i : ZMod ((p : ℕ) ^ r)) :=
          funext (he_apply t ⟨p, hp⟩)
        rw [← hfun]
        exact ht ⟨p, hp⟩
    rw [hfilt, Finset.card_image_of_injective _ hg_inj, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl)
  have hcard_pi : Fintype.card {w : ∀ p : S, PrimeCoord d r p.1 // ∀ p : S, w p ≠ v p.1} =
      ∏ p ∈ S, ((p : ℕ) ^ (d * r) - 1) := by
    let e_sub : {w : ∀ p : S, PrimeCoord d r p.1 // ∀ p : S, w p ≠ v p.1} ≃
        ∀ p : S, {u : PrimeCoord d r p.1 // u ≠ v p.1} :=
      { toFun := fun w p ↦ ⟨w.1 p, w.2 p⟩
        invFun := fun f ↦ ⟨fun p ↦ (f p).1, fun p ↦ (f p).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e_sub, Fintype.card_pi, Finset.prod_coe_sort S
      (fun p ↦ Fintype.card {u : PrimeCoord d r p // u ≠ v p})]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_unique, ← pow_mul, mul_comm r d]
  rw [hcard_eq, hcard_pi, Nat.cast_prod]
  have hM_prod : (M : ℝ) ^ d = ∏ p ∈ S, ((p : ℕ) : ℝ) ^ (d * r) := by
    simp only [M, Nat.cast_prod, Nat.cast_pow, ← Finset.prod_pow, ← pow_mul, mul_comm r d]
  rw [hM_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
  have h1_le : 1 ≤ (p : ℕ) ^ (d * r) := Nat.one_le_pow _ _ p.2.pos
  rw [Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one, Real.rpow_neg hp_pos.le, Real.rpow_natCast,
    mul_sub, mul_one, mul_inv_cancel₀ (pow_pos hp_pos (d * r)).ne']

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (T : Finset ι)
    (a : ι → ℝ) (ha : ∀ i ∈ T, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ T, a i ≤ ∏ i ∈ T, (1 - a i) ∧ ∏ i ∈ T, (1 - a i) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    have hai := ha i (Finset.mem_insert_self i T)
    have haT : ∀ j ∈ T, 0 ≤ a j ∧ a j ≤ 1 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    obtain ⟨hlo, hhi⟩ := ih haT
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hprod_nn : 0 ≤ ∏ j ∈ T, (1 - a j) :=
      Finset.prod_nonneg fun j hj ↦ by linarith [(haT j hj).2]
    have hsum_nn : 0 ≤ ∑ j ∈ T, a j := Finset.sum_nonneg fun j hj ↦ (haT j hj).1
    constructor
    · nlinarith only [hai.1, hai.2, hlo, hsum_nn]
    · nlinarith only [hai.1, hai.2, hhi, hprod_nn]

/-- CRT block-tiling bound for the uncovered window count up to primes $p \le y$. -/
theorem abs_uncoveredCount_sub_euler_le {d r : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {R y : ℝ} (v : ModelSpace d r) :
    let S : Finset Nat.Primes := primesUpTo ⌊y⌋₊
    let M : ℕ := ∏ p ∈ S, (p : ℕ) ^ r
    let h : ℝ := (d : ℝ) * (M : ℝ)
    |(uncoveredCount d r q R y v : ℝ) -
      (windowCount d q R : ℝ) * ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)))| ≤
      (windowCount d q R : ℝ) - (windowCount d q (R - h) : ℝ) := by
  intro S M h
  have hM_pos : 0 < M := prod_primeSet_pos r S
  let W := windowFinset d q R
  let U := uncoveredFinset d r q R y v
  let A_comp := (W.image fun n : Fin d → ℤ ↦ fun i ↦ n i / (M : ℤ)).filter
    fun a ↦ crtBlock d M a ⊆ W
  let W_comp := A_comp.biUnion (crtBlock d M)
  let W_incomp := W \ W_comp
  have hW_comp_sub : W_comp ⊆ W :=
    Finset.biUnion_subset.mpr fun a ha ↦ (Finset.mem_filter.mp ha).2
  have hA_disj : Set.PairwiseDisjoint (↑A_comp) (crtBlock d M) :=
    fun _ _ _ _ hne ↦ disjoint_crtBlock hne
  have hW_comp_card : W_comp.card = A_comp.card * M ^ d := by
    rw [Finset.card_biUnion hA_disj]
    simp [card_crtBlock]
  have hU_sub : U ⊆ W := by
    rw [show U = uncoveredFinset d r q R y v from rfl, uncoveredFinset_def]
    exact Finset.filter_subset _ W
  have hU_split : U.card = (U ∩ W_comp).card + (U ∩ W_incomp).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext n; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, W_incomp]
      constructor
      · intro hn; by_cases hc : n ∈ W_comp
        · exact Or.inl ⟨hn, hc⟩
        · exact Or.inr ⟨hn, hU_sub hn, hc⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _, _⟩) <;> exact hn
    · rw [Finset.disjoint_left]
      intro n h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have hU_comp_card : ((U ∩ W_comp).card : ℝ) =
      (W_comp.card : ℝ) * ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ))) := by
    have hbi : U ∩ W_comp = A_comp.biUnion fun a ↦ (crtBlock d M a).filter fun n ↦
        ∀ p ∈ S, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p := by
      ext n
      simp only [Finset.mem_inter, mem_uncoveredFinset_iff, Finset.mem_biUnion, Finset.mem_filter,
        U, W_comp, S]
      constructor
      · rintro ⟨⟨_, hunc⟩, ⟨a, ha, hna⟩⟩
        exact ⟨a, ha, hna, hunc⟩
      · rintro ⟨a, ha, hna, hunc⟩
        exact ⟨⟨(Finset.mem_filter.mp ha).2 hna, hunc⟩, ⟨a, ha, hna⟩⟩
    have hdisj_f : Set.PairwiseDisjoint (↑A_comp) (fun a ↦ (crtBlock d M a).filter fun n ↦
        ∀ p ∈ S, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p) :=
      fun a₁ ha₁ a₂ ha₂ hne ↦
        (hA_disj ha₁ ha₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hbi, Finset.card_biUnion hdisj_f, Nat.cast_sum]
    have hsum_eq : ∑ a ∈ A_comp, (((crtBlock d M a).filter fun n ↦
        ∀ p ∈ S, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p).card : ℝ) =
        ∑ _a ∈ A_comp, ((M : ℝ) ^ d *
          ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)))) :=
      Finset.sum_congr rfl fun a _ ↦ card_crtBlock_uncovered S a v
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hW_comp_card]
    push_cast; rfl
  have hWincomp_sub : W_incomp ⊆ W \ windowFinset d q (R - h) := by
    intro n hn
    rw [Finset.mem_sdiff] at hn ⊢
    refine ⟨hn.1, fun hn' ↦ ?_⟩
    let a : Fin d → ℤ := fun i ↦ n i / (M : ℤ)
    have ha_img : a ∈ W.image (fun m : Fin d → ℤ ↦ fun i ↦ m i / (M : ℤ)) :=
      Finset.mem_image_of_mem _ hn.1
    have hnot_sub : ¬ (crtBlock d M a ⊆ W) := fun hsub ↦
      hn.2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨ha_img, hsub⟩,
        mem_crtBlock_ediv hM_pos n⟩)
    rw [Finset.subset_iff] at hnot_sub
    push Not at hnot_sub
    obtain ⟨n', hn'_blk, hn'_notW⟩ := hnot_sub
    have hn_blk : n ∈ crtBlock d M a := mem_crtBlock_ediv hM_pos n
    rcases Finset.mem_image.mp hn_blk with ⟨t, _, hnt⟩
    rcases Finset.mem_image.mp hn'_blk with ⟨t', _, hnt'⟩
    have hdiff_le : lqNorm d q (fun i ↦ (n' i : ℝ) - (n i : ℝ)) ≤ h := by
      have h1 := lqNorm_antitone le_rfl hq (fun i ↦ (n' i : ℝ) - (n i : ℝ))
      rw [lqNorm_one] at h1
      calc lqNorm d q (fun i ↦ (n' i : ℝ) - (n i : ℝ))
          ≤ ∑ i : Fin d, |(n' i : ℝ) - (n i : ℝ)| := h1
        _ ≤ ∑ _i : Fin d, (M : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi1 := congrFun hnt i
            have hi2 := congrFun hnt' i
            have ht_lt : (t i : ℝ) < (M : ℝ) := by exact_mod_cast (t i).isLt
            have ht'_lt : (t' i : ℝ) < (M : ℝ) := by exact_mod_cast (t' i).isLt
            have ht_nn : (0 : ℝ) ≤ (t i : ℝ) := Nat.cast_nonneg _
            have ht'_nn : (0 : ℝ) ≤ (t' i : ℝ) := Nat.cast_nonneg _
            have hsub_eq : (n' i : ℝ) - (n i : ℝ) = (t' i : ℝ) - (t i : ℝ) := by
              rw [← hi2, ← hi1]; push_cast; ring
            rw [hsub_eq, abs_le]
            exact ⟨by linarith, by linarith⟩
        _ = h := by simp [h]
    have hn'_norm : lqNorm d q (fun i ↦ (n' i : ℝ)) ≤ R := by
      have htri : lqNorm d q (fun i ↦ (n' i : ℝ)) ≤
          lqNorm d q (fun i ↦ (n i : ℝ)) + lqNorm d q (fun i ↦ (n' i : ℝ) - (n i : ℝ)) := by
        have heq : (fun i : Fin d ↦ (n' i : ℝ)) =
            (fun i ↦ (n i : ℝ)) + (fun i ↦ (n' i : ℝ) - (n i : ℝ)) := by ext i; simp
        rw [heq]; exact lqNorm_add_le hq _ _
      have hn'_le := (mem_windowFinset_iff hq (R - h) n).mp hn'
      linarith
    exact hn'_notW ((mem_windowFinset_iff hq R n').mpr hn'_norm)
  let P : ℝ := ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)))
  have hP_bounds : 0 ≤ P ∧ P ≤ 1 := by
    have hsub := one_sub_sum_le_prod_one_sub S (fun p ↦ ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)))
      fun p _ ↦ ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le)
          (neg_nonpos.mpr (Nat.cast_nonneg _))⟩
    exact ⟨Finset.prod_nonneg fun p _ ↦ by
      have h1 : ((p : ℕ) : ℝ) ^ (-((d * r : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le)
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      linarith, hsub.2⟩
  have hW_eq : (W.card : ℝ) = (W_comp.card : ℝ) + (W_incomp.card : ℝ) := by
    have hsdiff := Finset.card_sdiff_add_card_eq_card hW_comp_sub
    have hsum : W_comp.card + W_incomp.card = W.card := by
      change W_incomp.card + W_comp.card = W.card at hsdiff; omega
    exact_mod_cast hsum.symm
  have hu_le : ((U ∩ W_incomp).card : ℝ) ≤ (W_incomp.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hb_le : (W_incomp.card : ℝ) ≤ (windowCount d q R : ℝ) - (windowCount d q (R - h) : ℝ) := by
    have hh_nn : 0 ≤ h := by positivity
    have hsub_R : windowFinset d q (R - h) ⊆ W := windowFinset_mono_R q (by linarith)
    have hcard_le : W_incomp.card ≤ (W \ windowFinset d q (R - h)).card :=
      Finset.card_le_card hWincomp_sub
    rw [Finset.card_sdiff_of_subset hsub_R] at hcard_le
    have hle_N : (windowFinset d q (R - h)).card ≤ W.card := Finset.card_le_card hsub_R
    have hcast : (W_incomp.card : ℝ) ≤ ((W.card - (windowFinset d q (R - h)).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rwa [Nat.cast_sub hle_N, ← windowCount_def, ← windowCount_def] at hcast
  have hdiff : (uncoveredCount d r q R y v : ℝ) - (windowCount d q R : ℝ) * P =
      ((U ∩ W_incomp).card : ℝ) - (W_incomp.card : ℝ) * P := by
    rw [uncoveredCount_def, show uncoveredFinset d r q R y v = U from rfl, hU_split, Nat.cast_add,
      hU_comp_card, windowCount_def, show windowFinset d q R = W from rfl, hW_eq]
    ring
  rw [hdiff]
  have hu_nn : (0 : ℝ) ≤ ((U ∩ W_incomp).card : ℝ) := Nat.cast_nonneg _
  have hbP_nn : 0 ≤ (W_incomp.card : ℝ) * P := mul_nonneg (Nat.cast_nonneg _) hP_bounds.1
  have hbP_le : (W_incomp.card : ℝ) * P ≤ (W_incomp.card : ℝ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) hP_bounds.2
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hb_le

/-- Dimension-uniform boundary-layer ratio estimate for $\ell_q$-windows. -/
theorem boundary_ratio_le {d : ℕ} (hd : 1 ≤ d) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {R h : ℝ} (hR : 0 < R) (hh : 0 ≤ h)
    (hRhδ : 0 ≤ R - h - deltaConst d q)
    (hsmall : (d : ℝ) * (h + deltaConst d q) / R ≤ 1 / 4) :
    ((windowCount d q R : ℝ) - (windowCount d q (R - h) : ℝ)) / (windowCount d q R : ℝ) ≤
      3 * (d : ℝ) * (h + 2 * deltaConst d q) / R := by
  set δ := deltaConst d q
  have hδ_nn : 0 ≤ δ := deltaConst_nonneg d q
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hRδ_pos : (3 / 4 : ℝ) * R ≤ R - δ := by
    have h1 : (d : ℝ) * δ ≤ (d : ℝ) * (h + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (d : ℝ) * (h + δ) ≤ R / 4 := (div_le_iff₀ hR).mp hsmall |>.trans_eq (by ring)
    have h3 : δ ≤ (d : ℝ) * δ := le_mul_of_one_le_left hδ_nn hd_ge1
    linarith
  have hRh_nn : 0 ≤ R - h := by linarith
  have hs1 := lattice_sandwich (d := d) hq hR.le
  have hs2 := lattice_sandwich (d := d) hq hRh_nn
  have hvol_pos : 0 < unitBallVol d q := unitBallVol_pos d q
  rw [max_eq_right (by linarith : 0 ≤ R - δ)] at hs1
  rw [max_eq_right hRhδ] at hs2
  have hstep1 : ((windowCount d q R : ℝ) - (windowCount d q (R - h) : ℝ)) /
      (windowCount d q R : ℝ) ≤
      ((R + δ) ^ d - (R - h - δ) ^ d) / (R - δ) ^ d := by
    have hnum : (windowCount d q R : ℝ) - (windowCount d q (R - h) : ℝ) ≤
        unitBallVol d q * ((R + δ) ^ d - (R - h - δ) ^ d) := by linarith [hs1.2, hs2.1]
    have hden : unitBallVol d q * (R - δ) ^ d ≤ (windowCount d q R : ℝ) := hs1.1
    calc ((windowCount d q R : ℝ) - (windowCount d q (R - h) : ℝ)) / (windowCount d q R : ℝ)
        ≤ (unitBallVol d q * ((R + δ) ^ d - (R - h - δ) ^ d)) /
            (unitBallVol d q * (R - δ) ^ d) := by
          have hnum_nn : 0 ≤ (R + δ) ^ d - (R - h - δ) ^ d :=
            sub_nonneg.mpr (pow_le_pow_left₀ hRhδ (by linarith) d)
          exact div_le_div₀ (mul_nonneg hvol_pos.le hnum_nn) hnum
            (mul_pos hvol_pos (pow_pos (by linarith) d)) hden
      _ = ((R + δ) ^ d - (R - h - δ) ^ d) / (R - δ) ^ d :=
          mul_div_mul_left _ _ hvol_pos.ne'
  have hpow_diff : (R + δ) ^ d - (R - h - δ) ^ d ≤
      (h + 2 * δ) * (d : ℝ) * (R + δ) ^ (d - 1) := by
    have hpow := pow_sub_pow_le hRhδ (by linarith : R - h - δ ≤ R + δ) d hd
    rwa [show R + δ - (R - h - δ) = h + 2 * δ by ring] at hpow
  have hratio_pow : ((R + δ) / (R - δ)) ^ (d - 1) ≤ 2 := by
    have hbase : (R + δ) / (R - δ) ≤ Real.exp ((8 / 3 : ℝ) * δ / R) := by
      have h1 : (R + δ) / (R - δ) = 1 + 2 * δ / (R - δ) := by
        field_simp [(by linarith : R - δ ≠ 0)]; ring
      have h2 : 2 * δ / (R - δ) ≤ (8 / 3 : ℝ) * δ / R := by
        have hdiv : 2 * δ / (R - δ) ≤ 2 * δ / ((3 / 4 : ℝ) * R) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hRδ_pos
        linarith [show 2 * δ / ((3 / 4 : ℝ) * R) = (8 / 3 : ℝ) * δ / R by
          field_simp [hR.ne']; ring]
      calc (R + δ) / (R - δ) = 1 + 2 * δ / (R - δ) := h1
        _ ≤ 1 + (8 / 3 : ℝ) * δ / R := by linarith
        _ ≤ Real.exp ((8 / 3 : ℝ) * δ / R) := by
          linarith [Real.add_one_le_exp ((8 / 3 : ℝ) * δ / R)]
    have hexp_le : Real.exp (((d - 1 : ℕ) : ℝ) * ((8 / 3 : ℝ) * δ / R)) ≤ 2 := by
      have hd1_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
      have harg : ((d - 1 : ℕ) : ℝ) * ((8 / 3 : ℝ) * δ / R) ≤ 2 / 3 := by
        have hδ_small : (d : ℝ) * δ / R ≤ 1 / 4 := by
          have : (d : ℝ) * δ ≤ (d : ℝ) * (h + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          exact (div_le_div_of_nonneg_right this hR.le).trans hsmall
        calc ((d - 1 : ℕ) : ℝ) * ((8 / 3 : ℝ) * δ / R)
            ≤ (d : ℝ) * ((8 / 3 : ℝ) * δ / R) := mul_le_mul_of_nonneg_right hd1_le (by positivity)
          _ = (8 / 3 : ℝ) * ((d : ℝ) * δ / R) := by ring
          _ ≤ (8 / 3 : ℝ) * (1 / 4 : ℝ) := by linarith
          _ = 2 / 3 := by norm_num
      have hexp23 : Real.exp (2 / 3 : ℝ) ≤ 2 := by
        have h3 : (Real.exp (2 / 3 : ℝ)) ^ 3 ≤ 2 ^ 3 := by
          rw [← Real.exp_nat_mul]
          have h2 : Real.exp 2 < 8 := by
            have he := Real.exp_one_lt_d9
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith only [he, Real.exp_pos 1]
          norm_num; linarith
        exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le zero_le_two (by norm_num)).mp h3
      exact (Real.exp_le_exp.mpr harg).trans hexp23
    calc ((R + δ) / (R - δ)) ^ (d - 1)
        ≤ (Real.exp ((8 / 3 : ℝ) * δ / R)) ^ (d - 1) :=
          pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hbase (d - 1)
      _ = Real.exp (((d - 1 : ℕ) : ℝ) * ((8 / 3 : ℝ) * δ / R)) := (Real.exp_nat_mul _ _).symm
      _ ≤ 2 := hexp_le
  have hpow_split : (R - δ) ^ d = (R - δ) * (R - δ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  calc ((windowCount d q R : ℝ) - (windowCount d q (R - h) : ℝ)) / (windowCount d q R : ℝ)
      ≤ ((R + δ) ^ d - (R - h - δ) ^ d) / (R - δ) ^ d := hstep1
    _ ≤ ((h + 2 * δ) * (d : ℝ) * (R + δ) ^ (d - 1)) / ((R - δ) * (R - δ) ^ (d - 1)) := by
        rw [← hpow_split]
        exact div_le_div_of_nonneg_right hpow_diff (pow_nonneg (by linarith) d)
    _ = ((h + 2 * δ) * (d : ℝ) / (R - δ)) * ((R + δ) / (R - δ)) ^ (d - 1) := by
        rw [div_pow]; field_simp [(by linarith : R - δ ≠ 0)]
    _ ≤ ((h + 2 * δ) * (d : ℝ) / ((3 / 4 : ℝ) * R)) * 2 := by
        refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hRδ_pos)
          hratio_pow (pow_nonneg (div_nonneg (by linarith) (by linarith)) _) (by positivity)
    _ ≤ 3 * (d : ℝ) * (h + 2 * δ) / R := by
        have heq : (h + 2 * δ) * (d : ℝ) / ((3 / 4 : ℝ) * R) * 2 =
            (8 / 3 : ℝ) * (d : ℝ) * (h + 2 * δ) / R := by field_simp [hR.ne']; ring
        rw [heq]
        have hnn : 0 ≤ (d : ℝ) * (h + 2 * δ) := by positivity
        exact div_le_div_of_nonneg_right (by linarith) hR.le

private lemma tsum_prime_gt_rpow_inv_le_three_div {s : ℕ} (hs : 2 ≤ s) {y : ℝ} (hy : 2 ≤ y) :
    (∑' p : Nat.Primes, if y < (p : ℝ) then (((p : ℕ) : ℝ) ^ (s : ℝ))⁻¹ else 0) ≤
      3 / ((s : ℝ) * y) := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  have hy1 : 1 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have h1 := tsum_prime_gt_rpow_inv_le hy1 hs1
  have hs_le_pow : (s : ℝ) ≤ y ^ (s - 1) := by
    have h2pow : s ≤ 2 ^ (s - 1) := by
      have : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ s)] using this (s - 1)
    calc (s : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by exact_mod_cast h2pow
      _ ≤ y ^ (s - 1) := pow_le_pow_left₀ zero_le_two hy (s - 1)
  have hterm1 : y ^ (-(s : ℝ)) ≤ 1 / ((s : ℝ) * y) := by
    have hpow : y ^ (s : ℝ) = y ^ (s - 1) * y := by
      rw [Real.rpow_natCast]; conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    rw [Real.rpow_neg hy_pos.le, hpow, one_div]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hs_le_pow hy_pos.le)
  have hterm2 : y ^ (1 - (s : ℝ)) / ((s : ℝ) - 1) ≤ 2 / ((s : ℝ) * y) := by
    have hpow_ge : y ^ (s - 2) ≥ 1 := one_le_pow₀ hy1
    have hy_eq : y ^ (1 - (s : ℝ)) = (y * y ^ (s - 2))⁻¹ := by
      rw [show (1 : ℝ) - (s : ℝ) = -(((s - 1 : ℕ) : ℝ)) by
          rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring,
        Real.rpow_neg hy_pos.le, Real.rpow_natCast]
      congr 1; conv_lhs => rw [show s - 1 = (s - 2) + 1 by omega, pow_succ, mul_comm]
    have hs_ratio : (s : ℝ) ≤ 2 * ((s : ℝ) - 1) := by
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hmul_pos : 0 < y * y ^ (s - 2) * ((s : ℝ) - 1) := by positivity
    rw [hy_eq, div_eq_mul_inv, ← mul_inv, div_eq_mul_inv,
      inv_le_iff_one_le_mul₀' hmul_pos]
    rw [show y * y ^ (s - 2) * ((s : ℝ) - 1) * (2 * ((s : ℝ) * y)⁻¹) =
        (2 * ((s : ℝ) - 1) * (y * y ^ (s - 2))) / ((s : ℝ) * y) by ring]
    rw [one_le_div (by positivity)]
    have hy_le : y ≤ y * y ^ (s - 2) := le_mul_of_one_le_right hy_pos.le hpow_ge
    nlinarith only [hs_ratio, hy_le, hy_pos, hs1]
  have hsum_eq : 1 / ((s : ℝ) * y) + 2 / ((s : ℝ) * y) = 3 / ((s : ℝ) * y) := by ring
  linarith

/-- Truncation error for the finite Euler product $\prod_{p \le y}(1 - p^{-s}) - \zeta(s)^{-1}$. -/
theorem abs_prod_primesUpTo_sub_inv_zetaReal_le {s : ℕ} (hs : 2 ≤ s) {y : ℝ} (hy : 2 ≤ y) :
    |(∏ p ∈ primesUpTo ⌊y⌋₊, (1 - ((p : ℕ) : ℝ) ^ (-(s : ℝ)))) - (zetaReal (s : ℝ))⁻¹| ≤
      3 / ((s : ℝ) * y) := by
  have hs1 : (1 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 1 < s)
  let S : Finset Nat.Primes := primesUpTo ⌊y⌋₊
  let P : ℝ := ∏ p ∈ S, (1 - ((p : ℕ) : ℝ) ^ (-(s : ℝ)))
  let tail : ℝ := ∑' p : Nat.Primes, if y < (p : ℝ) then (((p : ℕ) : ℝ) ^ (s : ℝ))⁻¹ else 0
  have hP_bounds : 0 ≤ P ∧ P ≤ 1 := by
    have h := one_sub_sum_le_prod_one_sub S (fun p ↦ ((p : ℕ) : ℝ) ^ (-(s : ℝ))) fun p _ ↦
      ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le)
          (neg_nonpos.mpr (Nat.cast_nonneg _))⟩
    exact ⟨Finset.prod_nonneg fun p _ ↦ by
      have : ((p : ℕ) : ℝ) ^ (-(s : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le)
          (neg_nonpos.mpr (Nat.cast_nonneg _))
      linarith, h.2⟩
  have hsum_tail := summable_prime_gt_rpow_inv y hs1
  have hhasProd := hasProd_inv_zetaReal hs1
  have hev_lo : ∀ᶠ F : Finset Nat.Primes in atTop,
      P - tail ≤ ∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-(s : ℝ))) := by
    filter_upwards [eventually_atTop.mpr ⟨S, fun _ h ↦ h⟩] with F hSF
    rw [← Finset.prod_sdiff hSF]
    have hT := one_sub_sum_le_prod_one_sub (F \ S) (fun p ↦ ((p : ℕ) : ℝ) ^ (-(s : ℝ)))
      fun p _ ↦ ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le)
          (neg_nonpos.mpr (Nat.cast_nonneg _))⟩
    have hsum_le : ∑ p ∈ F \ S, ((p : ℕ) : ℝ) ^ (-(s : ℝ)) ≤ tail := by
      have heq : ∑ p ∈ F \ S, ((p : ℕ) : ℝ) ^ (-(s : ℝ)) =
          ∑ p ∈ F \ S, if y < (p : ℝ) then (((p : ℕ) : ℝ) ^ (s : ℝ))⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_notS : p ∉ S := (Finset.mem_sdiff.mp hp).2
        have hgt : y < (p : ℝ) := by
          by_contra hle; push Not at hle
          exact hp_notS ((mem_primesUpTo_floor_iff p y).mpr hle)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, Real.rpow_neg (Nat.cast_nonneg _)]
      rw [heq]
      exact hsum_tail.sum_le_tsum (F \ S) fun p _ ↦ by split_ifs <;> positivity
    have h1 : 1 - tail ≤ ∏ p ∈ F \ S, (1 - ((p : ℕ) : ℝ) ^ (-(s : ℝ))) := by linarith [hT.1]
    have htail_nn : 0 ≤ tail := tsum_nonneg fun p ↦ by split_ifs <;> positivity
    calc P - tail ≤ P * (1 - tail) := by nlinarith only [hP_bounds.2, htail_nn]
      _ ≤ P * ∏ p ∈ F \ S, (1 - ((p : ℕ) : ℝ) ^ (-(s : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hP_bounds.1
      _ = (∏ p ∈ F \ S, (1 - ((p : ℕ) : ℝ) ^ (-(s : ℝ)))) * P := mul_comm _ _
  have hev_hi : ∀ᶠ F : Finset Nat.Primes in atTop,
      ∏ p ∈ F, (1 - ((p : ℕ) : ℝ) ^ (-(s : ℝ))) ≤ P := by
    filter_upwards [eventually_atTop.mpr ⟨S, fun _ h ↦ h⟩] with F hSF
    rw [← Finset.prod_sdiff hSF]
    have hT := one_sub_sum_le_prod_one_sub (F \ S) (fun p ↦ ((p : ℕ) : ℝ) ^ (-(s : ℝ)))
      fun p _ ↦ ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_le)
          (neg_nonpos.mpr (Nat.cast_nonneg _))⟩
    exact mul_le_of_le_one_left hP_bounds.1 hT.2
  have hlo : P - tail ≤ (zetaReal (s : ℝ))⁻¹ := ge_of_tendsto hhasProd hev_lo
  have hhi : (zetaReal (s : ℝ))⁻¹ ≤ P := le_of_tendsto hhasProd hev_hi
  have htail_bd := tsum_prime_gt_rpow_inv_le_three_div hs hy
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Elementary logarithm inequality $-\log(1 - u) \le 2u$ for $0 \le u \le 1/2$. -/
theorem neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  rw [← Real.log_inv]
  calc Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    _ = u / (1 - u) := by field_simp [hpos.ne']; ring
    _ ≤ u / (1 / 2) := div_le_div_of_nonneg_left hu0 (by norm_num) (by linarith)
    _ = 2 * u := by ring

/-- Intermediate-prime covering bound between cutoffs $y(R)$ and $(2R)^{1/r}$. -/
theorem intermediate_primes_cover_bound {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hdr : 1 < d * r) {q : ℝ≥0∞} (hq : 1 ≤ q) {R : ℝ}
    (hR2 : shellR2 r ≤ R)
    (hdR : (d : ℝ) ≤ c8Const r * (Real.log R) ^ r)
    (hdδR : (d : ℝ) * deltaConst d q / R ≤ 1 / 2)
    (hlog_cond : Real.log 2 + 2 * (r : ℝ) * Real.log (Real.log R) ≤ Real.log R / 4)
    (v : ModelSpace d r) :
    let y := shellY r R
    let z := (2 * R) ^ (1 / (r : ℝ))
    (uncoveredCount d r q R y v : ℝ) - (uncoveredCount d r q R z v : ℝ) ≤
      (24 * Real.exp 2 + 8) * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
  classical
  intro y z
  have hR_pos : 0 < R := (shellR2_pos r).trans_le hR2
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hs_ge2 : 2 ≤ d * r := by omega
  have hT_pos : 0 < Real.log R := by
    have : 16 * (r : ℝ) ≤ Real.log R := by
      rw [← Real.log_exp (16 * (r : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (by simpa [shellR2_def] using hR2)
    linarith
  have hy2 : 2 ≤ y := by
    rw [show y = shellY r R from rfl, shellY_def, le_div_iff₀ (by positivity)]
    have : 16 * (r : ℝ) ≤ Real.log R := by
      rw [← Real.log_exp (16 * (r : ℝ))]
      exact Real.log_le_log (Real.exp_pos _) (by simpa [shellR2_def] using hR2)
    linarith
  have hy_le_z : y ≤ z := by
    have harg : y < Real.log R / (r : ℝ) := by
      rw [show y = shellY r R from rfl, shellY_def]
      have : 0 < Real.log R / (r : ℝ) := div_pos hT_pos hr_pos
      linarith [show Real.log R / (8 * (r : ℝ)) = (Real.log R / (r : ℝ)) / 8 by ring]
    have h1 : y < Real.exp (Real.log R / (r : ℝ)) :=
      harg.trans (by linarith [Real.add_one_le_exp (Real.log R / (r : ℝ))])
    have h2 : Real.exp (Real.log R / (r : ℝ)) = R ^ (1 / (r : ℝ)) := by
      rw [Real.rpow_def_of_pos hR_pos]; congr 1; ring
    have h3 : R ^ (1 / (r : ℝ)) ≤ z :=
      Real.rpow_le_rpow hR_pos.le (by linarith) (by positivity)
    linarith
  let Sy := primesUpTo ⌊y⌋₊
  let Sz := primesUpTo ⌊z⌋₊
  let liftV (p : Nat.Primes) : Fin d → ℤ := fun i ↦ ((v p i).val : ℤ)
  have hcard_diff : uncoveredCount d r q R y v - uncoveredCount d r q R z v ≤
      ∑ p ∈ Sz \ Sy, (cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card := by
    have hsub := uncoveredFinset_anti_cutoff (d := d) (r := r) (q := q) (R := R) hy_le_z v
    rw [uncoveredCount_def, uncoveredCount_def, ← Finset.card_sdiff_of_subset hsub]
    have hcov : uncoveredFinset d r q R y v \ uncoveredFinset d r q R z v ⊆
        (Sz \ Sy).biUnion (fun p ↦ cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)) := by
      intro n hn
      rw [Finset.mem_sdiff, mem_uncoveredFinset_iff, mem_uncoveredFinset_iff] at hn
      rcases hn with ⟨⟨hnW, hny⟩, hnot⟩
      have hnot_all : ¬ ∀ p ∈ Sz, (fun i : Fin d ↦ (n i : ZMod ((p : ℕ) ^ r))) ≠ v p :=
        fun h ↦ hnot ⟨hnW, h⟩
      push Not at hnot_all
      obtain ⟨p, hpSz, hcong⟩ := hnot_all
      have hp_notSy : p ∉ Sy := fun hpSy ↦ hny p hpSy hcong
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpSz, hp_notSy⟩, ?_⟩
      rw [mem_cosetWindowFinset_iff hq]
      refine ⟨(mem_windowFinset_iff hq R n).mp hnW, fun i ↦ ?_⟩
      have : NeZero ((p : ℕ) ^ r) := ⟨pow_ne_zero r p.2.ne_zero⟩
      have hi := congrFun hcong i
      simpa [liftV, ZMod.natCast_zmod_val] using hi
    exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hcast_diff : (uncoveredCount d r q R y v : ℝ) - (uncoveredCount d r q R z v : ℝ) ≤
      ∑ p ∈ Sz \ Sy, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ) := by
    have hle := uncoveredCount_anti_cutoff (d := d) (r := r) (q := q) (R := R) hy_le_z v
    have h1 : ((uncoveredCount d r q R y v - uncoveredCount d r q R z v : ℕ) : ℝ) ≤
        ((∑ p ∈ Sz \ Sy, (cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_diff
    rwa [Nat.cast_sub hle, Nat.cast_sum] at h1
  set δ := deltaConst d q
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (half_le_deltaConst hd hq)
  have hδ_le : δ ≤ (d : ℝ) / 2 := deltaConst_le_half_dim hd hq
  have hRδ_ge : R / 2 ≤ R - δ := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : δ ≤ (d : ℝ) * δ := le_mul_of_one_le_left hδ_pos.le hd1
    have h2 : (d : ℝ) * δ ≤ R / 2 := (div_le_iff₀ hR_pos).mp hdδR |>.trans_eq (by ring)
    linarith
  have hN_lo : unitBallVol d q * (R - δ) ^ d ≤ (windowCount d q R : ℝ) := by
    have hs := (lattice_sandwich (d := d) hq hR_pos.le).1
    rwa [max_eq_right (by linarith : 0 ≤ R - δ)] at hs
  have hvol_pos : 0 < unitBallVol d q := unitBallVol_pos d q
  have hN_pos : 0 < (windowCount d q R : ℝ) :=
    lt_of_lt_of_le (mul_pos hvol_pos (pow_pos (by linarith) d)) hN_lo
  have hcap_norm : ∀ p : Nat.Primes,
      ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ) ≤
        (windowCount d q R : ℝ) * ((R / ((p : ℕ) : ℝ) ^ r + δ) / (R - δ)) ^ d := by
    intro p
    have hm : 1 ≤ (p : ℕ) ^ r := Nat.one_le_pow r (p : ℕ) p.2.pos
    have hc := cosetWindow_card_le (d := d) hq hR_pos.le hm (liftV p)
    rw [Nat.cast_pow] at hc
    rw [div_pow]
    have hRδ_pow : 0 < (R - δ) ^ d := pow_pos (by linarith) d
    calc ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ)
        ≤ unitBallVol d q * (R / ((p : ℕ) : ℝ) ^ r + δ) ^ d := hc
      _ = (unitBallVol d q * (R - δ) ^ d) *
            ((R / ((p : ℕ) : ℝ) ^ r + δ) ^ d / (R - δ) ^ d) := by
          field_simp [hRδ_pow.ne']
      _ ≤ (windowCount d q R : ℝ) * ((R / ((p : ℕ) : ℝ) ^ r + δ) ^ d / (R - δ) ^ d) :=
          mul_le_mul_of_nonneg_right hN_lo (by positivity)
  let F₁ := (Sz \ Sy).filter fun p : Nat.Primes ↦ ((p : ℕ) : ℝ) ^ r ≤ R / ((d : ℝ) * δ)
  let F₂ := (Sz \ Sy).filter fun p : Nat.Primes ↦ ¬ (((p : ℕ) : ℝ) ^ r ≤ R / ((d : ℝ) * δ))
  have hsplit_sum :
      ∑ p ∈ Sz \ Sy, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ) =
        (∑ p ∈ F₁, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ)) +
        (∑ p ∈ F₂, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (Sz \ Sy) _ _).symm
  have hF₁_bound :
      ∑ p ∈ F₁, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ) ≤
        (24 * Real.exp 2) * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
    have hterm : ∀ p ∈ F₁,
        ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ) ≤
          (windowCount d q R : ℝ) * Real.exp 2 * (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ := by
      intro p hp
      have hpr : ((p : ℕ) : ℝ) ^ r ≤ R / ((d : ℝ) * δ) := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.pos
      have hpr_pos : 0 < ((p : ℕ) : ℝ) ^ r := pow_pos hp_pos r
      have h1 : (R / ((p : ℕ) : ℝ) ^ r + δ) / (R - δ) =
          (((p : ℕ) : ℝ) ^ r)⁻¹ * (1 + δ * ((p : ℕ) : ℝ) ^ r / R) * (1 - δ / R)⁻¹ := by
        have h1m : 1 - δ / R ≠ 0 := by
          have : δ / R ≤ 1 / 2 := (div_le_iff₀ hR_pos).mpr (by linarith)
          linarith
        field_simp [hpr_pos.ne', hR_pos.ne', (by linarith : R - δ ≠ 0), h1m]
      have hfac1 : (1 + δ * ((p : ℕ) : ℝ) ^ r / R) ^ d ≤ Real.exp 1 := by
        have hu : δ * ((p : ℕ) : ℝ) ^ r / R ≤ 1 / (d : ℝ) := by
          rw [div_le_div_iff₀ hR_pos hd_pos, one_mul]
          have h := (le_div_iff₀ (mul_pos hd_pos hδ_pos)).mp hpr
          linarith
        calc (1 + δ * ((p : ℕ) : ℝ) ^ r / R) ^ d
            ≤ (Real.exp (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity)
              ((by linarith : 1 + δ * ((p : ℕ) : ℝ) ^ r / R ≤ 1 + 1 / (d : ℝ)).trans
                (by linarith [Real.add_one_le_exp (1 / (d : ℝ))])) d
          _ = Real.exp ((d : ℝ) * (1 / (d : ℝ))) := (Real.exp_nat_mul _ d).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hd_pos.ne']
      have hfac2 : ((1 - δ / R)⁻¹) ^ d ≤ Real.exp 1 := by
        have hδR_le : δ / R ≤ 1 / 2 := (div_le_iff₀ hR_pos).mpr (by linarith)
        have hpos : 0 < 1 - δ / R := by linarith
        have hbase : (1 - δ / R)⁻¹ ≤ Real.exp (2 * δ / R) := by
          rw [← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
          exact Real.exp_le_exp.mpr
            (by simpa [mul_div_assoc] using
              neg_log_one_sub_le_two_mul (div_nonneg hδ_pos.le hR_pos.le) hδR_le)
        calc ((1 - δ / R)⁻¹) ^ d
            ≤ (Real.exp (2 * δ / R)) ^ d := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hbase d
          _ = Real.exp ((d : ℝ) * (2 * δ / R)) := (Real.exp_nat_mul _ d).symm
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
              rw [show (d : ℝ) * (2 * δ / R) = 2 * ((d : ℝ) * δ / R) by ring]; linarith)
      have hpow_fac : ((R / ((p : ℕ) : ℝ) ^ r + δ) / (R - δ)) ^ d ≤
          Real.exp 2 * (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ := by
        rw [h1, mul_pow, mul_pow, inv_pow, ← pow_mul, mul_comm r d, ← Real.rpow_natCast]
        have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have hmul_le : (1 + δ * ((p : ℕ) : ℝ) ^ r / R) ^ d * ((1 - δ / R)⁻¹) ^ d ≤ Real.exp 2 := by
          have hδR_le : δ / R ≤ 1 / 2 := (div_le_iff₀ hR_pos).mpr (by linarith)
          rw [← he2]
          exact mul_le_mul hfac1 hfac2 (pow_nonneg (inv_nonneg.mpr (by linarith)) d)
            (Real.exp_pos 1).le
        have hnn : (0 : ℝ) ≤ (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ := by positivity
        calc (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ *
              (1 + δ * ((p : ℕ) : ℝ) ^ r / R) ^ d * ((1 - δ / R)⁻¹) ^ d
            = (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ *
                ((1 + δ * ((p : ℕ) : ℝ) ^ r / R) ^ d * ((1 - δ / R)⁻¹) ^ d) := by ring
          _ ≤ (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ * Real.exp 2 :=
              mul_le_mul_of_nonneg_left hmul_le hnn
          _ = Real.exp 2 * (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ := mul_comm _ _
      calc ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ)
          ≤ (windowCount d q R : ℝ) * ((R / ((p : ℕ) : ℝ) ^ r + δ) / (R - δ)) ^ d := hcap_norm p
        _ ≤ (windowCount d q R : ℝ) * (Real.exp 2 * (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left hpow_fac hN_pos.le
        _ = (windowCount d q R : ℝ) * Real.exp 2 *
              (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ := by ring
    have hsum_F1 : ∑ p ∈ F₁, (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ ≤
        ∑' p : Nat.Primes, if y < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0 := by
      have heq : ∑ p ∈ F₁, (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ =
          ∑ p ∈ F₁, if y < (p : ℝ) then (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_notSy : p ∉ Sy := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
        have hgt : y < (p : ℝ) := by
          by_contra hle; push Not at hle
          exact hp_notSy ((mem_primesUpTo_floor_iff p y).mpr hle)
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hgt h).symm
      rw [heq]
      exact (summable_prime_gt_rpow_inv y (by exact_mod_cast hdr)).sum_le_tsum F₁ fun p _ ↦ by
        split_ifs <;> positivity
    have htail := tsum_prime_gt_rpow_inv_le_three_div hs_ge2 hy2
    have hsy : 3 / (((d * r : ℕ) : ℝ) * y) = 24 / ((d : ℝ) * Real.log R) := by
      rw [show y = shellY r R from rfl, shellY_def, Nat.cast_mul]
      field_simp [hd_pos.ne', hr_pos.ne', hT_pos.ne']; ring
    calc ∑ p ∈ F₁, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ)
        ≤ ∑ p ∈ F₁, (windowCount d q R : ℝ) * Real.exp 2 *
            (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ := Finset.sum_le_sum hterm
      _ = (windowCount d q R : ℝ) * Real.exp 2 *
            ∑ p ∈ F₁, (((p : ℕ) : ℝ) ^ ((d * r : ℕ) : ℝ))⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ (windowCount d q R : ℝ) * Real.exp 2 * (24 / ((d : ℝ) * Real.log R)) :=
          mul_le_mul_of_nonneg_left (hsum_F1.trans (htail.trans_eq hsy)) (by positivity)
      _ = (24 * Real.exp 2) * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by ring
  have hF₂_bound :
      ∑ p ∈ F₂, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ) ≤
        8 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by
    by_cases hd1 : d = 1
    · have hF2_empty : F₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hpSz : p ∈ Sz := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
        have hnot : ¬ (((p : ℕ) : ℝ) ^ r ≤ R / ((d : ℝ) * δ)) := (Finset.mem_filter.mp hp).2
        have hδ1 : δ = 1 / 2 := le_antisymm
          (by rw [hd1] at hδ_le; norm_num at hδ_le; exact hδ_le)
          (half_le_deltaConst hd hq)
        have hpr_le : ((p : ℕ) : ℝ) ^ r ≤ 2 * R := by
          have := (prime_le_two_mul_rpow_inv_iff hr hR_pos.le p).mp
            ((mem_primesUpTo_floor_iff p z).mp hpSz)
          simpa [Nat.cast_pow] using this
        have hrhs : R / ((d : ℝ) * δ) = 2 * R := by rw [hd1, hδ1]; norm_num; ring
        exact hnot (hrhs ▸ hpr_le)
      rw [hF2_empty, Finset.sum_empty]
      positivity
    · have hd2 : 2 ≤ d := by omega
      have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hterm2 : ∀ p ∈ F₂,
          ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ) ≤
            (windowCount d q R : ℝ) * (2 * (d : ℝ) ^ 2 / R) ^ d := by
        intro p hp
        have hgt : R / ((d : ℝ) * δ) < ((p : ℕ) : ℝ) ^ r := not_le.mp (Finset.mem_filter.mp hp).2
        have hRpr_lt : R / ((p : ℕ) : ℝ) ^ r < (d : ℝ) * δ := by
          have hp_pos : 0 < ((p : ℕ) : ℝ) ^ r := pow_pos (by exact_mod_cast p.2.pos) r
          rw [div_lt_iff₀ hp_pos]
          have := (div_lt_iff₀ (mul_pos hd_pos hδ_pos)).mp hgt
          linarith
        have hnum : R / ((p : ℕ) : ℝ) ^ r + δ ≤ (d : ℝ) ^ 2 := by
          nlinarith only [hRpr_lt, hδ_le, hd2_r]
        have hfrac : (R / ((p : ℕ) : ℝ) ^ r + δ) / (R - δ) ≤ 2 * (d : ℝ) ^ 2 / R := by
          calc (R / ((p : ℕ) : ℝ) ^ r + δ) / (R - δ)
              ≤ (d : ℝ) ^ 2 / (R / 2) :=
                div_le_div₀ (by positivity) hnum (by positivity) hRδ_ge
            _ = 2 * (d : ℝ) ^ 2 / R := by field_simp [hR_pos.ne']
        have hfrac_nn : 0 ≤ (R / ((p : ℕ) : ℝ) ^ r + δ) / (R - δ) :=
          div_nonneg (add_nonneg (div_nonneg hR_pos.le (by positivity)) hδ_pos.le) (by linarith)
        exact (hcap_norm p).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hfrac_nn hfrac d) hN_pos.le)
      have hF2_card : (F₂.card : ℝ) ≤ z := by
        have h1 : F₂.card ≤ Sz.card :=
          Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
        have h2 : Sz.card ≤ ⌊z⌋₊ := by
          have hsub : Sz.image (fun p : Nat.Primes ↦ (p : ℕ)) ⊆ Finset.Icc 1 ⌊z⌋₊ := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
            exact Finset.mem_Icc.mpr ⟨p.2.pos, mem_primesUpTo_iff.mp hp⟩
          have hci : (Sz.image (fun p : Nat.Primes ↦ (p : ℕ))).card = Sz.card :=
            Finset.card_image_of_injective Sz Nat.Primes.coe_nat_injective
          have hle := (Finset.card_le_card hsub).trans_eq (Nat.card_Icc 1 ⌊z⌋₊)
          omega
        exact (Nat.cast_le.mpr (h1.trans h2)).trans
          (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
      have hprod_exp : z * (2 * (d : ℝ) ^ 2 / R) ^ d ≤ 8 / ((d : ℝ) * Real.log R) := by
        have hz_pos : 0 < z := Real.rpow_pos_of_pos (by positivity) _
        have hbase_pos : 0 < 2 * (d : ℝ) ^ 2 / R := by positivity
        have hlog_lhs : Real.log (z * (2 * (d : ℝ) ^ 2 / R) ^ d) ≤
            Real.log 2 - (d : ℝ) * Real.log R / 4 := by
          rw [Real.log_mul hz_pos.ne' (pow_pos hbase_pos d).ne', Real.log_pow,
            Real.log_rpow (by positivity), Real.log_div (by positivity) hR_pos.ne',
            Real.log_mul two_ne_zero (pow_pos hd_pos 2).ne', Real.log_pow,
            Real.log_mul two_ne_zero hR_pos.ne']
          have hlogd : Real.log (d : ℝ) ≤ (r : ℝ) * Real.log (Real.log R) := by
            have hdle : (d : ℝ) ≤ (Real.log R) ^ r :=
              hdR.trans (mul_le_of_le_one_left (pow_nonneg hT_pos.le r) (c8Const_le_one hr))
            simpa [Real.log_pow] using Real.log_le_log hd_pos hdle
          have hinvr_le1 : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hr) hr_pos.le
          have h1 : (1 / (r : ℝ)) * Real.log 2 ≤ Real.log 2 :=
            mul_le_of_le_one_left (Real.log_pos one_lt_two).le hinvr_le1
          have h2 : (1 / (r : ℝ)) * Real.log R ≤ (d : ℝ) / 2 * Real.log R := by
            have : 1 / (r : ℝ) ≤ (d : ℝ) / 2 := by linarith
            exact mul_le_mul_of_nonneg_right this hT_pos.le
          have h3 : (d : ℝ) * (Real.log 2 + 2 * Real.log (d : ℝ)) ≤
              (d : ℝ) * (Real.log R / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ hd_pos.le
            linarith
          push_cast
          linarith
        have hexp_bound : Real.exp (Real.log 2 - (d : ℝ) * Real.log R / 4) ≤
            8 / ((d : ℝ) * Real.log R) := by
          rw [Real.exp_sub, Real.exp_log two_pos]
          have hx_pos : 0 < (d : ℝ) * Real.log R / 4 := by positivity
          have hexp_ge : (d : ℝ) * Real.log R / 4 ≤ Real.exp ((d : ℝ) * Real.log R / 4) := by
            linarith [Real.add_one_le_exp ((d : ℝ) * Real.log R / 4)]
          calc 2 / Real.exp ((d : ℝ) * Real.log R / 4)
              ≤ 2 / ((d : ℝ) * Real.log R / 4) :=
                div_le_div_of_nonneg_left zero_le_two hx_pos hexp_ge
            _ = 8 / ((d : ℝ) * Real.log R) := by field_simp [hd_pos.ne', hT_pos.ne']; ring
        rw [← Real.exp_log (mul_pos hz_pos (pow_pos hbase_pos d))]
        exact (Real.exp_le_exp.mpr hlog_lhs).trans hexp_bound
      calc ∑ p ∈ F₂, ((cosetWindowFinset d q R ((p : ℕ) ^ r) (liftV p)).card : ℝ)
          ≤ ∑ _p ∈ F₂, (windowCount d q R : ℝ) * (2 * (d : ℝ) ^ 2 / R) ^ d :=
            Finset.sum_le_sum hterm2
        _ = (F₂.card : ℝ) * ((windowCount d q R : ℝ) * (2 * (d : ℝ) ^ 2 / R) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ z * ((windowCount d q R : ℝ) * (2 * (d : ℝ) ^ 2 / R) ^ d) :=
            mul_le_mul_of_nonneg_right hF2_card (by positivity)
        _ = (windowCount d q R : ℝ) * (z * (2 * (d : ℝ) ^ 2 / R) ^ d) := by ring
        _ ≤ (windowCount d q R : ℝ) * (8 / ((d : ℝ) * Real.log R)) :=
            mul_le_mul_of_nonneg_left hprod_exp hN_pos.le
        _ = 8 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by ring
  have hadd : (24 * Real.exp 2) * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) +
      8 * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) =
      (24 * Real.exp 2 + 8) * (windowCount d q R : ℝ) / ((d : ℝ) * Real.log R) := by ring
  linarith [hcast_diff, hsplit_sum, hF₁_bound, hF₂_bound, hadd]

end UniformSurvivors

end Papers.arxiv_2609_25457
