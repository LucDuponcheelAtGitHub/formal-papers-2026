module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daeyeoul Kim, Zekiye Pinar Cihan, Zeynep
   Demirkol Ozkaya, Ilker Inam, "On a Diophantine Equation with Jacobsthal and Fibonacci
   Numbers", arXiv:2607.20763v1, https://arxiv.org/abs/2607.20763, DOI:
   https://doi.org/10.15672/hujms.1823402. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20763.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified High-Precision Logarithm and Convergent Bounds

This module establishes certified fixed-point integer approximations and rigorous error bounds for
the real logarithms, continued-fraction convergent denominators, and Fibonacci logarithms used in
the Dujella–Pethő reduction step of `arXiv:2607.20763v1`:

- High-precision (`10^{-100}` at scale `10^{105}`) constants `log2Hi`, `log3Hi`, `log5Hi`, and
  `logPhiHi` for $\log 2$, $\log 3$, $\log 5$, and $\log \varphi$
  (via $L_{260} = F_{259} + F_{261}$).
- Continued-fraction convergents `p91`, `q91`, `p92`, `q92`, `p93`, `q93` of
  $\tau = \log 2 / \log \varphi$ with nearest-integer distance bounds `distInt_tau_q91_lt`,
  `distInt_tau_q92_lt`, and `distInt_tau_q93_lt`.
- Mid-precision (`10^{-60}` at scale `10^{65}`) table `fibLogApprox` and `fibLogTable` for
  $\log F_k$ ($1 \le k \le 114$, `abs_log_fib_sub_le`).

## Source correspondence

- `Hjms-arxiv.tex` (Section 4, Dujella–Pethő reduction with
  $\tau = \log 2 / \log \alpha$, convergents $p_{92}/q_{92}, p_{93}/q_{93}$ in $1$-based indexing,
  and reduced parameters $k \le 110, l \le 114$).
-/

public section

namespace Papers.arxiv_2607_20763

/-! ### General fixed-point logarithm series and error bounds -/

private def fixedTerm (S diff q : ℕ) : ℕ → ℕ
  | 0 => S
  | i + 1 => (fixedTerm S diff q i * diff) / q

private def fixedLogLoop (diff q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, i, t, acc =>
    let t' := (t * diff) / q
    fixedLogLoop diff q rem (i + 1) t' (acc + t' / (i + 1))

private def fixedLogSum (S p q terms : ℕ) : ℕ := fixedLogLoop (q - p) q terms 0 S 0

private lemma fixedLogLoop_eq (S diff q : ℕ) : ∀ (rem i acc : ℕ),
    fixedLogLoop diff q rem i (fixedTerm S diff q i) acc =
      acc + ∑ j ∈ Finset.range rem, fixedTerm S diff q (i + j + 1) / (i + j + 1) := by
  intro rem; induction rem with
  | zero => intro i acc; simp [fixedLogLoop]
  | succ rem ih =>
    intro i acc
    change fixedLogLoop diff q rem (i + 1) (fixedTerm S diff q (i + 1))
      (acc + fixedTerm S diff q (i + 1) / (i + 1)) = _
    rw [ih, Finset.sum_range_succ']
    have hsum : (∑ j ∈ Finset.range rem, fixedTerm S diff q (i + 1 + j + 1) / (i + 1 + j + 1)) =
        ∑ j ∈ Finset.range rem, fixedTerm S diff q (i + (j + 1) + 1) / (i + (j + 1) + 1) :=
      Finset.sum_congr rfl fun j _ => by simp only [Nat.add_assoc, Nat.add_comm 1 j]
    rw [hsum, show i + 0 + 1 = i + 1 by omega]; ring

private lemma fixedLogSum_eq (S p q terms : ℕ) :
    fixedLogSum S p q terms =
      ∑ j ∈ Finset.range terms, fixedTerm S (q - p) q (j + 1) / (j + 1) := by
  simpa [fixedLogSum, fixedTerm] using fixedLogLoop_eq S (q - p) q terms 0 0

private lemma nat_div_real_sub_bounds (a b : ℕ) (hb : 0 < b) :
    0 ≤ (a : ℝ) / b - ((a / b : ℕ) : ℝ) ∧ (a : ℝ) / b - ((a / b : ℕ) : ℝ) ≤ 1 := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  refine ⟨sub_nonneg.mpr ((le_div_iff₀ hbR).mpr (by exact_mod_cast Nat.div_mul_le_self a b)),
    sub_le_iff_le_add'.mpr ((div_le_iff₀ hbR).mpr ?_)⟩
  rw [add_one_mul]; exact_mod_cast (Nat.lt_div_mul_add hb).le

private lemma fixedTerm_error_bound (S diff q : ℕ) (hq : 0 < q) (hd : diff ≤ q) (i : ℕ) :
    0 ≤ (S : ℝ) * ((diff : ℝ) / q) ^ i - (fixedTerm S diff q i : ℝ) ∧
      (S : ℝ) * ((diff : ℝ) / q) ^ i - (fixedTerm S diff q i : ℝ) ≤ i := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdq_le : (diff : ℝ) / q ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hd)
  induction i with
  | zero => simp [fixedTerm]
  | succ i ih =>
    set t := fixedTerm S diff q i
    have hdiv := nat_div_real_sub_bounds (t * diff) q hq
    rw [Nat.cast_mul, mul_div_assoc] at hdiv
    dsimp only [fixedTerm]
    rw [show (S : ℝ) * ((diff : ℝ) / q) ^ (i + 1) - (((t * diff) / q : ℕ) : ℝ) =
        ((S : ℝ) * ((diff : ℝ) / q) ^ i - t) * ((diff : ℝ) / q) +
          ((t : ℝ) * ((diff : ℝ) / q) - (((t * diff) / q : ℕ) : ℝ)) by rw [pow_succ]; ring]
    have := mul_le_mul ih.2 hdq_le (by positivity) (Nat.cast_nonneg i)
    push_cast; exact ⟨add_nonneg (mul_nonneg ih.1 (by positivity)) hdiv.1, by linarith [hdiv.2]⟩

private lemma fixedLogSum_error_bound {S p q terms : ℕ} (hq : 0 < q) :
    let err := (S : ℝ) * ∑ j ∈ Finset.range terms,
        (((q - p : ℕ) : ℝ) / q) ^ (j + 1) / ((j : ℝ) + 1) - (fixedLogSum S p q terms : ℝ)
    0 ≤ err ∧ err ≤ 2 * (terms : ℝ) := by
  set x : ℝ := ((q - p : ℕ) : ℝ) / q
  have hterm : ∀ j ∈ Finset.range terms,
      0 ≤ (S : ℝ) * (x ^ (j + 1) / ((j : ℝ) + 1)) -
          ((fixedTerm S (q - p) q (j + 1) / (j + 1) : ℕ) : ℝ) ∧
        (S : ℝ) * (x ^ (j + 1) / ((j : ℝ) + 1)) -
          ((fixedTerm S (q - p) q (j + 1) / (j + 1) : ℕ) : ℝ) ≤ 2 := by
    intro j _; set a := fixedTerm S (q - p) q (j + 1)
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hft := fixedTerm_error_bound S (q - p) q hq (Nat.sub_le q p) (j + 1)
    have hdiv := nat_div_real_sub_bounds a (j + 1) (Nat.succ_pos j)
    push_cast at hdiv hft
    rw [show (S : ℝ) * (x ^ (j + 1) / ((j : ℝ) + 1)) - ((a / (j + 1) : ℕ) : ℝ) =
        ((S : ℝ) * x ^ (j + 1) - a) / ((j : ℝ) + 1) +
          ((a : ℝ) / ((j : ℝ) + 1) - ((a / (j + 1) : ℕ) : ℝ)) by ring]
    exact ⟨add_nonneg (div_nonneg hft.1 hj_pos.le) hdiv.1,
      by linarith [hdiv.2, (div_le_one hj_pos).mpr hft.2]⟩
  have hnn := Finset.sum_nonneg fun j hj => (hterm j hj).1
  have hle := Finset.sum_le_sum fun j hj => (hterm j hj).2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hnn hle
  dsimp only; rw [fixedLogSum_eq]; push_cast
  exact ⟨hnn, hle.trans (by simp [Finset.sum_const, nsmul_eq_mul]; linarith)⟩

private lemma abs_mul_log_div_add_fixedLogSum_le {S p q D terms : ℕ}
    (hq : 0 < q) (hpq : p ≤ q) (hD : 2 ≤ D) (hfrac : (q - p) * D ≤ q)
    (htail : 2 * S ≤ D ^ (terms + 1)) :
    |(S : ℝ) * Real.log ((p : ℝ) / q) + (fixedLogSum S p q terms : ℝ)| ≤
      2 * (terms : ℝ) + 1 := by
  set x : ℝ := ((q - p : ℕ) : ℝ) / q
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hDR : (0 : ℝ) < D := by positivity
  have hx_le : x ≤ 1 / D := by rw [div_le_div_iff₀ hqR hDR, one_mul]; exact_mod_cast hfrac
  have hD2 : 1 / (D : ℝ) ≤ 1 / 2 := by gcongr; exact_mod_cast hD
  have hx_lt1 : |x| < 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have h1mx : 1 - x = (p : ℝ) / q := by
    dsimp [x]; rw [Nat.cast_sub hpq]; field_simp [hqR.ne']; ring
  have hser := Real.abs_log_sub_add_sum_range_le hx_lt1 terms
  rw [h1mx, abs_of_nonneg (by positivity : 0 ≤ x)] at hser
  have hser_S : |(S : ℝ) * (∑ i ∈ Finset.range terms, x ^ (i + 1) / (↑i + 1)) +
      (S : ℝ) * Real.log ((p : ℝ) / q)| ≤ 1 := by
    have hdiv : x ^ (terms + 1) / (1 - x) ≤ (1 / (D : ℝ)) ^ (terms + 1) / (1 / 2) :=
      div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx_le _)
        (by norm_num) (by linarith)
    rw [← mul_add, abs_mul, abs_of_nonneg (Nat.cast_nonneg S)]
    refine (mul_le_mul_of_nonneg_left (hser.trans hdiv) (Nat.cast_nonneg S)).trans ?_
    rw [show (S : ℝ) * ((1 / (D : ℝ)) ^ (terms + 1) / (1 / 2)) =
        (2 * (S : ℝ)) / (D : ℝ) ^ (terms + 1) by rw [one_div, inv_pow]; ring,
      div_le_one (pow_pos hDR _)]
    exact_mod_cast htail
  have hsum := fixedLogSum_error_bound (S := S) hq (p := p) (terms := terms)
  rw [show (S : ℝ) * Real.log ((p : ℝ) / q) + (fixedLogSum S p q terms : ℝ) =
      ((S : ℝ) * (∑ i ∈ Finset.range terms, x ^ (i + 1) / (↑i + 1)) +
        (S : ℝ) * Real.log ((p : ℝ) / q)) -
      ((S : ℝ) * (∑ i ∈ Finset.range terms, x ^ (i + 1) / (↑i + 1)) -
        (fixedLogSum S p q terms : ℝ)) by ring]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hsum.1]; linarith [hsum.2])

private lemma rpow_int_eq_div (x : ℝ) (k : ℤ) : x ^ k = x ^ k.toNat / x ^ (-k).toNat := by
  by_cases hk : 0 ≤ k
  · rw [Int.toNat_of_nonpos (neg_nonpos.mpr hk), pow_zero, div_one, ← zpow_natCast,
      Int.toNat_of_nonneg hk]
  · have hle : k ≤ 0 := le_of_not_ge hk
    rw [Int.toNat_of_nonpos hle, pow_zero, one_div, ← zpow_natCast,
      Int.toNat_of_nonneg (neg_nonneg.mpr hle), ← zpow_neg, neg_neg]

private lemma abs_int_cast (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl

private def evalAbcLogZ (S log2A log3A log5A N terms : ℕ) (t : ℤ × ℤ × ℤ) : ℤ :=
  let (a, b, c) := t
  let num := N * 2 ^ (-a).toNat * 3 ^ (-b).toNat * 5 ^ (-c).toNat
  let den := 2 ^ a.toNat * 3 ^ b.toNat * 5 ^ c.toNat
  let s := fixedLogSum S (min num den) (max num den) terms
  a * (log2A : ℤ) + b * (log3A : ℤ) + c * (log5A : ℤ) + if num ≤ den then -(s : ℤ) else (s : ℤ)

private lemma abs_mul_log_sub_evalAbcLogZ_le
    {S log2A log3A log5A N D terms : ℕ} {E2 E3 E5 : ℝ} {t : ℤ × ℤ × ℤ}
    (hN : 0 < N) (hD : 2 ≤ D) (htail : 2 * S ≤ D ^ (terms + 1))
    (h2 : |(S : ℝ) * Real.log 2 - (log2A : ℝ)| ≤ E2)
    (h3 : |(S : ℝ) * Real.log 3 - (log3A : ℝ)| ≤ E3)
    (h5 : |(S : ℝ) * Real.log 5 - (log5A : ℝ)| ≤ E5)
    (hfrac : let (a, b, c) := t
      let n := N * 2 ^ (-a).toNat * 3 ^ (-b).toNat * 5 ^ (-c).toNat
      let d := 2 ^ a.toNat * 3 ^ b.toNat * 5 ^ c.toNat; (max n d - min n d) * D ≤ max n d) :
    |(S : ℝ) * Real.log (N : ℝ) - (evalAbcLogZ S log2A log3A log5A N terms t : ℝ)| ≤
      (t.1.natAbs : ℝ) * E2 + (t.2.1.natAbs : ℝ) * E3 + (t.2.2.natAbs : ℝ) * E5 +
        (2 * (terms : ℝ) + 1) := by
  rcases t with ⟨a, b, c⟩
  set num := N * 2 ^ (-a).toNat * 3 ^ (-b).toNat * 5 ^ (-c).toNat
  set den := 2 ^ a.toNat * 3 ^ b.toNat * 5 ^ c.toNat
  have hseries := abs_mul_log_div_add_fixedLogSum_le
    (lt_of_lt_of_le (by positivity) (le_max_right _ _)) min_le_max hD hfrac htail
  have hlogN : Real.log (N : ℝ) = (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 +
      (c : ℝ) * Real.log 5 + Real.log ((num : ℝ) / den) := by
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c * ((num : ℝ) / den) := by
      rw [rpow_int_eq_div 2 a, rpow_int_eq_div 3 b, rpow_int_eq_div 5 c]
      dsimp [num, den]; push_cast; field_simp
    rw [hN_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_zpow, Real.log_zpow, Real.log_zpow]
  set s := fixedLogSum S (min num den) (max num den) terms
  have hcorr : |(S : ℝ) * Real.log ((num : ℝ) / den) -
      (if num ≤ den then -(s : ℝ) else (s : ℝ))| ≤ 2 * (terms : ℝ) + 1 := by
    split_ifs with hle
    · rw [min_eq_left hle, max_eq_right hle] at hseries; simpa [sub_neg_eq_add] using hseries
    · rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)] at hseries
      rw [show Real.log ((num : ℝ) / den) = -Real.log ((den : ℝ) / num) by
        rw [← Real.log_inv, inv_div], show (S : ℝ) * -Real.log ((den : ℝ) / num) - s =
        -((S : ℝ) * Real.log ((den : ℝ) / num) + s) by ring, abs_neg]
      exact hseries
  have hmul {z : ℤ} {x E : ℝ} (hx : |x| ≤ E) : |(z : ℝ) * x| ≤ (z.natAbs : ℝ) * E := by
    rw [abs_mul, abs_int_cast]; exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  rw [show (S : ℝ) * Real.log (N : ℝ) - (evalAbcLogZ S log2A log3A log5A N terms (a, b, c) : ℝ) =
      (a : ℝ) * ((S : ℝ) * Real.log 2 - log2A) + (b : ℝ) * ((S : ℝ) * Real.log 3 - log3A) +
        (c : ℝ) * ((S : ℝ) * Real.log 5 - log5A) +
        ((S : ℝ) * Real.log ((num : ℝ) / den) - (if num ≤ den then -(s : ℝ) else s)) by
    dsimp [evalAbcLogZ]; rw [hlogN]; split_ifs <;> push_cast <;> ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hmul h2) (hmul h3))) (hmul h5))) hcorr)

private lemma abs_div_pow_le {x y B : ℝ} {S E : ℕ} (hS : E ≤ S)
    (hxy : |(10 ^ S : ℝ) * x - y| ≤ B) (hB : B ≤ (10 : ℝ) ^ (S - E)) :
    |x - y / (10 : ℝ) ^ S| ≤ 1 / (10 : ℝ) ^ E := by
  have hpos : (0 : ℝ) < (10 : ℝ) ^ S := by positivity
  rw [← show ((10 ^ S : ℝ) * x - y) / (10 : ℝ) ^ S = x - y / (10 : ℝ) ^ S by
    field_simp [hpos.ne'], abs_div, abs_of_pos hpos]
  refine (div_le_div_of_nonneg_right (hxy.trans hB) hpos.le).trans_eq ?_
  rw [show (10 : ℝ) ^ S = (10 : ℝ) ^ (S - E) * (10 : ℝ) ^ E by
    rw [← pow_add, Nat.sub_add_cancel hS], div_mul_eq_div_div, div_self (by positivity)]

/-! ### High-precision approximations to $\log 2$, $\log 3$, and $\log 5$ -/

/-- Certified scale-$10^{105}$ integer approximation to $\log 2$. -/
@[expose] def log2Hi : ℕ :=
  69314718055994530941723212145817656807550013436025 * 10 ^ 55 +
    5254120680009493393621969694715605863326996418687541500
/-- Definitional equality for `log2Hi`. -/
theorem log2Hi_def : log2Hi = 69314718055994530941723212145817656807550013436025 * 10 ^ 55 +
    5254120680009493393621969694715605863326996418687541500 := rfl

/-- Certified scale-$10^{105}$ integer approximation to $\log 3$. -/
@[expose] def log3Hi : ℕ :=
  109861228866810969139524523692252570464749055782274 * 10 ^ 55 +
    9451734694333637494293218608966873615754813732088787170
/-- Definitional equality for `log3Hi`. -/
theorem log3Hi_def : log3Hi = 109861228866810969139524523692252570464749055782274 * 10 ^ 55 +
    9451734694333637494293218608966873615754813732088787170 := rfl

/-- Certified scale-$10^{105}$ integer approximation to $\log 5$. -/
@[expose] def log5Hi : ℕ :=
  160943791243410037460075933322618763952560135426851 * 10 ^ 55 +
    7721912647891474178987707657764630133878093179610798799
/-- Definitional equality for `log5Hi`. -/
theorem log5Hi_def : log5Hi = 160943791243410037460075933322618763952560135426851 * 10 ^ 55 +
    7721912647891474178987707657764630133878093179610798799 := rfl

private lemma log_two_three_five_combo {k a b c : ℕ}
    (hk : (k : ℝ) = (16 / 15 : ℝ) ^ a * (25 / 24 : ℝ) ^ b * (81 / 80 : ℝ) ^ c) :
    |(10 ^ 105 : ℝ) * Real.log (k : ℝ) -
        ((a * fixedLogSum (10 ^ 105) 15 16 92 + b * fixedLogSum (10 ^ 105) 24 25 92 +
          c * fixedLogSum (10 ^ 105) 80 81 92 : ℕ) : ℝ)| ≤ 185 * ((a + b + c : ℕ) : ℝ) := by
  have hterm (p q : ℕ) (hq : 0 < q) (hpq : p ≤ q) (hf : (q - p) * 16 ≤ q) (m : ℕ) :
      |(m : ℝ) * ((10 ^ 105 : ℝ) * Real.log ((p : ℝ) / q) +
        (fixedLogSum (10 ^ 105) p q 92 : ℝ))| ≤ 185 * m := by
    have h := abs_mul_log_div_add_fixedLogSum_le (S := 10 ^ 105) (p := p) (q := q)
      (D := 16) (terms := 92) hq hpq (by decide) hf (by decide)
    rw [Nat.cast_pow, Nat.cast_ofNat, show 2 * ((92 : ℕ) : ℝ) + 1 = 185 by norm_num] at h
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm 185]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have ha := hterm 15 16 (by decide) (by decide) (by decide) a
  have hb := hterm 24 25 (by decide) (by decide) (by decide) b
  have hc := hterm 80 81 (by decide) (by decide) (by decide) c
  push_cast at ha hb hc
  have hlogk : Real.log (k : ℝ) = -(a : ℝ) * Real.log (15 / 16) -
      (b : ℝ) * Real.log (24 / 25) - (c : ℝ) * Real.log (80 / 81) := by
    rw [hk, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
      show Real.log (16 / 15 : ℝ) = -Real.log (15 / 16) by rw [← Real.log_inv]; norm_num,
      show Real.log (25 / 24 : ℝ) = -Real.log (24 / 25) by rw [← Real.log_inv]; norm_num,
      show Real.log (81 / 80 : ℝ) = -Real.log (80 / 81) by rw [← Real.log_inv]; norm_num]; ring
  rw [show (10 ^ 105 : ℝ) * Real.log (k : ℝ) - ((a * fixedLogSum (10 ^ 105) 15 16 92 +
        b * fixedLogSum (10 ^ 105) 24 25 92 + c * fixedLogSum (10 ^ 105) 80 81 92 : ℕ) : ℝ) =
      -((a : ℝ) * ((10 ^ 105 : ℝ) * Real.log (15 / 16) + (fixedLogSum (10 ^ 105) 15 16 92 : ℝ)) +
        (b : ℝ) * ((10 ^ 105 : ℝ) * Real.log (24 / 25) + (fixedLogSum (10 ^ 105) 24 25 92 : ℝ)) +
        (c : ℝ) * ((10 ^ 105 : ℝ) * Real.log (80 / 81) +
          (fixedLogSum (10 ^ 105) 80 81 92 : ℝ))) by rw [hlogk]; push_cast; ring, abs_neg]
  push_cast
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)).trans (by linarith)

private lemma log_2_3_5_hi_eq :
    let a := fixedLogSum (10 ^ 105) 15 16 92
    let b := fixedLogSum (10 ^ 105) 24 25 92
    let c := fixedLogSum (10 ^ 105) 80 81 92
    log2Hi = 7 * a + 5 * b + 3 * c ∧ log3Hi = 11 * a + 8 * b + 5 * c ∧
      log5Hi = 16 * a + 12 * b + 7 * c := by decide

private lemma abs_log_two_scaled_le : |(10 ^ 105 : ℝ) * Real.log 2 - (log2Hi : ℝ)| ≤ 2775 := by
  have h := log_two_three_five_combo (k := 2) (a := 7) (b := 5) (c := 3) (by norm_num)
  rw [← log_2_3_5_hi_eq.1] at h; exact h.trans_eq (by norm_num)

private lemma abs_log_three_scaled_le : |(10 ^ 105 : ℝ) * Real.log 3 - (log3Hi : ℝ)| ≤ 4440 := by
  have h := log_two_three_five_combo (k := 3) (a := 11) (b := 8) (c := 5) (by norm_num)
  rw [← log_2_3_5_hi_eq.2.1] at h; exact h.trans_eq (by norm_num)

private lemma abs_log_five_scaled_le : |(10 ^ 105 : ℝ) * Real.log 5 - (log5Hi : ℝ)| ≤ 6475 := by
  have h := log_two_three_five_combo (k := 5) (a := 16) (b := 12) (c := 7) (by norm_num)
  rw [← log_2_3_5_hi_eq.2.2] at h; exact h.trans_eq (by norm_num)

/-- Certified bound $|\log 2 - \mathrm{log2Hi} / 10^{105}| \le 10^{-100}$. -/
theorem abs_log_two_sub_hi :
    |Real.log 2 - (log2Hi : ℝ) / (10 : ℝ) ^ 105| ≤ 1 / (10 : ℝ) ^ 100 :=
  abs_div_pow_le (by decide) abs_log_two_scaled_le (by norm_num)

/-- Certified bound $|\log 3 - \mathrm{log3Hi} / 10^{105}| \le 10^{-100}$. -/
theorem abs_log_three_sub_hi :
    |Real.log 3 - (log3Hi : ℝ) / (10 : ℝ) ^ 105| ≤ 1 / (10 : ℝ) ^ 100 :=
  abs_div_pow_le (by decide) abs_log_three_scaled_le (by norm_num)

/-- Certified bound $|\log 5 - \mathrm{log5Hi} / 10^{105}| \le 10^{-100}$. -/
theorem abs_log_five_sub_hi :
    |Real.log 5 - (log5Hi : ℝ) / (10 : ℝ) ^ 105| ≤ 1 / (10 : ℝ) ^ 100 :=
  abs_div_pow_le (by decide) abs_log_five_scaled_le (by norm_num)

/-! ### High-precision approximation to $\log \varphi$ via $L_{260}$ -/

private def fibPairAux : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a, b => (a, b)
  | n + 1, a, b => fibPairAux n b (a + b)

private def fibPair (n : ℕ) : ℕ × ℕ := fibPairAux n 0 1

private lemma fibPairAux_eq (k : ℕ) : ∀ n : ℕ,
    fibPairAux n (Nat.fib k) (Nat.fib (k + 1)) = (Nat.fib (k + n), Nat.fib (k + n + 1)) := by
  intro n; induction n generalizing k with
  | zero => simp [fibPairAux]
  | succ n ih =>
    simp only [fibPairAux, (Nat.fib_add_two (n := k)).symm]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k + 1)

private lemma fibPair_fst (n : ℕ) : (fibPair n).1 = Nat.fib n := by
  simpa [fibPair, Nat.fib_zero, Nat.fib_one] using congrArg Prod.fst (fibPairAux_eq 0 n)

private lemma fib_add_fib_add_two_eq_binet (n : ℕ) :
    ((Nat.fib n + Nat.fib (n + 2) : ℕ) : ℝ) =
      Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1) := by
  push_cast; rw [fib_eq_binet n, fib_eq_binet (n + 2)]
  have hmul := Real.goldenRatio_mul_goldenConj
  have hsub : Real.goldenRatio - Real.goldenConj ≠ 0 := by
    rw [Real.goldenRatio_sub_goldenConj]; exact Real.sqrt_ne_zero'.mpr (by norm_num)
  have hphi : Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 2) =
      Real.goldenRatio ^ (n + 1) * (Real.goldenRatio - Real.goldenConj) := by
    linear_combination Real.goldenRatio ^ n * hmul
  have hpsi : Real.goldenConj ^ n + Real.goldenConj ^ (n + 2) =
      -(Real.goldenConj ^ (n + 1) * (Real.goldenRatio - Real.goldenConj)) := by
    linear_combination Real.goldenConj ^ n * hmul
  rw [← add_div, show Real.goldenRatio ^ n - Real.goldenConj ^ n + (Real.goldenRatio ^ (n + 2) -
      Real.goldenConj ^ (n + 2)) = (Real.goldenRatio ^ n + Real.goldenRatio ^ (n + 2)) -
        (Real.goldenConj ^ n + Real.goldenConj ^ (n + 2)) by ring, hphi, hpsi]
  field_simp [hsub]; ring

private def lucas260Val : ℕ := 2171633162255753626788043328758778223455281862390931127

private lemma lucas260Val_eq : lucas260Val = Nat.fib 259 + Nat.fib 261 := by
  rw [← fibPair_fst 259, ← fibPair_fst 261]; decide

/-- Certified scale-$10^{105}$ integer approximation to $\log \varphi$. -/
@[expose] def logPhiHi : ℕ :=
  48121182505960344749775891342436842313518433438566 * 10 ^ 55 +
    519661018168840163867608221774412009429122723474996883
/-- Definitional equality for `logPhiHi`. -/
theorem logPhiHi_def : logPhiHi = 48121182505960344749775891342436842313518433438566 * 10 ^ 55 +
    519661018168840163867608221774412009429122723474996883 := rfl

private lemma abs_260_log_phi_sub_log_L260 :
    |260 * Real.log Real.goldenRatio - Real.log (lucas260Val : ℝ)| ≤ 1 / (10 : ℝ) ^ 108 := by
  have hbin : (lucas260Val : ℝ) = Real.goldenRatio ^ 260 + Real.goldenConj ^ 260 := by
    have h := fib_add_fib_add_two_eq_binet 259
    rw [show (259 + 2 : ℕ) = 261 from rfl, show (259 + 1 : ℕ) = 260 from rfl,
      ← lucas260Val_eq] at h; exact h
  have hphi_pos := Real.goldenRatio_pos
  have hpsi_pow : Real.goldenConj ^ 260 = Real.goldenRatio ^ (-260 : ℤ) := by
    rw [show Real.goldenConj = -(Real.goldenRatio⁻¹) by rw [Real.inv_goldenRatio, neg_neg],
      (by decide : Even 260).neg_pow, inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
  set u : ℝ := Real.goldenRatio ^ (-520 : ℤ)
  have hprod : Real.goldenRatio ^ 260 + Real.goldenConj ^ 260 =
      Real.goldenRatio ^ 260 * (1 + u) := by
    rw [hpsi_pow, mul_add, mul_one, ← zpow_natCast, ← zpow_add₀ hphi_pos.ne']; norm_num
  have hlog : Real.log (lucas260Val : ℝ) =
      260 * Real.log Real.goldenRatio + Real.log (1 + u) := by
    rw [hbin, hprod, Real.log_mul (pow_pos hphi_pos _).ne' (by positivity), Real.log_pow]
    push_cast; rfl
  have hphi_gt : (1.618 : ℝ) < Real.goldenRatio := by
    have : (2.236 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    rw [Real.goldenRatio]; linarith
  have hphi10 : (122 : ℝ) < Real.goldenRatio ^ 10 := (by norm_num : (122 : ℝ) < 1.618 ^ 10).trans
    (pow_lt_pow_left₀ hphi_gt (by norm_num) (by decide))
  have hphi520 : (10 : ℝ) ^ 108 < Real.goldenRatio ^ 520 :=
    (by norm_num : (10 : ℝ) ^ 108 < 122 ^ 52).trans
      (by simpa [← pow_mul] using pow_lt_pow_left₀ hphi10 (by norm_num) (by decide : 52 ≠ 0))
  have hu_le : u ≤ 1 / (10 : ℝ) ^ 108 := by
    rw [show u = (Real.goldenRatio ^ 520)⁻¹ by dsimp [u]; rw [← zpow_natCast, zpow_neg]; rfl,
      one_div]
    exact inv_anti₀ (by positivity) hphi520.le
  have hu_pos : 0 < u := zpow_pos hphi_pos _
  rw [hlog, show 260 * Real.log Real.goldenRatio -
      (260 * Real.log Real.goldenRatio + Real.log (1 + u)) = -Real.log (1 + u) by ring,
    abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
  exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

/-- Certified bound $|\log \varphi - \mathrm{logPhiHi} / 10^{105}| \le 10^{-100}$. -/
theorem abs_log_goldenRatio_sub_hi :
    |Real.log Real.goldenRatio - (logPhiHi : ℝ) / (10 : ℝ) ^ 105| ≤ 1 / (10 : ℝ) ^ 100 := by
  have hS105 : ((10 ^ 105 : ℕ) : ℝ) = (10 : ℝ) ^ 105 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have heval := abs_mul_log_sub_evalAbcLogZ_le (S := 10 ^ 105) (log2A := log2Hi)
    (log3A := log3Hi) (log5A := log5Hi) (N := lucas260Val) (D := 512) (terms := 42)
    (E2 := 2775) (E3 := 4440) (E5 := 6475) (t := ((101 : ℤ), 15, 24))
    (by decide) (by decide) (by decide) (by rw [hS105]; exact abs_log_two_scaled_le)
    (by rw [hS105]; exact abs_log_three_scaled_le) (by rw [hS105]; exact abs_log_five_scaled_le)
    (by decide)
  set approxL : ℤ := evalAbcLogZ (10 ^ 105) log2Hi log3Hi log5Hi lucas260Val 42 (101, 15, 24)
  have hdiv260 : 260 * (logPhiHi : ℤ) ≤ approxL ∧ approxL ≤ 260 * (logPhiHi : ℤ) + 260 := by
    decide
  have hrem_abs : |(approxL : ℝ) - 260 * (logPhiHi : ℝ)| ≤ 260 := abs_sub_le_iff.mpr
    ⟨by exact_mod_cast (by omega : approxL - 260 * (logPhiHi : ℤ) ≤ 260),
     by exact_mod_cast (by omega : 260 * (logPhiHi : ℤ) - approxL ≤ 260)⟩
  have heval1 : |(10 : ℝ) ^ 105 * Real.log (lucas260Val : ℝ) - (approxL : ℝ)| ≤ 502360 := by
    rw [← hS105]; exact heval.trans_eq (by norm_num)
  have hscaled_L : |(10 ^ 105 : ℝ) * (260 * Real.log Real.goldenRatio -
      Real.log (lucas260Val : ℝ))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left abs_260_log_phi_sub_log_L260 (by positivity)).trans
      (by norm_num)
  have h260_err :
      |260 * ((10 ^ 105 : ℝ) * Real.log Real.goldenRatio - (logPhiHi : ℝ))| ≤ 502621 := by
    rw [show 260 * ((10 ^ 105 : ℝ) * Real.log Real.goldenRatio - (logPhiHi : ℝ)) =
        (10 ^ 105 : ℝ) * (260 * Real.log Real.goldenRatio - Real.log (lucas260Val : ℝ)) +
        ((10 ^ 105 : ℝ) * Real.log (lucas260Val : ℝ) - (approxL : ℝ)) +
        ((approxL : ℝ) - 260 * (logPhiHi : ℝ)) by ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hscaled_L heval1)) hrem_abs)).trans (by norm_num)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 260)] at h260_err
  exact abs_div_pow_le (B := 10 ^ 5) (by decide) (by linarith) (by norm_num)

/-! ### Continued-fraction convergents of $\tau = \log 2 / \log \varphi$ -/

/-- Numerator $p_{91}$ of the $91$-st continued-fraction convergent of $\tau$. -/
@[expose] def p91 : ℤ := 110504885181872237696754298142651378827960967
/-- Definitional equality for `p91`. -/
theorem p91_def : p91 = 110504885181872237696754298142651378827960967 := rfl

/-- Denominator $q_{91}$ of the $91$-st continued-fraction convergent of $\tau$. -/
@[expose] def q91 : ℕ := 76717122954194627742532516113798302944300109
/-- Definitional equality for `q91`. -/
theorem q91_def : q91 = 76717122954194627742532516113798302944300109 := rfl

/-- Numerator $p_{92}$ of the $92$-nd continued-fraction convergent of $\tau$. -/
@[expose] def p92 : ℤ := 669295863865024770420070282268629958816766571
/-- Definitional equality for `p92`. -/
theorem p92_def : p92 = 669295863865024770420070282268629958816766571 := rfl

/-- Denominator $q_{92}$ of the $92$-nd continued-fraction convergent of $\tau$. -/
@[expose] def q92 : ℕ := 464653241314711922144310025276040504720880720
/-- Definitional equality for `q92`. -/
theorem q92_def : q92 = 464653241314711922144310025276040504720880720 := rfl

/-- Numerator $p_{93}$ of the $93$-rd continued-fraction convergent of $\tau$. -/
@[expose] def p93 : ℤ := 779800749046897008116824580411281337644727538
/-- Definitional equality for `p93`. -/
theorem p93_def : p93 = 779800749046897008116824580411281337644727538 := rfl

/-- Denominator $q_{93}$ of the $93$-rd continued-fraction convergent of $\tau$. -/
@[expose] def q93 : ℕ := 541370364268906549886842541389838807665180829
/-- Definitional equality for `q93`. -/
theorem q93_def : q93 = 541370364268906549886842541389838807665180829 := rfl

private lemma distInt_tau_mul_lt_of_int {p : ℤ} {q N E : ℕ} (hq : 0 < q)
    (hcheck : 10 ^ (E + 9) * (((q : ℤ) * (log2Hi : ℤ) - p * (logPhiHi : ℤ)).natAbs +
      (q + p.natAbs) * 10 ^ 5) < N * 481211825 * 10 ^ 105) :
    distInt ((Real.log 2 / Real.log Real.goldenRatio) * (q : ℝ)) <
      (N : ℝ) / (10 : ℝ) ^ E := by
  have hphi_gt : (481211825 : ℝ) / 10 ^ 9 < Real.log Real.goldenRatio := by
    have := (abs_sub_le_iff.mp abs_log_goldenRatio_sub_hi).2
    linarith [show (481211825 : ℝ) / 10 ^ 9 <
      (logPhiHi : ℝ) / (10 : ℝ) ^ 105 - 1 / (10 : ℝ) ^ 100 by rw [logPhiHi_def]; norm_num]
  have hphi_pos : 0 < Real.log Real.goldenRatio := by linarith
  have hS_pos : (0 : ℝ) < (10 : ℝ) ^ 105 := by positivity
  set M := ((q : ℤ) * (log2Hi : ℤ) - p * (logPhiHi : ℤ)).natAbs + (q + p.natAbs) * 10 ^ 5
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by dsimp [M]; positivity)
  have hnum_le : |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio| ≤
      (M : ℝ) / (10 : ℝ) ^ 105 := by
    have herr (z : ℤ) {x y : ℝ} (h : |x - y| ≤ 1 / (10 : ℝ) ^ 100) :
        |(z : ℝ) * (x - y)| ≤ (z.natAbs : ℝ) * (1 / (10 : ℝ) ^ 100) := by
      rw [abs_mul, abs_int_cast]; exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    rw [show (q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio =
        ((q : ℤ) : ℝ) * (Real.log 2 - (log2Hi : ℝ) / (10 : ℝ) ^ 105) -
          (p : ℝ) * (Real.log Real.goldenRatio - (logPhiHi : ℝ) / (10 : ℝ) ^ 105) +
          (((q : ℤ) * (log2Hi : ℤ) - p * (logPhiHi : ℤ) : ℤ) : ℝ) / (10 : ℝ) ^ 105 by
      push_cast; field_simp [hS_pos.ne']; ring]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      (herr q abs_log_two_sub_hi) (herr p abs_log_goldenRatio_sub_hi)))
      (le_of_eq (by rw [abs_div, abs_of_pos hS_pos, abs_int_cast])))).trans_eq
      (by dsimp [M]; push_cast; ring)
  have hreal_check : (10 : ℝ) ^ (E + 9) * M < N * 481211825 * (10 : ℝ) ^ 105 := by
    dsimp [M]; exact_mod_cast hcheck
  have hdist : distInt ((Real.log 2 / Real.log Real.goldenRatio) * (q : ℝ)) ≤
      |(q : ℝ) * Real.log 2 - (p : ℝ) * Real.log Real.goldenRatio| /
        Real.log Real.goldenRatio := by
    refine (distInt_le_abs_sub_int _ p).trans_eq ?_
    rw [show (Real.log 2 / Real.log Real.goldenRatio) * (q : ℝ) - p =
        ((q : ℝ) * Real.log 2 - p * Real.log Real.goldenRatio) / Real.log Real.goldenRatio by
      field_simp [hphi_pos.ne'], abs_div, abs_of_pos hphi_pos]
  refine hdist.trans_lt ((div_le_div_of_nonneg_right hnum_le hphi_pos.le).trans_lt
    ((div_lt_div_of_pos_left (div_pos hM_pos hS_pos) (by norm_num) hphi_gt).trans ?_))
  rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpow : (10 : ℝ) ^ (E + 9) = (10 : ℝ) ^ E * (10 : ℝ) ^ 9 := pow_add _ E 9; nlinarith

/-- Certified convergent distance bound $\|\tau q_{91}\|_{\mathbb{Z}} < 18623 \cdot 10^{-49}$. -/
theorem distInt_tau_q91_lt :
    distInt ((Real.log 2 / Real.log Real.goldenRatio) * (q91 : ℝ)) < 18623 / (10 : ℝ) ^ 49 :=
  distInt_tau_mul_lt_of_int (p := p91) (q := q91) (N := 18623) (E := 49) (by decide) (by decide)

/-- Certified convergent distance bound $\|\tau q_{92}\|_{\mathbb{Z}} < 17561 \cdot 10^{-49}$. -/
theorem distInt_tau_q92_lt :
    distInt ((Real.log 2 / Real.log Real.goldenRatio) * (q92 : ℝ)) < 17561 / (10 : ℝ) ^ 49 :=
  distInt_tau_mul_lt_of_int (p := p92) (q := q92) (N := 17561) (E := 49) (by decide) (by decide)

/-- Certified convergent distance bound $\|\tau q_{93}\|_{\mathbb{Z}} < 10621 \cdot 10^{-50}$. -/
theorem distInt_tau_q93_lt :
    distInt ((Real.log 2 / Real.log Real.goldenRatio) * (q93 : ℝ)) < 10621 / (10 : ℝ) ^ 50 :=
  distInt_tau_mul_lt_of_int (p := p93) (q := q93) (N := 10621) (E := 50) (by decide) (by decide)

/-! ### Mid-precision approximations to $\log F_k$ ($1 \le k \le 114$) -/

private def log2Mid : ℕ := log2Hi / 10 ^ 40
private def log3Mid : ℕ := log3Hi / 10 ^ 40
private def log5Mid : ℕ := log5Hi / 10 ^ 40

private lemma abs_mid_le_two {x : ℝ} {hi : ℕ}
    (hhi : |x - (hi : ℝ) / (10 : ℝ) ^ 105| ≤ 1 / (10 : ℝ) ^ 100) :
    |(10 ^ 65 : ℝ) * x - ((hi / 10 ^ 40 : ℕ) : ℝ)| ≤ 2 := by
  have h1 : |(10 ^ 65 : ℝ) * x - (hi : ℝ) / (10 : ℝ) ^ 40| ≤ 1 := by
    rw [show (10 ^ 65 : ℝ) * x - (hi : ℝ) / (10 : ℝ) ^ 40 =
        (10 ^ 65 : ℝ) * (x - (hi : ℝ) / (10 : ℝ) ^ 105) by
      rw [show (105 : ℕ) = 65 + 40 from rfl, pow_add]; ring,
      abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hhi (by positivity)).trans ?_
    rw [mul_one_div, div_le_one (by positivity), show (100 : ℕ) = 65 + 35 from rfl, pow_add]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have h2 := nat_div_real_sub_bounds hi (10 ^ 40) (by decide)
  rw [show ((10 ^ 40 : ℕ) : ℝ) = (10 : ℝ) ^ 40 by rw [Nat.cast_pow, Nat.cast_ofNat]] at h2
  rw [show (10 ^ 65 : ℝ) * x - ((hi / 10 ^ 40 : ℕ) : ℝ) = ((10 ^ 65 : ℝ) * x -
      (hi : ℝ) / (10 : ℝ) ^ 40) + ((hi : ℝ) / (10 : ℝ) ^ 40 - ((hi / 10 ^ 40 : ℕ) : ℝ)) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg h2.1]; linarith [h2.2])

private def fibApproxTable : List (ℤ × ℤ × ℤ) :=
  [(0, 0, 0), (0, 0, 0), (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (3, 0, 0), (-4, -1, 4),
   (1, 8, -4), (0, 12, -6), (-9, 2, 5), (5, -2, 2), (4, 2, 0), (3, 6, -2), (17, 2, -5),
   (-7, 0, 7), (7, -4, 4), (6, 0, 2), (11, 9, -6), (-4, -6, 11), (-14, 11, 4), (0, 7, 1),
   (14, 3, -2), (-10, 1, 10), (4, -3, 7), (3, 1, 5), (2, 5, 3), (16, 1, 0), (-8, -1, 12),
   (6, -5, 9), (5, -1, 7), (10, 8, -1), (9, 12, -3), (8, 16, -5), (-1, 6, 6), (13, 2, 3),
   (12, 6, 1), (11, 10, -1), (2, 0, 10), (1, 4, 8), (15, 0, 5), (14, 4, 3), (28, 0, 0),
   (4, -2, 12), (-6, 15, 5), (8, 11, 2), (7, 15, 0), (-2, 5, 11), (12, 1, 8), (11, 5, 6),
   (25, 1, 3), (1, -1, 15), (0, 3, 13), (14, -1, 10), (13, 3, 8), (27, -1, 5), (3, -3, 17),
   (-7, 14, 10), (7, 10, 7), (21, 6, 4), (35, 2, 1), (11, 0, 13), (10, 4, 11), (24, 0, 8),
   (23, 4, 6), (-1, 2, 18), (36, 4, 1), (12, 2, 13), (26, -2, 10), (16, 15, 3), (30, 11, 0),
   (6, 9, 12), (20, 5, 9), (34, 1, 6), (33, 5, 4), (9, 3, 16), (8, 7, 14), (22, 3, 11),
   (21, 7, 9), (35, 3, 6), (11, 1, 18), (1, 18, 11), (15, 14, 8), (29, 10, 5), (43, 6, 2),
   (19, 4, 14), (33, 0, 11), (32, 4, 9), (46, 0, 6), (45, 4, 4), (21, 2, 16), (20, 6, 14),
   (34, 2, 11), (48, -2, 8), (0, 17, 16), (23, 0, 18), (28, 9, 10), (42, 5, 7), (56, 1, 4),
   (17, 7, 17), (31, 3, 14), (30, 7, 12), (44, 3, 9), (43, 7, 7), (57, 3, 4), (33, 1, 16),
   (23, 18, 9), (37, 14, 6), (51, 10, 3), (27, 8, 15), (41, 4, 12), (55, 0, 9), (54, 4, 7),
   (68, 0, 4), (29, 6, 17)]

/-- Scale-$10^{65}$ fixed-point integer approximation to $\log F_k$ for $1 \le k \le 114$. -/
def fibLogApprox (k : ℕ) : ℕ :=
  (evalAbcLogZ (10 ^ 65) log2Mid log3Mid log5Mid (fibPair k).1 26
    (fibApproxTable.getD k (0, 0, 0))).toNat

/-- Precomputed scale-$10^{65}$ Fibonacci logarithm approximations for $0 \le k \le 114$. -/
@[expose] def fibLogTable : List ℕ :=
  [0, 0, 0,
   69314718055994530941723212145817656807550013436025525412068000949,
   109861228866810969139524523692252570464749055782274945173469433363,
   160943791243410037460075933322618763952560135426851772191264789147,
   207944154167983592825169636437452970422650040308076576236204002847,
   256494935746153673605348744156531860480526794476020711641904551076,
   304452243772342299650059798036570543428457528740461064019408448344,
   352636052461616138966676673933130310366370314694600004141791774739,
   400733318523247091866270291119131693934730820820593489713121560049,
   448863636973213983831781554066984921940466038713295936410669757716,
   496981329957600062045941895967775768159698165308651991995210870522,
   545103845356570056530222487466888747858897585046091590774317211271,
   593224518744801076323675947392723021029978085868295119534071586236,
   641345895716735693276938055810997895391678323171003403897071154744,
   689467003943348158332154865013787914318062578942483467339459283045,
   737588214821501243380895507245342430719975845469902980985669104514,
   785709386490249246851025841413550977705208267696563936819723800258,
   833830573135656501295022716464746883592940797587062995838526071663,
   881951754060488841392471152115125023237120923542798598248517284436,
   930072937170386346305943579142059264640231014109512532981610062525,
   978194119445663223372793683253838642129576566770243186301315856506,
   1026315302039736812197570898602596829501869435235156790841083406209,
   1074436484512040892578875665638931009775194683186907210453081424201,
   1122557667030856786384392534690466874708390038875795131995985894727,
   1170678849531906748339112058118672394211018171242241232936233431947,
   1218800032039742692418855233056956252508402978336044879754092077209,
   1266921214544986621973864303554292785576715718251463017469304756316,
   1315042397051220612977984850471430371339405314640813070635164904954,
   1363163579557076434159495270353381860033942928484855369418735734803,
   1411284762063076703359723164796943262897367987698944138426456952207,
   1459405944569021798326408553938559905982075631262798954177459697582,
   1507527127074987967975003953982440444221672586941340578548381332945,
   1555648309580946087811411822180051880692975290456379149378830677926,
   1603769492086907282402472274366211964768961119443263488592280271680,
   1651890674592867302541762506338454046063320076092555053108211773227,
   1700011857098827771281710814950108118492142744763227704261958156479,
   1748133039604788068671455113855431794794933201226577958545171304151,
   1796254222110748431511153365240041059417214902999743513252557537468,
   1844375404616708769351193768893081118242331264434172040215811833394,
   1892496587122669116740253763261536956310527365110207963869433684115,
   1940617769628629460481912833215313750608898149732004828766690979565,
   1988738952134589805616755085697711763938330109064364015665181106677,
   2036860134640550150219448715008925144534810059513499942062481447612,
   2084981317146510495025405031305071201467263290471868720986553268507,
   2133102499652470839753721909817603861711591489582415005866410893638,
   2181223682158431184511694414696044035624042680733640165367966369561,
   2229344864664391529258339478260375065211455365859108106188516449376,
   2277466047170351874009311239401126014104577467753922961445837494702,
   2325587229676312218758630349126726349405422622247276312039238605853,
   2373708412182272563508580715521358606177361889608667268930050883949,
   2421829594688232908258289963324045712128291780917584938824109311076,
   2469950777194193253008091310233536349071155106134131047289514307014,
   2518071959700153597757857478414561543859227420857810386955546983500,
   2566193142206113942507637083674179534119739320777032229995248620625,
   2614314324712074287257411556426484580117723473796942520623692156866,
   2662435507218034632007187989622135663430851282055818651937977695088,
   2710556689723994976756963673995061579061075871458675432475775486539,
   2758677872229955321506739644392816960424866462185017069919918964739,
   2806799054735915666256515505538809112270862267796105385390804109803,
   2854920237241876011006291408415261486936676427429349450397430981378,
   2903041419747836355756067295352096422660830310111362174456986923087,
   2951162602253796700505843188377323452390146669624910631107972929740,
   2999283784759757045255619079076991639045635875595082860246556767999,
   3047404967265717390005394970664944260917444065363847985248677720534,
   3095526149771677734755170861913602420214122457280210642282097120112,
   3143647332277638079504946753291859532019871258955187806206876740977,
   3191768514783598424254722644620614248873538629206723917258318366018,
   3239889697289558769004498535968277198074379883969968680013908886130,
   3288010879795519113754274427308717845185780916621528540526815504296,
   3336132062301479458504050318651917166218328731096434456063103316815,
   3384253244807439803253826209994062767576876422212987108771855345439,
   3432374427313400148003602101336610854036277701581253494939822428130,
   3480495609819360492753377992679005204867118339552731943557678512566,
   3528616792325320837503153884021458277482787313462860471366652301366,
   3576737974831281182252929775363888920372531920953826699152383940868,
   3624859157337241527002705666706328130655221291763629747816724318896,
   3672980339843201871752481558048764068485000739036084633868480629876,
   3721101522349162216502257449391201256280565193601747186879380403349,
   3769222704855122561252033340733637966631684549825134901625433856372,
   3817343887361082906001809232076074859350354193782139464206882808235,
   3865465069867043250751585123418511682410818072880568321546991583961,
   3913586252373003595501361014760948532078348958821107446775725389310,
   3961707434878963940251136906103385371582884589093891473579924281951,
   4009828617384924285000912797445822214969338979527830527769102883099,
   4057949799890884629750688688788259056873032345146059598227877271455,
   4106070982396844974500464580130695899343090025050263592492884589665,
   4154192164902805319250240471473132741596815786912252799069597331093,
   4202313347408765664000016362815569583933172988614911444904960873033,
   4250434529914726008749792254158006426237967788837776560652666590245,
   4298555712420686353499568145500443268554818353659352827404694981086,
   4346676894926646698249344036842880110867064026164589171231413175807,
   4394798077432607042999119928185316953181068611020134132829739285237,
   4442919259938567387748895819527753795494401351141093164038551846623,
   4491040442444527732498671710870190637807990713115501368644297137416,
   4539161624950488077248447602212627480121482054264147983448757788101,
   4587282807456448421998223493555064322435010836036630194260139629611,
   4635403989962408766747999384897501164748525316763367206852042538782,
   4683525172468369111497775276239938007062045260003504218095461054187,
   4731646354974329456247551167582374849375563116749186431603811683229,
   4779767537480289800997327058924811691689081770464833039665850365133,
   4827888719986250145747102950267248534002600119765041261801892774852,
   4876009902492210490496878841609685376316118585341600247162235948230,
   4924131084998170835246654732952122218629637006504545328775673102797,
   4972252267504131179996430624294559060943155444631981358405527550144,
   5020373450010091524746206515636995903256673876279558447733036137941,
   5068494632516051869495982406979432745570192310402221409951165011545,
   5116615815022012214245758298321869587883710743579485693799778887327,
   5164736997527972558995534189664306430197229177117860139866317470797,
   5212858180033932903745310081006743272510747610518302777648596929033,
   5260979362539893248495085972349180114824266043971430678065729055273,
   5309100545045853593244861863691616957137784477404434598862562302738,
   5357221727551813937994637755034053799451302910845125195885439518529,
   5405342910057774282744413646376490641764821344282879743850483708113]

private def fibApproxCheck (k : ℕ) : Bool :=
  let fk := (fibPair k).1
  let t := fibApproxTable.getD k (0, 0, 0)
  let num := fk * 2 ^ (-t.1).toNat * 3 ^ (-t.2.1).toNat * 5 ^ (-t.2.2).toNat
  let den := 2 ^ t.1.toNat * 3 ^ t.2.1.toNat * 5 ^ t.2.2.toNat
  let val := evalAbcLogZ (10 ^ 65) log2Mid log3Mid log5Mid fk 26 t
  decide (0 < fk ∧ (max num den - min num den) * 512 ≤ max num den ∧ 0 ≤ val ∧
    (t.1.natAbs + t.2.1.natAbs + t.2.2.natAbs) * 2 + 53 ≤ 10 ^ 5 ∧
    val.toNat = fibLogTable.getD k 0)

private lemma fibApproxCheck_all : (List.range' 1 114).all fibApproxCheck = true := by decide

/-- Certified scale-$10^{65}$ bound $|\log F_k - \mathrm{fibLogApprox}(k) / 10^{65}| \le 10^{-60}$
for $1 \le k \le 114$. -/
theorem abs_log_fib_sub_le {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 114) :
    |Real.log (Nat.fib k : ℝ) - (fibLogApprox k : ℝ) / (10 : ℝ) ^ 65| ≤ 1 / (10 : ℝ) ^ 60 := by
  have hc := decide_eq_true_eq.mp (List.all_eq_true.mp fibApproxCheck_all k
    (List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩))
  rcases ht : fibApproxTable.getD k (0, 0, 0) with ⟨a, b, c⟩
  rw [ht] at hc; rcases hc with ⟨hfk, hfrac, hval_nn, herr_le, _⟩
  have hS65 : ((10 ^ 65 : ℕ) : ℝ) = (10 : ℝ) ^ 65 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have heval := abs_mul_log_sub_evalAbcLogZ_le (S := 10 ^ 65) (log2A := log2Mid)
    (log3A := log3Mid) (log5A := log5Mid) (N := (fibPair k).1) (D := 512) (terms := 26)
    (E2 := 2) (E3 := 2) (E5 := 2) (t := (a, b, c)) hfk (by decide) (by decide)
    (by rw [hS65]; exact abs_mid_le_two abs_log_two_sub_hi)
    (by rw [hS65]; exact abs_mid_le_two abs_log_three_sub_hi)
    (by rw [hS65]; exact abs_mid_le_two abs_log_five_sub_hi) hfrac
  have hval_cast : (fibLogApprox k : ℝ) =
      (evalAbcLogZ (10 ^ 65) log2Mid log3Mid log5Mid (fibPair k).1 26 (a, b, c) : ℝ) := by
    dsimp [fibLogApprox]; rw [ht]; exact_mod_cast Int.toNat_of_nonneg hval_nn
  rw [hS65, ← hval_cast, fibPair_fst] at heval
  have herrR : (((a.natAbs + b.natAbs + c.natAbs) * 2 + 53 : ℕ) : ℝ) ≤ 100000 := by
    exact_mod_cast herr_le
  push_cast at herrR
  exact abs_div_pow_le (B := 100000) (by decide)
    (heval.trans (by dsimp only; push_cast; linarith)) (by norm_num)

/-- Equality relating `fibLogApprox` to the exposed lookup table `fibLogTable` for $k \le 114$. -/
theorem fibLogApprox_eq_getD {k : ℕ} (hk : k ≤ 114) : fibLogApprox k = fibLogTable.getD k 0 := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
  · decide
  · exact (decide_eq_true_eq.mp (List.all_eq_true.mp fibApproxCheck_all k
      (List.mem_range'.mpr ⟨k - 1, by omega, by omega⟩))).2.2.2.2

end Papers.arxiv_2607_20763
