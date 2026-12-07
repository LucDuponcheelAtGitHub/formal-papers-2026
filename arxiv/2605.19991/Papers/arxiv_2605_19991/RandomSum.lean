module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On the exact decoding
   error probability exponent of the random coding on BSC", arXiv:2605.19991 (v1),
   https://arxiv.org/abs/2605.19991. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19991.Defs
import PaperLib.InformationTheory.Coding.SpherePacking
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Concentration Bounds for the Random Codebook Weight Sum

This module establishes Hamming weight combinatorics, Chernoff/Hoeffding moment generating
function bounds, and concentration inequalities for the random statistical weight sum
$S(z, M, n)(c) = \sum_{j=1}^M z^{w(c_j)}$ over i.i.d. uniform binary codebooks
$c : \mathrm{Fin}\, M \to \mathrm{Fin}\, n \to \mathrm{Bool}$.

## Main declarations

* `card_boolWeight_eq`: the number of binary words of length $n$ and Hamming weight $k$ is
  $\binom{n}{k}$.
* `sum_bool_exp_boolWeight`, `sum_bool_exp_centered_boolWeight`: exact exponential generating
  function $(1 + e^t)^n$ and centered subgaussian MGF bound $2^n e^{n t^2 / 8}$.
* `count_boolWeight_sub_half_ge_le`, `prob_abs_boolWeight_sub_half_ge_sqrt_log`: two-sided
  Hoeffding concentration around $n / 2$ for a single random binary word.
* `theorem2_exact_one`: exact $M = 1$ logarithmic concentration bound with tail $(n + 1)^{-1}$.
* `abs_log_randomWeightSum_div_le_of_forall`, `theorem2_union_bound`: general-$M$ union-bound
  concentration with tail $2 M (n + 1)^{-2}$ (correcting the false $(n + 1)^{-M}$ bound claimed
  in Eq. (14)).
* `randomWeightSum_ge_count_half_mul`, `randomWeightSum_lower_tail_le`: doubly-exponential
  lower-tail concentration of $S(z, M, n)$ for $0 < z \leq 1$.

## Source correspondence

* `card_boolWeight_eq`, `sum_bool_exp_boolWeight`, `sum_bool_exp_centered_boolWeight`: Section II,
  binomial weight identities (`arXiv:2605.19991v1`).
* `theorem2_exact_one`, `theorem2_union_bound`: Section II, Theorem 2 (Eq. (14),
  `RandomCod5e.tex:252`).
* `randomWeightSum_ge_count_half_mul`, `randomWeightSum_lower_tail_le`: Section II, lower-tail
  estimate supporting Eq. (20) (`RandomCod5e.tex:330`).
-/

public section

namespace Papers.arxiv_2605_19991

open Finset Real

/-! ### Hamming Weight Combinatorics and Exponential Generating Functions -/

/-- The number of binary vectors `x : Fin n → Bool` with `boolWeight x = k` equals `n.choose k`. -/
theorem card_boolWeight_eq (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → Bool ↦ boolWeight x = k).card = n.choose k := by
  let z₀ : Fin n → Bool := fun _ ↦ false
  have hset : (Finset.univ.filter fun x : Fin n → Bool ↦ boolWeight x = k) =
      TauCeti.hammingSphere z₀ k := by
    ext x
    rw [Finset.mem_filter, TauCeti.mem_hammingSphere, boolWeight_def, hammingDist_comm]
    simp [z₀]
  rw [hset, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]
  simp

private lemma boolWeight_le_length {n : ℕ} (x : Fin n → Bool) : boolWeight x ≤ n := by
  rw [boolWeight_def]
  simpa using (hammingDist_le_card_fintype (x := x) (y := fun _ : Fin n ↦ false))

/-- Exact exponential generating function $\sum_{x \in \{0,1\}^n} e^{t w(x)} = (1 + e^t)^n$. -/
theorem sum_bool_exp_boolWeight (n : ℕ) (t : ℝ) :
    ∑ x : Fin n → Bool, Real.exp (t * (boolWeight x : ℝ)) = (1 + Real.exp t) ^ n := by
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      boolWeight x ∈ Finset.range (n + 1) := fun x _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (boolWeight_le_length x))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ boolWeight x = k),
        Real.exp (t * (boolWeight x : ℝ))) =
        (Real.exp t) ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by
    intro k _
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ boolWeight x = k),
        Real.exp (t * (boolWeight x : ℝ)) = Real.exp (t * (k : ℝ)) := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_boolWeight_eq, nsmul_eq_mul,
      one_pow, mul_one, mul_comm (t : ℝ) (k : ℝ), Real.exp_nat_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← add_pow (Real.exp t) 1 n, add_comm]

/-- Centered subgaussian MGF bound
$\sum_{x \in \{0,1\}^n} e^{t (w(x) - n/2)} \leq 2^n e^{n t^2 / 8}$. -/
theorem sum_bool_exp_centered_boolWeight (n : ℕ) (t : ℝ) :
    ∑ x : Fin n → Bool, Real.exp (t * ((boolWeight x : ℝ) - (n : ℝ) / 2)) ≤
      (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
  have hsplit : ∀ x : Fin n → Bool,
      Real.exp (t * ((boolWeight x : ℝ) - (n : ℝ) / 2)) =
        Real.exp (-t * (n : ℝ) / 2) * Real.exp (t * (boolWeight x : ℝ)) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hsplit]
  rw [← Finset.mul_sum, sum_bool_exp_boolWeight]
  have hpre : Real.exp (-t * (n : ℝ) / 2) = (Real.exp (-t / 2)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpre, ← mul_pow]
  have hbase : Real.exp (-t / 2) * (1 + Real.exp t) ≤ 2 * Real.exp (t ^ 2 / 8) := by
    have hexp_eq : Real.exp (-t / 2) * (1 + Real.exp t) = 2 * Real.cosh (t / 2) := by
      rw [mul_add, mul_one, ← Real.exp_add, Real.cosh_eq]
      have harg : -t / 2 + t = t / 2 := by ring
      rw [harg]
      ring
    have hcosh : Real.cosh (t / 2) ≤ Real.exp (t ^ 2 / 8) := by
      calc
        Real.cosh (t / 2) ≤ Real.exp ((t / 2) ^ 2 / 2) := Real.cosh_le_exp_half_sq (t / 2)
        _ = Real.exp (t ^ 2 / 8) := by congr 1; ring
    linarith
  have hnonneg : 0 ≤ Real.exp (-t / 2) * (1 + Real.exp t) := by positivity
  calc
    (Real.exp (-t / 2) * (1 + Real.exp t)) ^ n ≤ (2 * Real.exp (t ^ 2 / 8)) ^ n :=
      pow_le_pow_left₀ hnonneg hbase n
    _ = (2 : ℝ) ^ n * (Real.exp (t ^ 2 / 8)) ^ n := mul_pow _ _ n
    _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring

/-! ### Single-Codeword Concentration and Exact $M = 1$ Theorem 2 -/

private lemma count_boolWeight_sub_half_one_sided_le {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((Finset.univ.filter fun x : Fin n → Bool ↦
      a ≤ s * ((boolWeight x : ℝ) - (n : ℝ) / 2)).card : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp (-2 * a ^ 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let t : ℝ := 4 * a / (n : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  let S := Finset.univ.filter fun x : Fin n → Bool ↦
    a ≤ s * ((boolWeight x : ℝ) - (n : ℝ) / 2)
  have hterm : ∀ x ∈ S,
      Real.exp (t * a) ≤ Real.exp ((t * s) * ((boolWeight x : ℝ) - (n : ℝ) / 2)) := by
    intro x hx
    have hx' : a ≤ s * ((boolWeight x : ℝ) - (n : ℝ) / 2) := (Finset.mem_filter.mp hx).2
    apply Real.exp_le_exp.mpr
    calc
      t * a ≤ t * (s * ((boolWeight x : ℝ) - (n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hx' ht_nonneg
      _ = (t * s) * ((boolWeight x : ℝ) - (n : ℝ) / 2) := by ring
  have hsum_le : (S.card : ℝ) * Real.exp (t * a) ≤
      (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
    calc
      (S.card : ℝ) * Real.exp (t * a) = ∑ _ ∈ S, Real.exp (t * a) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, Real.exp ((t * s) * ((boolWeight x : ℝ) - (n : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
      _ ≤ ∑ x : Fin n → Bool, Real.exp ((t * s) * ((boolWeight x : ℝ) - (n : ℝ) / 2)) :=
        Finset.sum_le_univ_sum_of_nonneg fun x ↦ Real.exp_nonneg _
      _ ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * (t * s) ^ 2 / 8) :=
        sum_bool_exp_centered_boolWeight n (t * s)
      _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
        rcases hs with rfl | rfl <;> congr 2 <;> ring
  have hdiv : (S.card : ℝ) ≤
      (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) * Real.exp (-(t * a)) := by
    calc
      (S.card : ℝ) = (S.card : ℝ) * Real.exp (t * a) * Real.exp (-(t * a)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8) * Real.exp (-(t * a)) :=
        mul_le_mul_of_nonneg_right hsum_le (Real.exp_nonneg _)
  have hexp_alg : (n : ℝ) * t ^ 2 / 8 + -(t * a) = -2 * a ^ 2 / (n : ℝ) := by
    dsimp [t]
    field_simp [hn_pos.ne']
    ring
  calc
    (S.card : ℝ) ≤ (2 : ℝ) ^ n * (Real.exp ((n : ℝ) * t ^ 2 / 8) * Real.exp (-(t * a))) := by
      simpa [mul_assoc] using hdiv
    _ = (2 : ℝ) ^ n * Real.exp ((n : ℝ) * t ^ 2 / 8 + -(t * a)) := by rw [← Real.exp_add]
    _ = (2 : ℝ) ^ n * Real.exp (-2 * a ^ 2 / (n : ℝ)) := by rw [hexp_alg]

/-- Two-sided Hoeffding count bound for `boolWeight` around `n / 2`. -/
theorem count_boolWeight_sub_half_ge_le {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    ((Finset.univ.filter fun x : Fin n → Bool ↦
      a ≤ |(boolWeight x : ℝ) - (n : ℝ) / 2|).card : ℝ) ≤
      2 * (2 : ℝ) ^ n * Real.exp (-2 * a ^ 2 / (n : ℝ)) := by
  let S := Finset.univ.filter fun x : Fin n → Bool ↦
    a ≤ |(boolWeight x : ℝ) - (n : ℝ) / 2|
  let S₁ := Finset.univ.filter fun x : Fin n → Bool ↦
    a ≤ (1 : ℝ) * ((boolWeight x : ℝ) - (n : ℝ) / 2)
  let S₂ := Finset.univ.filter fun x : Fin n → Bool ↦
    a ≤ (-1 : ℝ) * ((boolWeight x : ℝ) - (n : ℝ) / 2)
  have hsub : S ⊆ S₁ ∪ S₂ := by
    intro x hx
    have hx' : a ≤ |(boolWeight x : ℝ) - (n : ℝ) / 2| := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_union]
    rcases le_abs.mp hx' with h1 | h2
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith⟩
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by linarith⟩
  have hcard_le : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  have h1 := count_boolWeight_sub_half_one_sided_le hn ha 1 (Or.inl rfl)
  have h2 := count_boolWeight_sub_half_one_sided_le hn ha (-1) (Or.inr rfl)
  linarith

/-- Single-codeword tail probability bound `≤ 2 (n + 1)⁻²` at threshold $\sqrt{n \ln(n + 1)}$. -/
theorem prob_abs_boolWeight_sub_half_ge_sqrt_log_le {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ n)⁻¹ *
      ((Finset.univ.filter fun x : Fin n → Bool ↦
        Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) ≤
          |(boolWeight x : ℝ) - (n : ℝ) / 2|).card : ℝ) ≤
      2 * ((n : ℝ) + 1)⁻¹ ^ 2 := by
  have hn_pos_nat : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  let a : ℝ := Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1))
  have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = (n : ℝ) * Real.log ((n : ℝ) + 1) :=
    Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nonneg)
  have hexp_eq : Real.exp (-2 * a ^ 2 / (n : ℝ)) = ((n : ℝ) + 1)⁻¹ ^ 2 := by
    have harg : -2 * a ^ 2 / (n : ℝ) = (-2 : ℝ) * Real.log ((n : ℝ) + 1) := by
      rw [ha_sq]
      field_simp [hn_pos.ne']
    rw [harg, mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log hn1_pos]
    norm_num [zpow_neg, zpow_two, inv_pow]
  have hcount := count_boolWeight_sub_half_ge_le hn_pos_nat ha_nonneg
  rw [hexp_eq] at hcount
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    ((2 : ℝ) ^ n)⁻¹ *
        ((Finset.univ.filter fun x : Fin n → Bool ↦
          a ≤ |(boolWeight x : ℝ) - (n : ℝ) / 2|).card : ℝ) ≤
      ((2 : ℝ) ^ n)⁻¹ * (2 * (2 : ℝ) ^ n * ((n : ℝ) + 1)⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hcount (inv_nonneg.mpr hpow_pos.le)
    _ = 2 * ((n : ℝ) + 1)⁻¹ ^ 2 := by
      field_simp [hpow_pos.ne']

/-- Single-codeword tail probability bound `≤ (n + 1)⁻¹` at threshold $\sqrt{n \ln(n + 1)}$. -/
theorem prob_abs_boolWeight_sub_half_ge_sqrt_log {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ n)⁻¹ *
      ((Finset.univ.filter fun x : Fin n → Bool ↦
        Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) ≤
          |(boolWeight x : ℝ) - (n : ℝ) / 2|).card : ℝ) ≤
      ((n : ℝ) + 1)⁻¹ := by
  have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have htwo_le : 2 * ((n : ℝ) + 1)⁻¹ ^ 2 ≤ ((n : ℝ) + 1)⁻¹ := by
    have hdiv : 2 * ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hn1_pos]
      exact hn1
    calc
      2 * ((n : ℝ) + 1)⁻¹ ^ 2 = (2 * ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1)⁻¹ := by ring
      _ ≤ 1 * ((n : ℝ) + 1)⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv (inv_nonneg.mpr hn1_pos.le)
      _ = ((n : ℝ) + 1)⁻¹ := one_mul _
  exact (prob_abs_boolWeight_sub_half_ge_sqrt_log_le hn).trans htwo_le

/-- Exact `M = 1` logarithmic concentration bound: for `1 ≤ n`, `0 < z`, and `z ≠ 1`, the
fraction of length-`n` codewords with
$\left|\ln\frac{S(z, 1, n)}{z^{n/2}}\right| \geq \sqrt{n\ln(n+1)}\,|\ln z|$ is at most
$(n + 1)^{-1}$. -/
theorem theorem2_exact_one {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1) :
    ((2 : ℝ) ^ (n * 1))⁻¹ *
      ((Finset.univ.filter fun c : Fin 1 → Fin n → Bool ↦
        Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z| ≤
          |Real.log (randomWeightSum z c / ((1 : ℝ) * z ^ ((n : ℝ) / 2)))|).card : ℝ) ≤
      ((n : ℝ) + 1)⁻¹ := by
  have hlogz_ne : Real.log z ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hz hz1
  have habs_pos : 0 < |Real.log z| := abs_pos.mpr hlogz_ne
  have hlog_eq : ∀ c : Fin 1 → Fin n → Bool,
      |Real.log (randomWeightSum z c / ((1 : ℝ) * z ^ ((n : ℝ) / 2)))| =
        |(boolWeight (c 0) : ℝ) - (n : ℝ) / 2| * |Real.log z| := by
    intro c
    have hsum : randomWeightSum z c = z ^ ((boolWeight (c 0) : ℝ) - (n : ℝ) / 2) *
        z ^ ((n : ℝ) / 2) := by
      rw [randomWeightSum_def, Fin.sum_univ_one, ← Real.rpow_natCast,
        ← Real.rpow_add hz, sub_add_cancel]
    have hden_ne : z ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    rw [hsum, one_mul, mul_div_cancel_right₀ _ hden_ne, Real.log_rpow hz, abs_mul]
  let e : (Fin 1 → Fin n → Bool) ≃ (Fin n → Bool) := Equiv.funUnique (Fin 1) (Fin n → Bool)
  have hcard :
      (Finset.univ.filter fun c : Fin 1 → Fin n → Bool ↦
        Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z| ≤
          |Real.log (randomWeightSum z c / ((1 : ℝ) * z ^ ((n : ℝ) / 2)))|).card =
      (Finset.univ.filter fun x : Fin n → Bool ↦
        Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) ≤
          |(boolWeight x : ℝ) - (n : ℝ) / 2|).card := by
    refine Finset.card_bij (fun c _ ↦ c 0) ?_ ?_ ?_
    · intro c hc
      have hc' := (Finset.mem_filter.mp hc).2
      rw [hlog_eq c, mul_le_mul_iff_left₀ habs_pos] at hc'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩
    · intro c₁ _ c₂ _ h
      exact funext fun j ↦ by rw [Fin.eq_zero j]; exact h
    · intro x hx
      refine ⟨fun _ ↦ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hlog_eq, mul_le_mul_iff_left₀ habs_pos]
      exact (Finset.mem_filter.mp hx).2
  rw [mul_one, hcard]
  exact prob_abs_boolWeight_sub_half_ge_sqrt_log hn

/-! ### General-$M$ Union-Bound Concentration (Eq. (14) Repair) -/

/-- If every codeword $c_j$ satisfies $|w(c_j) - n/2| < a$, then
$|\ln(S(z, M, n)(c) / (M z^{n/2}))| < a |\ln z|$. -/
theorem abs_log_randomWeightSum_div_le_of_forall {z : ℝ} (hz : 0 < z) (hz1 : z ≠ 1)
    {M n : ℕ} (hM : 1 ≤ M) {a : ℝ} {c : Fin M → Fin n → Bool}
    (hc : ∀ j : Fin M, |(boolWeight (c j) : ℝ) - (n : ℝ) / 2| < a) :
    |Real.log (randomWeightSum z c / ((M : ℝ) * z ^ ((n : ℝ) / 2)))| < a * |Real.log z| := by
  have hM_pos_nat : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  have hne : Nonempty (Fin M) := ⟨⟨0, hM_pos_nat⟩⟩
  have hden_pos : 0 < z ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hz _
  have hquot : randomWeightSum z c / ((M : ℝ) * z ^ ((n : ℝ) / 2)) =
      (∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2)) / (M : ℝ) := by
    have hsum : randomWeightSum z c =
        z ^ ((n : ℝ) / 2) * ∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2) := by
      rw [randomWeightSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_add hz, add_sub_cancel]
    rw [hsum]
    field_simp [hM_pos.ne', hden_pos.ne']
  rw [hquot]
  rcases lt_or_gt_of_ne hz1 with hz_lt | hz_gt
  · have hlog_neg : Real.log z < 0 := Real.log_neg hz hz_lt
    have habs_log : |Real.log z| = -Real.log z := abs_of_neg hlog_neg
    have hanti := Real.strictAnti_rpow_of_base_lt_one hz hz_lt
    have hlo : z ^ a < (∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2)) / (M : ℝ) := by
      rw [lt_div_iff₀ hM_pos]
      have hsum_lt : ∑ _ : Fin M, z ^ a <
          ∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hanti (abs_lt.mp (hc j)).2
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_lt
    have hhi : (∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2)) / (M : ℝ) < z ^ (-a) := by
      rw [div_lt_iff₀ hM_pos]
      have hsum_lt : ∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2) <
          ∑ _ : Fin M, z ^ (-a) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hanti (abs_lt.mp (hc j)).1
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_lt
    have hza_pos : 0 < z ^ a := Real.rpow_pos_of_pos hz a
    have hdiv_pos : 0 < (∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2)) / (M : ℝ) :=
      lt_trans hza_pos hlo
    have hlog_lo := Real.log_lt_log hza_pos hlo
    have hlog_hi := Real.log_lt_log hdiv_pos hhi
    rw [Real.log_rpow hz] at hlog_lo hlog_hi
    rw [habs_log, abs_lt]
    constructor <;> linarith
  · have hlog_pos : 0 < Real.log z := Real.log_pos hz_gt
    have habs_log : |Real.log z| = Real.log z := abs_of_pos hlog_pos
    have hmono := Real.strictMono_rpow_of_base_gt_one hz_gt
    have hlo : z ^ (-a) <
        (∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2)) / (M : ℝ) := by
      rw [lt_div_iff₀ hM_pos]
      have hsum_lt : ∑ _ : Fin M, z ^ (-a) <
          ∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hmono (abs_lt.mp (hc j)).1
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_lt
    have hhi : (∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2)) / (M : ℝ) < z ^ a := by
      rw [div_lt_iff₀ hM_pos]
      have hsum_lt : ∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2) <
          ∑ _ : Fin M, z ^ a :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hmono (abs_lt.mp (hc j)).2
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_lt
    have hzna_pos : 0 < z ^ (-a) := Real.rpow_pos_of_pos hz (-a)
    have hdiv_pos : 0 < (∑ j : Fin M, z ^ ((boolWeight (c j) : ℝ) - (n : ℝ) / 2)) / (M : ℝ) :=
      lt_trans hzna_pos hlo
    have hlog_lo := Real.log_lt_log hzna_pos hlo
    have hlog_hi := Real.log_lt_log hdiv_pos hhi
    rw [Real.log_rpow hz] at hlog_lo hlog_hi
    rw [habs_log, abs_lt]
    constructor <;> linarith

private lemma card_filter_coord_mem {M n : ℕ} (j : Fin M) (S : Finset (Fin n → Bool)) :
    (Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ c j ∈ S).card =
      S.card * (2 ^ n) ^ (M - 1) := by
  let T : Fin M → Finset (Fin n → Bool) := fun i ↦ if i = j then S else Finset.univ
  have heq : (Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ c j ∈ S) =
      Fintype.piFinset T := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, T]
    constructor
    · intro hc i
      split_ifs with hij
      · exact hij ▸ hc
      · exact Finset.mem_univ _
    · intro h
      have hj := h j
      simp only [ite_true] at hj
      exact hj
  rw [heq, Fintype.card_piFinset]
  have hprod : (∏ i : Fin M, (T i).card) =
      (T j).card * ∏ i ∈ Finset.univ.erase j, (T i).card :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (T i).card) (Finset.mem_univ j)).symm
  rw [hprod]
  have hTj : (T j).card = S.card := by simp [T]
  have herase : ∏ i ∈ Finset.univ.erase j, (T i).card = (2 ^ n) ^ (M - 1) := by
    have hconst : ∀ i ∈ Finset.univ.erase j, (T i).card = 2 ^ n := by
      intro i hi
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      simp [T, hij]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  rw [hTj, herase]

/-- General-`M` union-bound concentration of `randomWeightSum`: for `1 ≤ n`, `1 ≤ M`, `0 < z`,
and `z ≠ 1`, the probability that
$\left|\ln\frac{S(z, M, n)}{M z^{n/2}}\right| \geq \sqrt{n\ln(n+1)}\,|\ln z|$ is at most
$2 M (n + 1)^{-2}$. -/
theorem theorem2_union_bound {n M : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) {z : ℝ} (hz : 0 < z)
    (hz1 : z ≠ 1) :
    ((2 : ℝ) ^ (n * M))⁻¹ *
      ((Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
        Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z| ≤
          |Real.log (randomWeightSum z c / ((M : ℝ) * z ^ ((n : ℝ) / 2)))|).card : ℝ) ≤
      2 * (M : ℝ) * ((n : ℝ) + 1)⁻¹ ^ 2 := by
  let a : ℝ := Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1))
  let S : Finset (Fin n → Bool) := Finset.univ.filter fun x : Fin n → Bool ↦
    a ≤ |(boolWeight x : ℝ) - (n : ℝ) / 2|
  let Bad := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
    a * |Real.log z| ≤ |Real.log (randomWeightSum z c / ((M : ℝ) * z ^ ((n : ℝ) / 2)))|
  let BadJ : Fin M → Finset (Fin M → Fin n → Bool) := fun j ↦
    Finset.univ.filter fun c : Fin M → Fin n → Bool ↦ c j ∈ S
  have hsub : Bad ⊆ Finset.univ.biUnion BadJ := by
    intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    by_contra hnot
    rw [Finset.mem_biUnion] at hnot
    push Not at hnot
    have hall : ∀ j : Fin M, |(boolWeight (c j) : ℝ) - (n : ℝ) / 2| < a := by
      intro j
      have hj := hnot j (Finset.mem_univ j)
      simp only [BadJ, S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      exact hj
    have hlt := abs_log_randomWeightSum_div_le_of_forall hz hz1 hM hall
    linarith
  have hcard_le : Bad.card ≤ M * (S.card * (2 ^ n) ^ (M - 1)) := by
    calc
      Bad.card ≤ (Finset.univ.biUnion BadJ).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin M, (BadJ j).card := Finset.card_biUnion_le
      _ = ∑ _ : Fin M, S.card * (2 ^ n) ^ (M - 1) :=
        Finset.sum_congr rfl fun j _ ↦ card_filter_coord_mem j S
      _ = M * (S.card * (2 ^ n) ^ (M - 1)) := by
        rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hpow_eq : (2 : ℝ) ^ (n * M) = (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ (M - 1) := by
    have hM_eq : M = 1 + (M - 1) := by omega
    conv_lhs => rw [hM_eq, mul_add, mul_one, pow_add, pow_mul]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n * M) := by positivity
  have hpow_n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_rem_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (M - 1) := by positivity
  have hcard_real : (Bad.card : ℝ) ≤
      (M : ℝ) * ((S.card : ℝ) * ((2 : ℝ) ^ n) ^ (M - 1)) := by
    exact_mod_cast hcard_le
  have hsingle := prob_abs_boolWeight_sub_half_ge_sqrt_log_le hn
  calc
    ((2 : ℝ) ^ (n * M))⁻¹ * (Bad.card : ℝ) ≤
      ((2 : ℝ) ^ (n * M))⁻¹ * ((M : ℝ) * ((S.card : ℝ) * ((2 : ℝ) ^ n) ^ (M - 1))) :=
      mul_le_mul_of_nonneg_left hcard_real (inv_nonneg.mpr hpow_pos.le)
    _ = (M : ℝ) * (((2 : ℝ) ^ n)⁻¹ * (S.card : ℝ)) := by
      rw [hpow_eq]
      field_simp [hpow_n_pos.ne', hpow_rem_pos.ne']
    _ ≤ (M : ℝ) * (2 * ((n : ℝ) + 1)⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg M)
    _ = 2 * (M : ℝ) * ((n : ℝ) + 1)⁻¹ ^ 2 := by ring

/-! ### Lower-Tail Concentration for $0 < z \leq 1$ (Eq. (20) Support) -/

/-- For $0 < z \leq 1$, each codeword $c_j$ with $w(c_j) \leq n / 2$ contributes at least
$z^{n / 2}$ to $S(z, M, n)(c)$. -/
theorem randomWeightSum_ge_count_half_mul {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) {M n : ℕ}
    (c : Fin M → Fin n → Bool) :
    ((Finset.univ.filter fun j : Fin M ↦
      (boolWeight (c j) : ℝ) ≤ (n : ℝ) / 2).card : ℝ) * z ^ ((n : ℝ) / 2) ≤
      randomWeightSum z c := by
  let H := Finset.univ.filter fun j : Fin M ↦ (boolWeight (c j) : ℝ) ≤ (n : ℝ) / 2
  have hterm : ∀ j ∈ H, z ^ ((n : ℝ) / 2) ≤ z ^ boolWeight (c j) := by
    intro j hj
    have hj' : (boolWeight (c j) : ℝ) ≤ (n : ℝ) / 2 := (Finset.mem_filter.mp hj).2
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hz hz1 hj'
  calc
    (H.card : ℝ) * z ^ ((n : ℝ) / 2) = ∑ _ ∈ H, z ^ ((n : ℝ) / 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ H, z ^ boolWeight (c j) := Finset.sum_le_sum hterm
    _ ≤ ∑ j : Fin M, z ^ boolWeight (c j) :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ pow_nonneg hz.le _
    _ = randomWeightSum z c := (randomWeightSum_def z c).symm

private lemma boolWeight_not_add_boolWeight {n : ℕ} (x : Fin n → Bool) :
    boolWeight x + boolWeight (fun i ↦ !(x i)) = n := by
  rw [boolWeight_def, boolWeight_def, hammingDist, hammingDist]
  have hcard_not : (Finset.univ.filter fun i : Fin n ↦ (!x i) ≠ false).card =
      (Finset.univ.filter fun i : Fin n ↦ ¬ (x i ≠ false)).card := by
    congr 1
  rw [hcard_not]
  simpa using (Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i : Fin n ↦ x i ≠ false))

private lemma half_le_prob_boolWeight_le_half (n : ℕ) :
    (1 / 2 : ℝ) ≤
      ((Finset.univ.filter fun x : Fin n → Bool ↦
        (boolWeight x : ℝ) ≤ (n : ℝ) / 2).card : ℝ) / ((2 : ℝ) ^ n) := by
  let H := Finset.univ.filter fun x : Fin n → Bool ↦ (boolWeight x : ℝ) ≤ (n : ℝ) / 2
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x i ↦ !(x i)
  have hsub : (Finset.univ : Finset (Fin n → Bool)) ⊆ H ∪ H.image flip := by
    intro x _
    rw [Finset.mem_union]
    have hsum : (boolWeight x : ℝ) + (boolWeight (flip x) : ℝ) = (n : ℝ) := by
      exact_mod_cast boolWeight_not_add_boolWeight x
    rcases le_total (boolWeight x : ℝ) ((n : ℝ) / 2) with h1 | h2
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩
    · right
      rw [Finset.mem_image]
      refine ⟨flip x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, ?_⟩
      ext i
      simp [flip]
  have hcard : 2 ^ n ≤ 2 * H.card := by
    calc
      2 ^ n = (Finset.univ : Finset (Fin n → Bool)).card := by simp
      _ ≤ (H ∪ H.image flip).card := Finset.card_le_card hsub
      _ ≤ H.card + (H.image flip).card := Finset.card_union_le _ _
      _ ≤ H.card + H.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * H.card := by ring
  have hcard_real : (2 : ℝ) ^ n ≤ 2 * (H.card : ℝ) := by exact_mod_cast hcard
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [le_div_iff₀ hpow_pos]
  linarith

private lemma prob_boolWeight_le_half_le_one (n : ℕ) :
    ((Finset.univ.filter fun x : Fin n → Bool ↦
      (boolWeight x : ℝ) ≤ (n : ℝ) / 2).card : ℝ) / ((2 : ℝ) ^ n) ≤ 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_one hpow_pos]
  have hcard : (Finset.univ.filter fun x : Fin n → Bool ↦
      (boolWeight x : ℝ) ≤ (n : ℝ) / 2).card ≤ 2 ^ n := by
    calc
      (Finset.univ.filter fun x : Fin n → Bool ↦
          (boolWeight x : ℝ) ≤ (n : ℝ) / 2).card ≤
        (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by simp
  exact_mod_cast hcard

private lemma bernoulli_mgf_le_exp_sq_div_eight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    p * Real.exp (t * (p - 1)) + (1 - p) * Real.exp (t * p) ≤ Real.exp (t ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp only [zero_mul, sub_zero, one_mul, mul_zero, Real.exp_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · simp only [one_mul, sub_self, mul_zero, Real.exp_zero, zero_mul, add_zero]
    exact Real.one_le_exp (by positivity)
  let g : ℝ → ℝ := fun s ↦ p * Real.exp (s * (p - 1)) + (1 - p) * Real.exp (s * p)
  let g' : ℝ → ℝ := fun s ↦
    p * (p - 1) * Real.exp (s * (p - 1)) + (1 - p) * p * Real.exp (s * p)
  let g'' : ℝ → ℝ := fun s ↦
    p * (p - 1) ^ 2 * Real.exp (s * (p - 1)) + (1 - p) * p ^ 2 * Real.exp (s * p)
  have hg_pos : ∀ s : ℝ, 0 < g s := fun s ↦ by
    dsimp [g]
    have h1p : 0 < 1 - p := sub_pos.mpr hp_lt
    positivity
  have hdg : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have h1 : HasDerivAt (fun u ↦ p * Real.exp (u * (p - 1)))
        (p * (Real.exp (s * (p - 1)) * (1 * (p - 1)))) s :=
      ((hasDerivAt_id s).mul_const (p - 1)).exp.const_mul p
    have h2 : HasDerivAt (fun u ↦ (1 - p) * Real.exp (u * p))
        ((1 - p) * (Real.exp (s * p) * (1 * p))) s :=
      ((hasDerivAt_id s).mul_const p).exp.const_mul (1 - p)
    convert h1.add h2 using 1
    dsimp [g']
    ring
  have hdg' : ∀ s : ℝ, HasDerivAt g' (g'' s) s := by
    intro s
    have h1 : HasDerivAt (fun u ↦ p * (p - 1) * Real.exp (u * (p - 1)))
        (p * (p - 1) * (Real.exp (s * (p - 1)) * (1 * (p - 1)))) s :=
      ((hasDerivAt_id s).mul_const (p - 1)).exp.const_mul (p * (p - 1))
    have h2 : HasDerivAt (fun u ↦ (1 - p) * p * Real.exp (u * p))
        ((1 - p) * p * (Real.exp (s * p) * (1 * p))) s :=
      ((hasDerivAt_id s).mul_const p).exp.const_mul ((1 - p) * p)
    convert h1.add h2 using 1
    dsimp [g'']
    ring
  let φ : ℝ → ℝ := fun s ↦ s ^ 2 / 8 - Real.log (g s)
  let φ' : ℝ → ℝ := fun s ↦ s / 4 - g' s / g s
  let φ'' : ℝ → ℝ := fun s ↦ 1 / 4 - (g'' s * g s - (g' s) ^ 2) / (g s) ^ 2
  have hdφ : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 8) ((2 * s ^ 1) / 8) s :=
      (hasDerivAt_pow 2 s).div_const 8
    have hlog : HasDerivAt (fun u ↦ Real.log (g u)) (g' s / g s) s :=
      (hdg s).log (hg_pos s).ne'
    convert hsq.sub hlog using 1
    dsimp [φ']
    ring
  have hdφ' : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ u / 4) (1 / 4) s := (hasDerivAt_id s).div_const 4
    have hdiv : HasDerivAt (fun u ↦ g' u / g u) ((g'' s * g s - g' s * g' s) / (g s) ^ 2) s :=
      (hdg' s).div (hdg s) (hg_pos s).ne'
    convert hlin.sub hdiv using 1
    dsimp [φ'']
    ring
  have hφ''_nonneg : ∀ s : ℝ, 0 ≤ φ'' s := by
    intro s
    dsimp [φ'']
    have hg_sq_pos : 0 < (g s) ^ 2 := sq_pos_of_pos (hg_pos s)
    rw [sub_nonneg, div_le_div_iff₀ hg_sq_pos (by norm_num : (0 : ℝ) < 4)]
    let A := p * Real.exp (s * (p - 1))
    let B := (1 - p) * Real.exp (s * p)
    have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
    have hB_nonneg : 0 ≤ B := by
      dsimp [B]
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp_lt.le
      positivity
    have hid : g'' s * g s - (g' s) ^ 2 = A * B := by
      dsimp [g, g', g'', A, B]
      ring
    have hgs : g s = A + B := rfl
    rw [hid, hgs]
    nlinarith [sq_nonneg (A - B)]
  have hφ'_mono : Monotone φ' :=
    monotone_of_deriv_nonneg (fun s ↦ (hdφ' s).differentiableAt)
      (fun s ↦ (hdφ' s).deriv.symm ▸ hφ''_nonneg s)
  have hφ0 : φ 0 = 0 := by
    have hg0 : g 0 = 1 := by dsimp [g]; simp
    dsimp [φ]
    rw [hg0]
    simp
  have hφ'0 : φ' 0 = 0 := by
    have hg'0 : g' 0 = 0 := by dsimp [g']; simp; ring
    dsimp [φ']
    rw [hg'0]
    simp
  have hφ_nonneg : 0 ≤ φ t := by
    rcases le_total 0 t with ht0 | ht0
    · have hmonoOn : MonotoneOn φ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ ↦ (hdφ s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hdφ s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Ici] at hs
            rw [(hdφ s).deriv, ← hφ'0]
            exact hφ'_mono (le_of_lt hs))
      rw [← hφ0]
      exact hmonoOn Set.self_mem_Ici ht0 ht0
    · have hantiOn : AntitoneOn φ (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ ↦ (hdφ s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hdφ s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Iic] at hs
            rw [(hdφ s).deriv, ← hφ'0]
            exact hφ'_mono (le_of_lt hs))
      rw [← hφ0]
      exact hantiOn ht0 Set.self_mem_Iic ht0
  have hlog_le : Real.log (g t) ≤ t ^ 2 / 8 := by
    dsimp [φ] at hφ_nonneg
    linarith
  calc
    g t = Real.exp (Real.log (g t)) := (Real.exp_log (hg_pos t)).symm
    _ ≤ Real.exp (t ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- Doubly-exponential lower-tail concentration of `randomWeightSum z c` for $0 < z \leq 1$:
setting $\alpha = \exp(-\sqrt{n\ln(n+1)}\,|\ln z|)$, whenever $\alpha \leq 1 / 2$ we have
$\mathbf{P}(S(z, M, n) \leq M z^{n/2} \alpha) \leq \exp(-2 M (1/2 - \alpha)^2)$. -/
theorem randomWeightSum_lower_tail_le {n M : ℕ} {z : ℝ} (hz : 0 < z)
    (hz1 : z ≤ 1)
    (hα : Real.exp (-Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z|) ≤ 1 / 2) :
    ((2 : ℝ) ^ (n * M))⁻¹ *
      ((Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
        randomWeightSum z c ≤
          (M : ℝ) * z ^ ((n : ℝ) / 2) *
            Real.exp (-Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z|)).card : ℝ) ≤
      Real.exp (-2 * (M : ℝ) *
        (1 / 2 - Real.exp (-Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z|)) ^ 2) := by
  let α : ℝ := Real.exp (-Real.sqrt ((n : ℝ) * Real.log ((n : ℝ) + 1)) * |Real.log z|)
  let H_n := Finset.univ.filter fun x : Fin n → Bool ↦ (boolWeight x : ℝ) ≤ (n : ℝ) / 2
  let p_n : ℝ := (H_n.card : ℝ) / ((2 : ℝ) ^ n)
  have hp0 : 0 ≤ p_n := le_trans (by norm_num) (half_le_prob_boolWeight_le_half n)
  have hp_half : 1 / 2 ≤ p_n := half_le_prob_boolWeight_le_half n
  have hp1 : p_n ≤ 1 := prob_boolWeight_le_half_le_one n
  let t : ℝ := 4 * (1 / 2 - α)
  have ht_nonneg : 0 ≤ t := by dsimp [t]; linarith
  let X : (Fin n → Bool) → ℝ := fun x ↦ if (boolWeight x : ℝ) ≤ (n : ℝ) / 2 then 1 else 0
  let Bad := Finset.univ.filter fun c : Fin M → Fin n → Bool ↦
    randomWeightSum z c ≤ (M : ℝ) * z ^ ((n : ℝ) / 2) * α
  have hdev_ge : ∀ c ∈ Bad,
      t * (M : ℝ) * (1 / 2 - α) ≤ t * ∑ j : Fin M, (p_n - X (c j)) := by
    intro c hc
    have hc' : randomWeightSum z c ≤ (M : ℝ) * z ^ ((n : ℝ) / 2) * α :=
      (Finset.mem_filter.mp hc).2
    have hlow := randomWeightSum_ge_count_half_mul hz hz1 c
    have hzpow_pos : 0 < z ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hz _
    have hcnt_le :
        ((Finset.univ.filter fun j : Fin M ↦
          (boolWeight (c j) : ℝ) ≤ (n : ℝ) / 2).card : ℝ) ≤ (M : ℝ) * α := by
      have hmul : ((Finset.univ.filter fun j : Fin M ↦
          (boolWeight (c j) : ℝ) ≤ (n : ℝ) / 2).card : ℝ) * z ^ ((n : ℝ) / 2) ≤
          ((M : ℝ) * α) * z ^ ((n : ℝ) / 2) := by
        linarith
      exact le_of_mul_le_mul_right hmul hzpow_pos
    have hsumX : (∑ j : Fin M, X (c j)) =
        ((Finset.univ.filter fun j : Fin M ↦
          (boolWeight (c j) : ℝ) ≤ (n : ℝ) / 2).card : ℝ) := by
      simp [X, Finset.sum_boole]
    have hsum_dev : (M : ℝ) * (1 / 2 - α) ≤ ∑ j : Fin M, (p_n - X (c j)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsumX]
      have hMp : (M : ℝ) * (1 / 2) ≤ (M : ℝ) * p_n :=
        mul_le_mul_of_nonneg_left hp_half (Nat.cast_nonneg M)
      linarith
    calc
      t * (M : ℝ) * (1 / 2 - α) = t * ((M : ℝ) * (1 / 2 - α)) := by ring
      _ ≤ t * ∑ j : Fin M, (p_n - X (c j)) := mul_le_mul_of_nonneg_left hsum_dev ht_nonneg
  have hsingle_mgf : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, Real.exp (t * (p_n - X x)) ≤
      Real.exp (t ^ 2 / 8) := by
    have hsplit_sum : ∑ x : Fin n → Bool, Real.exp (t * (p_n - X x)) =
        (∑ x ∈ H_n, Real.exp (t * (p_n - X x))) +
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ ((boolWeight x : ℝ) ≤ (n : ℝ) / 2)),
            Real.exp (t * (p_n - X x)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    have hH_sum : ∑ x ∈ H_n, Real.exp (t * (p_n - X x)) =
        (H_n.card : ℝ) * Real.exp (t * (p_n - 1)) := by
      have hcongr : ∀ x ∈ H_n, Real.exp (t * (p_n - X x)) = Real.exp (t * (p_n - 1)) := by
        intro x hx
        have hx' : (boolWeight x : ℝ) ≤ (n : ℝ) / 2 := (Finset.mem_filter.mp hx).2
        simp [X, hx']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hHc_sum :
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ ((boolWeight x : ℝ) ≤ (n : ℝ) / 2)),
          Real.exp (t * (p_n - X x))) =
        (((2 : ℝ) ^ n) - (H_n.card : ℝ)) * Real.exp (t * p_n) := by
      have hcongr : ∀ x ∈ Finset.univ.filter
          (fun x : Fin n → Bool ↦ ¬ ((boolWeight x : ℝ) ≤ (n : ℝ) / 2)),
          Real.exp (t * (p_n - X x)) = Real.exp (t * p_n) := by
        intro x hx
        have hx' : ¬ ((boolWeight x : ℝ) ≤ (n : ℝ) / 2) := (Finset.mem_filter.mp hx).2
        simp [X, hx']
      have hcard_not : ((Finset.univ.filter
          (fun x : Fin n → Bool ↦ ¬ ((boolWeight x : ℝ) ≤ (n : ℝ) / 2))).card : ℝ) =
          (2 : ℝ) ^ n - (H_n.card : ℝ) := by
        have hnat : H_n.card + (Finset.univ.filter
            (fun x : Fin n → Bool ↦ ¬ ((boolWeight x : ℝ) ≤ (n : ℝ) / 2))).card = 2 ^ n := by
          simpa [H_n] using (Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun x : Fin n → Bool ↦ (boolWeight x : ℝ) ≤ (n : ℝ) / 2))
        have hreal : (H_n.card : ℝ) + ((Finset.univ.filter
            (fun x : Fin n → Bool ↦ ¬ ((boolWeight x : ℝ) ≤ (n : ℝ) / 2))).card : ℝ) =
            (2 : ℝ) ^ n := by exact_mod_cast hnat
        linarith
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard_not]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hnorm : ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, Real.exp (t * (p_n - X x)) =
        p_n * Real.exp (t * (p_n - 1)) + (1 - p_n) * Real.exp (t * p_n) := by
      rw [hsplit_sum, hH_sum, hHc_sum]
      dsimp [p_n]
      field_simp [hpow_pos.ne']
    rw [hnorm]
    exact bernoulli_mgf_le_exp_sq_div_eight hp0 hp1 t
  have hfull_mgf : ((2 : ℝ) ^ (n * M))⁻¹ *
      ∑ c : Fin M → Fin n → Bool, Real.exp (t * ∑ j : Fin M, (p_n - X (c j))) ≤
      Real.exp ((M : ℝ) * t ^ 2 / 8) := by
    have hprod_eq : ∑ c : Fin M → Fin n → Bool, Real.exp (t * ∑ j : Fin M, (p_n - X (c j))) =
        (∑ x : Fin n → Bool, Real.exp (t * (p_n - X x))) ^ M := by
      have hterm : ∀ c : Fin M → Fin n → Bool,
          Real.exp (t * ∑ j : Fin M, (p_n - X (c j))) =
            ∏ j : Fin M, Real.exp (t * (p_n - X (c j))) := by
        intro c
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun _ : Fin M ↦ fun x : Fin n → Bool ↦ Real.exp (t * (p_n - X x))),
        Finset.prod_const, Finset.card_fin]
    have hpow_split : ((2 : ℝ) ^ (n * M))⁻¹ = (((2 : ℝ) ^ n)⁻¹) ^ M := by
      rw [pow_mul, inv_pow]
    rw [hprod_eq, hpow_split, ← mul_pow]
    have hnonneg : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, Real.exp (t * (p_n - X x)) := by
      positivity
    calc
      (((2 : ℝ) ^ n)⁻¹ * ∑ x : Fin n → Bool, Real.exp (t * (p_n - X x))) ^ M ≤
          (Real.exp (t ^ 2 / 8)) ^ M := pow_le_pow_left₀ hnonneg hsingle_mgf M
      _ = Real.exp ((M : ℝ) * t ^ 2 / 8) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n * M) := by positivity
  have hmarkov : ((2 : ℝ) ^ (n * M))⁻¹ * (Bad.card : ℝ) * Real.exp (t * (M : ℝ) * (1 / 2 - α)) ≤
      Real.exp ((M : ℝ) * t ^ 2 / 8) := by
    calc
      ((2 : ℝ) ^ (n * M))⁻¹ * (Bad.card : ℝ) * Real.exp (t * (M : ℝ) * (1 / 2 - α)) =
          ((2 : ℝ) ^ (n * M))⁻¹ * ∑ _ ∈ Bad, Real.exp (t * (M : ℝ) * (1 / 2 - α)) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((2 : ℝ) ^ (n * M))⁻¹ * ∑ c ∈ Bad, Real.exp (t * ∑ j : Fin M, (p_n - X (c j))) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun c hc ↦ Real.exp_le_exp.mpr (hdev_ge c hc))
          (inv_nonneg.mpr hpow_pos.le)
      _ ≤ ((2 : ℝ) ^ (n * M))⁻¹ *
          ∑ c : Fin M → Fin n → Bool, Real.exp (t * ∑ j : Fin M, (p_n - X (c j))) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun c ↦ Real.exp_nonneg _)
          (inv_nonneg.mpr hpow_pos.le)
      _ ≤ Real.exp ((M : ℝ) * t ^ 2 / 8) := hfull_mgf
  have hdiv : ((2 : ℝ) ^ (n * M))⁻¹ * (Bad.card : ℝ) ≤
      Real.exp ((M : ℝ) * t ^ 2 / 8) * Real.exp (-(t * (M : ℝ) * (1 / 2 - α))) := by
    calc
      ((2 : ℝ) ^ (n * M))⁻¹ * (Bad.card : ℝ) =
          ((2 : ℝ) ^ (n * M))⁻¹ * (Bad.card : ℝ) *
            Real.exp (t * (M : ℝ) * (1 / 2 - α)) * Real.exp (-(t * (M : ℝ) * (1 / 2 - α))) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ Real.exp ((M : ℝ) * t ^ 2 / 8) * Real.exp (-(t * (M : ℝ) * (1 / 2 - α))) :=
        mul_le_mul_of_nonneg_right hmarkov (Real.exp_nonneg _)
  have hexp_alg : (M : ℝ) * t ^ 2 / 8 + -(t * (M : ℝ) * (1 / 2 - α)) =
      -2 * (M : ℝ) * (1 / 2 - α) ^ 2 := by
    dsimp [t]
    ring
  calc
    ((2 : ℝ) ^ (n * M))⁻¹ * (Bad.card : ℝ) ≤
        Real.exp ((M : ℝ) * t ^ 2 / 8 + -(t * (M : ℝ) * (1 / 2 - α))) := by
      rwa [← Real.exp_add] at hdiv
    _ = Real.exp (-2 * (M : ℝ) * (1 / 2 - α) ^ 2) := by rw [hexp_alg]

end Papers.arxiv_2605_19991

end
