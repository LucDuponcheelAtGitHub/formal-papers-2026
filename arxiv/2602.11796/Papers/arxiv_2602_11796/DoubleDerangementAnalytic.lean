module

public import Mathlib.Analysis.Complex.ExponentialBounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-! # Alternating-Sum Analytic Bounds for the Double-Derangement Estimate
Finite-sum alternating-series monotonicity bounds, exponential tail estimates, and explicit
`e⁻²` approximations for `altSum` used in the proof of Lemma 5 (standard Lean
axioms).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset

/-! ### 1. Exponential and Product Helpers -/

section Helpers

/-- For `198 ≤ m`, `12 * m.log2 + 96 ≤ m`. -/
theorem log2_bound {m : ℕ} (hm : 198 ≤ m) : 12 * m.log2 + 96 ≤ m := by
  by_cases hm256 : m < 256
  · have hlt : m.log2 < 8 := (Nat.log2_lt (by omega)).mpr (by norm_num; exact hm256)
    omega
  · have h8 : 8 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
    have hpow : ∀ k : ℕ, 8 ≤ k → 12 * k + 96 ≤ 2 ^ k := fun k hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact (hpow m.log2 h8).trans (Nat.log2_self_le (by omega))

private lemma four_pow_div_fact_le {n : ℕ} (hn : 16 ≤ n) :
    (4 : ℝ) ^ n / (n.factorial : ℝ) ≤ 1 / 4000 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast (by decide : 4 ^ 16 * 4000 ≤ Nat.factorial 16)
  | succ k hk ih =>
    have hstep : (4 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        ((4 : ℝ) ^ k / (k.factorial : ℝ)) * (4 / ((k : ℝ) + 1)) := by
      rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp
    have hle : (4 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 4 ≤ k + 1)
    calc (4 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)
        = ((4 : ℝ) ^ k / (k.factorial : ℝ)) * (4 / ((k : ℝ) + 1)) := hstep
      _ ≤ (1 / 4000) * 1 := mul_le_mul ih hle (by positivity) (by positivity)
      _ = 1 / 4000 := mul_one _

private lemma two_pow_div_fact_mul_sq_le {m K : ℕ} (hm : 198 ≤ m) (hK : 2 * m.log2 + 14 ≤ K) :
    (2 : ℝ) ^ K / (K.factorial : ℝ) * 2 ≤ 1 / (1000000 * (m : ℝ) ^ 2) := by
  have hm0 : m ≠ 0 := by omega
  have hlog7 : 7 ≤ m.log2 := (Nat.le_log2 hm0).mpr (by norm_num; omega)
  have hK16 : 16 ≤ K := by omega
  have hm_lt : m < 2 ^ (m.log2 + 1) := (Nat.log2_lt hm0).mp (Nat.lt_succ_self _)
  have hsq : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * m.log2 + 2) := by
    have hmR : (m : ℝ) ≤ (2 : ℝ) ^ (m.log2 + 1) := by exact_mod_cast hm_lt.le
    calc (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (m.log2 + 1)) ^ 2 := by gcongr
      _ = (2 : ℝ) ^ (2 * m.log2 + 2) := by rw [← pow_mul]; congr 1; ring
  have hpow : (2 : ℝ) ^ K * (m : ℝ) ^ 2 * 4096 ≤ (4 : ℝ) ^ K := by
    calc (2 : ℝ) ^ K * (m : ℝ) ^ 2 * 4096
        ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ (2 * m.log2 + 2) * (2 : ℝ) ^ 12 := by
          norm_num; gcongr
      _ = (2 : ℝ) ^ (K + 2 * m.log2 + 14) := by simp [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ (2 * K) := by gcongr <;> [norm_num; omega]
      _ = (4 : ℝ) ^ K := by rw [pow_mul]; norm_num
  have h4 := four_pow_div_fact_le hK16
  rw [le_div_iff₀ (by positivity)]
  calc (2 : ℝ) ^ K / (K.factorial : ℝ) * 2 * (1000000 * (m : ℝ) ^ 2)
      = ((2 : ℝ) ^ K * (m : ℝ) ^ 2 * 4096) / (K.factorial : ℝ) * (2000000 / 4096) := by ring
    _ ≤ ((4 : ℝ) ^ K / (K.factorial : ℝ)) * (2000000 / 4096) := by gcongr
    _ ≤ (1 / 4000) * (2000000 / 4096) := by gcongr
    _ ≤ 1 := by norm_num

private lemma exp_neg_two_sub_sum_le {K : ℕ} (hK : 3 ≤ K) :
    |Real.exp (-2) - ∑ j ∈ Finset.range K, (-2 : ℝ) ^ j / (j.factorial : ℝ)| ≤
      (2 : ℝ) ^ K / (K.factorial : ℝ) * 2 := by
  have hnorm : ‖(-2 : ℂ)‖ = 2 := by rw [norm_neg, Complex.norm_ofNat]
  have hx : ‖(-2 : ℂ)‖ / (K.succ : ℝ) ≤ 1 / 2 := by
    rw [hnorm, Nat.cast_succ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (3 : ℝ) ≤ K by exact_mod_cast hK]
  have hb := Complex.exp_bound' hx
  rw [hnorm] at hb
  have hre : ((Real.exp (-2) - ∑ j ∈ Finset.range K, (-2 : ℝ) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) =
      Complex.exp (-2 : ℂ) - ∑ j ∈ Finset.range K, (-2 : ℂ) ^ j / (j.factorial : ℂ) := by
    push_cast; simp
  rwa [← Real.norm_eq_abs, ← Complex.norm_real, hre]

private lemma exp_le_cubic {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 := by
  have hb := Real.exp_bound' h1 h2 (n := 3) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hb
  norm_num at hb; nlinarith [pow_nonneg h1 3]

private lemma prod_one_add_ge_sum {ι : Type*} (s : Finset ι) {y : ι → ℝ} (hy : ∀ i ∈ s, 0 ≤ y i) :
    1 + ∑ i ∈ s, y i ≤ ∏ i ∈ s, (1 + y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hy' : ∀ j ∈ s, 0 ≤ y j := fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)
    have hyi : 0 ≤ y i := hy i (Finset.mem_insert_self _ _)
    have hsum : 0 ≤ ∑ j ∈ s, y j := Finset.sum_nonneg hy'
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    calc 1 + (y i + ∑ j ∈ s, y j) ≤ (1 + y i) * (1 + ∑ j ∈ s, y j) := by nlinarith
      _ ≤ (1 + y i) * ∏ j ∈ s, (1 + y j) := mul_le_mul_of_nonneg_left (ih hy') (by linarith)

private lemma prod_one_add_ge_quad {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    1 + ∑ i ∈ s, y i + ((∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2) / 2 ≤
      ∏ i ∈ s, (1 + y i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hy' : ∀ j ∈ s, 0 ≤ y j := fun j hj ↦ hy j (Finset.mem_insert_of_mem hj)
    have hyi : 0 ≤ y i := hy i (Finset.mem_insert_self _ _)
    have hsq : ∑ j ∈ s, y j ^ 2 ≤ (∑ j ∈ s, y j) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg hy'
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    have hmul : (1 + y i) * (1 + ∑ j ∈ s, y j + ((∑ j ∈ s, y j) ^ 2 - ∑ j ∈ s, y j ^ 2) / 2) ≤
        (1 + y i) * ∏ j ∈ s, (1 + y j) := mul_le_mul_of_nonneg_left (ih hy') (by linarith)
    nlinarith

private lemma prod_one_add_le_exp_sum {ι : Type*} (s : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ 1 + y i) :
    ∏ i ∈ s, (1 + y i) ≤ Real.exp (∑ i ∈ s, y i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ hy fun i _ ↦ by linarith [Real.add_one_le_exp (y i)]

private lemma prod_sub_pow_abs_le {ι : Type*} (s : Finset ι) {a : ι → ℝ} {b B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i ∈ s, |a i| ≤ B) (hb : |b| ≤ B) :
    |∏ i ∈ s, a i - b ^ #s| ≤ B ^ (#s - 1) * ∑ i ∈ s, |a i - b| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have ha' : ∀ j ∈ s, |a j| ≤ B := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hai : |a i| ≤ B := ha i (Finset.mem_insert_self _ _)
    have hprod : |∏ j ∈ s, a j| ≤ B ^ #s := by
      rw [Finset.abs_prod]
      calc ∏ j ∈ s, |a j| ≤ ∏ _j ∈ s, B := Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _)
            (fun j hj ↦ ha' j hj)
        _ = B ^ #s := by simp
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_sub_cancel]
    have hsplit : a i * ∏ j ∈ s, a j - b ^ (#s + 1) =
        (a i - b) * ∏ j ∈ s, a j + b * (∏ j ∈ s, a j - b ^ #s) := by ring
    rw [hsplit]
    calc |(a i - b) * ∏ j ∈ s, a j + b * (∏ j ∈ s, a j - b ^ #s)|
        ≤ |(a i - b) * ∏ j ∈ s, a j| + |b * (∏ j ∈ s, a j - b ^ #s)| := abs_add_le _ _
      _ = |a i - b| * |∏ j ∈ s, a j| + |b| * |∏ j ∈ s, a j - b ^ #s| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a i - b| * B ^ #s + B * (B ^ (#s - 1) * ∑ j ∈ s, |a j - b|) := by
          gcongr; exact ih ha'
      _ ≤ B ^ #s * (|a i - b| + ∑ j ∈ s, |a j - b|) := by
          rcases Nat.eq_zero_or_pos #s with h0 | hpos
          · have hs0 : s = ∅ := Finset.card_eq_zero.mp h0
            simp [hs0]
          · have hpow : B * B ^ (#s - 1) = B ^ #s := by
              conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
            nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ s) ↦ abs_nonneg (a j - b))]

private lemma sum_range_cast_id (k : ℕ) :
    ∑ i ∈ Finset.range k, (i : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cast_sq (k : ℕ) :
    ∑ i ∈ Finset.range k, (i : ℝ) ^ 2 = ((k : ℝ) - 1) * (k : ℝ) * (2 * (k : ℝ) - 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_sq_sub_sq_sum_le {ι : Type*} (s : Finset ι) {y z : ι → ℝ}
    (hz : ∀ i ∈ s, 0 ≤ z i) (hzy : ∀ i ∈ s, z i ≤ y i) :
    (∑ i ∈ s, z i) ^ 2 - ∑ i ∈ s, z i ^ 2 ≤ (∑ i ∈ s, y i) ^ 2 - ∑ i ∈ s, y i ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hz' : ∀ j ∈ s, 0 ≤ z j := fun j hj ↦ hz j (Finset.mem_insert_of_mem hj)
    have hzy' : ∀ j ∈ s, z j ≤ y j := fun j hj ↦ hzy j (Finset.mem_insert_of_mem hj)
    have hzi := hz i (Finset.mem_insert_self _ _)
    have hzyi := hzy i (Finset.mem_insert_self _ _)
    have hSz0 : 0 ≤ ∑ j ∈ s, z j := Finset.sum_nonneg hz'
    have hSzy : ∑ j ∈ s, z j ≤ ∑ j ∈ s, y j := Finset.sum_le_sum hzy'
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    nlinarith [ih hz' hzy']

private lemma alt_sum_even_le {f : ℕ → ℝ} {A B : ℕ} (hAB : A ≤ B) (hAe : A % 2 = 0)
    (hBe : B % 2 = 0) (hdec : ∀ k, A ≤ k → k + 1 < B → f (k + 1) ≤ f k) :
    ∑ k ∈ Finset.range A, (-1 : ℝ) ^ k * f k ≤ ∑ k ∈ Finset.range B, (-1 : ℝ) ^ k * f k := by
  obtain ⟨t, ht⟩ : ∃ t, B = A + 2 * t := ⟨(B - A) / 2, by omega⟩
  subst ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ∑ k ∈ Finset.range (A + 2 * (t + 1)), (-1 : ℝ) ^ k * f k =
        ∑ k ∈ Finset.range (A + 2 * t), (-1 : ℝ) ^ k * f k +
          f (A + 2 * t) - f (A + 2 * t + 1) := by
      rw [show A + 2 * (t + 1) = A + 2 * t + 2 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have hp0 : (-1 : ℝ) ^ (A + 2 * t) = 1 := by
        rw [show A + 2 * t = 2 * (A / 2 + t) by omega, pow_mul]; norm_num
      have hp1 : (-1 : ℝ) ^ (A + 2 * t + 1) = -1 := by rw [pow_succ, hp0]; ring
      rw [hp0, hp1]; ring
    have hd := hdec (A + 2 * t) (by omega) (by omega)
    have ih' := ih (by omega) (by omega) (fun k hk1 hk2 ↦ hdec k hk1 (by omega))
    linarith

private lemma alt_sum_odd_ge {f : ℕ → ℝ} {A B : ℕ} (hAB : A ≤ B) (hAo : A % 2 = 1)
    (hnn : ∀ k, A ≤ k → k < B → 0 ≤ f k)
    (hdec : ∀ k, A ≤ k → k + 1 < B → f (k + 1) ≤ f k) :
    ∑ k ∈ Finset.range B, (-1 : ℝ) ^ k * f k ≤ ∑ k ∈ Finset.range A, (-1 : ℝ) ^ k * f k := by
  have heven : ∀ t, A + 2 * t ≤ B →
      ∑ k ∈ Finset.range (A + 2 * t), (-1 : ℝ) ^ k * f k ≤
        ∑ k ∈ Finset.range A, (-1 : ℝ) ^ k * f k := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : ∑ k ∈ Finset.range (A + 2 * (t + 1)), (-1 : ℝ) ^ k * f k =
          ∑ k ∈ Finset.range (A + 2 * t), (-1 : ℝ) ^ k * f k -
            f (A + 2 * t) + f (A + 2 * t + 1) := by
        rw [show A + 2 * (t + 1) = A + 2 * t + 2 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ]
        have hp0 : (-1 : ℝ) ^ (A + 2 * t) = -1 := by
          rw [show A + 2 * t = 2 * (A / 2 + t) + 1 by omega, pow_add, pow_mul]; norm_num
        have hp1 : (-1 : ℝ) ^ (A + 2 * t + 1) = 1 := by rw [pow_succ, hp0]; ring
        rw [hp0, hp1]; ring
      linarith [hdec (A + 2 * t) (by omega) (by omega), ih (by omega)]
  rcases Nat.even_or_odd (B - A) with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [show B = A + 2 * t by omega]; exact heven t (by omega)
  · have h1 : ∑ k ∈ Finset.range B, (-1 : ℝ) ^ k * f k =
        ∑ k ∈ Finset.range (A + 2 * t), (-1 : ℝ) ^ k * f k - f (A + 2 * t) := by
      rw [show B = A + 2 * t + 1 by omega, Finset.sum_range_succ]
      have hp0 : (-1 : ℝ) ^ (A + 2 * t) = -1 := by
        rw [show A + 2 * t = 2 * (A / 2 + t) + 1 by omega, pow_add, pow_mul]; norm_num
      rw [hp0, neg_one_mul]; ring
    linarith [heven t (by omega), hnn (A + 2 * t) (by omega) (by omega)]

end Helpers

/-! ### 2. Alternating Binomial-Factorial Terms and Bounds -/

section AltSum

/-- The `k`-th Bonferroni ratio term `binom(E', k) * (M' - k)! / M'!`. -/
@[nolint defsWithUnderscore]
noncomputable def altTerm (E' M' k : ℕ) : ℝ :=
  (E'.choose k : ℝ) * ((M' - k).factorial : ℝ) / (M'.factorial : ℝ)

/-- Definitional unfolding of `altTerm`. -/
theorem altTerm_def (E' M' k : ℕ) :
    altTerm E' M' k = (E'.choose k : ℝ) * ((M' - k).factorial : ℝ) / (M'.factorial : ℝ) := by
  rfl

/-- Truncated alternating sum `∑ j < K, (-1)^j * altTerm E' M' j`. -/
@[nolint defsWithUnderscore]
noncomputable def altSum (K E' M' : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * altTerm E' M' k

/-- Definitional unfolding of `altSum`. -/
theorem altSum_def (K E' M' : ℕ) :
    altSum K E' M' = ∑ k ∈ Finset.range K, (-1 : ℝ) ^ k * altTerm E' M' k := by rfl

/-- Nonnegativity of `altTerm`. -/
theorem altTerm_nonneg (E' M' k : ℕ) : 0 ≤ altTerm E' M' k := by
  rw [altTerm_def]; positivity

private lemma altTerm_eq_prod {E' M' k : ℕ} (hk : k ≤ M') :
    altTerm E' M' k =
      (1 / (k.factorial : ℝ)) *
        ∏ i ∈ Finset.range k, (((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ))) := by
  rw [altTerm_def]
  have hM : (∏ i ∈ Finset.range k, ((M' : ℝ) - (i : ℝ))) * ((M' - k).factorial : ℝ) =
      (M'.factorial : ℝ) := by
    have hnat : (∏ i ∈ Finset.range k, (M' - i)) * (M' - k).factorial = M'.factorial := by
      rw [← Nat.descFactorial_eq_prod_range, mul_comm]
      exact Nat.factorial_mul_descFactorial hk
    have hcast : ((∏ i ∈ Finset.range k, (M' - i) : ℕ) : ℝ) =
        ∏ i ∈ Finset.range k, ((M' : ℝ) - (i : ℝ)) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; exact Nat.cast_sub (by omega)
    exact_mod_cast (by rw [← hcast]; exact_mod_cast hnat :
      (∏ i ∈ Finset.range k, ((M' : ℝ) - (i : ℝ))) * ((M' - k).factorial : ℝ) =
        (M'.factorial : ℝ))
  have hprodM_ne : (∏ i ∈ Finset.range k, ((M' : ℝ) - (i : ℝ))) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hM
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M')) hM.symm
  by_cases hEk : k ≤ E'
  · have hE : (∏ i ∈ Finset.range k, ((E' : ℝ) - (i : ℝ))) =
        (k.factorial : ℝ) * (E'.choose k : ℝ) := by
      have hnat : ∏ i ∈ Finset.range k, (E' - i) = k.factorial * E'.choose k := by
        rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
      have hcast : ((∏ i ∈ Finset.range k, (E' - i) : ℕ) : ℝ) =
          ∏ i ∈ Finset.range k, ((E' : ℝ) - (i : ℝ)) := by
        rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; exact Nat.cast_sub (by omega)
      exact_mod_cast (by rw [← hcast]; exact_mod_cast hnat :
        (∏ i ∈ Finset.range k, ((E' : ℝ) - (i : ℝ))) = (k.factorial : ℝ) * (E'.choose k : ℝ))
    rw [Finset.prod_div_distrib, hE]
    field_simp; rw [← hM]; ring
  · have hlt : E' < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_div]
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (by simp), mul_zero]

private lemma altTerm_antitone {E' M' K k : ℕ} (hE : E' ≤ 2 * M' + 4)
    (hK : 6 * K ≤ M' + 3) (hk2 : 2 ≤ k) (hk : k + 1 < K) :
    altTerm E' M' (k + 1) ≤ altTerm E' M' k := by
  by_cases hEk : k + 1 ≤ E'
  · have hkM : k + 1 ≤ M' := by omega
    rw [altTerm_eq_prod hkM, altTerm_eq_prod (by omega), Finset.prod_range_succ]
    have hprod_nn : 0 ≤ ∏ i ∈ Finset.range k, (((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ))) :=
      Finset.prod_nonneg fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : i ≤ E')))
          (sub_nonneg.mpr (by exact_mod_cast (by omega : i ≤ M')))
    have hstep : ((1 : ℝ) / ((k + 1).factorial : ℝ)) *
          (((E' : ℝ) - (k : ℝ)) / ((M' : ℝ) - (k : ℝ))) ≤ 1 / (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hden : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hMk : (0 : ℝ) < (M' : ℝ) - (k : ℝ) := by
        rw [sub_pos]; exact_mod_cast (by omega : k < M')
      have hineq : (E' : ℝ) - (k : ℝ) ≤ ((k : ℝ) + 1) * ((M' : ℝ) - (k : ℝ)) := by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ k + 1)
        have hle1 : (E' : ℝ) - (k : ℝ) ≤ 2 * (M' : ℝ) + 4 - (k : ℝ) := by
          linarith [show (E' : ℝ) ≤ 2 * (M' : ℝ) + 4 by exact_mod_cast hE]
        have hk6 : 6 * (k : ℝ) + 3 ≤ (M' : ℝ) := by exact_mod_cast (by omega : 6 * k + 3 ≤ M')
        nlinarith
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) hden]
      nlinarith
    calc (1 / ((k + 1).factorial : ℝ)) *
          ((∏ i ∈ Finset.range k, (((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)))) *
            (((E' : ℝ) - (k : ℝ)) / ((M' : ℝ) - (k : ℝ))))
        = ((1 / ((k + 1).factorial : ℝ)) * (((E' : ℝ) - (k : ℝ)) / ((M' : ℝ) - (k : ℝ)))) *
            (∏ i ∈ Finset.range k, (((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)))) := by ring
      _ ≤ (1 / (k.factorial : ℝ)) *
            (∏ i ∈ Finset.range k, (((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)))) :=
          mul_le_mul_of_nonneg_right hstep hprod_nn
  · have hlt : E' < k + 1 := by omega
    rw [altTerm_def, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_div]
    exact altTerm_nonneg E' M' k

private lemma poly7_ge {x : ℝ} (hx1 : x ≤ 41 / 20) :
    (0.122 : ℝ) ≤ ∑ k ∈ Finset.range 8, (-x) ^ k / (k.factorial : ℝ) := by
  set t : ℝ := 41 / 20 - x
  have ht : 0 ≤ t := sub_nonneg.mpr hx1
  have hx_eq : x = 41 / 20 - t := by ring
  rw [hx_eq]
  have hid : ∑ k ∈ Finset.range 8, (-(41 / 20 - t)) ^ k / (k.factorial : ℝ) =
      263332074353 / 2150400000000 + (7033932121 / 46080000000) * t +
        (19031899 / 768000000) * t ^ 2 +
        t ^ 3 * ((841 / 192000) * (t - 18461 / 10092) ^ 2 + 5102410921 / 116259840000) +
        t ^ 5 * ((1 / 5040) * (t - 147 / 40) ^ 2 + 653 / 384000) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_succ, Nat.factorial_zero]
    norm_num; ring
  rw [hid]
  have h1 : 0 ≤ (841 / 192000 : ℝ) * (t - 18461 / 10092) ^ 2 + 5102410921 / 116259840000 := by
    positivity
  have h2 : 0 ≤ (1 / 5040 : ℝ) * (t - 147 / 40) ^ 2 + 653 / 384000 := by positivity
  nlinarith [pow_nonneg ht 3, pow_nonneg ht 5]

/-- Uniform bounds `0.05 ≤ altSum K E' M' ≤ 1.1` for truncated alternating sums. -/
theorem altSum_bounds {E' M' K : ℕ} (hM : 195 ≤ M') (hE : E' ≤ 2 * M' + 4)
    (hK8 : 8 ≤ K) (hK6 : 6 * K ≤ M' + 3) :
    (0.05 : ℝ) ≤ altSum K E' M' ∧ altSum K E' M' ≤ 1.1 := by
  have hdec : ∀ k, 2 ≤ k → k + 1 < K → altTerm E' M' (k + 1) ≤ altTerm E' M' k :=
    fun k hk2 hk ↦ altTerm_antitone hE hK6 hk2 hk
  have hlo : altSum 8 E' M' ≤ altSum K E' M' := by
    have heven : ∀ t, 8 + 2 * t ≤ K → altSum 8 E' M' ≤ altSum (8 + 2 * t) E' M' := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        rw [show 8 + 2 * (t + 1) = 8 + 2 * t + 2 by ring]
        have h1 : altSum (8 + 2 * t + 2) E' M' = altSum (8 + 2 * t) E' M' +
            altTerm E' M' (8 + 2 * t) - altTerm E' M' (8 + 2 * t + 1) := by
          rw [altSum_def, Finset.sum_range_succ, Finset.sum_range_succ, ← altSum_def]
          have hp0 : (-1 : ℝ) ^ (8 + 2 * t) = 1 := by
            rw [show 8 + 2 * t = 2 * (4 + t) by ring, pow_mul]; norm_num
          have hp1 : (-1 : ℝ) ^ (8 + 2 * t + 1) = -1 := by rw [pow_succ, hp0]; ring
          rw [hp0, hp1]; ring
        have hstep := hdec (8 + 2 * t) (by omega) (by omega)
        linarith [ih (by omega)]
    rcases Nat.even_or_odd (K - 8) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [show K = 8 + 2 * t by omega]; exact heven t (by omega)
    · have h1 : altSum K E' M' = altSum (8 + 2 * t) E' M' + altTerm E' M' (8 + 2 * t) := by
        rw [show K = (8 + 2 * t) + 1 by omega, altSum_def, Finset.sum_range_succ, ← altSum_def]
        have hp0 : (-1 : ℝ) ^ (8 + 2 * t) = 1 := by
          rw [show 8 + 2 * t = 2 * (4 + t) by ring, pow_mul]; norm_num
        rw [hp0, one_mul]
      linarith [heven t (by omega), altTerm_nonneg E' M' (8 + 2 * t)]
  have hhi : altSum K E' M' ≤ altSum 3 E' M' := by
    have hodd : ∀ t, 3 + 2 * t ≤ K → altSum (3 + 2 * t) E' M' ≤ altSum 3 E' M' := by
      intro t ht; induction t with
      | zero => simp
      | succ t ih =>
        rw [show 3 + 2 * (t + 1) = 3 + 2 * t + 2 by ring]
        have h1 : altSum (3 + 2 * t + 2) E' M' = altSum (3 + 2 * t) E' M' -
            altTerm E' M' (3 + 2 * t) + altTerm E' M' (3 + 2 * t + 1) := by
          rw [altSum_def, Finset.sum_range_succ, Finset.sum_range_succ, ← altSum_def]
          have hp0 : (-1 : ℝ) ^ (3 + 2 * t) = -1 := by
            rw [show 3 + 2 * t = 2 * (t + 1) + 1 by ring, pow_add, pow_mul]; norm_num
          have hp1 : (-1 : ℝ) ^ (3 + 2 * t + 1) = 1 := by rw [pow_succ, hp0]; ring
          rw [hp0, hp1]; ring
        have hstep := hdec (3 + 2 * t) (by omega) (by omega)
        linarith [ih (by omega)]
    rcases Nat.even_or_odd (K - 3) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [show K = 3 + 2 * t by omega]; exact hodd t (by omega)
    · have h1 : altSum K E' M' = altSum (3 + 2 * t) E' M' - altTerm E' M' (3 + 2 * t) := by
        rw [show K = (3 + 2 * t) + 1 by omega, altSum_def, Finset.sum_range_succ, ← altSum_def]
        have hp0 : (-1 : ℝ) ^ (3 + 2 * t) = -1 := by
          rw [show 3 + 2 * t = 2 * (t + 1) + 1 by ring, pow_add, pow_mul]; norm_num
        rw [hp0, neg_one_mul]; ring
      linarith [hodd t (by omega), altTerm_nonneg E' M' (3 + 2 * t)]
  constructor
  · refine le_trans ?_ hlo
    set x : ℝ := (E' : ℝ) / (M' : ℝ)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 41 / 20 := by
      dsimp [x]; rw [div_le_iff₀ (by positivity)]
      have : (E' : ℝ) ≤ 2 * (M' : ℝ) + 4 := by exact_mod_cast hE
      have : (195 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
      nlinarith
    have hpoly := poly7_ge hx1
    have herr : |altSum 8 E' M' - ∑ k ∈ Finset.range 8, (-x) ^ k / (k.factorial : ℝ)| ≤
        ∑ k ∈ Finset.range 8,
          |(-1 : ℝ) ^ k * altTerm E' M' k - (-x) ^ k / (k.factorial : ℝ)| := by
      rw [altSum_def, ← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
    have hterm_err : ∀ k ∈ Finset.range 8,
        |(-1 : ℝ) ^ k * altTerm E' M' k - (-x) ^ k / (k.factorial : ℝ)| ≤
          (1 / (k.factorial : ℝ)) *
            ((2.1 : ℝ) ^ (k - 1) * ((k * (k - 1) : ℕ) : ℝ) / 2 * (199 / 36855)) := by
      intro k hk; rw [Finset.mem_range] at hk
      have hkM : k ≤ M' := by omega
      rw [altTerm_eq_prod hkM]
      have hneg : (-x) ^ k / (k.factorial : ℝ) =
          (-1 : ℝ) ^ k * ((1 / (k.factorial : ℝ)) * x ^ k) := by
        rw [show -x = (-1 : ℝ) * x by ring, mul_pow]; ring
      rw [hneg, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k.factorial : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hB : (0 : ℝ) ≤ 2.1 := by norm_num
      have hxB : |x| ≤ 2.1 := by rw [abs_of_nonneg hx0]; linarith
      have haB : ∀ i ∈ Finset.range k,
          |((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ))| ≤ 2.1 := fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have hMi : (189 : ℝ) ≤ (M' : ℝ) - (i : ℝ) := by
          have : (M' : ℝ) ≥ 195 := by exact_mod_cast hM
          have : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
          linarith
        have hE' : (E' : ℝ) ≤ 2 * (M' : ℝ) + 4 := by exact_mod_cast hE
        rw [abs_div, abs_of_pos (by linarith : 0 < (M' : ℝ) - (i : ℝ))]
        rw [div_le_iff₀ (by linarith)]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hi6 : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
        rw [abs_le]; constructor <;> nlinarith
      have hdiff := prod_sub_pow_abs_le (Finset.range k) hB haB hxB
      rw [Finset.card_range] at hdiff
      have hsum_i : ∑ i ∈ Finset.range k,
          |((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)) - x| ≤
          ((k * (k - 1) : ℕ) : ℝ) / 2 * (199 / 36855) := by
        calc ∑ i ∈ Finset.range k, |((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)) - x|
            ≤ ∑ i ∈ Finset.range k, (i : ℝ) * (199 / 36855) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rw [Finset.mem_range] at hi
              have hMi : (189 : ℝ) ≤ (M' : ℝ) - (i : ℝ) := by
                have : (M' : ℝ) ≥ 195 := by exact_mod_cast hM
                have : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
                linarith
              have hM195 : (195 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
              have heq : ((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)) - x =
                  (i : ℝ) * ((E' : ℝ) - (M' : ℝ)) / ((M' : ℝ) * ((M' : ℝ) - (i : ℝ))) := by
                dsimp [x]; field_simp; ring
              rw [heq, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg i),
                abs_of_pos (by positivity : (0 : ℝ) < (M' : ℝ) * ((M' : ℝ) - (i : ℝ)))]
              have hnum : |(E' : ℝ) - (M' : ℝ)| ≤ (M' : ℝ) + 4 := by
                have : (E' : ℝ) ≤ 2 * (M' : ℝ) + 4 := by exact_mod_cast hE
                rw [abs_le]; constructor <;> linarith
              have hden : (M' : ℝ) * 189 ≤ (M' : ℝ) * ((M' : ℝ) - (i : ℝ)) := by gcongr
              calc (i : ℝ) * |(E' : ℝ) - (M' : ℝ)| / ((M' : ℝ) * ((M' : ℝ) - (i : ℝ)))
                  ≤ (i : ℝ) * ((M' : ℝ) + 4) / ((M' : ℝ) * 189) := by gcongr
                _ ≤ (i : ℝ) * (199 / 36855) := by
                    rw [div_le_iff₀ (by positivity)]
                    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
                    nlinarith
          _ = ((k * (k - 1) : ℕ) : ℝ) / 2 * (199 / 36855) := by
              rw [← Finset.sum_mul, ← Nat.cast_sum]
              have htri : ∑ i ∈ Finset.range k, i = k * (k - 1) / 2 := by
                simpa [Nat.mul_comm] using Finset.sum_range_id k
              rw [htri]
              obtain ⟨q, hq⟩ : (2 : ℕ) ∣ k * (k - 1) := by
                rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
                  [exact ⟨a * (a + a - 1), by ring⟩;
                   exact ⟨(2 * a + 1) * a, by simp; ring⟩]
              have hdiv : k * (k - 1) / 2 = q := by omega
              rw [hdiv, hq]; push_cast; ring
      calc |∏ i ∈ Finset.range k, (((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ))) - x ^ k|
          ≤ (2.1 : ℝ) ^ (k - 1) * ∑ i ∈ Finset.range k,
              |((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)) - x| := hdiff
        _ ≤ (2.1 : ℝ) ^ (k - 1) * (((k * (k - 1) : ℕ) : ℝ) / 2 * (199 / 36855)) := by gcongr
        _ = (2.1 : ℝ) ^ (k - 1) * ((k * (k - 1) : ℕ) : ℝ) / 2 * (199 / 36855) := by ring
    have hsum_err : ∑ k ∈ Finset.range 8,
        (1 / (k.factorial : ℝ)) *
          ((2.1 : ℝ) ^ (k - 1) * ((k * (k - 1) : ℕ) : ℝ) / 2 * (199 / 36855)) ≤ 0.05 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num
    have herr' := herr.trans ((Finset.sum_le_sum hterm_err).trans hsum_err)
    rw [abs_sub_le_iff] at herr'; linarith
  · refine hhi.trans ?_
    have hM1 : 2 ≤ M' := by omega
    rw [altSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [altTerm_eq_prod (by omega), altTerm_eq_prod (by omega), altTerm_eq_prod (by omega)]
    simp only [Finset.range_zero, Finset.prod_empty, Finset.range_one, Finset.prod_singleton,
      Nat.factorial, Nat.cast_one, Nat.cast_zero, sub_zero, mul_one, div_one, pow_zero, pow_one,
      neg_one_mul, one_mul]
    rw [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one]
    have h1 : (E' : ℝ) / (M' : ℝ) * (((E' : ℝ) - 1) / ((M' : ℝ) - 1)) / 2 - (E' : ℝ) / (M' : ℝ) =
        (E' : ℝ) * ((E' : ℝ) + 1 - 2 * (M' : ℝ)) / (2 * (M' : ℝ) * ((M' : ℝ) - 1)) := by
      have hM0 : (M' : ℝ) ≠ 0 := by positivity
      have hM1' : (M' : ℝ) - 1 ≠ 0 := by
        have : (195 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
        linarith
      field_simp; ring
    have hM195 : (195 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM
    have hE' : (E' : ℝ) ≤ 2 * (M' : ℝ) + 4 := by exact_mod_cast hE
    have hE0 : 0 ≤ (E' : ℝ) := Nat.cast_nonneg E'
    have hle : (E' : ℝ) * ((E' : ℝ) + 1 - 2 * (M' : ℝ)) /
        (2 * (M' : ℝ) * ((M' : ℝ) - 1)) ≤ 0.1 := by
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    linarith

/-- Falling-factorial ratio identity `(m - a)! / m! = 1 / ∏ i < a, (m - i)` for `a ≤ m`. -/
theorem fact_div_fact_sub {m a : ℕ} (ha : a ≤ m) :
    ((m - a).factorial : ℝ) / (m.factorial : ℝ) =
      1 / ∏ i ∈ Finset.range a, ((m : ℝ) - (i : ℝ)) := by
  have hnat : (∏ i ∈ Finset.range a, (m - i)) * (m - a).factorial = m.factorial := by
    rw [← Nat.descFactorial_eq_prod_range, mul_comm]; exact Nat.factorial_mul_descFactorial ha
  have hcast : ∏ i ∈ Finset.range a, ((m : ℝ) - (i : ℝ)) =
      ((∏ i ∈ Finset.range a, (m - i) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; exact (Nat.cast_sub (by omega)).symm
  have hprod0 : ((∏ i ∈ Finset.range a, (m - i) : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    intro i hi; rw [Finset.mem_range] at hi; omega
  rw [hcast, div_eq_div_iff (by positivity) hprod0, one_mul, mul_comm]
  exact_mod_cast hnat

/-- Index-shifting factorization for binomial-factorial terms. -/
theorem choose_mul_fact_div {a j m E' : ℕ} (ha : a ≤ j) (hj : j ≤ m) :
    (E'.choose (j - a) : ℝ) * ((m - j).factorial : ℝ) / (m.factorial : ℝ) =
      (((m - a).factorial : ℝ) / (m.factorial : ℝ)) * altTerm E' (m - a) (j - a) := by
  rw [altTerm_def, show m - a - (j - a) = m - j by omega]
  have hm0 : ((m - a).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- Range sum identity dropping terms below `a ≤ R`. -/
theorem sum_range_ite_ge (a R : ℕ) (ha : a ≤ R) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range R, (if a ≤ j then f (j - a) else 0) =
      ∑ k ∈ Finset.range (R - a), f k := by
  conv_lhs => rw [show R = a + (R - a) by omega, Finset.sum_range_add]
  have h0 : ∑ j ∈ Finset.range a, (if a ≤ j then f (j - a) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [h0, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Difference identity `altSum K E M - altSum K (E + 1) M = (1 / M) * altSum (K - 1) E (M - 1)`. -/
theorem altSum_sub_succ {K E M : ℕ} (hK : 1 ≤ K) (hKM : K ≤ M) :
    altSum K E M - altSum K (E + 1) M = (1 / (M : ℝ)) * altSum (K - 1) E (M - 1) := by
  rw [altSum_def, altSum_def, ← Finset.sum_sub_distrib, altSum_def, Finset.mul_sum]
  have hrew : ∀ j ∈ Finset.range K,
      (-1 : ℝ) ^ j * altTerm E M j - (-1 : ℝ) ^ j * altTerm (E + 1) M j =
      if 1 ≤ j then (1 / (M : ℝ)) * ((-1 : ℝ) ^ (j - 1) * altTerm E (M - 1) (j - 1)) else 0 :=
    fun j hj ↦ by
    rw [Finset.mem_range] at hj
    by_cases h1 : 1 ≤ j
    · simp only [h1, ite_true]
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, altTerm_def, Nat.choose_succ_succ]
      have hM1 : (M.factorial : ℝ) = (M : ℝ) * ((M - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : M ≠ 0)).symm
      rw [hM1, show M - (k + 1) = (M - 1) - k by omega]
      have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hM10 : ((M - 1).factorial : ℝ) ≠ 0 := by positivity
      rw [pow_succ]; push_cast; field_simp; ring
    · obtain rfl : j = 0 := by omega
      simp [altTerm_def]
  rw [Finset.sum_congr rfl hrew]
  exact sum_range_ite_ge 1 K hK
    (fun k ↦ (1 / (M : ℝ)) * ((-1 : ℝ) ^ k * altTerm E (M - 1) k))

/-- Geometric tail bound on `(2.2)^t / t!` for `t ≥ 10`. -/
theorem two_two_tail_sum_le (K : ℕ) :
    ∑ t ∈ Finset.range K, (if 10 ≤ t then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) ≤ 0.001 := by
  have hterm : ∀ t, 10 ≤ t →
      (2.2 : ℝ) ^ t / (t.factorial : ℝ) ≤
        ((2.2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (1 / 5 : ℝ) ^ (t - 10) := fun t ht ↦ by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      rw [show t + 1 - 10 = (t - 10) + 1 by omega, pow_succ (1 / 5 : ℝ), ← mul_assoc,
        pow_succ (2.2 : ℝ), Nat.factorial_succ]
      push_cast
      have hdiv : (2.2 : ℝ) ^ t * 2.2 / (((t : ℝ) + 1) * (t.factorial : ℝ)) =
          ((2.2 : ℝ) ^ t / (t.factorial : ℝ)) * (2.2 / ((t : ℝ) + 1)) := by
        rw [div_mul_div_comm, mul_comm (t.factorial : ℝ)]
      have h15 : 2.2 / ((t : ℝ) + 1) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (10 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        linarith
      rw [hdiv]
      exact mul_le_mul ih h15 (by positivity) (by positivity)
  have hgeom : ∀ M : ℕ, ∑ s ∈ Finset.range M, (1 / 5 : ℝ) ^ s ≤ 5 / 4 := fun M ↦ by
    induction M with
    | zero => simp; norm_num
    | succ M ih =>
      rw [Finset.sum_range_succ', pow_zero]
      have hmul : ∑ s ∈ Finset.range M, (1 / 5 : ℝ) ^ (s + 1) =
          (1 / 5 : ℝ) * ∑ s ∈ Finset.range M, (1 / 5 : ℝ) ^ s := by
        simp_rw [pow_succ', Finset.mul_sum]
      linarith
  by_cases hK : K ≤ 10
  · have hz : ∑ t ∈ Finset.range K,
        (if 10 ≤ t then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        rw [Finset.mem_range] at ht; exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hz]; norm_num
  · have hsum_split : ∑ t ∈ Finset.range K,
        (if 10 ≤ t then (2.2 : ℝ) ^ t / (t.factorial : ℝ) else 0) ≤
        ((2.2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) *
          ∑ s ∈ Finset.range (K - 10), (1 / 5 : ℝ) ^ s := by
      rw [Finset.mul_sum, ← sum_range_ite_ge 10 K (by omega)
        (fun s ↦ ((2.2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (1 / 5 : ℝ) ^ s)]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      split_ifs with h10
      · exact hterm t h10
      · exact le_rfl
    have hcoeff : ((2.2 : ℝ) ^ 10 / ((10 : ℕ).factorial : ℝ)) * (5 / 4) ≤ 0.001 := by
      norm_num [Nat.factorial]
    exact hsum_split.trans
      ((mul_le_mul_of_nonneg_left (hgeom (K - 10)) (by positivity)).trans hcoeff)

/-- Upper bound `altTerm E' M' k ≤ c^k / k!` when every ratio `(E' - i) / (M' - i)` is at most
`c`. -/
theorem altTerm_le_pow_div_fact {E' M' k : ℕ} {c : ℝ} (hk : k ≤ M') (hc : 0 ≤ c)
    (hstep : ∀ i ∈ Finset.range k, ((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)) ≤ c) :
    altTerm E' M' k ≤ c ^ k / (k.factorial : ℝ) := by
  by_cases hEk : k ≤ E'
  · rw [altTerm_eq_prod hk, show c ^ k / (k.factorial : ℝ) = (1 / (k.factorial : ℝ)) * c ^ k by
      ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∏ i ∈ Finset.range k, (((E' : ℝ) - (i : ℝ)) / ((M' : ℝ) - (i : ℝ)))
        ≤ ∏ _i ∈ Finset.range k, c := Finset.prod_le_prod₀ (fun i hi ↦ by
          rw [Finset.mem_range] at hi
          exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : i ≤ E')))
            (sub_nonneg.mpr (by exact_mod_cast (by omega : i ≤ M')))) hstep
      _ = c ^ k := by simp
  · have hlt : E' < k := by omega
    rw [altTerm_def, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_div]
    positivity

end AltSum

/-! ### 3. Explicit `e⁻²` Tail Estimates for `E = 2 * m` and `E = 2 * m - 2` -/

section TailEstimates

private noncomputable def uTerm (m j : ℕ) : ℝ :=
  ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
    ((∏ i ∈ Finset.range j, (1 + (i : ℝ) / (2 * ((m : ℝ) - (i : ℝ))))) - 1)

private noncomputable def vTerm (m k : ℕ) : ℝ :=
  ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
    ((∏ i ∈ Finset.range k, (1 + ((i : ℝ) + 2) / (2 * ((m : ℝ) - 2 - (i : ℝ))))) - 1)

private lemma altTerm_two_mul {m j : ℕ} (hj : j ≤ m) :
    altTerm (2 * m) m j = (2 : ℝ) ^ j / (j.factorial : ℝ) + uTerm m j := by
  rw [altTerm_eq_prod hj, uTerm]
  have hprod : ∏ i ∈ Finset.range j, (((2 * m : ℕ) : ℝ) - (i : ℝ)) / ((m : ℝ) - (i : ℝ)) =
      (2 : ℝ) ^ j * ∏ i ∈ Finset.range j, (1 + (i : ℝ) / (2 * ((m : ℝ) - (i : ℝ)))) := by
    rw [show (2 : ℝ) ^ j = ∏ _i ∈ Finset.range j, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hmi : (m : ℝ) - (i : ℝ) ≠ 0 := by
      have : (i : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : i < m)
      linarith
    push_cast; field_simp; ring
  rw [hprod]; ring

private lemma altTerm_two_mul_sub_two {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m - 2) :
    altTerm (2 * m - 2) (m - 2) k = (2 : ℝ) ^ k / (k.factorial : ℝ) + vTerm m k := by
  rw [altTerm_eq_prod hk, vTerm]
  have hprod : ∏ i ∈ Finset.range k,
      (((2 * m - 2 : ℕ) : ℝ) - (i : ℝ)) / (((m - 2 : ℕ) : ℝ) - (i : ℝ)) =
      (2 : ℝ) ^ k * ∏ i ∈ Finset.range k,
        (1 + ((i : ℝ) + 2) / (2 * ((m : ℝ) - 2 - (i : ℝ)))) := by
    rw [show (2 : ℝ) ^ k = ∏ _i ∈ Finset.range k, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hmi : (m : ℝ) - 2 - (i : ℝ) ≠ 0 := by
      have : (i : ℝ) < (m : ℝ) - 2 := by exact_mod_cast (by omega : i < m - 2)
      linarith
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * m), Nat.cast_sub hm]
    push_cast; field_simp; ring
  rw [hprod]; ring

private lemma uTerm_nonneg {m j : ℕ} (hj : j ≤ m) : 0 ≤ uTerm m j := by
  rw [uTerm]
  let y : ℕ → ℝ := fun i ↦ (i : ℝ) / (2 * ((m : ℝ) - (i : ℝ)))
  have hy : ∀ i ∈ Finset.range j, 0 ≤ y i := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i ≤ m)
    dsimp [y]; exact div_nonneg (Nat.cast_nonneg i) (by linarith)
  have h := prod_one_add_ge_sum (Finset.range j) (y := y) hy
  have hsum : 0 ≤ ∑ i ∈ Finset.range j, y i := Finset.sum_nonneg hy
  exact mul_nonneg (by positivity) (by linarith)

private lemma vTerm_nonneg {m k : ℕ} (hk : k ≤ m - 2) : 0 ≤ vTerm m k := by
  rw [vTerm]
  let z : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2) / (2 * ((m : ℝ) - 2 - (i : ℝ)))
  have hz : ∀ i ∈ Finset.range k, 0 ≤ z i := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have : (i : ℝ) ≤ (m : ℝ) - 2 := by
      have : (i : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ m)
      linarith
    dsimp [z]; exact div_nonneg (by positivity) (by linarith)
  have h := prod_one_add_ge_sum (Finset.range k) (y := z) hz
  have hsum : 0 ≤ ∑ i ∈ Finset.range k, z i := Finset.sum_nonneg hz
  exact mul_nonneg (by positivity) (by linarith)

private lemma uTerm_antitone {m R j : ℕ} (h6R : 6 * R ≤ m) (hj4 : 4 ≤ j) (hjR : j + 1 < R) :
    uTerm m (j + 1) ≤ uTerm m j := by
  let y : ℕ → ℝ := fun i ↦ (i : ℝ) / (2 * ((m : ℝ) - (i : ℝ)))
  let P : ℝ := ∏ i ∈ Finset.range j, (1 + y i)
  have hP_ge : (j : ℝ) * ((j : ℝ) - 1) / (4 * (m : ℝ)) ≤ P - 1 := by
    have h1 := prod_one_add_ge_sum (Finset.range j) (y := y) fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : i ≤ m)
      dsimp [y]; exact div_nonneg (Nat.cast_nonneg i) (by linarith)
    have h2 : ∑ i ∈ Finset.range j, (i : ℝ) / (2 * (m : ℝ)) ≤ ∑ i ∈ Finset.range j, y i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hmi : (0 : ℝ) < (m : ℝ) - (i : ℝ) := by
        have : (i : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : i < m)
        linarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) (by positivity) (by linarith)
    have h3 : ∑ i ∈ Finset.range j, (i : ℝ) / (2 * (m : ℝ)) =
        (j : ℝ) * ((j : ℝ) - 1) / (4 * (m : ℝ)) := by
      have hs : ∑ i ∈ Finset.range j, (i : ℝ) / (2 * (m : ℝ)) =
          (∑ i ∈ Finset.range j, (i : ℝ)) / (2 * (m : ℝ)) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [hs, sum_range_cast_id]; ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h6j : 6 * (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 * j ≤ m)
  have hmj_pos : (0 : ℝ) < (m : ℝ) - (j : ℝ) := by linarith
  have hj4R : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
  have hy_le_P : y j ≤ (4 / 5) * (P - 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hP_ge (by norm_num))
    dsimp [y]
    rw [show (4 / 5 : ℝ) * ((j : ℝ) * ((j : ℝ) - 1) / (4 * (m : ℝ))) =
        (j : ℝ) * ((j : ℝ) - 1) / (5 * (m : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc (j : ℝ) * (5 * (m : ℝ))
        ≤ (j : ℝ) * (3 * (2 * ((m : ℝ) - (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (j : ℝ) * (((j : ℝ) - 1) * (2 * ((m : ℝ) - (j : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
      _ = (j : ℝ) * ((j : ℝ) - 1) * (2 * ((m : ℝ) - (j : ℝ))) := by ring
  have hy_le : y j ≤ 1 / 10 := by
    dsimp [y]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hyj_nn : 0 ≤ y j := by dsimp [y]; positivity
  have hP_nn : 0 ≤ P - 1 := by
    have : 0 ≤ (j : ℝ) - 1 := by linarith
    have : (0 : ℝ) ≤ (j : ℝ) * ((j : ℝ) - 1) / (4 * (m : ℝ)) := by positivity
    linarith
  have hj1 : (2 : ℝ) / ((j : ℝ) + 1) ≤ 2 / 5 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (5 : ℝ) ≤ (j : ℝ) + 1 by exact_mod_cast (by omega : 5 ≤ j + 1)]
  have hmain : (2 : ℝ) / ((j : ℝ) + 1) * ((P - 1) * (1 + y j) + y j) ≤ P - 1 := by
    have hmul : (P - 1) * (1 + y j) + y j ≤ (19 / 10) * (P - 1) := by nlinarith
    calc (2 : ℝ) / ((j : ℝ) + 1) * ((P - 1) * (1 + y j) + y j)
        ≤ (2 / 5) * ((19 / 10) * (P - 1)) := by
          refine mul_le_mul hj1 hmul (by nlinarith) (by positivity)
      _ = (19 / 25) * (P - 1) := by ring
      _ ≤ P - 1 := by linarith
  have hLHS : uTerm m (j + 1) =
      ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
        ((2 : ℝ) / ((j : ℝ) + 1) * ((P - 1) * (1 + y j) + y j)) := by
    rw [uTerm, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]; push_cast
    dsimp [P, y]; field_simp; ring
  rw [hLHS, uTerm]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

private lemma vTerm_antitone {m R k : ℕ} (h6R : 6 * R ≤ m) (hk3 : 3 ≤ k) (hkR : k + 1 < R - 2) :
    vTerm m (k + 1) ≤ vTerm m k := by
  let z : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2) / (2 * ((m : ℝ) - 2 - (i : ℝ)))
  let Q : ℝ := ∏ i ∈ Finset.range k, (1 + z i)
  have hsum_id2 : ∑ i ∈ Finset.range k, ((i : ℝ) + 2) = (k : ℝ) * ((k : ℝ) + 3) / 2 := by
    rw [Finset.sum_add_distrib, sum_range_cast_id, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hQ_ge : (k : ℝ) * ((k : ℝ) + 3) / (4 * (m : ℝ)) ≤ Q - 1 := by
    have h1 := prod_one_add_ge_sum (Finset.range k) (y := z) fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have : (i : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ m)
      dsimp [z]; exact div_nonneg (by positivity) (by linarith)
    have h2 : ∑ i ∈ Finset.range k, ((i : ℝ) + 2) / (2 * (m : ℝ)) ≤ ∑ i ∈ Finset.range k, z i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hmi : (0 : ℝ) < (m : ℝ) - 2 - (i : ℝ) := by
        have : (i : ℝ) + 2 < (m : ℝ) := by exact_mod_cast (by omega : i + 2 < m)
        linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : ∑ i ∈ Finset.range k, ((i : ℝ) + 2) / (2 * (m : ℝ)) =
        (k : ℝ) * ((k : ℝ) + 3) / (4 * (m : ℝ)) := by
      have hs : ∑ i ∈ Finset.range k, ((i : ℝ) + 2) / (2 * (m : ℝ)) =
          (∑ i ∈ Finset.range k, ((i : ℝ) + 2)) / (2 * (m : ℝ)) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [hs, hsum_id2]; ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h6k : 6 * ((k : ℝ) + 2) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 * (k + 2) ≤ m)
  have hmk_pos : (0 : ℝ) < (m : ℝ) - 2 - (k : ℝ) := by linarith
  have hz_le_Q : z k ≤ (2 / 3) * (Q - 1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ_ge (by norm_num))
    dsimp [z]
    rw [show (2 / 3 : ℝ) * ((k : ℝ) * ((k : ℝ) + 3) / (4 * (m : ℝ))) =
        (k : ℝ) * ((k : ℝ) + 3) / (6 * (m : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hk3R : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
    have hquad : 18 * ((k : ℝ) + 2) ≤ 5 * (k : ℝ) * ((k : ℝ) + 3) := by nlinarith
    have h5m : 5 * (m : ℝ) ≤ 6 * ((m : ℝ) - 2 - (k : ℝ)) := by linarith
    calc ((k : ℝ) + 2) * (6 * (m : ℝ))
        = (18 * ((k : ℝ) + 2) * (m : ℝ)) / 3 := by ring
      _ ≤ (5 * (k : ℝ) * ((k : ℝ) + 3) * (m : ℝ)) / 3 := by gcongr
      _ = (k : ℝ) * ((k : ℝ) + 3) * (5 * (m : ℝ)) / 3 := by ring
      _ ≤ (k : ℝ) * ((k : ℝ) + 3) * (6 * ((m : ℝ) - 2 - (k : ℝ))) / 3 := by gcongr
      _ = (k : ℝ) * ((k : ℝ) + 3) * (2 * ((m : ℝ) - 2 - (k : ℝ))) := by ring
  have hz_le : z k ≤ 1 / 10 := by
    dsimp [z]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hzk_nn : 0 ≤ z k := by dsimp [z]; positivity
  have hQ_nn : 0 ≤ Q - 1 := by
    have : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 3) / (4 * (m : ℝ)) := by positivity
    linarith
  have hk1 : (2 : ℝ) / ((k : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (4 : ℝ) ≤ (k : ℝ) + 1 by exact_mod_cast (by omega : 4 ≤ k + 1)]
  have hmain : (2 : ℝ) / ((k : ℝ) + 1) * ((Q - 1) * (1 + z k) + z k) ≤ Q - 1 := by
    have hmul : (Q - 1) * (1 + z k) + z k ≤ (53 / 30) * (Q - 1) := by nlinarith
    calc (2 : ℝ) / ((k : ℝ) + 1) * ((Q - 1) * (1 + z k) + z k)
        ≤ (1 / 2) * ((53 / 30) * (Q - 1)) := by
          refine mul_le_mul hk1 hmul (by nlinarith) (by positivity)
      _ = (53 / 60) * (Q - 1) := by ring
      _ ≤ Q - 1 := by linarith
  have hLHS : vTerm m (k + 1) =
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
        ((2 : ℝ) / ((k : ℝ) + 1) * ((Q - 1) * (1 + z k) + z k)) := by
    rw [vTerm, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]; push_cast
    dsimp [Q, z]; field_simp; ring
  rw [hLHS, vTerm]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

private noncomputable def uS1 (j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) - 1) / 4
private noncomputable def uS2 (j : ℕ) : ℝ := ((j : ℝ) - 1) * (j : ℝ) * (2 * (j : ℝ) - 1) / 12
private noncomputable def uSsq (j : ℕ) : ℝ := ((j : ℝ) - 1) * (j : ℝ) * (2 * (j : ℝ) - 1) / 24
private noncomputable def uA (j : ℕ) : ℝ := uS1 j + uS2 j / 188

private lemma sum_uTerm_twelve_ge {m : ℕ} (hm : 198 ≤ m) :
    (0.117 : ℝ) ≤ ∑ j ∈ Finset.range 12, (-1 : ℝ) ^ j * ((m : ℝ) * uTerm m j) := by
  have hmR : (198 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hu_even : ∀ j : ℕ, 2 ≤ j → j ≤ 10 →
      ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
          (uS1 j + (uS2 j + (uS1 j ^ 2 - uSsq j) / 2) / (m : ℝ)) ≤
        (m : ℝ) * uTerm m j := fun j hj2 hj10 ↦ by
    let y : ℕ → ℝ := fun i ↦ (i : ℝ) / (2 * ((m : ℝ) - (i : ℝ)))
    let z : ℕ → ℝ := fun i ↦ (i : ℝ) / (2 * (m : ℝ))
    have hzy : ∀ i ∈ Finset.range j, z i ≤ y i := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hi10 : (i : ℝ) ≤ 10 := by exact_mod_cast (by omega : i ≤ 10)
      have hmi : 0 < (m : ℝ) - (i : ℝ) := by linarith
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) (by positivity) (by linarith)
    have hquad := prod_one_add_ge_quad (Finset.range j) (y := y) fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hmi : 0 < (m : ℝ) - (i : ℝ) := by
        linarith [show (i : ℝ) ≤ 10 by exact_mod_cast (by omega : i ≤ 10)]
      dsimp [y]; positivity
    have hlin : uS1 j / (m : ℝ) + uS2 j / (m : ℝ) ^ 2 ≤ ∑ i ∈ Finset.range j, y i := by
      have hpt : ∀ i ∈ Finset.range j,
          (i : ℝ) / (2 * (m : ℝ)) + (i : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) ≤ y i := fun i hi ↦ by
        rw [Finset.mem_range] at hi
        have hmi : 0 < (m : ℝ) - (i : ℝ) := by
          linarith [show (i : ℝ) ≤ 10 by exact_mod_cast (by omega : i ≤ 10)]
        dsimp [y]
        rw [show (i : ℝ) / (2 * (m : ℝ)) + (i : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) =
            (i : ℝ) * ((m : ℝ) + (i : ℝ)) / (2 * (m : ℝ) ^ 2) by field_simp,
          div_le_div_iff₀ (by positivity) (by positivity)]
        calc (i : ℝ) * ((m : ℝ) + (i : ℝ)) * (2 * ((m : ℝ) - (i : ℝ)))
            = 2 * (i : ℝ) * ((m : ℝ) ^ 2 - (i : ℝ) ^ 2) := by ring
          _ ≤ 2 * (i : ℝ) * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (i : ℝ)]
          _ = (i : ℝ) * (2 * (m : ℝ) ^ 2) := by ring
      calc uS1 j / (m : ℝ) + uS2 j / (m : ℝ) ^ 2
          = ∑ i ∈ Finset.range j, ((i : ℝ) / (2 * (m : ℝ)) + (i : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2)) := by
            rw [Finset.sum_add_distrib]
            have h1 : ∑ i ∈ Finset.range j, (i : ℝ) / (2 * (m : ℝ)) = uS1 j / (m : ℝ) := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← div_eq_mul_inv, sum_range_cast_id, uS1]; ring
            have h2 : ∑ i ∈ Finset.range j, (i : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) =
                uS2 j / (m : ℝ) ^ 2 := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← div_eq_mul_inv, sum_range_cast_sq, uS2]; ring
            rw [h1, h2]
        _ ≤ ∑ i ∈ Finset.range j, y i := Finset.sum_le_sum hpt
    have hsq := sum_sq_sub_sq_sum_le (Finset.range j)
      (fun i _ ↦ by dsimp [z]; positivity) hzy
    have hz1 : ∑ i ∈ Finset.range j, z i = uS1 j / (m : ℝ) := by
      dsimp [z]; simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, sum_range_cast_id, uS1]; ring
    have hz2 : ∑ i ∈ Finset.range j, z i ^ 2 = uSsq j / (m : ℝ) ^ 2 := by
      dsimp [z]; simp_rw [div_pow, div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv, sum_range_cast_sq, uSsq]; ring
    rw [hz1, hz2] at hsq
    have hP : uS1 j / (m : ℝ) + (uS2 j + (uS1 j ^ 2 - uSsq j) / 2) / (m : ℝ) ^ 2 ≤
        (∏ i ∈ Finset.range j, (1 + y i)) - 1 := by
      have hring : uS1 j / (m : ℝ) + (uS2 j + (uS1 j ^ 2 - uSsq j) / 2) / (m : ℝ) ^ 2 =
          (uS1 j / (m : ℝ) + uS2 j / (m : ℝ) ^ 2) +
            ((uS1 j / (m : ℝ)) ^ 2 - uSsq j / (m : ℝ) ^ 2) / 2 := by ring
      rw [hring]; linarith
    rw [uTerm]
    calc ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
          (uS1 j + (uS2 j + (uS1 j ^ 2 - uSsq j) / 2) / (m : ℝ))
        = ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
            ((m : ℝ) * (uS1 j / (m : ℝ) + (uS2 j + (uS1 j ^ 2 - uSsq j) / 2) / (m : ℝ) ^ 2)) := by
          field_simp
      _ ≤ ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
            ((m : ℝ) * ((∏ i ∈ Finset.range j, (1 + y i)) - 1)) := by gcongr
      _ = (m : ℝ) *
            (((2 : ℝ) ^ j / (j.factorial : ℝ)) * ((∏ i ∈ Finset.range j, (1 + y i)) - 1)) := by
          ring
  have hu_odd : ∀ j : ℕ, 3 ≤ j → j ≤ 11 →
      (m : ℝ) * uTerm m j ≤ ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
        (uS1 j + ((198 / 188 : ℝ) * uS2 j + uA j ^ 2 / 2 + uA j ^ 3 / 198) / (m : ℝ)) :=
    fun j hj3 hj11 ↦ by
    let y : ℕ → ℝ := fun i ↦ (i : ℝ) / (2 * ((m : ℝ) - (i : ℝ)))
    have hy_pt : ∀ i ∈ Finset.range j,
        y i ≤ (i : ℝ) / (2 * (m : ℝ)) + (198 / 188 : ℝ) * (i : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) :=
      fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hi10 : (i : ℝ) ≤ 10 := by exact_mod_cast (by omega : i ≤ 10)
      have hmi : 0 < (m : ℝ) - (i : ℝ) := by linarith
      have heq : y i = (i : ℝ) / (2 * (m : ℝ)) +
          (i : ℝ) ^ 2 / (2 * (m : ℝ) * ((m : ℝ) - (i : ℝ))) := by
        dsimp [y]; field_simp; ring
      rw [heq]; refine add_le_add le_rfl ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h188 : 188 * (m : ℝ) ≤ 198 * ((m : ℝ) - (i : ℝ)) := by linarith
      calc (i : ℝ) ^ 2 * (2 * (m : ℝ) ^ 2)
          = (i : ℝ) ^ 2 * (2 * (m : ℝ)) * (m : ℝ) := by ring
        _ ≤ (i : ℝ) ^ 2 * (2 * (m : ℝ)) * ((198 / 188 : ℝ) * ((m : ℝ) - (i : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (198 / 188 : ℝ) * (i : ℝ) ^ 2 * (2 * (m : ℝ) * ((m : ℝ) - (i : ℝ))) := by ring
    have hX_le : ∑ i ∈ Finset.range j, y i ≤
        uS1 j / (m : ℝ) + (198 / 188 : ℝ) * uS2 j / (m : ℝ) ^ 2 := by
      calc ∑ i ∈ Finset.range j, y i
          ≤ ∑ i ∈ Finset.range j,
              ((i : ℝ) / (2 * (m : ℝ)) + (198 / 188 : ℝ) * (i : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2)) :=
            Finset.sum_le_sum hy_pt
        _ = uS1 j / (m : ℝ) + (198 / 188 : ℝ) * uS2 j / (m : ℝ) ^ 2 := by
            rw [Finset.sum_add_distrib]
            have h1 : ∑ i ∈ Finset.range j, (i : ℝ) / (2 * (m : ℝ)) = uS1 j / (m : ℝ) := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← div_eq_mul_inv, sum_range_cast_id, uS1]; ring
            have h2 : ∑ i ∈ Finset.range j, (198 / 188 : ℝ) * (i : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) =
                (198 / 188 : ℝ) * uS2 j / (m : ℝ) ^ 2 := by
              simp_rw [mul_div_assoc, ← Finset.mul_sum]
              have h2' : ∑ i ∈ Finset.range j, (i : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) =
                  uS2 j / (m : ℝ) ^ 2 := by
                simp_rw [div_eq_mul_inv]
                rw [← Finset.sum_mul, ← div_eq_mul_inv, sum_range_cast_sq, uS2]; ring
              rw [h2']
            rw [h1, h2]
    have hj3R : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
    have hj11R : (j : ℝ) ≤ 11 := by exact_mod_cast hj11
    have huS2_nn : 0 ≤ uS2 j := by
      have : 0 ≤ (j : ℝ) - 1 := by linarith
      have : 0 ≤ 2 * (j : ℝ) - 1 := by linarith
      dsimp [uS2]; positivity
    have hX_A : ∑ i ∈ Finset.range j, y i ≤ uA j / (m : ℝ) := by
      have h2 : (198 / 188 : ℝ) * uS2 j / (m : ℝ) ^ 2 ≤ (uS2 j / 188) / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h198 : 198 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left h198 huS2_nn
        linarith
      rw [uA, add_div]; linarith
    have huA_le : uA j ≤ 198 := by
      have huS1_le : uS1 j ≤ 27.5 := by dsimp [uS1]; nlinarith
      have hjj : ((j : ℝ) - 1) * (j : ℝ) ≤ 110 := by nlinarith
      have huS2_le : uS2 j ≤ 192.5 := by dsimp [uS2]; nlinarith
      dsimp [uA]; linarith
    have hX_nn : 0 ≤ ∑ i ∈ Finset.range j, y i := Finset.sum_nonneg fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hmi : 0 < (m : ℝ) - (i : ℝ) := by
        linarith [show (i : ℝ) ≤ 10 by exact_mod_cast (by omega : i ≤ 10)]
      dsimp [y]; positivity
    have hX_le1 : ∑ i ∈ Finset.range j, y i ≤ 1 := by
      refine hX_A.trans ?_; rw [div_le_one hm_pos]; linarith
    have hexp := (prod_one_add_le_exp_sum (Finset.range j) (y := y) fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hmi : 0 < (m : ℝ) - (i : ℝ) := by
        linarith [show (i : ℝ) ≤ 10 by exact_mod_cast (by omega : i ≤ 10)]
      dsimp [y]; positivity).trans (exp_le_cubic hX_nn hX_le1)
    have hX2 : (∑ i ∈ Finset.range j, y i) ^ 2 ≤ (uA j / (m : ℝ)) ^ 2 := by gcongr
    have hX3 : (∑ i ∈ Finset.range j, y i) ^ 3 ≤ (uA j / (m : ℝ)) ^ 3 := by gcongr
    have huA_nn : 0 ≤ uA j := by
      have : 0 ≤ (j : ℝ) - 1 := by linarith
      dsimp [uA, uS1]; positivity
    have hX3' : (uA j / (m : ℝ)) ^ 3 ≤ (uA j ^ 3 / 198) / (m : ℝ) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h198 : 198 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left h198 (pow_nonneg huA_nn 3)
      linarith
    have hP_le : (∏ i ∈ Finset.range j, (1 + y i)) - 1 ≤
        uS1 j / (m : ℝ) +
          ((198 / 188 : ℝ) * uS2 j + uA j ^ 2 / 2 + uA j ^ 3 / 198) / (m : ℝ) ^ 2 := by
      calc (∏ i ∈ Finset.range j, (1 + y i)) - 1
          ≤ (∑ i ∈ Finset.range j, y i) + (∑ i ∈ Finset.range j, y i) ^ 2 / 2 +
              (∑ i ∈ Finset.range j, y i) ^ 3 := by linarith
        _ ≤ (uS1 j / (m : ℝ) + (198 / 188 : ℝ) * uS2 j / (m : ℝ) ^ 2) +
              (uA j / (m : ℝ)) ^ 2 / 2 + (uA j ^ 3 / 198) / (m : ℝ) ^ 2 := by linarith
        _ = uS1 j / (m : ℝ) +
              ((198 / 188 : ℝ) * uS2 j + uA j ^ 2 / 2 + uA j ^ 3 / 198) / (m : ℝ) ^ 2 := by ring
    rw [uTerm]
    calc (m : ℝ) * (((2 : ℝ) ^ j / (j.factorial : ℝ)) * ((∏ i ∈ Finset.range j, (1 + y i)) - 1))
        = ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
            ((m : ℝ) * ((∏ i ∈ Finset.range j, (1 + y i)) - 1)) := by ring
      _ ≤ ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
            ((m : ℝ) * (uS1 j / (m : ℝ) +
              ((198 / 188 : ℝ) * uS2 j + uA j ^ 2 / 2 + uA j ^ 3 / 198) / (m : ℝ) ^ 2)) := by gcongr
      _ = ((2 : ℝ) ^ j / (j.factorial : ℝ)) *
            (uS1 j + ((198 / 188 : ℝ) * uS2 j + uA j ^ 2 / 2 + uA j ^ 3 / 198) / (m : ℝ)) := by
          field_simp
  let c : ℕ → ℝ := fun j ↦
    if j < 2 then 0 else (-1 : ℝ) ^ j * ((2 : ℝ) ^ j / (j.factorial : ℝ)) * uS1 j
  let d : ℕ → ℝ := fun j ↦
    if j < 2 then 0
    else if j % 2 = 0 then ((2 : ℝ) ^ j / (j.factorial : ℝ)) * (uS2 j + (uS1 j ^ 2 - uSsq j) / 2)
    else -(((2 : ℝ) ^ j / (j.factorial : ℝ)) *
        ((198 / 188 : ℝ) * uS2 j + uA j ^ 2 / 2 + uA j ^ 3 / 198))
  have hsum_term : ∀ j ∈ Finset.range 12,
      c j + d j / (m : ℝ) ≤ (-1 : ℝ) ^ j * ((m : ℝ) * uTerm m j) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    by_cases hj2 : j < 2
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [c, d, uTerm]
    · by_cases hje : j % 2 = 0
      · have hp : (-1 : ℝ) ^ j = 1 := by
          rw [← Nat.div_add_mod j 2, hje, add_zero, pow_mul]; norm_num
        simp only [c, d, hj2, hje, ite_false, ite_true]
        have h := hu_even j (by omega) (by omega)
        rw [mul_add, mul_div_assoc'] at h; rw [hp]; linarith
      · have hjo : j % 2 = 1 := by omega
        have hp : (-1 : ℝ) ^ j = -1 := by
          rw [← Nat.div_add_mod j 2, hjo, pow_add, pow_mul]; norm_num
        have hrew : c j + d j / (m : ℝ) = -(((2 : ℝ) ^ j / (j.factorial : ℝ)) *
            (uS1 j + ((198 / 188 : ℝ) * uS2 j + uA j ^ 2 / 2 + uA j ^ 3 / 198) / (m : ℝ))) := by
          simp only [c, d, hj2, show j % 2 ≠ 0 by omega, ite_false]
          rw [hp]; ring
        rw [hrew, hp]
        linarith [hu_odd j (by omega) (by omega)]
  have hsum_ge : (∑ j ∈ Finset.range 12, c j) + (∑ j ∈ Finset.range 12, d j) / (m : ℝ) ≤
      ∑ j ∈ Finset.range 12, (-1 : ℝ) ^ j * ((m : ℝ) * uTerm m j) := by
    have hdiv : (∑ j ∈ Finset.range 12, d j) / (m : ℝ) =
        ∑ j ∈ Finset.range 12, d j / (m : ℝ) := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [hdiv, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hsum_term
  have hc_val : ∑ j ∈ Finset.range 12, c j = 383 / 2835 := by
    dsimp [c, uS1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hd_val : (-3.4 : ℝ) ≤ ∑ j ∈ Finset.range 12, d j := by
    dsimp [d, uA, uS1, uS2, uSsq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
  have hd_neg : (-3.4 : ℝ) / 198 ≤ (-3.4 : ℝ) / (m : ℝ) := by
    rw [neg_div, neg_div, neg_le_neg_iff]; gcongr
  have hd_div : (-3.4 : ℝ) / (m : ℝ) ≤ (∑ j ∈ Finset.range 12, d j) / (m : ℝ) := by gcongr
  have h117 : (0.117 : ℝ) ≤ 383 / 2835 + (-3.4 : ℝ) / 198 := by norm_num
  linarith

private lemma sum_vTerm_seven_le {m : ℕ} (hm : 198 ≤ m) :
    ∑ k ∈ Finset.range 7, (-1 : ℝ) ^ k * ((m : ℝ) * vTerm m k) ≤ 0.8 := by
  have hmR : (198 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hv_odd : ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) * ((k : ℝ) * ((k : ℝ) + 3) / 4) ≤
        (m : ℝ) * vTerm m k := fun k hk1 hk6 ↦ by
    let z : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2) / (2 * ((m : ℝ) - 2 - (i : ℝ)))
    have h1 := prod_one_add_ge_sum (Finset.range k) (y := z) fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hmi : 0 < (m : ℝ) - 2 - (i : ℝ) := by
        linarith [show (i : ℝ) ≤ 5 by exact_mod_cast (by omega : i ≤ 5)]
      dsimp [z]; positivity
    have h2 : ∑ i ∈ Finset.range k, ((i : ℝ) + 2) / (2 * (m : ℝ)) ≤ ∑ i ∈ Finset.range k, z i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hmi : 0 < (m : ℝ) - 2 - (i : ℝ) := by
        linarith [show (i : ℝ) ≤ 5 by exact_mod_cast (by omega : i ≤ 5)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : ∑ i ∈ Finset.range k, ((i : ℝ) + 2) / (2 * (m : ℝ)) =
        ((k : ℝ) * ((k : ℝ) + 3) / 4) / (m : ℝ) := by
      have hs : ∑ i ∈ Finset.range k, ((i : ℝ) + 2) / (2 * (m : ℝ)) =
          (∑ i ∈ Finset.range k, ((i : ℝ) + 2)) / (2 * (m : ℝ)) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [hs, Finset.sum_add_distrib, sum_range_cast_id, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; ring
    rw [vTerm]
    have hP : ((k : ℝ) * ((k : ℝ) + 3) / 4) / (m : ℝ) ≤
        (∏ i ∈ Finset.range k, (1 + z i)) - 1 := by linarith
    calc ((2 : ℝ) ^ k / (k.factorial : ℝ)) * ((k : ℝ) * ((k : ℝ) + 3) / 4)
        = ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((m : ℝ) * (((k : ℝ) * ((k : ℝ) + 3) / 4) / (m : ℝ))) := by field_simp
      _ ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((m : ℝ) * ((∏ i ∈ Finset.range k, (1 + z i)) - 1)) := by gcongr
      _ = (m : ℝ) * (((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((∏ i ∈ Finset.range k, (1 + z i)) - 1)) := by ring
  have hv_even : ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      let B : ℝ := (198 / 191 : ℝ) * ((k : ℝ) * ((k : ℝ) + 3) / 4)
      (m : ℝ) * vTerm m k ≤
        ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (B + B ^ 2 / (2 * 198) + B ^ 3 / 198 ^ 2) :=
    fun k hk1 hk6 ↦ by
    intro B
    let z : ℕ → ℝ := fun i ↦ ((i : ℝ) + 2) / (2 * ((m : ℝ) - 2 - (i : ℝ)))
    have hz_pt : ∀ i ∈ Finset.range k,
        z i ≤ (198 / 191 : ℝ) * ((i : ℝ) + 2) / (2 * (m : ℝ)) := fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have hi5 : (i : ℝ) ≤ 5 := by exact_mod_cast (by omega : i ≤ 5)
      have hmi : 0 < (m : ℝ) - 2 - (i : ℝ) := by linarith
      dsimp [z]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h191 : 191 * (m : ℝ) ≤ 198 * ((m : ℝ) - 2 - (i : ℝ)) := by linarith
      calc ((i : ℝ) + 2) * (2 * (m : ℝ))
          ≤ ((i : ℝ) + 2) * (2 * ((198 / 191 : ℝ) * ((m : ℝ) - 2 - (i : ℝ)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (198 / 191 : ℝ) * ((i : ℝ) + 2) * (2 * ((m : ℝ) - 2 - (i : ℝ))) := by ring
    have hX_le : ∑ i ∈ Finset.range k, z i ≤ B / (m : ℝ) := by
      calc ∑ i ∈ Finset.range k, z i
          ≤ ∑ i ∈ Finset.range k, (198 / 191 : ℝ) * ((i : ℝ) + 2) / (2 * (m : ℝ)) :=
            Finset.sum_le_sum hz_pt
        _ = B / (m : ℝ) := by
            have hs : ∑ i ∈ Finset.range k, ((i : ℝ) + 2) / (2 * (m : ℝ)) =
                ((k : ℝ) * ((k : ℝ) + 3) / 4) / (m : ℝ) := by
              simp_rw [div_eq_mul_inv]
              rw [← Finset.sum_mul, ← div_eq_mul_inv, Finset.sum_add_distrib, sum_range_cast_id,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            simp_rw [mul_div_assoc, ← Finset.mul_sum, hs]
            dsimp [B]; ring
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hB_le : B ≤ 14 := by
      have hk6R : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
      dsimp [B]; nlinarith
    have hX_nn : 0 ≤ ∑ i ∈ Finset.range k, z i := Finset.sum_nonneg fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have : (i : ℝ) ≤ 5 := by exact_mod_cast (by omega : i ≤ 5)
      dsimp [z]; exact div_nonneg (by positivity) (by linarith)
    have hX_le1 : ∑ i ∈ Finset.range k, z i ≤ 1 := by
      refine hX_le.trans ?_; rw [div_le_one hm_pos]; linarith
    have hexp := (prod_one_add_le_exp_sum (Finset.range k) (y := z) fun i hi ↦ by
      rw [Finset.mem_range] at hi
      have : (i : ℝ) ≤ 5 := by exact_mod_cast (by omega : i ≤ 5)
      have hz_nn : 0 ≤ z i := by
        dsimp [z]; exact div_nonneg (by positivity) (by linarith)
      linarith).trans (exp_le_cubic hX_nn hX_le1)
    have hX2 : (∑ i ∈ Finset.range k, z i) ^ 2 ≤ (B / (m : ℝ)) ^ 2 := by gcongr
    have hX3 : (∑ i ∈ Finset.range k, z i) ^ 3 ≤ (B / (m : ℝ)) ^ 3 := by gcongr
    have hP_le : (∏ i ∈ Finset.range k, (1 + z i)) - 1 ≤
        (B + B ^ 2 / (2 * 198) + B ^ 3 / 198 ^ 2) / (m : ℝ) := by
      have h2 : (B / (m : ℝ)) ^ 2 / 2 ≤ (B ^ 2 / (2 * 198)) / (m : ℝ) := by
        rw [div_pow, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hmR (mul_nonneg (sq_nonneg B) hm_pos.le)
        linarith
      have h3 : (B / (m : ℝ)) ^ 3 ≤ (B ^ 3 / 198 ^ 2) / (m : ℝ) := by
        rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm2 : (198 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left hm2 (mul_nonneg (pow_nonneg hB_nn 3) hm_pos.le)
        linarith
      have hsum3 : B / (m : ℝ) + (B / (m : ℝ)) ^ 2 / 2 + (B / (m : ℝ)) ^ 3 ≤
          (B + B ^ 2 / (2 * 198) + B ^ 3 / 198 ^ 2) / (m : ℝ) := by
        calc B / (m : ℝ) + (B / (m : ℝ)) ^ 2 / 2 + (B / (m : ℝ)) ^ 3
            ≤ B / (m : ℝ) + (B ^ 2 / (2 * 198)) / (m : ℝ) + (B ^ 3 / 198 ^ 2) / (m : ℝ) := by
              linarith
          _ = (B + B ^ 2 / (2 * 198) + B ^ 3 / 198 ^ 2) / (m : ℝ) := by ring
      linarith
    rw [vTerm]
    calc (m : ℝ) * (((2 : ℝ) ^ k / (k.factorial : ℝ)) * ((∏ i ∈ Finset.range k, (1 + z i)) - 1))
        = ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((m : ℝ) * ((∏ i ∈ Finset.range k, (1 + z i)) - 1)) := by ring
      _ ≤ ((2 : ℝ) ^ k / (k.factorial : ℝ)) *
            ((m : ℝ) * ((B + B ^ 2 / (2 * 198) + B ^ 3 / 198 ^ 2) / (m : ℝ))) := by gcongr
      _ = ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (B + B ^ 2 / (2 * 198) + B ^ 3 / 198 ^ 2) := by
          field_simp
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if k % 2 = 1 then -(((2 : ℝ) ^ k / (k.factorial : ℝ)) * ((k : ℝ) * ((k : ℝ) + 3) / 4))
    else let B : ℝ := (198 / 191 : ℝ) * ((k : ℝ) * ((k : ℝ) + 3) / 4)
      ((2 : ℝ) ^ k / (k.factorial : ℝ)) * (B + B ^ 2 / (2 * 198) + B ^ 3 / 198 ^ 2)
  have hsum_term : ∀ k ∈ Finset.range 7,
      (-1 : ℝ) ^ k * ((m : ℝ) * vTerm m k) ≤ g k := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0; simp [g, vTerm]
    · by_cases hko : k % 2 = 1
      · have hp : (-1 : ℝ) ^ k = -1 := by
          rw [← Nat.div_add_mod k 2, hko, pow_add, pow_mul]; norm_num
        simp only [g, hk0, hko, ite_false, ite_true]
        rw [hp]; linarith [hv_odd k (by omega) (by omega)]
      · have hke : k % 2 = 0 := by omega
        have hp : (-1 : ℝ) ^ k = 1 := by
          rw [← Nat.div_add_mod k 2, hke, add_zero, pow_mul]; norm_num
        simp only [g, hk0, show k % 2 ≠ 1 by omega, ite_false]
        rw [hp]; linarith [hv_even k (by omega) (by omega)]
  refine (Finset.sum_le_sum hsum_term).trans ?_
  dsimp [g]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num [Nat.factorial]

/-- Lower bound on `(m : ℝ) * altSum (2 * (m.log2 + 8)) (2 * m) m` for `198 ≤ m`. -/
theorem altSum_two_mul_ge {m : ℕ} (hm : 198 ≤ m) :
    let R := 2 * (m.log2 + 8)
    (m : ℝ) * Real.exp (-2) + 0.1169 ≤ (m : ℝ) * altSum R (2 * m) m := by
  intro R
  have hlog : 7 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have h6R : 6 * R ≤ m := by dsimp [R]; linarith [log2_bound hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmR : (198 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hS0_eq : altSum R (2 * m) m =
      (∑ j ∈ Finset.range R, (-2 : ℝ) ^ j / (j.factorial : ℝ)) +
        ∑ j ∈ Finset.range R, (-1 : ℝ) ^ j * uTerm m j := by
    rw [altSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [altTerm_two_mul (by omega), show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow]
    ring
  have hu_ge : (0.117 : ℝ) ≤ ∑ j ∈ Finset.range R, (-1 : ℝ) ^ j * ((m : ℝ) * uTerm m j) := by
    refine (sum_uTerm_twelve_ge hm).trans ?_
    exact alt_sum_even_le (by omega) (by norm_num) (by omega) fun k _ hk2 ↦ by
      have := uTerm_antitone h6R (by omega : 4 ≤ k) hk2
      exact mul_le_mul_of_nonneg_left this hm_pos.le
  have hexp_err0 : Real.exp (-2) - 1 / (1000000 * (m : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.range R, (-2 : ℝ) ^ j / (j.factorial : ℝ) := by
    have h1 := exp_neg_two_sub_sum_le (K := R) (by omega)
    have h2 := two_pow_div_fact_mul_sq_le hm (K := R) (by omega)
    rw [abs_sub_le_iff] at h1; linarith
  have hsum_u : ∑ j ∈ Finset.range R, (-1 : ℝ) ^ j * ((m : ℝ) * uTerm m j) =
      (m : ℝ) * ∑ j ∈ Finset.range R, (-1 : ℝ) ^ j * uTerm m j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have herr : (m : ℝ) * (1 / (1000000 * (m : ℝ) ^ 2)) ≤ 0.0001 := by
    rw [show (m : ℝ) * (1 / (1000000 * (m : ℝ) ^ 2)) = 1 / (1000000 * (m : ℝ)) by field_simp]
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hmR]
  have hm_exp := mul_le_mul_of_nonneg_left hexp_err0 hm_pos.le
  have hm_mul_sub : (m : ℝ) * (Real.exp (-2) - 1 / (1000000 * (m : ℝ) ^ 2)) =
      (m : ℝ) * Real.exp (-2) - (m : ℝ) * (1 / (1000000 * (m : ℝ) ^ 2)) := by ring
  rw [hsum_u] at hu_ge
  rw [hS0_eq, mul_add]
  linarith only [hm_exp, hu_ge, herr, hm_mul_sub]

/-- Upper bound on `altSum (2 * (m.log2 + 8) - 2) (2 * m - 2) (m - 2)` for `198 ≤ m`. -/
theorem altSum_two_mul_sub_two_le {m : ℕ} (hm : 198 ≤ m) :
    let R := 2 * (m.log2 + 8)
    altSum (R - 2) (2 * m - 2) (m - 2) ≤
      Real.exp (-2) + 1 / (1000000 * (m : ℝ) ^ 2) + 0.8 / (m : ℝ) := by
  intro R
  have hlog : 7 ≤ m.log2 := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have h6R : 6 * R ≤ m := by dsimp [R]; linarith [log2_bound hm]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hS1_eq : altSum (R - 2) (2 * m - 2) (m - 2) =
      (∑ k ∈ Finset.range (R - 2), (-2 : ℝ) ^ k / (k.factorial : ℝ)) +
        ∑ k ∈ Finset.range (R - 2), (-1 : ℝ) ^ k * vTerm m k := by
    rw [altSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [altTerm_two_mul_sub_two (by omega) (by omega),
      show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow]
    ring
  have hv_le : ∑ k ∈ Finset.range (R - 2), (-1 : ℝ) ^ k * ((m : ℝ) * vTerm m k) ≤ 0.8 := by
    refine le_trans ?_ (sum_vTerm_seven_le hm)
    exact alt_sum_odd_ge (by omega) (by norm_num)
      (fun k _ hk ↦ mul_nonneg hm_pos.le (vTerm_nonneg (by omega)))
      (fun k _ hk2 ↦ mul_le_mul_of_nonneg_left
        (vTerm_antitone h6R (by omega : 3 ≤ k) hk2) hm_pos.le)
  have hexp_err1 : ∑ k ∈ Finset.range (R - 2), (-2 : ℝ) ^ k / (k.factorial : ℝ) ≤
      Real.exp (-2) + 1 / (1000000 * (m : ℝ) ^ 2) := by
    have h1 := exp_neg_two_sub_sum_le (K := R - 2) (by omega)
    have h2 := two_pow_div_fact_mul_sq_le hm (K := R - 2) (by omega)
    rw [abs_sub_le_iff] at h1; linarith
  have hsum_v : ∑ k ∈ Finset.range (R - 2), (-1 : ℝ) ^ k * ((m : ℝ) * vTerm m k) =
      (m : ℝ) * ∑ k ∈ Finset.range (R - 2), (-1 : ℝ) ^ k * vTerm m k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_v] at hv_le
  have hv_sum_le : ∑ k ∈ Finset.range (R - 2), (-1 : ℝ) ^ k * vTerm m k ≤ 0.8 / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; linarith
  rw [hS1_eq]; linarith

end TailEstimates

end Papers.arxiv_2602_11796
