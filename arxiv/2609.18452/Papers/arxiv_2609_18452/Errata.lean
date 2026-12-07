module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.QuadraticCharSum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2609_18452.GalSumUpper

import PaperLib.FieldTheory.Finite.IrreducibleCount
import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics

/-!
# Verified Counterexamples to Source Statements in arXiv:2609.18452v3

This module provides compiling Lean 4 counterexamples on genuine mathematical carriers satisfying
every standing and local assumption of `arXiv:2609.18452v3` (`New_version.tex`) for the
discrepancies documented in `README.md#formalization-notes`:

1. **Lemma 2.4**: For every odd-characteristic finite field `F` and every degree `n ≥ 1`, taking
   the monic product `A = ∏ P ∈ P_n, P` makes `∑_{P ∈ P_n} χ_P(A^2) = 0`, whereas `q^n / n`
   dominates `C * (q^{n/2} / n + |ln ln d(A)|)` for arbitrarily large `n`.
2. **Proposition 3.1 (all `κ ≥ 0`, including `σ = 1/2`, `κ = 0`)**: For every finite field `F`
   (including every odd prime power `q ≥ 3`) and every `κ ≥ 0`, the true squarefree Gál-sum upper
   bound `2 * exp(-κ)` from `GalSumUpper.lean` is strictly smaller than
   `exp(-κ) * √(((√q + 1) / (√q - 1)) * ln q)`.
-/

open scoped Polynomial BigOperators

namespace Papers.arxiv_2609_18452

public section

/-! ### 1. Counterexample to Lemma 2.4 (Section 2) -/

section Lemma24

/-- For every odd-characteristic finite field `F` and every `n ≥ 1`, the monic polynomial
`A = ∏ P ∈ P_n, P` makes the character sum `∑_{P ∈ P_n} χ_P(A^2)` vanish identically while
satisfying `A.natDegree ≤ q^n`. -/
theorem lemma_2_4_vanishing_witness {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    let A : F[X] := ∏ P ∈ Polynomial.monicIrreduciblesFinset F n, P
    A.Monic ∧
      (A.natDegree : ℝ) ≤ (Nat.card F : ℝ) ^ n ∧
      (∑ P ∈ Polynomial.monicIrreduciblesFinset F n, (Polynomial.quadChar P (A ^ 2) : ℝ)) = 0 := by
  intro A
  have hmon : A.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun P hP ↦
      (Polynomial.mem_monicIrreduciblesFinset.mp hP).1
  have hdeg : (A.natDegree : ℝ) ≤ (Nat.card F : ℝ) ^ n := by
    have hd : A.natDegree = n * Polynomial.monicIrreducibleCount F n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun P hP ↦
        (Polynomial.mem_monicIrreduciblesFinset.mp hP).1]
      have hconst : ∑ P ∈ Polynomial.monicIrreduciblesFinset F n, P.natDegree =
          ∑ _P ∈ Polynomial.monicIrreduciblesFinset F n, n :=
        Finset.sum_congr rfl fun P hP ↦ (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2
      rw [hconst, Finset.sum_const, smul_eq_mul, Polynomial.card_monicIrreduciblesFinset, mul_comm]
    rw [hd, Nat.cast_mul]
    have hle := Polynomial.monicIrreducibleCount_le_div (F := F) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    exact hmul
  have hsum : (∑ P ∈ Polynomial.monicIrreduciblesFinset F n,
      (Polynomial.quadChar P (A ^ 2) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    have hPm := (Polynomial.mem_monicIrreduciblesFinset.mp hP).1
    have hPi := (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.1
    have hP_dvd : P ∣ A ^ 2 := (Finset.dvd_prod_of_mem _ hP).trans (dvd_pow_self A (by norm_num))
    have hzero : Polynomial.quadChar P (A ^ 2) = 0 :=
      (Polynomial.quadChar_prime_eq_zero_iff h2 hPm hPi _).mpr hP_dvd
    simp [hzero]
  exact ⟨hmon, hdeg, hsum⟩

/-- **Counterexample to Lemma 2.4 (`arXiv:2609.18452v3`, `New_version.tex`, Section 2)**:
For every odd-characteristic finite field `F`, no uniform error bound of the form
`C * (q^{n/2} / n + |ln ln d(A)|)` can hold for `|∑_{P ∈ P_n} χ_P(A^2) - q^n / n|` across all
monic polynomials `A ∈ F[X]` and all large degrees `n`. -/
theorem lemma_2_4_counterexample (F : Type*) [Field F] [Finite F] (h2 : (2 : F) ≠ 0) (C : ℝ) :
    ∀ n₀ : ℕ, ∃ n ≥ n₀, ∃ A : F[X], A.Monic ∧ 0 < A.natDegree ∧
      C * ((Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n +
          |Real.log (Real.log (A.natDegree : ℝ))|) <
        |(∑ P ∈ Polynomial.monicIrreduciblesFinset F n, (Polynomial.quadChar P (A ^ 2) : ℝ)) -
          (Nat.card F : ℝ) ^ n / n| := by
  intro n₀
  have hq : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by linarith
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq1
  let K : ℝ := max (|C| + 1) 1
  have hK_pos : 0 < K := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 3) / (Nat.card F : ℝ) ^ ((n : ℝ) / 2))
      Filter.atTop (nhds 0) := by
    have hpow : ∀ n : ℕ, (Nat.card F : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt (Nat.card F)) ^ n := by
      intro n
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    simp_rw [hpow]
    have hsq_gt : 1 < Real.sqrt (Nat.card F) := by rw [Real.lt_sqrt zero_le_one]; linarith
    exact tendsto_pow_const_div_const_pow_of_one_lt 3 hsq_gt
  have htarget_pos : 0 < (2 * K * (1 + Real.log (Nat.card F)))⁻¹ := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) _ htarget_pos
  let n : ℕ := max (max n₀ 2) (max N₁ (Nat.ceil (Real.exp 1) + 1))
  have hn_ge_n0 : n₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn2 : 2 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_N1 : N₁ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  let A : F[X] := ∏ P ∈ Polynomial.monicIrreduciblesFinset F n, P
  obtain ⟨hmon, hdeg_le, hsum0⟩ := lemma_2_4_vanishing_witness h2 hn1
  have hdeg_ge : (n : ℝ) ≤ (A.natDegree : ℝ) := by
    have hne : (Polynomial.monicIrreduciblesFinset F n).Nonempty := by
      rw [← Finset.card_pos, Polynomial.card_monicIrreduciblesFinset]
      have hpos := Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F hn1
      have hqpow : 0 < Nat.card F ^ n :=
        pow_pos (by exact_mod_cast (by linarith : (0 : ℝ) < Nat.card F)) n
      by_contra hc
      have h0 : Polynomial.monicIrreducibleCount F n = 0 := Nat.eq_zero_of_not_pos hc
      rw [h0, mul_zero] at hpos; omega
    obtain ⟨P, hP⟩ := hne
    have hPdeg : P.natDegree = n := (Polynomial.mem_monicIrreduciblesFinset.mp hP).2.2
    have hP_le : P.natDegree ≤ A.natDegree :=
      Polynomial.natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ hP) hmon.ne_zero
    exact_mod_cast hPdeg ▸ hP_le
  have hdeg_pos : 0 < A.natDegree := by
    have : (1 : ℝ) ≤ (A.natDegree : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (A.natDegree : ℝ))
  refine ⟨n, hn_ge_n0, A, hmon, hdeg_pos, ?_⟩
  have hmain_pos : 0 < (Nat.card F : ℝ) ^ n / (n : ℝ) := div_pos (pow_pos (by linarith) n) hn_pos
  rw [hsum0, zero_sub, abs_neg, abs_of_pos hmain_pos]
  have hlogA_ge1 : 1 ≤ Real.log (A.natDegree : ℝ) := by
    have he_le : Real.exp 1 ≤ (n : ℝ) := by
      have hceil : Nat.ceil (Real.exp 1) ≤ n :=
        (Nat.le_succ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have h1 : Real.log (Real.exp 1) ≤ Real.log (A.natDegree : ℝ) :=
      Real.log_le_log (Real.exp_pos 1) (he_le.trans hdeg_ge)
    rwa [Real.log_exp] at h1
  have hloglog_le : |Real.log (Real.log (A.natDegree : ℝ))| ≤ (n : ℝ) * Real.log (Nat.card F) := by
    rw [abs_of_nonneg (Real.log_nonneg hlogA_ge1)]
    have h1 : Real.log (Real.log (A.natDegree : ℝ)) ≤ Real.log (A.natDegree : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log (A.natDegree : ℝ))]
    have h2 : Real.log (A.natDegree : ℝ) ≤ Real.log ((Nat.card F : ℝ) ^ n) :=
      Real.log_le_log (by exact_mod_cast hdeg_pos) hdeg_le
    rw [Real.log_pow] at h2
    linarith
  have hsmall := hN₁ n hn_N1
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hsmall
  have hqn_split : (Nat.card F : ℝ) ^ n =
      (Nat.card F : ℝ) ^ ((n : ℝ) / 2) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_natCast]; congr 1; ring
  have hqhalf_pos : 0 < (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hqhalf_ge : 2 * K * (1 + Real.log (Nat.card F)) * (n : ℝ) ^ 3 <
      (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by
    rw [div_lt_iff₀ hqhalf_pos] at hsmall
    have hmul := mul_lt_mul_of_pos_left hsmall
      (show 0 < 2 * K * (1 + Real.log (Nat.card F)) by positivity)
    rw [mul_inv_cancel_left₀ (by positivity)] at hmul
    linarith
  have hC_le_K : C ≤ K :=
    (le_abs_self C).trans (by dsimp only [K]; linarith [le_max_left (|C| + 1) 1])
  have hbrack_nn : 0 ≤ (Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n +
      |Real.log (Real.log (A.natDegree : ℝ))| := by positivity
  have hstep1 : C * ((Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n +
      |Real.log (Real.log (A.natDegree : ℝ))|) ≤
      K * ((Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n + (n : ℝ) * Real.log (Nat.card F)) := by
    calc _ ≤ K * ((Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n +
            |Real.log (Real.log (A.natDegree : ℝ))|) :=
          mul_le_mul_of_nonneg_right hC_le_K hbrack_nn
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hloglog_le) hK_pos.le
  have hqhalf_ge1 : (1 : ℝ) ≤ (Nat.card F : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow hq1.le (by positivity)
  have hstep2 : K * ((Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n + (n : ℝ) * Real.log (Nat.card F)) <
      (Nat.card F : ℝ) ^ n / n := by
    rw [hqn_split, lt_div_iff₀ hn_pos]
    have h1 : K * ((Nat.card F : ℝ) ^ ((n : ℝ) / 2) / n + (n : ℝ) * Real.log (Nat.card F)) * n =
        K * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) + K * Real.log (Nat.card F) * (n : ℝ) ^ 2 := by
      field_simp [hn_pos.ne']
    rw [h1]
    have hn23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have : (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 := by ring
      nlinarith [sq_nonneg (n : ℝ)]
    have h2 : K * Real.log (Nat.card F) * (n : ℝ) ^ 2 ≤
        K * Real.log (Nat.card F) * (n : ℝ) ^ 3 * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by
      calc K * Real.log (Nat.card F) * (n : ℝ) ^ 2
        _ ≤ K * Real.log (Nat.card F) * (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hn23 (by positivity)
        _ ≤ K * Real.log (Nat.card F) * (n : ℝ) ^ 3 * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) :=
            le_mul_of_one_le_right (by positivity) hqhalf_ge1
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h4 : K + K * Real.log (Nat.card F) * (n : ℝ) ^ 3 ≤
        2 * K * (1 + Real.log (Nat.card F)) * (n : ℝ) ^ 3 := by
      have hKn : K ≤ K * (n : ℝ) ^ 3 := le_mul_of_one_le_right hK_pos.le h3
      have hKln : 0 ≤ K * Real.log (Nat.card F) * (n : ℝ) ^ 3 := by positivity
      have hEq : 2 * K * (1 + Real.log (Nat.card F)) * (n : ℝ) ^ 3 =
          2 * (K * (n : ℝ) ^ 3) + 2 * (K * Real.log (Nat.card F) * (n : ℝ) ^ 3) := by ring
      linarith
    have h5 : (K + K * Real.log (Nat.card F) * (n : ℝ) ^ 3) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) <
        (Nat.card F : ℝ) ^ ((n : ℝ) / 2) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) :=
      mul_lt_mul_of_pos_right (lt_of_le_of_lt h4 hqhalf_ge) hqhalf_pos
    have h6 : K * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) +
        K * Real.log (Nat.card F) * (n : ℝ) ^ 3 * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) =
        (K + K * Real.log (Nat.card F) * (n : ℝ) ^ 3) * (Nat.card F : ℝ) ^ ((n : ℝ) / 2) := by ring
    linarith
  exact lt_of_le_of_lt hstep1 hstep2

end Lemma24

/-! ### 2. Counterexample to Proposition 3.1 (Section 3) -/

section Prop31

/-- **Refutation of Proposition 3.1 (`arXiv:2609.18452v3`, `New_version.tex`, at `σ = 1/2`,
`κ = 0`)**: for every finite field `F` (in particular every odd prime power `q ≥ 3`), there exists a
positive constant gap `δ > 0` and threshold `N₀` such that EVERY squarefree monic family
`M ⊂ F[X]` of size `N ≥ N₀` has `S(M)` strictly below
`N * exp((√(((√q + 1) / (√q - 1)) * ln q) - δ) * √(ln N ln₃ N / ln₂ N))`. -/
theorem prop_3_1_counterexample (F : Type*) [Field F] [Finite F] :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : Finset F[X],
      (∀ A ∈ M, A.Monic ∧ Squarefree A) → M.card = N →
        galSum M < (N : ℝ) * Real.exp
          ((Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
              Real.log (Nat.card F)) - δ) *
            Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
              Real.log (Real.log N))) := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := prop31_refutation (F := F)
  refine ⟨δ, hδ, max N₀ 1, fun N hN M hM hcard ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hN
  have hlt := hN₀ N ((le_max_left N₀ 1).trans hN) M hM hcard
  have hmul := (div_lt_iff₀ hN_pos).mp hlt
  linarith

/-- Concrete odd-characteristic instance of the Proposition 3.1 refutation over `F = ZMod 3`. -/
theorem prop_3_1_counterexample_zmod3 :
    (2 : ZMod 3) ≠ 0 ∧
      ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : Finset (ZMod 3)[X],
        (∀ A ∈ M, A.Monic ∧ Squarefree A) → M.card = N →
          galSum M < (N : ℝ) * Real.exp
            ((Real.sqrt ((Real.sqrt (Nat.card (ZMod 3)) + 1) /
                (Real.sqrt (Nat.card (ZMod 3)) - 1) * Real.log (Nat.card (ZMod 3))) - δ) *
              Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
                Real.log (Real.log N))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨by decide, prop_3_1_counterexample (ZMod 3)⟩

/-- **Refutation of Proposition 3.1 (`arXiv:2609.18452v3`, `New_version.tex`, Section 3) for
EVERY `κ ≥ 0` and EVERY finite field `F`**: with `σ = 1/2 + κ / ln_2 N`, there exists a positive
constant gap `δ > 0` and threshold `N₀` such that EVERY squarefree monic family `M ⊂ F[X]` of size
`N ≥ N₀` has `S_σ(M)` strictly below
`N * exp((e^{-κ} √(((√q + 1) / (√q - 1)) * ln q) - δ) * √(ln N ln₃ N / ln₂ N))`. -/
theorem prop_3_1_counterexample_sigma (F : Type*) [Field F] [Finite F]
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : Finset F[X],
      (∀ A ∈ M, A.Monic ∧ Squarefree A) → M.card = N →
        galSumSigma (1 / 2 + κ / Real.log (Real.log N)) M < (N : ℝ) * Real.exp
          ((Real.exp (-κ) *
            Real.sqrt ((Real.sqrt (Nat.card F) + 1) / (Real.sqrt (Nat.card F) - 1) *
              Real.log (Nat.card F)) - δ) *
            Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
              Real.log (Real.log N))) := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := prop31_refutation_sigma (F := F) hκ
  refine ⟨δ, hδ, max N₀ 1, fun N hN M hM hcard ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hN
  have hlt := hN₀ N ((le_max_left N₀ 1).trans hN) M hM hcard
  have hmul := (div_lt_iff₀ hN_pos).mp hlt
  linarith

/-- Concrete odd-characteristic instance of the all-`κ ≥ 0` Proposition 3.1 refutation over
`F = ZMod 3`. -/
theorem prop_3_1_counterexample_sigma_zmod3 {κ : ℝ} (hκ : 0 ≤ κ) :
    (2 : ZMod 3) ≠ 0 ∧
      ∃ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ M : Finset (ZMod 3)[X],
        (∀ A ∈ M, A.Monic ∧ Squarefree A) → M.card = N →
          galSumSigma (1 / 2 + κ / Real.log (Real.log N)) M < (N : ℝ) * Real.exp
            ((Real.exp (-κ) *
              Real.sqrt ((Real.sqrt (Nat.card (ZMod 3)) + 1) /
                (Real.sqrt (Nat.card (ZMod 3)) - 1) * Real.log (Nat.card (ZMod 3))) - δ) *
              Real.sqrt (Real.log N * Real.log (Real.log (Real.log N)) /
                Real.log (Real.log N))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨by decide, prop_3_1_counterexample_sigma (ZMod 3) hκ⟩

end Prop31

end

end Papers.arxiv_2609_18452
