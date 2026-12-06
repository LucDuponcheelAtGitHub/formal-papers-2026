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
public import Papers.arxiv_2609_18452.NearCentralDefs

import PaperLib.FieldTheory.Finite.IrreducibleCount
import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Verified Counterexamples to Source Statements in arXiv:2609.18452v3 (and v2)

This module provides compiling Lean 4 counterexamples on genuine mathematical carriers satisfying
every standing and local assumption of `arXiv:2609.18452v3` (`New_version.tex`) and
`arXiv:2609.18452v2` (`version_2.tex`) for the discrepancies documented in
`README.md#formalization-notes`:

1. **Lemma 2.4**: For every odd-characteristic finite field `F` and every degree `n ≥ 1`, taking
   the monic product `A = ∏ P ∈ P_n, P` makes `∑_{P ∈ P_n} χ_P(A^2) = 0`, whereas `q^n / n`
   dominates `C * (q^{n/2} / n + |ln ln d(A)|)` for arbitrarily large `n`.
2. **Proposition 3.1 (at `σ = 1/2`, `κ = 0`)**: For every finite field `F` (including every odd
   prime power `q ≥ 3`), the true squarefree Gál-sum upper bound `2` from `GalSumUpper.lean` is
   strictly smaller than `√(((√q + 1) / (√q - 1)) * ln q)`.
3. **Lemma 5.1 of `arXiv:2609.18452v2` (`version_2.tex`, removed in `arXiv:2609.18452v3`)**:
   Using the unrescaled multiplicity thresholds `origTheta` from v2 Section 5.1, whenever
   `1 < a' < 1 / γ'` and `a' * γ' * exp(-2κ) * ln q > 1` (for example on `F = ZMod 5` with
   `κ = 1/10`, `γ' = 4/5`, `a' = 6/5`), the unrescaled resonator satisfies
   `|origResonatorSet| > N` for all sufficiently large `N`. Note that this refutes Lemma 5.1 of
   v2 (removed in v3), not Lemma 3.2 of v3.
-/

open scoped Polynomial BigOperators

namespace Papers.arxiv_2609_18452

public section

/-! ### 1. Counterexample to Lemma 2.4 (`\label{char sum}`) -/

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

/-- **Counterexample to Lemma 2.4 (`arXiv:2609.18452v3`, `New_version.tex`; v2 lines 533–539)**:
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

/-! ### 2. Counterexample to Proposition 3.1 (`\label{prop}`) -/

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

/-- **Refutation of Proposition 3.1 (`arXiv:2609.18452v3`, `New_version.tex`, lines 607–633) for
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

/-! ### 3. Counterexample to Lemma 5.1 (Unrescaled Resonator Size) -/

section Lemma51

/-- Elementary binomial lower bound `(m / r) ^ r ≤ m.choose r` for `1 ≤ r ≤ m`. -/
private lemma div_pow_le_choose {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    ((m : ℝ) / (r : ℝ)) ^ r ≤ (m.choose r : ℝ) := by
  have hnat : m ^ r ≤ m.choose r * r ^ r := by
    have hdesc : m.choose r * r.factorial = m.descFactorial r := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hstep : ∀ k : ℕ, k ≤ r → m ^ k * (r.factorial / (r - k).factorial) ≤
        m.descFactorial k * r ^ k := by
      intro k hk
      induction k with
      | zero => simp [Nat.div_self (Nat.factorial_pos r)]
      | succ k ih =>
        have hk_le : k ≤ r := by omega
        have hih := ih hk_le
        have hfact_dvd : (r - (k + 1)).factorial ∣ (r - k).factorial :=
          Nat.factorial_dvd_factorial (by omega)
        have hsub : r - k = (r - (k + 1)) + 1 := by omega
        have hfact_eq : (r - k).factorial = (r - k) * (r - (k + 1)).factorial := by
          conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
        have hdiv_eq : r.factorial / (r - (k + 1)).factorial =
            (r.factorial / (r - k).factorial) * (r - k) := by
          have hdvd1 : (r - k).factorial ∣ r.factorial := Nat.factorial_dvd_factorial (by omega)
          have hpos : 0 < (r - (k + 1)).factorial := Nat.factorial_pos _
          apply Nat.eq_of_mul_eq_mul_right hpos
          rw [Nat.div_mul_cancel (hfact_dvd.trans hdvd1), mul_assoc, ← hfact_eq,
            Nat.div_mul_cancel hdvd1]
        have hineq : m * (r - k) ≤ (m - k) * r := by
          zify [hrm, (by omega : k ≤ r), (by omega : k ≤ m)]
          nlinarith
        rw [pow_succ, hdiv_eq, Nat.descFactorial_succ, pow_succ]
        calc m ^ k * m * (r.factorial / (r - k).factorial * (r - k))
          _ = (m ^ k * (r.factorial / (r - k).factorial)) * (m * (r - k)) := by ring
          _ ≤ (m.descFactorial k * r ^ k) * ((m - k) * r) := Nat.mul_le_mul hih hineq
          _ = (m - k) * m.descFactorial k * (r ^ k * r) := by ring
    have hfull := hstep r le_rfl
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.div_one] at hfull
    rw [← hdesc] at hfull
    have hmul : m ^ r * r.factorial ≤ m.choose r * r ^ r * r.factorial := by
      calc m ^ r * r.factorial ≤ m.choose r * r.factorial * r ^ r := hfull
        _ = m.choose r * r ^ r * r.factorial := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  rw [div_pow, div_le_iff₀ (pow_pos hr_pos r)]
  exact_mod_cast hnat

/-- Exact lower bound on the cardinality of `origResonatorSet` by the product of single-size
binomial coefficients `∏_{k=1}^K choose |P_k| ⌊origTheta k⌋`. -/
private lemma prod_choose_le_card_origResonatorSet {F : Type*} [Field F] [Finite F]
    (N : ℕ) (κ a' γ' : ℝ) :
    ∏ k ∈ Finset.Icc 1 (nearKMax N γ'),
        (nearBlockPrimes F N k).card.choose (Nat.floor (origTheta N κ a' k)) ≤
      (origResonatorSet F N κ a' γ').card := by
  classical
  let K := nearKMax N γ'
  let B : ℕ → Finset (Finset F[X]) := fun k ↦
    (nearBlockPrimes F N k).powersetCard (Nat.floor (origTheta N κ a' k))
  let Ψ : (∀ k ∈ Finset.Icc 1 K, Finset F[X]) → F[X] := fun f ↦
    ∏ k ∈ (Finset.Icc 1 K).attach, ∏ P ∈ f k.1 k.2, P
  have hblk_recover : ∀ (f : ∀ k ∈ Finset.Icc 1 K, Finset F[X]),
      (∀ j (hj : j ∈ Finset.Icc 1 K), f j hj ∈ B j) →
      (Ψ f ∈ nearSupport F N γ' ∧
        ∀ k (hk : k ∈ Finset.Icc 1 K), (nearBlockPrimes F N k).filter (· ∣ Ψ f) = f k hk) := by
    intro f hf
    let S : Finset F[X] := (Finset.Icc 1 K).attach.biUnion (fun k ↦ f k.1 k.2)
    have hdisj : Set.PairwiseDisjoint
        ((Finset.Icc 1 K).attach : Set {k // k ∈ Finset.Icc 1 K}) (fun k ↦ f k.1 k.2) := by
      intro k₁ _ k₂ _ hne
      exact (disjoint_nearBlockPrimes (fun h ↦ hne (Subtype.ext h))).mono
        (Finset.mem_powersetCard.mp (hf k₁.1 k₁.2)).1
        (Finset.mem_powersetCard.mp (hf k₂.1 k₂.2)).1
    have hprod_eq : Ψ f = ∏ P ∈ S, P := (Finset.prod_biUnion hdisj).symm
    have hS_sub : S ⊆ nearPrimes F N γ' := by
      intro P hP
      obtain ⟨k, _, hPk⟩ := Finset.mem_biUnion.mp hP
      exact mem_nearPrimes_iff.mpr
        ⟨k.1, k.2, (Finset.mem_powersetCard.mp (hf k.1 k.2)).1 hPk⟩
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [hprod_eq]
      exact Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS_sub, rfl⟩
    · ext P
      simp only [Finset.mem_filter, hprod_eq]
      constructor
      · rintro ⟨hPk, hdvd⟩
        have hPS := (dvd_prod_nearPrimes_iff hS_sub
          (mem_nearPrimes_iff.mpr ⟨k, hk, hPk⟩)).mp hdvd
        obtain ⟨j, _, hPj⟩ := Finset.mem_biUnion.mp hPS
        have hjk : j.1 = k := by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_nearBlockPrimes hne)
            ((Finset.mem_powersetCard.mp (hf j.1 j.2)).1 hPj) hPk
        subst hjk; exact hPj
      · intro hPf
        exact ⟨(Finset.mem_powersetCard.mp (hf k hk)).1 hPf,
          Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, hPf⟩)⟩
  have hmaps : Set.MapsTo Ψ (((Finset.Icc 1 K).pi B : Finset _) : Set _)
      (origResonatorSet F N κ a' γ' : Set F[X]) := by
    intro f hf
    rw [Finset.mem_coe, Finset.mem_pi] at hf
    obtain ⟨hsupp, hblk⟩ := hblk_recover f hf
    rw [Finset.mem_coe]
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hsupp, fun k hk ↦ ?_⟩
    convert (Finset.mem_powersetCard.mp (hf k hk)).2.le
    exact hblk k hk
  have hinj : Set.InjOn Ψ (((Finset.Icc 1 K).pi B : Finset _) : Set _) := by
    intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_coe, Finset.mem_pi] at hf₁ hf₂
    funext k hk
    rw [← (hblk_recover f₁ hf₁).2 k hk, ← (hblk_recover f₂ hf₂).2 k hk, heq]
  have hle := Finset.card_le_card_of_injOn Ψ hmaps hinj
  rw [Finset.card_pi] at hle
  exact (Finset.prod_congr rfl fun k _ ↦ (Finset.card_powersetCard _ _).symm).trans_le hle

/-- Helper: lower bound on block prime counts `|P_k| ≥ c₁ * q^k * L₁` in Lemma 5.1. -/
private lemma lemma_5_1_block_low {F : Type*} [Field F] [Finite F]
    {N k K : ℕ}
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_le_L₂ : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)))
    (hK_le_L₂ : (K : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hk1 : 1 ≤ k) (hk_le : k ≤ K) :
    (1 / (4 / Real.log (Nat.card F) + 4)) * (Nat.card F : ℝ) ^ k * Real.log (N : ℝ) ≤
      ((nearBlockPrimes F N k).card : ℝ) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  set L₁ := Real.log (N : ℝ)
  set L₂ := Real.log L₁
  set m : ℕ := nearBaseDeg F N + k + 1
  have hM_low : (Nat.card F : ℝ) ^ m / (2 * (m : ℝ)) ≤ ((nearBlockPrimes F N k).card : ℝ) := by
    rw [nearBlockPrimes_def, Polynomial.card_monicIrreduciblesFinset]
    have hnat : (Nat.card F : ℝ) ^ m ≤
        2 * (m : ℝ) * (Polynomial.monicIrreducibleCount F m : ℝ) := by
      exact_mod_cast Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F (by omega)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hqm_ge : (Nat.card F : ℝ) ^ k * (L₁ * L₂) ≤ (Nat.card F : ℝ) ^ m := by
    set x : ℝ := Real.logb (Nat.card F) (L₁ * L₂)
    have hqx : (Nat.card F : ℝ) ^ x = L₁ * L₂ :=
      Real.rpow_logb (by linarith) hq.ne' (by nlinarith)
    have hlt : x < (nearBaseDeg F N : ℝ) + 1 := Nat.lt_floor_add_one x
    calc (Nat.card F : ℝ) ^ k * (L₁ * L₂)
      _ = (Nat.card F : ℝ) ^ (k : ℝ) * (Nat.card F : ℝ) ^ x := by rw [hqx, Real.rpow_natCast]
      _ = (Nat.card F : ℝ) ^ ((k : ℝ) + x) := (Real.rpow_add (by linarith) _ _).symm
      _ ≤ (Nat.card F : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq.le (by simp only [m]; push_cast; linarith)
      _ = (Nat.card F : ℝ) ^ m := Real.rpow_natCast _ _
  have hm_le : (m : ℝ) ≤ (2 / Real.log (Nat.card F) + 2) * L₂ := by
    have hx_le : Real.logb (Nat.card F) (L₁ * L₂) ≤ 2 * L₂ / Real.log (Nat.card F) := by
      dsimp only [Real.logb]; rw [Real.log_mul (by linarith) (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) hlq.le
    have hfl : (nearBaseDeg F N : ℝ) ≤ Real.logb (Nat.card F) (L₁ * L₂) :=
      Nat.floor_le (Real.logb_pos hq (by nlinarith)).le
    have hk_r : (k : ℝ) ≤ L₂ := (by exact_mod_cast hk_le : (k : ℝ) ≤ (K : ℝ)).trans hK_le_L₂
    simp only [m]; push_cast
    have : (2 / Real.log (Nat.card F) + 2) * L₂ =
        2 * L₂ / Real.log (Nat.card F) + 2 * L₂ := by ring
    linarith
  have h1 : (Nat.card F : ℝ) ^ k * (L₁ * L₂) / (2 * ((2 / Real.log (Nat.card F) + 2) * L₂)) ≤
      (Nat.card F : ℝ) ^ m / (2 * (m : ℝ)) :=
    div_le_div₀ (by positivity) hqm_ge (by positivity) (by nlinarith)
  have h2 : (Nat.card F : ℝ) ^ k * (L₁ * L₂) / (2 * ((2 / Real.log (Nat.card F) + 2) * L₂)) =
      (1 / (4 / Real.log (Nat.card F) + 4)) * (Nat.card F : ℝ) ^ k * L₁ := by
    field_simp [(by linarith : L₂ ≠ 0), hlq.ne']; ring
  linarith

/-- Helper: lower bound on the exponent sum exceeding `L₁` in Lemma 5.1. -/
private lemma lemma_5_1_exp_sum_gt
    {L₁ L₂ L₃ c₀ lq D γ' δ p : ℝ} {K : ℕ}
    (hc₀ : 0 < c₀) (hlq : 0 < lq) (hD : 0 < D) (hγ0 : 0 < γ') (hδ : 0 < δ)
    (hL₁ : 1 < L₁) (hL₂ : 1 < L₂) (hL₃_ge2 : 2 ≤ L₃)
    (hL₃_def : L₃ = Real.log L₂)
    (hp_pos : 0 < p) (hp_le : p ≤ L₃) (hp_sqrt : Real.sqrt L₃ ≤ p)
    (hcoeff : c₀ * lq * γ' = 1 + 2 * δ)
    (hK_le_L₂ : (K : ℝ) ≤ L₂) (hK_ge : L₂ ^ γ' < (K : ℝ) + 1)
    (hL₂_pow4 : L₂ ^ 4 / L₁ ≤ 24)
    (hM₂ : (4 * (2 * c₀ * D + c₀ * lq + 1) / δ) ^ 2 ≤ L₃)
    (hM₃ : 48 * (lq + D) / δ ≤ L₂) :
    L₁ < (c₀ * lq * L₁ / p) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) -
      (c₀ * D * L₁ / p) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) -
      ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * lq + D) := by
  have hL₁_pos : 0 < L₁ := by linarith
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₃_pos : 0 < L₃ := by linarith
  have hinv_ge : γ' * L₃ - 1 ≤ ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ := by
    have h1 : γ' * L₃ ≤ Real.log ((K : ℝ) + 1) := by
      calc γ' * L₃ = Real.log (L₂ ^ γ') := by rw [Real.log_rpow hL₂_pos, hL₃_def]
        _ ≤ Real.log ((K : ℝ) + 1) := Real.log_le_log (Real.rpow_pos_of_pos hL₂_pos _) hK_ge.le
    have h2 : Real.log ((K : ℝ) + 2) ≤ ∑ k ∈ Finset.Icc 1 (K + 1), ((k : ℝ))⁻¹ := by
      have := log_add_two_le_sum_Icc_inv K; push_cast at this; exact this
    have hsplit_K : ∑ k ∈ Finset.Icc 1 (K + 1), ((k : ℝ))⁻¹ =
        (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) + (((K + 1 : ℕ) : ℝ))⁻¹ := by
      have hsub : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp), add_comm]
    have hlast_le : (((K + 1 : ℕ) : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ K + 1))
    have h3 : Real.log ((K : ℝ) + 1) ≤ Real.log ((K : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hmain_ge : c₀ * lq * γ' * L₁ - c₀ * lq * L₁ / Real.sqrt L₃ ≤
      (c₀ * lq * L₁ / p) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) := by
    have hfac_nn : 0 ≤ c₀ * lq * L₁ / p := div_nonneg (by positivity) hp_pos.le
    have h1 := mul_le_mul_of_nonneg_left hinv_ge hfac_nn
    have hL₃_div : (1 : ℝ) ≤ L₃ / p := (one_le_div hp_pos).mpr hp_le
    have hterm1 : c₀ * lq * γ' * L₁ ≤ (c₀ * lq * L₁ / p) * (γ' * L₃) := by
      have hmul : (c₀ * lq * L₁ / p) * (γ' * L₃) = (c₀ * lq * γ' * L₁) * (L₃ / p) := by ring
      rw [hmul]; exact le_mul_of_one_le_right (by positivity) hL₃_div
    have hterm2 : c₀ * lq * L₁ / p ≤ c₀ * lq * L₁ / Real.sqrt L₃ :=
      div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hL₃_pos) hp_sqrt
    linarith
  have herr1 : (c₀ * D * L₁ / p) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) ≤
      2 * c₀ * D * L₁ / Real.sqrt L₃ := by
    have hcoef_nn : 0 ≤ c₀ * D * L₁ / p :=
      div_nonneg (mul_nonneg (mul_nonneg hc₀.le hD.le) hL₁_pos.le) hp_pos.le
    have h1 := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two K) hcoef_nn
    have h2 : (c₀ * D * L₁ / p) * 2 = 2 * c₀ * D * L₁ / p := by ring
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hL₃_pos) hp_sqrt)
  have herr2 : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * lq + D) ≤ (δ / 2) * L₁ := by
    have hsum_le : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * lq + D) ≤ (lq + D) * L₂ ^ 2 := by
      calc ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * lq + D)
        _ ≤ ∑ _k ∈ Finset.Icc 1 K, (L₂ * lq + D) := Finset.sum_le_sum fun k hk ↦ by
            have hk_L₂ : (k : ℝ) ≤ L₂ :=
              (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k : ℝ) ≤ (K : ℝ)).trans hK_le_L₂
            linarith [mul_le_mul_of_nonneg_right hk_L₂ hlq.le]
        _ = (K : ℝ) * (L₂ * lq + D) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ L₂ * (L₂ * lq + L₂ * D) := mul_le_mul hK_le_L₂
            (add_le_add le_rfl (le_mul_of_one_le_left hD.le hL₂.le)) (by positivity) hL₂_pos.le
        _ = (lq + D) * L₂ ^ 2 := by ring
    have h1 : 48 * (lq + D) ≤ δ * L₂ := by have := (div_le_iff₀ hδ).mp hM₃; linarith
    have h2 : L₂ ^ 4 ≤ 24 * L₁ := (div_le_iff₀ hL₁_pos).mp hL₂_pow4
    have h3 : (lq + D) * L₂ ^ 2 ≤ (δ / 48) * L₂ ^ 3 := by
      have hle : lq + D ≤ (δ / 48) * L₂ := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg L₂)
      linarith
    have h4 : L₂ ^ 3 ≤ L₂ ^ 4 := by
      have : L₂ ^ 4 = L₂ * L₂ ^ 3 := by ring
      rw [this]; exact le_mul_of_one_le_left (pow_nonneg hL₂_pos.le 3) hL₂.le
    have h5 : (δ / 48) * L₂ ^ 3 ≤ (δ / 48) * (24 * L₁) :=
      mul_le_mul_of_nonneg_left (h4.trans h2) (by positivity)
    linarith
  have hsqrt_err : (2 * c₀ * D + c₀ * lq) / Real.sqrt L₃ ≤ δ / 2 := by
    have hsqrt_ge : 4 * (2 * c₀ * D + c₀ * lq + 1) / δ ≤ Real.sqrt L₃ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (2 * c₀ * D + c₀ * lq + 1) / δ)]
      exact Real.sqrt_le_sqrt hM₂
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hL₃_pos)]
    have hmul : 4 * (2 * c₀ * D + c₀ * lq + 1) ≤ δ * Real.sqrt L₃ := by
      have := (div_le_iff₀ hδ).mp hsqrt_ge; linarith
    have hhalf : δ / 2 * Real.sqrt L₃ = (δ * Real.sqrt L₃) / 2 := by ring
    have hnn : 0 ≤ δ * Real.sqrt L₃ := mul_nonneg hδ.le (Real.sqrt_nonneg _)
    linarith
  have hsub_le : c₀ * lq * L₁ / Real.sqrt L₃ + 2 * c₀ * D * L₁ / Real.sqrt L₃ ≤ (δ / 2) * L₁ := by
    have hEq : c₀ * lq * L₁ / Real.sqrt L₃ + 2 * c₀ * D * L₁ / Real.sqrt L₃ =
        ((2 * c₀ * D + c₀ * lq) / Real.sqrt L₃) * L₁ := by ring
    rw [hEq]; exact mul_le_mul_of_nonneg_right hsqrt_err hL₁_pos.le
  have hmain_eq : c₀ * lq * γ' * L₁ = (1 + 2 * δ) * L₁ := by rw [hcoeff]
  have hδL₁ : 0 < δ * L₁ := mul_pos hδ hL₁_pos
  linarith

/-- **General Counterexample to Lemma 5.1 of `arXiv:2609.18452v2` (`version_2.tex`, removed in
v3)**: whenever `1 < a' < 1 / γ'` and `1 < a' * γ' * exp(-2κ) * ln q`, the unrescaled resonator
`origResonatorSet` from v2 Section 5.1 strictly exceeds `N` in cardinality for all sufficiently
large `N`. This refutes Lemma 5.1 of v2 (not Lemma 3.2 of v3). -/
theorem lemma_5_1_counterexample (F : Type*) [Field F] [Finite F]
    {κ a' γ' : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1)
    (ha1 : 1 < a') (hgt : 1 < a' * γ' * Real.exp (-2 * κ) * Real.log (Nat.card F)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, N < (origResonatorSet F N κ a' γ').card := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  let c₀ : ℝ := a' * Real.exp (-2 * κ)
  have hc₀_pos : 0 < c₀ := by positivity
  let c₁ : ℝ := 1 / (4 / Real.log (Nat.card F) + 4)
  have hc₁_pos : 0 < c₁ := by positivity
  let D : ℝ := |Real.log (c₁ / a')| + 1
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := (a' * γ' * Real.exp (-2 * κ) * Real.log (Nat.card F) - 1) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let M₁ : ℝ := (a' * (4 / Real.log (Nat.card F) + 4)) ^ 2 + 8 * κ
  let M₂ : ℝ := (4 * (2 * c₀ * D + c₀ * Real.log (Nat.card F) + 1) / δ) ^ 2
  let M₃ : ℝ := max (24 / c₀) (48 * (Real.log (Nat.card F) + D) / δ)
  obtain ⟨N₀, hN₀⟩ := exists_large_N (max (max M₁ M₂) M₃)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨_, hL₁, hL₂, hL₃, hexpL₃, hexpL₂, hexpL₁⟩ := hN₀ N hN
  set L₁ := Real.log (N : ℝ)
  set L₂ := Real.log L₁
  set L₃ := Real.log L₂
  set K := nearKMax N γ'
  have hL₃_M₁ : M₁ ≤ L₃ := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans hL₃)
  have hL₃_M₂ : M₂ ≤ L₃ := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans hL₃)
  have hL₃_M₃ : M₃ ≤ L₃ := (le_max_right _ _).trans ((le_max_left _ _).trans hL₃)
  have hL₃_ge2 : 2 ≤ L₃ := (le_max_right _ _).trans hL₃
  have hL₃_le_L₂ : L₃ ≤ L₂ := by
    have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
  have hL₂_M₃ : M₃ ≤ L₂ := hL₃_M₃.trans hL₃_le_L₂
  have h2sub_ge : 1 / 2 ≤ 2 - 2 * nearSigma N κ := by
    rw [nearSigma_def]
    have h8k : 8 * κ ≤ L₂ := by
      have : 8 * κ ≤ M₁ := by
        dsimp only [M₁]; linarith [sq_nonneg (a' * (4 / Real.log (Nat.card F) + 4))]
      linarith
    have h1 : 2 * κ / L₂ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 2 - 2 * (1 / 2 + κ / L₂) = 1 - 2 * κ / L₂ := by ring
    change 1 / 2 ≤ 2 - 2 * (1 / 2 + κ / L₂); linarith
  have h2sub_lt : 2 - 2 * nearSigma N κ < 1 := by
    rw [nearSigma_def]; have : 0 < κ / L₂ := div_pos hκ (by linarith); linarith
  have hK_le : (K : ℝ) ≤ L₂ ^ γ' := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hK_le_L₂ : (K : ℝ) ≤ L₂ :=
    hK_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL₂.le hγ1.le)
  have hK_ge : L₂ ^ γ' < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL₃_pow_pos : 0 < L₃ ^ (2 - 2 * nearSigma N κ) := Real.rpow_pos_of_pos (by linarith) _
  have hL₃_pow_le : L₃ ^ (2 - 2 * nearSigma N κ) ≤ L₃ := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ L₃) h2sub_lt.le
  have hL₃_pow_ge_sqrt : Real.sqrt L₃ ≤ L₃ ^ (2 - 2 * nearSigma N κ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) h2sub_ge
  have hΘ_eq : ∀ k ∈ Finset.Icc 1 K,
      origTheta N κ a' k = c₀ * L₁ / ((k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ)) := fun k _ ↦ by
    rw [origTheta_def, rpow_log_two_sub_two_sigma hL₁ (by linarith) κ]; dsimp only [c₀]; ring
  have hL₂_pow4 : L₂ ^ 4 / L₁ ≤ 24 := by
    have hpow := pow_mul_exp_neg_le zero_lt_one (by linarith : 0 < L₂) 3
    simp only [neg_mul, one_mul, one_pow, Nat.factorial] at hpow
    rw [Real.exp_neg, hexpL₂] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ L₂)
    rw [div_mul_cancel₀ _ (by linarith : L₂ ≠ 0)] at hmul
    have heq : L₂ ^ 3 * L₁⁻¹ * L₂ = L₂ ^ 4 / L₁ := by rw [div_eq_mul_inv]; ring
    rw [heq] at hmul; norm_num at hmul; exact hmul
  have hL₂_3_le_L₁ : L₂ ^ 3 ≤ c₀ * L₁ := by
    have h1 : 24 / c₀ ≤ L₂ := (le_max_left _ _).trans hL₂_M₃
    have h2 : 24 ≤ c₀ * L₂ := by have := (div_le_iff₀ hc₀_pos).mp h1; linarith
    have h3 : L₂ ^ 4 ≤ 24 * L₁ := (div_le_iff₀ (by linarith)).mp hL₂_pow4
    have h4 : L₂ ^ 4 ≤ (c₀ * L₂) * L₁ := h3.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
    have h5 : L₂ * L₂ ^ 3 ≤ L₂ * (c₀ * L₁) := by linarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  have hblk_low : ∀ k ∈ Finset.Icc 1 K,
      c₁ * (Nat.card F : ℝ) ^ k * L₁ ≤ ((nearBlockPrimes F N k).card : ℝ) := fun k hk ↦
    lemma_5_1_block_low hL₁ hL₂ hL₃_le_L₂ hK_le_L₂ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hr_bounds : ∀ k ∈ Finset.Icc 1 K,
      1 ≤ Nat.floor (origTheta N κ a' k) ∧
        Nat.floor (origTheta N κ a' k) ≤ (nearBlockPrimes F N k).card := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hΘ_ge1 : 1 ≤ origTheta N κ a' k := by
      rw [hΘ_eq k hk]
      have hk_L₂ : (k : ℝ) ≤ L₂ := (by exact_mod_cast hk_le : (k : ℝ) ≤ (K : ℝ)).trans hK_le_L₂
      have hk2 : (k : ℝ) ^ 2 ≤ L₂ ^ 2 := sq_le_sq' (by linarith) hk_L₂
      have hden_le : (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ) ≤ L₂ ^ 3 :=
        (mul_le_mul hk2 (hL₃_pow_le.trans hL₃_le_L₂) hL₃_pow_pos.le (sq_nonneg _)).trans_eq
          (by ring)
      exact (one_le_div (by positivity)).mpr (hden_le.trans hL₂_3_le_L₁)
    have hΘ_le_M : origTheta N κ a' k ≤ ((nearBlockPrimes F N k).card : ℝ) := by
      have hexp1 : Real.exp (-2 * κ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk1)
      have hΘ_up : origTheta N κ a' k ≤ a' * L₁ / Real.sqrt L₃ := by
        rw [hΘ_eq k hk]
        have hnum : c₀ * L₁ ≤ a' * L₁ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) hexp1) (by linarith)
        have hden : Real.sqrt L₃ ≤ (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ) :=
          hL₃_pow_ge_sqrt.trans (le_mul_of_one_le_left hL₃_pow_pos.le hk2_ge1)
        exact div_le_div₀ (by positivity) hnum (Real.sqrt_pos.mpr (by linarith)) hden
      have hsqrt_ge : a' * (4 / Real.log (Nat.card F) + 4) ≤ Real.sqrt L₃ := by
        have h1 : (a' * (4 / Real.log (Nat.card F) + 4)) ^ 2 ≤ M₁ := by dsimp only [M₁]; linarith
        rw [← Real.sqrt_sq (by positivity : 0 ≤ a' * (4 / Real.log (Nat.card F) + 4))]
        exact Real.sqrt_le_sqrt (h1.trans hL₃_M₁)
      have hup_le : a' * L₁ / Real.sqrt L₃ ≤ c₁ * L₁ := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))]
        have h2 : a' ≤ c₁ * Real.sqrt L₃ := by
          dsimp only [c₁]; rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
        calc a' * L₁ ≤ (c₁ * Real.sqrt L₃) * L₁ := mul_le_mul_of_nonneg_right h2 (by linarith)
          _ = c₁ * L₁ * Real.sqrt L₃ := by ring
      have hlow : c₁ * L₁ ≤ ((nearBlockPrimes F N k).card : ℝ) := by
        have h1 : c₁ * L₁ ≤ c₁ * (Nat.card F : ℝ) ^ k * L₁ :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hc₁_pos.le (one_le_pow₀ hq.le (n := k))) (by linarith : 0 ≤ L₁)
        exact h1.trans (hblk_low k hk)
      linarith
    exact ⟨Nat.le_floor (by simpa using hΘ_ge1),
      by exact_mod_cast (Nat.floor_le (by linarith)).trans hΘ_le_M⟩
  have hcard_ge_exp :
      Real.exp (∑ k ∈ Finset.Icc 1 K,
        (Nat.floor (origTheta N κ a' k) : ℝ) * ((k : ℝ) * Real.log (Nat.card F) - D)) ≤
      ((origResonatorSet F N κ a' γ').card : ℝ) := by
    have hprod_le : ∏ k ∈ Finset.Icc 1 K,
          Real.exp ((Nat.floor (origTheta N κ a' k) : ℝ) *
            ((k : ℝ) * Real.log (Nat.card F) - D)) ≤
        ∏ k ∈ Finset.Icc 1 K,
          (((nearBlockPrimes F N k).card.choose (Nat.floor (origTheta N κ a' k)) : ℕ) : ℝ) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun k hk ↦ ?_
      set r := Nat.floor (origTheta N κ a' k)
      have hr1 : 1 ≤ r := (hr_bounds k hk).1
      have hrm : r ≤ (nearBlockPrimes F N k).card := (hr_bounds k hk).2
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hr_le : (r : ℝ) ≤ a' * L₁ := by
        have h1 : (r : ℝ) ≤ origTheta N κ a' k := Nat.floor_le (by rw [hΘ_eq k hk]; positivity)
        have hexp1 : Real.exp (-2 * κ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hden1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast (Finset.mem_Icc.mp hk).1))
            (Real.one_le_rpow (by linarith) (by linarith))
        have h2 : origTheta N κ a' k ≤ c₀ * L₁ := by
          rw [hΘ_eq k hk]; exact div_le_self (by positivity) hden1
        have h3 : c₀ * L₁ ≤ a' * L₁ :=
          mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) hexp1) (by linarith)
        linarith
      have hrat_ge : (c₁ / a') * (Nat.card F : ℝ) ^ k ≤
          ((nearBlockPrimes F N k).card : ℝ) / (r : ℝ) := by
        calc (c₁ / a') * (Nat.card F : ℝ) ^ k
          _ = (c₁ * (Nat.card F : ℝ) ^ k * L₁) / (a' * L₁) := by
              field_simp [(by linarith : a' ≠ 0), (by linarith : L₁ ≠ 0)]
          _ ≤ ((nearBlockPrimes F N k).card : ℝ) / (r : ℝ) :=
              div_le_div₀ (by positivity) (hblk_low k hk) hr_pos hr_le
      have hlog_ge : (k : ℝ) * Real.log (Nat.card F) - D ≤
          Real.log (((nearBlockPrimes F N k).card : ℝ) / (r : ℝ)) := by
        have hlog_lhs : Real.log ((c₁ / a') * (Nat.card F : ℝ) ^ k) =
            Real.log (c₁ / a') + (k : ℝ) * Real.log (Nat.card F) := by
          rw [Real.log_mul (by positivity) (pow_pos (by linarith) k).ne', Real.log_pow]
        have h1 := Real.log_le_log (by positivity) hrat_ge
        rw [hlog_lhs] at h1
        have hD_ge : -D ≤ Real.log (c₁ / a') := by
          dsimp only [D]; linarith [neg_abs_le (Real.log (c₁ / a'))]
        linarith
      have hcard_pos : (0 : ℝ) < ((nearBlockPrimes F N k).card : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by omega : 0 < r) hrm)
      calc Real.exp ((r : ℝ) * ((k : ℝ) * Real.log (Nat.card F) - D))
        _ ≤ Real.exp ((r : ℝ) * Real.log (((nearBlockPrimes F N k).card : ℝ) / (r : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlog_ge hr_pos.le)
        _ = (((nearBlockPrimes F N k).card : ℝ) / (r : ℝ)) ^ r := by
            rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hcard_pos hr_pos), Real.rpow_natCast]
        _ ≤ (((nearBlockPrimes F N k).card.choose r : ℕ) : ℝ) := div_pow_le_choose hr1 hrm
    rw [Real.exp_sum]
    exact hprod_le.trans (by exact_mod_cast prod_choose_le_card_origResonatorSet N κ a' γ')
  have hsum_split :
      (c₀ * Real.log (Nat.card F) * L₁ / L₃ ^ (2 - 2 * nearSigma N κ)) *
          (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) -
        (c₀ * D * L₁ / L₃ ^ (2 - 2 * nearSigma N κ)) *
          (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) -
        ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * Real.log (Nat.card F) + D) ≤
      ∑ k ∈ Finset.Icc 1 K,
        (Nat.floor (origTheta N κ a' k) : ℝ) * ((k : ℝ) * Real.log (Nat.card F) - D) := by
    have hrew :
        (c₀ * Real.log (Nat.card F) * L₁ / L₃ ^ (2 - 2 * nearSigma N κ)) *
            (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) -
          (c₀ * D * L₁ / L₃ ^ (2 - 2 * nearSigma N κ)) *
            (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) -
          ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) * Real.log (Nat.card F) + D) =
        ∑ k ∈ Finset.Icc 1 K,
          ((c₀ * Real.log (Nat.card F) * L₁ / L₃ ^ (2 - 2 * nearSigma N κ)) * ((k : ℝ))⁻¹ -
            (c₀ * D * L₁ / L₃ ^ (2 - 2 * nearSigma N κ)) * ((k : ℝ) ^ 2)⁻¹ -
            ((k : ℝ) * Real.log (Nat.card F) + D)) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrew]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hfl_ge : origTheta N κ a' k - 1 ≤ (Nat.floor (origTheta N κ a' k) : ℝ) :=
      le_of_lt (Nat.sub_one_lt_floor _)
    have hfl_le : (Nat.floor (origTheta N κ a' k) : ℝ) ≤ origTheta N κ a' k :=
      Nat.floor_le (by rw [hΘ_eq k hk]; positivity)
    have h1 := mul_le_mul_of_nonneg_right hfl_ge (mul_pos hk_pos hlq).le
    have h2 := mul_le_mul_of_nonneg_right hfl_le hD_pos.le
    have h3 : origTheta N κ a' k * ((k : ℝ) * Real.log (Nat.card F)) =
        (c₀ * Real.log (Nat.card F) * L₁ / L₃ ^ (2 - 2 * nearSigma N κ)) * ((k : ℝ))⁻¹ := by
      rw [hΘ_eq k hk]; field_simp [hk_pos.ne', hL₃_pow_pos.ne']
    have h4 : origTheta N κ a' k * D =
        (c₀ * D * L₁ / L₃ ^ (2 - 2 * nearSigma N κ)) * ((k : ℝ) ^ 2)⁻¹ := by
      rw [hΘ_eq k hk]; field_simp [hk_pos.ne', hL₃_pow_pos.ne']
    linarith
  have hsum_gt : L₁ < ∑ k ∈ Finset.Icc 1 K,
      (Nat.floor (origTheta N κ a' k) : ℝ) * ((k : ℝ) * Real.log (Nat.card F) - D) :=
    lt_of_lt_of_le (lemma_5_1_exp_sum_gt hc₀_pos hlq hD_pos hγ0 hδ_pos hL₁ hL₂ hL₃_ge2 rfl
      hL₃_pow_pos hL₃_pow_le hL₃_pow_ge_sqrt (by dsimp only [c₀, δ]; ring)
      hK_le_L₂ hK_ge hL₂_pow4 hL₃_M₂ ((le_max_right _ _).trans hL₂_M₃)) hsum_split
  have hreal : (N : ℝ) < ((origResonatorSet F N κ a' γ').card : ℝ) :=
    calc (N : ℝ) = Real.exp L₁ := hexpL₁.symm
      _ < Real.exp (∑ k ∈ Finset.Icc 1 K,
            (Nat.floor (origTheta N κ a' k) : ℝ) * ((k : ℝ) * Real.log (Nat.card F) - D)) :=
          Real.exp_lt_exp.mpr hsum_gt
      _ ≤ ((origResonatorSet F N κ a' γ').card : ℝ) := hcard_ge_exp
  exact_mod_cast hreal

/-- **Concrete odd-characteristic counterexample to Lemma 5.1 of `arXiv:2609.18452v2`**
(`version_2.tex`, removed in `arXiv:2609.18452v3`): there exists an odd-characteristic finite
field `F` of cardinality `5` (`F = ZMod 5`) and parameters `κ = 1/10`, `γ' = 4/5`, `a' = 6/5`
satisfying every hypothesis of Lemma 5.1 (`0 < κ`, `0 < γ' < 1`, `1 < a' < 1/γ'`), yet the
unrescaled resonator `origResonatorSet` satisfies `|origResonatorSet| > N` for all sufficiently
large `N`. -/
theorem lemma_5_1_counterexample_exists :
    ∃ (F : Type) (_ : Field F) (_ : Finite F),
      (2 : F) ≠ 0 ∧ Nat.card F = 5 ∧
      (0 : ℝ) < (1 / 10 : ℝ) ∧
      (0 : ℝ) < (4 / 5 : ℝ) ∧ (4 / 5 : ℝ) < 1 ∧
      (1 : ℝ) < (6 / 5 : ℝ) ∧ (6 / 5 : ℝ) * (4 / 5 : ℝ) < 1 ∧
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        N < (origResonatorSet F N (1 / 10) (6 / 5) (4 / 5)).card := by
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨ZMod 5, inferInstance, inferInstance, h2, by simp,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  apply lemma_5_1_counterexample (ZMod 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcard : Nat.card (ZMod 5) = 5 := by simp
  rw [hcard]
  have hexp : (4 / 5 : ℝ) ≤ Real.exp (-2 * (1 / 10 : ℝ)) := by
    have := Real.add_one_le_exp (-2 * (1 / 10 : ℝ)); linarith
  have hlog5 : 2 * Real.log 2 < Real.log (5 : ℝ) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) < (5 : ℝ) := by norm_num
    have := Real.log_lt_log (by norm_num) h4
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h1 : (1 : ℝ) < (6 / 5 : ℝ) * (4 / 5 : ℝ) * (4 / 5 : ℝ) * (2 * (0.6931471803 : ℝ)) := by
    norm_num
  have h2' : (6 / 5 : ℝ) * (4 / 5 : ℝ) * (4 / 5 : ℝ) ≤
      (6 / 5 : ℝ) * (4 / 5 : ℝ) * Real.exp (-2 * (1 / 10 : ℝ)) := by linarith
  have h3 : (2 * (0.6931471803 : ℝ)) < Real.log ((5 : ℕ) : ℝ) := by push_cast; linarith
  nlinarith

end Lemma51

end

end Papers.arxiv_2609_18452
