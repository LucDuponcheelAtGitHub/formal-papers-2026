module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian Zuniga
   Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16010.LowZeroArgument

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Papers.arxiv_2610_16010.IntervalSoundnessDeltaPrime
import Papers.arxiv_2610_16010.StechkinPrimeLow
import Papers.arxiv_2610_16010.StechkinPrimeHigh
import Papers.arxiv_2610_16010.StechkinOmegaLow
import Papers.arxiv_2610_16010.StechkinOmegaHigh

/-!
# Stechkin's Trick Parameters, Theorems 1.1–1.2, and Non-Vacuity Witness (§6.3–§6.4)

This module formalizes Section 6.3 (An improvement via Stechkin's trick — Proof of Theorem 1.1,
$T = 0.58$) and Section 6.4 (Proof of Theorem 1.2) of Trudgian and Zuniga-Alterman
(`arXiv:2610.16010v5`), together with a cyclotomic non-vacuity witness producing number fields of
arbitrarily large degree satisfying $h(K) < 0.58$, using kernel-verified interval arithmetic
(`decide +kernel`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16010.stechkinSigma`, `stechkinSigma_def`, `stechkinH`, `stechkinH_def`,
  `stechkinEta`, `stechkinEta_def`, `stechkin_thetaParam`: Stechkin's parameter tuple
  $\boldsymbol{\sigma} = (1.00001, 1.00614, 1.00205)$, $h = 0.00070$, $\eta = 0.99769$, and
  $\theta(\boldsymbol{\sigma}) = 204 / 613$.
* `Papers.arxiv_2610_16010.stechkin_tail_le_J4`, `stechkin_wTheta_pos`, `stechkin_xTheta_lt`,
  `stechkin_primeTruncIdx`, `stechkin_deltaR_pos`, `stechkin_deltaC_pos`,
  `stechkin_partialPrimeSum_nonneg`, `stechkin_omega_nonpos`: certified rational and
  interval-arithmetic verifications of all conditions of Optimisation Problem D at $T = 0.58$,
  $T_0 = 40000$, and $K = 4$.
* `Papers.arxiv_2610_16010.stechkin_problemD`, `stechkin_problemA`, `stechkin_bound`,
  `theorem_main`, `theorem_main_strict`, `theorem_main_quantitative`: admissibility for Problems D
  and A, Theorem 1.1 ($h(K) < 0.58$ for sufficiently large $n_K$), and Theorem 1.2
  ($N_K(0.58) \ge c n_K$ for some absolute $c > 0$ and sufficiently large $n_K$).
* `Papers.arxiv_2610_16010.exists_numberField_ge_degree`,
  `exists_numberField_firstZeroHeight_lt`: non-vacuity witnesses via prime-order cyclotomic fields
  $\mathbb{Q}(\zeta_p)$ showing arbitrarily high-degree number fields satisfy $h(K) < 0.58$.

## Source correspondence

Source: `arXiv:2610.16010v5` (`Trudgian_Zuniga-Alterman_v5.tex`).

* §1 (Theorem 1.1 and Theorem 1.2): `theorem_main`, `theorem_main_strict`,
  `theorem_main_quantitative`.
* §6.3–§6.4 (Stechkin parameter tuple and proofs of Theorems 1.1–1.2): `stechkinSigma`,
  `stechkinH`, `stechkinEta`, `stechkin_thetaParam`, `stechkin_wTheta_pos`, `stechkin_xTheta_lt`,
  `stechkin_primeTruncIdx`, `stechkin_partialPrimeSum_nonneg`, `stechkin_tail_le_J4`,
  `stechkin_omega_nonpos`, `stechkin_deltaR_pos`, `stechkin_deltaC_pos`, `stechkin_problemD`,
  `stechkin_problemA`, `stechkin_bound`, `theorem_main`, `theorem_main_quantitative`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_16010

/-! ### 1. Stechkin's parameters and algebraic invariants -/

/-- Stechkin's parameter triple $\boldsymbol{\sigma} = (1.00001, 1.00614, 1.00205)$. -/
noncomputable def stechkinSigma : ℝ × ℝ × ℝ :=
  (100001 / 100000, 100614 / 100000, 100205 / 100000)

/-- Definitional unfolding of `stechkinSigma`. -/
theorem stechkinSigma_def :
    stechkinSigma = (100001 / 100000, 100614 / 100000, 100205 / 100000) := by rfl

/-- Stechkin shift parameter $h = 0.00070$. -/
noncomputable def stechkinH : ℝ := 7 / 10000

/-- Definitional unfolding of `stechkinH`. -/
theorem stechkinH_def : stechkinH = 7 / 10000 := by rfl

/-- Stechkin deformation parameter $\eta = 0.99769$. -/
noncomputable def stechkinEta : ℝ := 99769 / 100000

/-- Definitional unfolding of `stechkinEta`. -/
theorem stechkinEta_def : stechkinEta = 99769 / 100000 := by rfl

/-- Exact evaluation $\theta(\boldsymbol{\sigma}) = 204 / 613$ for Stechkin's parameters. -/
theorem stechkin_thetaParam : thetaParam stechkinSigma = 204 / 613 := by
  rw [thetaParam_def, stechkinSigma_def]
  norm_num

/-- Exact rational verification of the tail threshold condition at $T_0 = 40000$ for Stechkin's
parameters:
$\max(0, J_6^* / 40000^2 + J_8^* / ((\sigma_1 - \sigma_0) \cdot 40000^4)) \le J_4$. -/
theorem stechkin_tail_le_J4 :
    max 0 (coeffJ6Star stechkinSigma stechkinH stechkinEta / (40000 : ℝ) ^ 2 +
      coeffJ8Star stechkinSigma stechkinH stechkinEta /
        ((stechkinSigma.2.1 - stechkinSigma.1) * (40000 : ℝ) ^ 4)) ≤
      coeffJ4Closed stechkinSigma stechkinH stechkinEta := by
  rw [coeffJ4Closed_def, coeffJ6Star_def, coeffJ8Star_def,
    stechkinSigma_def, stechkinH_def, stechkinEta_def]
  norm_num

private lemma stechkin_tail_le_J4_15000 :
    max 0 (coeffJ6Star stechkinSigma stechkinH stechkinEta / (15000 : ℝ) ^ 2 +
      coeffJ8Star stechkinSigma stechkinH stechkinEta /
        ((stechkinSigma.2.1 - stechkinSigma.1) * (15000 : ℝ) ^ 4)) ≤
      coeffJ4Closed stechkinSigma stechkinH stechkinEta := by
  rw [coeffJ4Closed_def, coeffJ6Star_def, coeffJ8Star_def,
    stechkinSigma_def, stechkinH_def, stechkinEta_def]
  norm_num

/-! ### 2. Certified enclosures for $\log 2$, $W_\theta(0.01960)$, and $v = 5$ -/

private lemma log_two_bounds : (693 / 1000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 694 / 1000 := by
  have hcert :
      log1pAtanhSI 100000 5 (ScaledInterval.ofInt 100000 1) = some ⟨69310, 69320⟩ := by
    decide +kernel
  have hmem := log_two_mem_SI (by decide : 0 < 100000) hcert
  rw [ScaledInterval.mem_mk] at hmem
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Certified positivity $W_\theta(0.01960) > 0$ for Stechkin's parameters. -/
theorem stechkin_wTheta_pos :
    0 < wTheta (thetaParam stechkinSigma) (196 / 10000) := by
  rw [stechkin_thetaParam]
  have hS : 0 < (10 ^ 15 : ℕ) := by decide
  have hcert :
      checkWThetaPos (10 ^ 15) (siOfFrac (10 ^ 15) 204 613) (siOfFrac (10 ^ 15) 196 10000) =
        true := by
    decide +kernel
  have hθ : (siOfFrac (10 ^ 15) 204 613).mem (10 ^ 15) (204 / 613 : ℝ) := by
    simpa using mem_siOfFrac hS (p := 204) (q := 613) (by decide)
  have hx : (siOfFrac (10 ^ 15) 196 10000).mem (10 ^ 15) (196 / 10000 : ℝ) := by
    simpa using mem_siOfFrac hS (p := 196) (q := 10000) (by decide)
  exact wTheta_pos_of_cert hS hθ hx (by norm_num) (by norm_num) hcert

/-- Upper bound $x_\theta < 0.01960$ for Stechkin's parameters. -/
theorem stechkin_xTheta_lt :
    xTheta (thetaParam stechkinSigma) < 196 / 10000 := by
  refine xTheta_lt_of_wTheta_pos ?_ ?_ (by norm_num) stechkin_wTheta_pos
  · rw [stechkin_thetaParam]; norm_num
  · rw [stechkin_thetaParam]; norm_num

/-- Exact prime-truncation index $v = \lceil 0.01960 / ((1.00614 - 1.00001) \log 2) \rceil = 5$. -/
theorem stechkin_primeTruncIdx :
    primeTruncIdx stechkinSigma (196 / 10000) = 5 := by
  rw [primeTruncIdx_def, stechkinSigma_def]
  have ⟨hlogLo, hlogHi⟩ := log_two_bounds
  have hden_pos : 0 < ((100614 / 100000 : ℝ) - 100001 / 100000) * Real.log 2 := by nlinarith
  have hgt :
      (4 : ℝ) < (196 / 10000 : ℝ) / (((100614 / 100000 : ℝ) - 100001 / 100000) * Real.log 2) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have hle :
      (196 / 10000 : ℝ) / (((100614 / 100000 : ℝ) - 100001 / 100000) * Real.log 2) ≤ (5 : ℝ) := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hle))
    (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hgt)))

/-! ### 3. Certified positivity of $\Delta_{\mathbb{R}}$, $\Delta_{\mathbb{C}}$, and $S_{20}$ -/

private lemma stechkin_params_mem {S : ℕ} (hS : 0 < S) :
    (siOfFrac S 100001 100000).mem S stechkinSigma.1 ∧
    (siOfFrac S 100614 100000).mem S stechkinSigma.2.1 ∧
    (siOfFrac S 100205 100000).mem S stechkinSigma.2.2 ∧
    (siOfFrac S 7 10000).mem S stechkinH ∧
    (siOfFrac S 99769 100000).mem S stechkinEta := by
  rw [stechkinSigma_def, stechkinH_def, stechkinEta_def]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using mem_siOfFrac hS (p := 100001) (q := 100000) (by decide)
  · simpa using mem_siOfFrac hS (p := 100614) (q := 100000) (by decide)
  · simpa using mem_siOfFrac hS (p := 100205) (q := 100000) (by decide)
  · simpa using mem_siOfFrac hS (p := 7) (q := 10000) (by decide)
  · simpa using mem_siOfFrac hS (p := 99769) (q := 100000) (by decide)

/-- Certified strict positivity $\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) > 0$ for
Stechkin's parameters. -/
theorem stechkin_deltaR_pos :
    0 < deltaR stechkinSigma stechkinH stechkinEta := by
  have hS : 0 < (10 ^ 19 : ℕ) := by decide
  have ⟨hσ₀, hσ₁, hσ₂, hh, hη⟩ := stechkin_params_mem hS
  have hcert :
      checkDeltaRPos (10 ^ 19) 3
        (siOfFrac (10 ^ 19) 100001 100000) (siOfFrac (10 ^ 19) 100614 100000)
        (siOfFrac (10 ^ 19) 100205 100000) (siOfFrac (10 ^ 19) 7 10000)
        (siOfFrac (10 ^ 19) 99769 100000) 25 = true := by
    decide +kernel
  exact deltaR_pos_of_cert hS hσ₀ hσ₁ hσ₂ hh hη
    (by rw [stechkinSigma_def]; norm_num) (by rw [stechkinSigma_def]; norm_num)
    (by rw [stechkinSigma_def]; norm_num) (by rw [stechkinH_def]; norm_num)
    (by rw [stechkinEta_def]; norm_num) (by rw [stechkinEta_def]; norm_num) (by decide) hcert

/-- Certified strict positivity $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta) > 0$ for
Stechkin's parameters. -/
theorem stechkin_deltaC_pos :
    0 < deltaC stechkinSigma stechkinH stechkinEta := by
  have hS : 0 < (10 ^ 20 : ℕ) := by decide
  have ⟨hσ₀, hσ₁, hσ₂, hh, hη⟩ := stechkin_params_mem hS
  have hcert :
      checkDeltaCPos (10 ^ 20) 2
        (siOfFrac (10 ^ 20) 100001 100000) (siOfFrac (10 ^ 20) 100614 100000)
        (siOfFrac (10 ^ 20) 100205 100000) (siOfFrac (10 ^ 20) 7 10000)
        (siOfFrac (10 ^ 20) 99769 100000) 400 = true := by
    decide +kernel
  exact deltaC_pos_of_cert hS hσ₀ hσ₁ hσ₂ hh hη
    (by rw [stechkinSigma_def]; norm_num) (by rw [stechkinSigma_def]; norm_num)
    (by rw [stechkinSigma_def]; norm_num) (by rw [stechkinH_def]; norm_num)
    (by rw [stechkinEta_def]; norm_num) (by rw [stechkinEta_def]; norm_num) (by decide) hcert

/-- Certified non-negativity of the truncated prime sum $S_{20}(t) \ge 0$ on
$[\log 2, 0.01960 / (\sigma_1 - \sigma_0)]$ for Stechkin's parameters. -/
theorem stechkin_partialPrimeSum_nonneg :
    ∀ t ∈ Set.Icc (Real.log 2) ((196 / 10000 : ℝ) / (stechkinSigma.2.1 - stechkinSigma.1)),
      0 ≤ partialPrimeSum stechkinSigma stechkinH stechkinEta 20 t := by
  intro t ht
  rw [stechkinSigma_def, stechkinH_def, stechkinEta_def]
  have hlo : (693 / 1000 : ℝ) ≤ t := le_trans log_two_bounds.1 ht.1
  have hhi : t ≤ 3198 / 1000 := le_trans ht.2 (by rw [stechkinSigma_def]; norm_num)
  by_cases hmid : t ≤ 18 / 10
  · exact stechkin_partialPrimeSum_nonneg_low t ⟨hlo, hmid⟩
  · exact stechkin_partialPrimeSum_nonneg_high t ⟨le_of_not_ge hmid, hhi⟩

/-! ### 4. Certified 2D non-positivity of $\Omega_{\boldsymbol{\sigma}}$ on
$[1/2, 1] \times [0.58, 40000]$ -/

/-- Certified 2D non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; h, \eta) \le 0$ on
$[1/2, 1] \times [0.58, 40000]$ for Stechkin's parameters. For $\gamma \ge 15000$ the tail bound
at $T_0' = 15000$ applies directly; on $[0.58, 15000]$ we cover $y = \gamma^2 \in
[0.3364, 225000000]$ via the kernel-certified adaptive interval-arithmetic bands in
`StechkinOmegaLow` and `StechkinOmegaHigh`. -/
theorem stechkin_omega_nonpos :
    ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc (58 / 100 : ℝ) 40000,
      omegaWeight stechkinSigma β γ stechkinH stechkinEta ≤ 0 := by
  intro β hβ γ hγ
  by_cases htail : (15000 : ℝ) ≤ γ
  · exact omegaWeight_nonpos_of_tail
      (by rw [stechkinSigma_def]; norm_num) (by rw [stechkinSigma_def]; norm_num)
      (by rw [stechkinSigma_def]; norm_num) (by rw [stechkinH_def]; norm_num)
      (by rw [stechkinEta_def]; norm_num) (by norm_num)
      stechkin_tail_le_J4_15000 hβ.1 hβ.2 htail
  · rw [← omegaWeightSq_sq_eq, stechkinSigma_def, stechkinH_def, stechkinEta_def]
    have hγHi : γ ≤ 15000 := le_of_not_ge htail
    have hyLo : (3364 / 10000 : ℝ) ≤ γ ^ 2 := by nlinarith [hγ.1]
    have hyHi : γ ^ 2 ≤ 225000000 := by nlinarith [hγ.1, hγHi]
    by_cases h1 : γ ^ 2 ≤ 65 / 100
    · exact stechkin_omegaSq_low β hβ (γ ^ 2) ⟨hyLo, h1⟩
    · exact stechkin_omegaSq_high β hβ (γ ^ 2) ⟨le_of_not_ge h1, hyHi⟩

/-! ### 5. Problem D, Problem A, Theorem 1.1, and Theorem 1.2 -/

/-- Solution of Optimisation Problem D with Stechkin's parameters at $T = 0.58$, $T_0 = 40000$,
and $K = 4$. -/
theorem stechkin_problemD :
    ProblemD stechkinSigma stechkinH stechkinEta (58 / 100) 40000 4 := by
  refine ProblemD.mkOfUpperBound (xu := 196 / 10000)
    (by rw [stechkinSigma_def]; norm_num)
    (by rw [stechkinSigma_def]; norm_num)
    (by rw [stechkinEta_def]; norm_num)
    (by rw [stechkinEta_def]; norm_num)
    (by rw [stechkinH_def]; norm_num)
    (by norm_num) (by norm_num) (by decide)
    stechkin_tail_le_J4 stechkin_omega_nonpos
    (by rw [stechkin_thetaParam]; norm_num)
    (by rw [stechkin_thetaParam]; norm_num)
    (by norm_num) stechkin_wTheta_pos ?_ stechkin_deltaR_pos stechkin_deltaC_pos
  rw [stechkin_primeTruncIdx]
  exact stechkin_partialPrimeSum_nonneg

/-- Solution of Optimisation Problem A with Stechkin's parameters at $T = 0.58$. -/
theorem stechkin_problemA :
    ProblemA stechkinSigma stechkinH stechkinEta (58 / 100) :=
  stechkin_problemD.toProblemA

/-- Combined uniform low-lying zero height and quantitative positive-proportion bound from
Stechkin's parameters: there exist $N_0 \in \mathbb{N}$ and an absolute constant $c > 0$ such that
every number field $K$ of degree $n_K \ge N_0$ satisfies both $h(K) < 0.58$ and
$N_K(0.58) \ge c n_K$. -/
theorem stechkin_bound.{u} :
    ∃ N₀ : ℕ, ∃ c > 0,
      ∀ (K : Type u) [Field K] [NumberField K],
        N₀ ≤ Module.finrank ℚ K →
          firstZeroHeight K < 58 / 100 ∧
          c * (Module.finrank ℚ K : ℝ) ≤ (nonnegZeroCount K (58 / 100) : ℝ) := by
  obtain ⟨N₁, _, _, _, h1⟩ := exists_degree_bound_of_problemA.{u} stechkin_problemA
  obtain ⟨c, hc_pos, N₂, h2⟩ := exists_pos_proportion_of_problemA.{u} stechkin_problemA
  refine ⟨max N₁ N₂, c, hc_pos, fun K _ _ hdeg ↦
    ⟨(h1 K).1 (le_trans (le_max_left N₁ N₂) hdeg),
      h2 K (le_trans (le_max_right N₁ N₂) hdeg)⟩⟩

/-- **Theorem 1.1**: for every number field $K$ of sufficiently large degree $n_K$,
$h(K) < 0.58$. -/
theorem theorem_main_strict.{u} :
    ∃ N₀ : ℕ, ∀ (K : Type u) [Field K] [NumberField K],
      N₀ ≤ Module.finrank ℚ K → firstZeroHeight K < 58 / 100 := by
  obtain ⟨N₀, _, _, h⟩ := stechkin_bound.{u}
  exact ⟨N₀, fun K _ _ hdeg ↦ (h K hdeg).1⟩

/-- **Theorem 1.1**: for sufficiently large $n_K$, $h(K) < 0.58$. -/
theorem theorem_main.{u} :
    ∃ N₀ : ℕ, ∀ (K : Type u) [Field K] [NumberField K],
      N₀ ≤ Module.finrank ℚ K → firstZeroHeight K < 58 / 100 :=
  theorem_main_strict.{u}

/-- **Theorem 1.2**: there exists an absolute constant $c > 0$ such that
$N_K(0.58) \ge c n_K$ for every number field $K$ of sufficiently large degree $n_K$. -/
theorem theorem_main_quantitative.{u} :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (K : Type u) [Field K] [NumberField K],
      N₀ ≤ Module.finrank ℚ K →
        c * (Module.finrank ℚ K : ℝ) ≤ (nonnegZeroCount K (58 / 100) : ℝ) :=
  exists_pos_proportion_of_problemA.{u} stechkin_problemA

/-! ### 6. Non-vacuity witness via cyclotomic number fields -/

/-- Non-vacuity of the degree threshold: for every $N \in \mathbb{N}$ there exists a number field
$K$ with $[K : \mathbb{Q}] \ge N$, realized by the $p$-th cyclotomic field $\mathbb{Q}(\zeta_p)$
for any prime $p \ge N + 1$. -/
theorem exists_numberField_ge_degree (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), N ≤ Module.finrank ℚ K := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp_prime.ne_zero⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  refine ⟨CyclotomicField p ℚ, inferInstance, inferInstance, ?_⟩
  rw [IsCyclotomicExtension.finrank (CyclotomicField p ℚ)
    (Polynomial.cyclotomic.irreducible_rat hp_prime.pos), Nat.totient_prime hp_prime]
  omega

/-- Non-vacuity of Theorem 1.1: for every $N \in \mathbb{N}$ there exists a number field $K$ of
degree $[K : \mathbb{Q}] \ge N$ whose Dedekind zeta function has $h(K) < 0.58$. -/
theorem exists_numberField_firstZeroHeight_lt (N : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      N ≤ Module.finrank ℚ K ∧ firstZeroHeight K < 58 / 100 := by
  obtain ⟨N₀, hN₀⟩ := theorem_main.{0}
  obtain ⟨K, _, _, hdeg⟩ := exists_numberField_ge_degree (max N N₀)
  exact ⟨K, inferInstance, inferInstance, le_trans (le_max_left N N₀) hdeg,
    hN₀ K (le_trans (le_max_right N N₀) hdeg)⟩

end Papers.arxiv_2610_16010
