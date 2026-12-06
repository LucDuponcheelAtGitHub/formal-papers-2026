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

import Papers.arxiv_2610_16010.IntervalSoundnessDeltaPrime
import Papers.arxiv_2610_16010.IntervalSoundnessOmega

/-!
# Hoffstein's Parameters and Direct Improvement (§6.1–§6.2)

This module formalizes Section 6.1 (Recovering Hoffstein's result, $T = 0.87$) and Section 6.2
(A direct improvement on Hoffstein's result, $T = 0.825$) of Trudgian and Zuniga-Alterman
(`arXiv:2610.16010v2`), using certified kernel-verified interval arithmetic (`decide`) under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2610.16010».hoffsteinSigma`, `hoffsteinSigma_def`, `hoffstein_thetaParam`:
  Hoffstein's triple $\boldsymbol{\sigma} = (1.01, 1.2, 1.071)$ and $\theta(\boldsymbol{\sigma}) =
  61 / 190$.
* `Papers.«arxiv-2610.16010».hoffstein_wTheta_pos`, `hoffstein_xTheta_lt`,
  `hoffstein_primeTruncIdx`: certified positivity $W_\theta(0.4514) > 0$, upper bound
  $x_\theta < 0.4514$, and truncation index $v = 4$.
* `Papers.«arxiv-2610.16010».hoffstein_tail_le_J4`, `hoffstein_deltaR_pos`,
  `hoffstein_deltaC_pos`, `hoffstein_partialPrimeSum_nonneg`: certified tail condition at
  $T_0 = 16$, positivity of $\Delta_{\mathbb{R}}$ and $\Delta_{\mathbb{C}}$, and compact
  non-negativity of $S_{16}(t)$ on $[\log 2, 0.4514 / 0.19]$.
* `Papers.«arxiv-2610.16010».hoffstein_omega_nonpos_improved`, `hoffstein_omega_nonpos`:
  certified 2D non-positivity of $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; 0, 0)$ on
  $[1/2, 1] \times [0.825, 16]$ and $[1/2, 1] \times [0.87, 16]$.
* `Papers.«arxiv-2610.16010».hoffstein_problemD_improved`, `hoffstein_problemD`,
  `hoffstein_problemA_improved`, `hoffstein_problemA`, `hoffstein_improved_bound`,
  `hoffstein_bound`: admissibility for Problems D and A and uniform low-lying zero height and
  positive-proportion bounds for $T = 0.825$ and $T = 0.87$.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v2.tex`).

* §6.1 (`\label{Hoffstein:parameters}`): `hoffsteinSigma`, `hoffstein_thetaParam`,
  `hoffstein_wTheta_pos`, `hoffstein_xTheta_lt`, `hoffstein_tail_le_J4`,
  `hoffstein_primeTruncIdx`, `hoffstein_partialPrimeSum_nonneg`, `hoffstein_omega_nonpos`,
  `hoffstein_deltaR_pos`, `hoffstein_deltaC_pos`, `hoffstein_problemD`, `hoffstein_problemA`,
  `hoffstein_bound`.
* §6.2: `hoffstein_omega_nonpos_improved`, `hoffstein_problemD_improved`,
  `hoffstein_problemA_improved`, `hoffstein_improved_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_16010

/-! ### 1. Hoffstein's parameter triple and algebraic invariants (§6.1) -/

/-- Hoffstein's parameter triple $\boldsymbol{\sigma} = (1.01, 1.2, 1.071)$
(`\label{Hoffstein:parameters}`). -/
noncomputable def hoffsteinSigma : ℝ × ℝ × ℝ :=
  (101 / 100, 12 / 10, 1071 / 1000)

/-- Definitional unfolding of `hoffsteinSigma`. -/
theorem hoffsteinSigma_def :
    hoffsteinSigma = (101 / 100, 12 / 10, 1071 / 1000) := by rfl

/-- Exact evaluation $\theta(\boldsymbol{\sigma}) = 61 / 190$ for Hoffstein's parameters (§6.1). -/
theorem hoffstein_thetaParam : thetaParam hoffsteinSigma = 61 / 190 := by
  rw [thetaParam_def, hoffsteinSigma_def]
  norm_num

/-- Exact rational verification of the tail threshold condition at $T_0 = 16$ for Hoffstein's
parameters (§6.1):
$\max(0, J_6^* / 16^2 + J_8^* / ((\sigma_1 - \sigma_0) \cdot 16^4)) \le J_4$. -/
theorem hoffstein_tail_le_J4 :
    max 0 (coeffJ6Star hoffsteinSigma 0 0 / (16 : ℝ) ^ 2 +
      coeffJ8Star hoffsteinSigma 0 0 / ((hoffsteinSigma.2.1 - hoffsteinSigma.1) * (16 : ℝ) ^ 4)) ≤
      coeffJ4Closed hoffsteinSigma 0 0 := by
  rw [coeffJ4Closed_def, coeffJ6Star_def, coeffJ8Star_def, hoffsteinSigma_def]
  norm_num

/-! ### 2. Certified enclosures for $\log 2$, $W_\theta(0.4514)$, and $v = 4$ (§6.1) -/

private lemma log_two_bounds : (693 / 1000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 694 / 1000 := by
  have hcert :
      log1pAtanhSI 100000 5 (ScaledInterval.ofInt 100000 1) = some ⟨69310, 69320⟩ := by
    decide +kernel
  have hmem := log_two_mem_SI (by decide : 0 < 100000) hcert
  rw [ScaledInterval.mem_mk] at hmem
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Certified positivity $W_\theta(0.4514) > 0$ for Hoffstein's parameters (§6.1). -/
theorem hoffstein_wTheta_pos :
    0 < wTheta (thetaParam hoffsteinSigma) (4514 / 10000) := by
  rw [hoffstein_thetaParam]
  have hS : 0 < (10 ^ 13 : ℕ) := by decide
  have hcert :
      checkWThetaPos (10 ^ 13) (siOfFrac (10 ^ 13) 61 190) (siOfFrac (10 ^ 13) 4514 10000) =
        true := by
    decide +kernel
  have hθ : (siOfFrac (10 ^ 13) 61 190).mem (10 ^ 13) (61 / 190 : ℝ) := by
    simpa using mem_siOfFrac hS (p := 61) (q := 190) (by decide)
  have hx : (siOfFrac (10 ^ 13) 4514 10000).mem (10 ^ 13) (4514 / 10000 : ℝ) := by
    simpa using mem_siOfFrac hS (p := 4514) (q := 10000) (by decide)
  exact wTheta_pos_of_cert hS hθ hx (by norm_num) (by norm_num) hcert

/-- Upper bound $x_\theta < 0.4514$ for Hoffstein's parameters (§6.1). -/
theorem hoffstein_xTheta_lt :
    xTheta (thetaParam hoffsteinSigma) < 4514 / 10000 := by
  refine xTheta_lt_of_wTheta_pos ?_ ?_ (by norm_num) hoffstein_wTheta_pos
  · rw [hoffstein_thetaParam]; norm_num
  · rw [hoffstein_thetaParam]; norm_num

/-- Exact prime-truncation index $v = \lceil 0.4514 / ((1.2 - 1.01) \log 2) \rceil = 4$ (§6.1). -/
theorem hoffstein_primeTruncIdx :
    primeTruncIdx hoffsteinSigma (4514 / 10000) = 4 := by
  rw [primeTruncIdx_def, hoffsteinSigma_def]
  have ⟨hlogLo, hlogHi⟩ := log_two_bounds
  have hden_pos : 0 < ((12 / 10 : ℝ) - 101 / 100) * Real.log 2 := by nlinarith
  have hgt : (3 : ℝ) < (4514 / 10000 : ℝ) / (((12 / 10 : ℝ) - 101 / 100) * Real.log 2) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have hle : (4514 / 10000 : ℝ) / (((12 / 10 : ℝ) - 101 / 100) * Real.log 2) ≤ (4 : ℝ) := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hle))
    (Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast hgt)))

/-! ### 3. Certified positivity of $\Delta_{\mathbb{R}}$, $\Delta_{\mathbb{C}}$, and $S_{16}$
(§6.1) -/

private lemma hoffstein_sigma_mem {S : ℕ} (hS : 0 < S) :
    (siOfFrac S 101 100).mem S hoffsteinSigma.1 ∧
    (siOfFrac S 12 10).mem S hoffsteinSigma.2.1 ∧
    (siOfFrac S 1071 1000).mem S hoffsteinSigma.2.2 ∧
    (siOfFrac S 0 1).mem S (0 : ℝ) := by
  rw [hoffsteinSigma_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using mem_siOfFrac hS (p := 101) (q := 100) (by decide)
  · simpa using mem_siOfFrac hS (p := 12) (q := 10) (by decide)
  · simpa using mem_siOfFrac hS (p := 1071) (q := 1000) (by decide)
  · simpa using mem_siOfFrac hS (p := 0) (q := 1) (by decide)

/-- Certified strict positivity $\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; 0, 0) > 0$ for
Hoffstein's parameters (§6.1). -/
theorem hoffstein_deltaR_pos : 0 < deltaR hoffsteinSigma 0 0 := by
  have hS : 0 < (10 ^ 10 : ℕ) := by decide
  have ⟨hσ₀, hσ₁, hσ₂, h0⟩ := hoffstein_sigma_mem hS
  have hcert :
      checkDeltaRPos (10 ^ 10) 5
        (siOfFrac (10 ^ 10) 101 100) (siOfFrac (10 ^ 10) 12 10) (siOfFrac (10 ^ 10) 1071 1000)
        (siOfFrac (10 ^ 10) 0 1) (siOfFrac (10 ^ 10) 0 1) 12 = true := by
    decide +kernel
  exact deltaR_pos_of_cert hS hσ₀ hσ₁ hσ₂ h0 h0
    (by rw [hoffsteinSigma_def]; norm_num) (by rw [hoffsteinSigma_def]; norm_num)
    (by rw [hoffsteinSigma_def]; norm_num) le_rfl le_rfl (by norm_num) (by decide) hcert

/-- Certified strict positivity $\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; 0, 0) > 0$ for
Hoffstein's parameters (§6.1). -/
theorem hoffstein_deltaC_pos : 0 < deltaC hoffsteinSigma 0 0 := by
  have hS : 0 < (10 ^ 10 : ℕ) := by decide
  have ⟨hσ₀, hσ₁, hσ₂, h0⟩ := hoffstein_sigma_mem hS
  have hcert :
      checkDeltaCPos (10 ^ 10) 5
        (siOfFrac (10 ^ 10) 101 100) (siOfFrac (10 ^ 10) 12 10) (siOfFrac (10 ^ 10) 1071 1000)
        (siOfFrac (10 ^ 10) 0 1) (siOfFrac (10 ^ 10) 0 1) 25 = true := by
    decide +kernel
  exact deltaC_pos_of_cert hS hσ₀ hσ₁ hσ₂ h0 h0
    (by rw [hoffsteinSigma_def]; norm_num) (by rw [hoffsteinSigma_def]; norm_num)
    (by rw [hoffsteinSigma_def]; norm_num) le_rfl le_rfl (by norm_num) (by decide) hcert

/-- Certified non-negativity of the truncated prime sum $S_{16}(t) \ge 0$ on
$[\log 2, 0.4514 / (\sigma_1 - \sigma_0)]$ for Hoffstein's parameters (§6.1). -/
theorem hoffstein_partialPrimeSum_nonneg :
    ∀ t ∈ Set.Icc (Real.log 2) ((4514 / 10000 : ℝ) / (hoffsteinSigma.2.1 - hoffsteinSigma.1)),
      0 ≤ partialPrimeSum hoffsteinSigma 0 0 16 t := by
  have hS : 0 < (10 ^ 10 : ℕ) := by decide
  have ⟨hσ₀, hσ₁, hσ₂, h0⟩ := hoffstein_sigma_mem hS
  have hcert :
      checkPartialPrimeSumAdaptive (10 ^ 10)
        (siOfFrac (10 ^ 10) 101 100) (siOfFrac (10 ^ 10) 12 10) (siOfFrac (10 ^ 10) 1071 1000)
        (siOfFrac (10 ^ 10) 0 1) (siOfFrac (10 ^ 10) 0 1)
        16 8 6930000000 23760000000 = true := by
    decide +kernel
  have hmain := partialPrimeSum_nonneg_of_adaptive_cert hS hσ₀ hσ₁ hσ₂ h0 h0
    (by rw [hoffsteinSigma_def]; norm_num) (by rw [hoffsteinSigma_def]; norm_num)
    (by rw [hoffsteinSigma_def]; norm_num) le_rfl (by decide) (by decide) hcert
  intro t ht
  refine hmain t ⟨?_, ?_⟩
  · have hlog := log_two_bounds.1
    have hlo : ((6930000000 : ℤ) : ℝ) / (10 ^ 10 : ℕ) = 693 / 1000 := by norm_num
    linarith [ht.1]
  · have hhi : (4514 / 10000 : ℝ) / (hoffsteinSigma.2.1 - hoffsteinSigma.1) ≤
        ((23760000000 : ℤ) : ℝ) / (10 ^ 10 : ℕ) := by
      rw [hoffsteinSigma_def]; norm_num
    exact le_trans ht.2 hhi

/-! ### 4. Certified 2D non-positivity of $\Omega_{\boldsymbol{\sigma}}$ (§6.1–§6.2) -/

private lemma hoffstein_omegaSq_band {S m fuel : ℕ} (hS : 0 < S) {y₀ y₁ : ℤ}
    (hb : (S / 2 : ℤ) ≤ S) (hy₀ : 0 < y₀) (hy : y₀ ≤ y₁)
    (hcert : checkOmegaAdaptive S m
      (siOfFrac S 101 100) (siOfFrac S 12 10) (siOfFrac S 1071 1000)
      (siOfFrac S 0 1) (siOfFrac S 0 1) fuel (S / 2) S y₀ y₁ = true)
    (hb0 : (((S / 2 : ℤ) : ℝ) / S) = 1 / 2) :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ Set.Icc ((y₀ : ℝ) / S) ((y₁ : ℝ) / S), omegaWeightSq hoffsteinSigma b y 0 0 ≤ 0 := by
  have ⟨hσ₀, hσ₁, hσ₂, h0⟩ := hoffstein_sigma_mem hS
  have hmain := omegaWeightSq_nonpos_of_adaptive_cert hS hσ₀ hσ₁ hσ₂ h0 le_rfl h0
    hb hy₀ hy hcert
  have hb1 : ((S : ℤ) : ℝ) / S = 1 := by
    have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
    simp [hS']
  intro b hbIcc y hyIcc
  exact hmain b ⟨by linarith [hbIcc.1, hb0], by linarith [hbIcc.2, hb1]⟩ y hyIcc

private lemma hoffstein_omegaSq_band1 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (680625 / 1000000 : ℝ) 1,
      omegaWeightSq hoffsteinSigma b y 0 0 ≤ 0 := by
  have hS : 0 < (10 ^ 12 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 12) 6
      (siOfFrac (10 ^ 12) 101 100) (siOfFrac (10 ^ 12) 12 10) (siOfFrac (10 ^ 12) 1071 1000)
      (siOfFrac (10 ^ 12) 0 1) (siOfFrac (10 ^ 12) 0 1)
      10 (10 ^ 12 / 2) (10 ^ 12) 680625000000 1000000000000 = true := by
    decide +kernel
  have h := hoffstein_omegaSq_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; exact hy.2⟩

private lemma hoffstein_omegaSq_band2 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (1 : ℝ) 4,
      omegaWeightSq hoffsteinSigma b y 0 0 ≤ 0 := by
  have hS : 0 < (10 ^ 12 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 12) 6
      (siOfFrac (10 ^ 12) 101 100) (siOfFrac (10 ^ 12) 12 10) (siOfFrac (10 ^ 12) 1071 1000)
      (siOfFrac (10 ^ 12) 0 1) (siOfFrac (10 ^ 12) 0 1)
      10 (10 ^ 12 / 2) (10 ^ 12) 1000000000000 4000000000000 = true := by
    decide +kernel
  have h := hoffstein_omegaSq_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; exact hy.1, by norm_num; exact hy.2⟩

private lemma hoffstein_omegaSq_band3 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (4 : ℝ) 16,
      omegaWeightSq hoffsteinSigma b y 0 0 ≤ 0 := by
  have hS : 0 < (10 ^ 12 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 12) 5
      (siOfFrac (10 ^ 12) 101 100) (siOfFrac (10 ^ 12) 12 10) (siOfFrac (10 ^ 12) 1071 1000)
      (siOfFrac (10 ^ 12) 0 1) (siOfFrac (10 ^ 12) 0 1)
      10 (10 ^ 12 / 2) (10 ^ 12) 4000000000000 16000000000000 = true := by
    decide +kernel
  have h := hoffstein_omegaSq_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; exact hy.1, by norm_num; exact hy.2⟩

private lemma hoffstein_omegaSq_band4 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (16 : ℝ) 64,
      omegaWeightSq hoffsteinSigma b y 0 0 ≤ 0 := by
  have hS : 0 < (10 ^ 12 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 12) 4
      (siOfFrac (10 ^ 12) 101 100) (siOfFrac (10 ^ 12) 12 10) (siOfFrac (10 ^ 12) 1071 1000)
      (siOfFrac (10 ^ 12) 0 1) (siOfFrac (10 ^ 12) 0 1)
      10 (10 ^ 12 / 2) (10 ^ 12) 16000000000000 64000000000000 = true := by
    decide +kernel
  have h := hoffstein_omegaSq_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; exact hy.1, by norm_num; exact hy.2⟩

private lemma hoffstein_omegaSq_band5 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (64 : ℝ) 256,
      omegaWeightSq hoffsteinSigma b y 0 0 ≤ 0 := by
  have hS : 0 < (10 ^ 13 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 13) 4
      (siOfFrac (10 ^ 13) 101 100) (siOfFrac (10 ^ 13) 12 10) (siOfFrac (10 ^ 13) 1071 1000)
      (siOfFrac (10 ^ 13) 0 1) (siOfFrac (10 ^ 13) 0 1)
      10 (10 ^ 13 / 2) (10 ^ 13) 640000000000000 2560000000000000 = true := by
    decide +kernel
  have h := hoffstein_omegaSq_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; exact hy.1, by norm_num; exact hy.2⟩

/-- Certified 2D non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; 0, 0) \le 0$ on
$[1/2, 1] \times [0.825, 16]$ for Hoffstein's parameters (§6.2). -/
theorem hoffstein_omega_nonpos_improved :
    ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc (825 / 1000 : ℝ) 16,
      omegaWeight hoffsteinSigma β γ 0 0 ≤ 0 := by
  intro β hβ γ hγ
  rw [← omegaWeightSq_sq_eq]
  have hyLo : (680625 / 1000000 : ℝ) ≤ γ ^ 2 := by nlinarith [hγ.1]
  have hyHi : γ ^ 2 ≤ 256 := by nlinarith [hγ.1, hγ.2]
  by_cases h1 : γ ^ 2 ≤ 1
  · exact hoffstein_omegaSq_band1 β hβ (γ ^ 2) ⟨hyLo, h1⟩
  · by_cases h2 : γ ^ 2 ≤ 4
    · exact hoffstein_omegaSq_band2 β hβ (γ ^ 2) ⟨le_of_not_ge h1, h2⟩
    · by_cases h3 : γ ^ 2 ≤ 16
      · exact hoffstein_omegaSq_band3 β hβ (γ ^ 2) ⟨le_of_not_ge h2, h3⟩
      · by_cases h4 : γ ^ 2 ≤ 64
        · exact hoffstein_omegaSq_band4 β hβ (γ ^ 2) ⟨le_of_not_ge h3, h4⟩
        · exact hoffstein_omegaSq_band5 β hβ (γ ^ 2) ⟨le_of_not_ge h4, hyHi⟩

/-- Certified 2D non-positivity $\Omega_{\boldsymbol{\sigma}}(\beta, \gamma; 0, 0) \le 0$ on
$[1/2, 1] \times [0.87, 16]$ for Hoffstein's parameters (§6.1). -/
theorem hoffstein_omega_nonpos :
    ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ γ ∈ Set.Icc (87 / 100 : ℝ) 16,
      omegaWeight hoffsteinSigma β γ 0 0 ≤ 0 :=
  fun β hβ γ hγ ↦ hoffstein_omega_nonpos_improved β hβ γ ⟨by linarith [hγ.1], hγ.2⟩

/-! ### 5. Problem D, Problem A, and low-lying zero bounds (§6.1–§6.2) -/

/-- Solution of Optimisation Problem D with Hoffstein's parameters and improved threshold
$T = 0.825$ (§6.2). -/
theorem hoffstein_problemD_improved :
    ProblemD hoffsteinSigma 0 0 (825 / 1000) 16 4 := by
  refine ProblemD.mkOfUpperBound (xu := 4514 / 10000)
    (by rw [hoffsteinSigma_def]; norm_num)
    (by rw [hoffsteinSigma_def]; norm_num)
    le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by decide)
    hoffstein_tail_le_J4 hoffstein_omega_nonpos_improved
    (by rw [hoffstein_thetaParam]; norm_num)
    (by rw [hoffstein_thetaParam]; norm_num)
    (by norm_num) hoffstein_wTheta_pos ?_ hoffstein_deltaR_pos hoffstein_deltaC_pos
  rw [hoffstein_primeTruncIdx]
  exact hoffstein_partialPrimeSum_nonneg

/-- Solution of Optimisation Problem D recovering Hoffstein's threshold $T = 0.87$ (§6.1). -/
theorem hoffstein_problemD :
    ProblemD hoffsteinSigma 0 0 (87 / 100) 16 4 :=
  hoffstein_problemD_improved.anti_T (by norm_num) (by norm_num)

/-- Solution of Optimisation Problem A with Hoffstein's parameters and improved threshold
$T = 0.825$ (§6.2). -/
theorem hoffstein_problemA_improved :
    ProblemA hoffsteinSigma 0 0 (825 / 1000) :=
  hoffstein_problemD_improved.toProblemA

/-- Solution of Optimisation Problem A recovering Hoffstein's threshold $T = 0.87$ (§6.1). -/
theorem hoffstein_problemA :
    ProblemA hoffsteinSigma 0 0 (87 / 100) :=
  hoffstein_problemD.toProblemA

/-- Direct improvement on Hoffstein's result (§6.2): there exist $N_0 \in \mathbb{N}$, $c > 0$,
and $B \in \mathbb{R}$ such that every number field $K$ of degree $n_K \ge N_0$ has a non-trivial
zero of $\zeta_K$ with height $< 0.825$, and $N_K^{\ge 0}(0.825) \ge c n_K - B$. -/
theorem hoffstein_improved_bound.{u} :
    ∃ N₀ : ℕ, ∃ c > 0, ∃ B : ℝ,
      ∀ (K : Type u) [Field K] [NumberField K],
        (N₀ ≤ Module.finrank ℚ K → firstZeroHeight K < 825 / 1000) ∧
        c * (Module.finrank ℚ K : ℝ) - B ≤ (nonnegZeroCount K (825 / 1000) : ℝ) :=
  exists_degree_bound_of_problemA.{u} hoffstein_problemA_improved

/-- Recovery of Hoffstein's result (§6.1): there exist $N_0 \in \mathbb{N}$, $c > 0$, and
$B \in \mathbb{R}$ such that every number field $K$ of degree $n_K \ge N_0$ has a non-trivial
zero of $\zeta_K$ with height $< 0.87$, and $N_K^{\ge 0}(0.87) \ge c n_K - B$. -/
theorem hoffstein_bound.{u} :
    ∃ N₀ : ℕ, ∃ c > 0, ∃ B : ℝ,
      ∀ (K : Type u) [Field K] [NumberField K],
        (N₀ ≤ Module.finrank ℚ K → firstZeroHeight K < 87 / 100) ∧
        c * (Module.finrank ℚ K : ℝ) - B ≤ (nonnegZeroCount K (87 / 100) : ℝ) :=
  exists_degree_bound_of_problemA.{u} hoffstein_problemA

end Papers.arxiv_2610_16010
