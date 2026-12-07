module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian
   Zuniga-Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16010.IntervalSoundnessOmega

/-!
# Stechkin 2D Weight Certification — High Height Bands (§6.3)

This module certifies non-positivity of the squared-height symmetrised weight
$\Omega_{\mathrm{sq}}(\beta, y) \le 0$ for Stechkin's parameters
$\boldsymbol{\sigma} = (1.00001, 1.00614, 1.00205)$, $h = 0.00070$, $\eta = 0.99769$
on $[1/2, 1] \times [0.65, 225000000]$ (covering $\gamma \in [\sqrt{0.65}, 15000]$),
using twelve kernel-verified adaptive 2D interval-arithmetic bands
(`decide +kernel`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16010.stechkin_omegaSq_high`: certified non-positivity
  of `omegaWeightSq` on $[1/2, 1] \times [0.65, 225000000]$.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v5.tex`), §6.3
(Stechkin's trick parameter tuple and proof of Theorem 1.1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_16010

private lemma stechkin_omegaSq_high_band {S m fuel : ℕ} (hS : 0 < S) {y₀ y₁ : ℤ}
    (hb : (S / 2 : ℤ) ≤ S) (hy₀ : 0 < y₀) (hy : y₀ ≤ y₁)
    (hcert : checkOmegaAdaptive S m
      (siOfFrac S 100001 100000) (siOfFrac S 100614 100000) (siOfFrac S 100205 100000)
      (siOfFrac S 7 10000) (siOfFrac S 99769 100000) fuel (S / 2) S y₀ y₁ = true)
    (hb0 : (((S / 2 : ℤ) : ℝ) / S) = 1 / 2) :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ Set.Icc ((y₀ : ℝ) / S) ((y₁ : ℝ) / S),
        omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
          b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hmain := omegaWeightSq_nonpos_of_adaptive_cert
    (σ := (100001 / 100000, 100614 / 100000, 100205 / 100000))
    (h := 7 / 10000) (η := 99769 / 100000) hS
    (by simpa using mem_siOfFrac hS (p := 100001) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 100614) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 100205) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 7) (q := 10000) (by decide))
    (by norm_num)
    (by simpa using mem_siOfFrac hS (p := 99769) (q := 100000) (by decide))
    hb hy₀ hy hcert
  have hb1 : ((S : ℤ) : ℝ) / S = 1 := by
    have hS' : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
    simp [hS']
  intro b hbIcc y hyIcc
  exact hmain b ⟨by linarith [hbIcc.1, hb0], by linarith [hbIcc.2, hb1]⟩ y hyIcc

private lemma stechkin_omegaSq_band0 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (65 / 100 : ℝ) 1,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 18 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000)
      10 (10 ^ 18 / 2) (10 ^ 18) (65 * 10 ^ 16) (100 * 10 ^ 16) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band1 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (1 : ℝ) 2,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 16 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 16) 2
      (siOfFrac (10 ^ 16) 100001 100000) (siOfFrac (10 ^ 16) 100614 100000)
      (siOfFrac (10 ^ 16) 100205 100000) (siOfFrac (10 ^ 16) 7 10000)
      (siOfFrac (10 ^ 16) 99769 100000)
      10 (10 ^ 16 / 2) (10 ^ 16) (1 * 10 ^ 16) (2 * 10 ^ 16) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band2 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (2 : ℝ) 4,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 16 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 16) 2
      (siOfFrac (10 ^ 16) 100001 100000) (siOfFrac (10 ^ 16) 100614 100000)
      (siOfFrac (10 ^ 16) 100205 100000) (siOfFrac (10 ^ 16) 7 10000)
      (siOfFrac (10 ^ 16) 99769 100000)
      10 (10 ^ 16 / 2) (10 ^ 16) (2 * 10 ^ 16) (4 * 10 ^ 16) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band3 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (4 : ℝ) 32,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 18 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 18) 1
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000)
      10 (10 ^ 18 / 2) (10 ^ 18) (4 * 10 ^ 18) (32 * 10 ^ 18) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band4 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (32 : ℝ) 256,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 20 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 20) 1
      (siOfFrac (10 ^ 20) 100001 100000) (siOfFrac (10 ^ 20) 100614 100000)
      (siOfFrac (10 ^ 20) 100205 100000) (siOfFrac (10 ^ 20) 7 10000)
      (siOfFrac (10 ^ 20) 99769 100000)
      10 (10 ^ 20 / 2) (10 ^ 20) (32 * 10 ^ 20) (256 * 10 ^ 20) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band5 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (256 : ℝ) 2048,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 22 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 22) 1
      (siOfFrac (10 ^ 22) 100001 100000) (siOfFrac (10 ^ 22) 100614 100000)
      (siOfFrac (10 ^ 22) 100205 100000) (siOfFrac (10 ^ 22) 7 10000)
      (siOfFrac (10 ^ 22) 99769 100000)
      10 (10 ^ 22 / 2) (10 ^ 22) (256 * 10 ^ 22) (2048 * 10 ^ 22) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band6 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (2048 : ℝ) 16384,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 24 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 24) 1
      (siOfFrac (10 ^ 24) 100001 100000) (siOfFrac (10 ^ 24) 100614 100000)
      (siOfFrac (10 ^ 24) 100205 100000) (siOfFrac (10 ^ 24) 7 10000)
      (siOfFrac (10 ^ 24) 99769 100000)
      10 (10 ^ 24 / 2) (10 ^ 24) (2048 * 10 ^ 24) (16384 * 10 ^ 24) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band7 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (16384 : ℝ) 131072,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 26 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 26) 1
      (siOfFrac (10 ^ 26) 100001 100000) (siOfFrac (10 ^ 26) 100614 100000)
      (siOfFrac (10 ^ 26) 100205 100000) (siOfFrac (10 ^ 26) 7 10000)
      (siOfFrac (10 ^ 26) 99769 100000)
      10 (10 ^ 26 / 2) (10 ^ 26) (16384 * 10 ^ 26) (131072 * 10 ^ 26) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band8 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (131072 : ℝ) 1048576,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 28 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 28) 1
      (siOfFrac (10 ^ 28) 100001 100000) (siOfFrac (10 ^ 28) 100614 100000)
      (siOfFrac (10 ^ 28) 100205 100000) (siOfFrac (10 ^ 28) 7 10000)
      (siOfFrac (10 ^ 28) 99769 100000)
      10 (10 ^ 28 / 2) (10 ^ 28) (131072 * 10 ^ 28) (1048576 * 10 ^ 28) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band9 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (1048576 : ℝ) 8388608,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 30 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 30) 1
      (siOfFrac (10 ^ 30) 100001 100000) (siOfFrac (10 ^ 30) 100614 100000)
      (siOfFrac (10 ^ 30) 100205 100000) (siOfFrac (10 ^ 30) 7 10000)
      (siOfFrac (10 ^ 30) 99769 100000)
      10 (10 ^ 30 / 2) (10 ^ 30) (1048576 * 10 ^ 30) (8388608 * 10 ^ 30) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band10 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (8388608 : ℝ) 67108864,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 32 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 32) 1
      (siOfFrac (10 ^ 32) 100001 100000) (siOfFrac (10 ^ 32) 100614 100000)
      (siOfFrac (10 ^ 32) 100205 100000) (siOfFrac (10 ^ 32) 7 10000)
      (siOfFrac (10 ^ 32) 99769 100000)
      10 (10 ^ 32 / 2) (10 ^ 32) (8388608 * 10 ^ 32) (67108864 * 10 ^ 32) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_band11 :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (67108864 : ℝ) 225000000,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 34 : ℕ) := by decide
  have hcert : checkOmegaAdaptive (10 ^ 34) 1
      (siOfFrac (10 ^ 34) 100001 100000) (siOfFrac (10 ^ 34) 100614 100000)
      (siOfFrac (10 ^ 34) 100205 100000) (siOfFrac (10 ^ 34) 7 10000)
      (siOfFrac (10 ^ 34) 99769 100000)
      10 (10 ^ 34 / 2) (10 ^ 34) (67108864 * 10 ^ 34) (225000000 * 10 ^ 34) = true := by
    decide +kernel
  have h := stechkin_omegaSq_high_band hS (by decide) (by decide) (by decide) hcert (by norm_num)
  intro b hb y hy
  exact h b hb y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

/-- Certified 2D non-positivity $\Omega_{\mathrm{sq}}(\beta, y) \le 0$ on
$[1/2, 1] \times [0.65, 225000000]$ for Stechkin's parameters. -/
theorem stechkin_omegaSq_high :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (65 / 100 : ℝ) 225000000,
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  intro b hb y hy
  by_cases h0 : y ≤ 1
  · exact stechkin_omegaSq_band0 b hb y ⟨hy.1, h0⟩
  · by_cases h1 : y ≤ 2
    · exact stechkin_omegaSq_band1 b hb y ⟨le_of_not_ge h0, h1⟩
    · by_cases h2 : y ≤ 4
      · exact stechkin_omegaSq_band2 b hb y ⟨le_of_not_ge h1, h2⟩
      · by_cases h3 : y ≤ 32
        · exact stechkin_omegaSq_band3 b hb y ⟨le_of_not_ge h2, h3⟩
        · by_cases h4 : y ≤ 256
          · exact stechkin_omegaSq_band4 b hb y ⟨le_of_not_ge h3, h4⟩
          · by_cases h5 : y ≤ 2048
            · exact stechkin_omegaSq_band5 b hb y ⟨le_of_not_ge h4, h5⟩
            · by_cases h6 : y ≤ 16384
              · exact stechkin_omegaSq_band6 b hb y ⟨le_of_not_ge h5, h6⟩
              · by_cases h7 : y ≤ 131072
                · exact stechkin_omegaSq_band7 b hb y ⟨le_of_not_ge h6, h7⟩
                · by_cases h8 : y ≤ 1048576
                  · exact stechkin_omegaSq_band8 b hb y ⟨le_of_not_ge h7, h8⟩
                  · by_cases h9 : y ≤ 8388608
                    · exact stechkin_omegaSq_band9 b hb y ⟨le_of_not_ge h8, h9⟩
                    · by_cases h10 : y ≤ 67108864
                      · exact stechkin_omegaSq_band10 b hb y ⟨le_of_not_ge h9, h10⟩
                      · exact stechkin_omegaSq_band11 b hb y ⟨le_of_not_ge h10, hy.2⟩

end Papers.arxiv_2610_16010
