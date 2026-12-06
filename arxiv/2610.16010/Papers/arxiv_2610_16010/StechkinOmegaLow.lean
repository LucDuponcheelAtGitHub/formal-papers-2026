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

public import Papers.arxiv_2610_16010.IntervalSoundnessOmega

/-!
# Stechkin 2D Weight Certification — Low Height Band (§6.3)

This module certifies non-positivity of the squared-height symmetrised weight
$\Omega_{\mathrm{sq}}(\beta, y) \le 0$ for Stechkin's parameters
$\boldsymbol{\sigma} = (1.00001, 1.00614, 1.00205)$, $h = 0.00070$, $\eta = 0.99769$
on $[1/2, 1] \times [0.3364, 0.65]$ (covering $\gamma \in [0.58, \sqrt{0.65}]$),
using seven kernel-verified adaptive 2D interval-arithmetic sub-boxes
(`decide +kernel`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16010.stechkin_omegaSq_low`: certified non-positivity
  of `omegaWeightSq` on $[1/2, 1] \times [0.3364, 0.65]$.

## Source correspondence

Source: `arXiv:2610.16010v5` (`Trudgian_Zuniga-Alterman_v5.tex`), §6.3
(Stechkin's trick parameter tuple and proof of Theorem 1.1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_16010

private lemma stechkin_omegaSq_low_box {fuel : ℕ} {b₀ b₁ y₀ y₁ : ℤ}
    (hb : b₀ ≤ b₁) (hy₀ : 0 < y₀) (hy : y₀ ≤ y₁)
    (hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000) fuel b₀ b₁ y₀ y₁ = true) :
    ∀ b ∈ Set.Icc ((b₀ : ℝ) / (10 ^ 18 : ℕ)) ((b₁ : ℝ) / (10 ^ 18 : ℕ)),
      ∀ y ∈ Set.Icc ((y₀ : ℝ) / (10 ^ 18 : ℕ)) ((y₁ : ℝ) / (10 ^ 18 : ℕ)),
        omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
          b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hS : 0 < (10 ^ 18 : ℕ) := by decide
  exact omegaWeightSq_nonpos_of_adaptive_cert
    (σ := (100001 / 100000, 100614 / 100000, 100205 / 100000))
    (h := 7 / 10000) (η := 99769 / 100000) hS
    (by simpa using mem_siOfFrac hS (p := 100001) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 100614) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 100205) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 7) (q := 10000) (by decide))
    (by norm_num)
    (by simpa using mem_siOfFrac hS (p := 99769) (q := 100000) (by decide))
    hb hy₀ hy hcert

private lemma stechkin_omegaSq_sub1a :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) (52 / 100), ∀ y ∈ Set.Icc (3364 / 10000 : ℝ) (48 / 100),
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000) 12
      (5000 * 10 ^ 14) (5200 * 10 ^ 14) (3364 * 10 ^ 14) (4800 * 10 ^ 14) = true := by
    decide +kernel
  have h := stechkin_omegaSq_low_box (by decide) (by decide) (by decide) hcert
  intro b hb y hy
  exact h b ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
    y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_sub1b :
    ∀ b ∈ Set.Icc (52 / 100 : ℝ) (99 / 100), ∀ y ∈ Set.Icc (3364 / 10000 : ℝ) (48 / 100),
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000) 12
      (5200 * 10 ^ 14) (9900 * 10 ^ 14) (3364 * 10 ^ 14) (4800 * 10 ^ 14) = true := by
    decide +kernel
  have h := stechkin_omegaSq_low_box (by decide) (by decide) (by decide) hcert
  intro b hb y hy
  exact h b ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
    y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_sub1c :
    ∀ b ∈ Set.Icc (99 / 100 : ℝ) 1, ∀ y ∈ Set.Icc (3364 / 10000 : ℝ) (48 / 100),
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000) 12
      (9900 * 10 ^ 14) (10000 * 10 ^ 14) (3364 * 10 ^ 14) (4800 * 10 ^ 14) = true := by
    decide +kernel
  have h := stechkin_omegaSq_low_box (by decide) (by decide) (by decide) hcert
  intro b hb y hy
  exact h b ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
    y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_sub2a :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) (99 / 100), ∀ y ∈ Set.Icc (48 / 100 : ℝ) (65 / 100),
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000) 10
      (5000 * 10 ^ 14) (9900 * 10 ^ 14) (4800 * 10 ^ 14) (6500 * 10 ^ 14) = true := by
    decide +kernel
  have h := stechkin_omegaSq_low_box (by decide) (by decide) (by decide) hcert
  intro b hb y hy
  exact h b ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
    y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_sub2b :
    ∀ b ∈ Set.Icc (99 / 100 : ℝ) 1, ∀ y ∈ Set.Icc (48 / 100 : ℝ) (525 / 1000),
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000) 12
      (9900 * 10 ^ 14) (10000 * 10 ^ 14) (4800 * 10 ^ 14) (5250 * 10 ^ 14) = true := by
    decide +kernel
  have h := stechkin_omegaSq_low_box (by decide) (by decide) (by decide) hcert
  intro b hb y hy
  exact h b ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
    y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_sub2c :
    ∀ b ∈ Set.Icc (99 / 100 : ℝ) 1, ∀ y ∈ Set.Icc (525 / 1000 : ℝ) (535 / 1000),
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000) 12
      (9900 * 10 ^ 14) (10000 * 10 ^ 14) (5250 * 10 ^ 14) (5350 * 10 ^ 14) = true := by
    decide +kernel
  have h := stechkin_omegaSq_low_box (by decide) (by decide) (by decide) hcert
  intro b hb y hy
  exact h b ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
    y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private lemma stechkin_omegaSq_sub2d :
    ∀ b ∈ Set.Icc (99 / 100 : ℝ) 1, ∀ y ∈ Set.Icc (535 / 1000 : ℝ) (65 / 100),
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  have hcert : checkOmegaAdaptive (10 ^ 18) 2
      (siOfFrac (10 ^ 18) 100001 100000) (siOfFrac (10 ^ 18) 100614 100000)
      (siOfFrac (10 ^ 18) 100205 100000) (siOfFrac (10 ^ 18) 7 10000)
      (siOfFrac (10 ^ 18) 99769 100000) 12
      (9900 * 10 ^ 14) (10000 * 10 ^ 14) (5350 * 10 ^ 14) (6500 * 10 ^ 14) = true := by
    decide +kernel
  have h := stechkin_omegaSq_low_box (by decide) (by decide) (by decide) hcert
  intro b hb y hy
  exact h b ⟨by norm_num; linarith [hb.1], by norm_num; linarith [hb.2]⟩
    y ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

/-- Certified 2D non-positivity $\Omega_{\mathrm{sq}}(\beta, y) \le 0$ on
$[1/2, 1] \times [0.3364, 0.65]$ for Stechkin's parameters. -/
theorem stechkin_omegaSq_low :
    ∀ b ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (3364 / 10000 : ℝ) (65 / 100),
      omegaWeightSq (100001 / 100000, 100614 / 100000, 100205 / 100000)
        b y (7 / 10000) (99769 / 100000) ≤ 0 := by
  intro b hb y hy
  by_cases hy1 : y ≤ 48 / 100
  · by_cases hb1 : b ≤ 52 / 100
    · exact stechkin_omegaSq_sub1a b ⟨hb.1, hb1⟩ y ⟨hy.1, hy1⟩
    · by_cases hb2 : b ≤ 99 / 100
      · exact stechkin_omegaSq_sub1b b ⟨le_of_not_ge hb1, hb2⟩ y ⟨hy.1, hy1⟩
      · exact stechkin_omegaSq_sub1c b ⟨le_of_not_ge hb2, hb.2⟩ y ⟨hy.1, hy1⟩
  · by_cases hb2 : b ≤ 99 / 100
    · exact stechkin_omegaSq_sub2a b ⟨hb.1, hb2⟩ y ⟨le_of_not_ge hy1, hy.2⟩
    · by_cases hy2 : y ≤ 525 / 1000
      · exact stechkin_omegaSq_sub2b b ⟨le_of_not_ge hb2, hb.2⟩ y ⟨le_of_not_ge hy1, hy2⟩
      · by_cases hy3 : y ≤ 535 / 1000
        · exact stechkin_omegaSq_sub2c b ⟨le_of_not_ge hb2, hb.2⟩ y ⟨le_of_not_ge hy2, hy3⟩
        · exact stechkin_omegaSq_sub2d b ⟨le_of_not_ge hb2, hb.2⟩ y ⟨le_of_not_ge hy3, hy.2⟩

end Papers.arxiv_2610_16010
