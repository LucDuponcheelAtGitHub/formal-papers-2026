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

public import Papers.arxiv_2610_16010.PrimeKernelCalculus

import Papers.arxiv_2610_16010.IntervalSoundnessDeltaPrime

/-!
# Stechkin Truncated Prime Sum Certification — Upper Subrange (§6.3)

This module certifies non-negativity of the truncated prime sum
$S_{20}(t) \ge 0$ for Stechkin's parameters
$\boldsymbol{\sigma} = (1.00001, 1.00614, 1.00205)$, $h = 0.00070$, $\eta = 0.99769$
on the upper subinterval $t \in [1.8, 3.198]$, using kernel-verified adaptive
Taylor interval arithmetic (`decide +kernel`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16010.stechkin_partialPrimeSum_nonneg_high`: certified
  non-negativity of $S_{20}(t)$ on $[1.8, 3.198]$.

## Source correspondence

Source: `arXiv:2610.16010v5` (`Trudgian_Zuniga-Alterman_v5.tex`), §6.3
(Stechkin's trick parameter tuple and proof of Theorem 1.1).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_16010

/-- Certified non-negativity $S_{20}(t) \ge 0$ on $[1.8, 3.198]$ for Stechkin's parameters. -/
theorem stechkin_partialPrimeSum_nonneg_high :
    ∀ t ∈ Set.Icc (18 / 10 : ℝ) (3198 / 1000),
      0 ≤ partialPrimeSum (100001 / 100000, 100614 / 100000, 100205 / 100000)
        (7 / 10000) (99769 / 100000) 20 t := by
  have hS : 0 < (10 ^ 16 : ℕ) := by decide
  have hcert : checkPartialPrimeSumAdaptiveTaylor (10 ^ 16)
      (siOfFrac (10 ^ 16) 100001 100000) (siOfFrac (10 ^ 16) 100614 100000)
      (siOfFrac (10 ^ 16) 100205 100000) (siOfFrac (10 ^ 16) 7 10000)
      (siOfFrac (10 ^ 16) 99769 100000) 20 8
      (1800 * 10 ^ 13) (3198 * 10 ^ 13) = true := by
    decide +kernel
  have h := partialPrimeSum_nonneg_of_adaptive_taylor_cert
    (σ := (100001 / 100000, 100614 / 100000, 100205 / 100000)) hS
    (by simpa using mem_siOfFrac hS (p := 100001) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 100614) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 100205) (q := 100000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 7) (q := 10000) (by decide))
    (by simpa using mem_siOfFrac hS (p := 99769) (q := 100000) (by decide))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) hcert
  intro t ht
  exact h t ⟨by norm_num; linarith [ht.1], by norm_num; linarith [ht.2]⟩

end Papers.arxiv_2610_16010
