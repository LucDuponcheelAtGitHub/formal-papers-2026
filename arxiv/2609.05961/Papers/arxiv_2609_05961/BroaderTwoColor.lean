module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed El Bachraoui, "A $q$-microscope for mock-theta denominator patterns", arXiv:2609.05961
(v1), https://arxiv.org/abs/2609.05961v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2609_05961.FiniteTheta

import Mathlib.Tactic.FieldSimp

/-!
# Broader Two-Color Sequences and Open Speculative Outlook (Section 7)

Formalization of Section 7 of Mohamed El Bachraoui,
*"A $q$-microscope for mock-theta denominator patterns"* (`arXiv:2609.05961v1`).

Section 7 introduces the three broader two-color families from Andrews--El Bachraoui:
$$\mathcal{C}_k(q) := \sum_{n \ge 0} q^{2n} \frac{(q; q^2)_n^2}{(-q^2; q^2)_n (-q^{2k}; q^2)_n},$$
$$\mathcal{G}_k(q) := \sum_{n \ge 0} q^{2n}
\frac{(q; q^2)_n (-q; q^2)_n}{(q^2; q^2)_n (-q^{2k}; q^2)_n},$$
$$\mathcal{H}_k(q) := \sum_{n \ge 0} q^{2n}
\frac{(q; q^2)_n (-q; q^2)_n}{(q^2; q^2)_n (q^{2k}; q^2)_n},$$
and states `Conjecture 1` as an open qualitative research problem asking
for microscopic congruences modulo $(a - q^n)(1 - a q^n)$ for natural $a$-extensions whose
$a = q^{\pm n}$ specializations are finite theta sums or short linear combinations thereof (without
proposing an explicit closed-form target).

Here we define the truncated $a = 1$ sums (`twoColorFamilyCTruncated`, `twoColorFamilyGTruncated`,
`twoColorFamilyHTruncated`), the natural $a$-extension `twoColorFamilyCAExtension` of
$\mathcal{C}_k(q)$ obtained by replacing $(q; q^2)_j^2$ with $(aq, q/a; q^2)_j$ together with its
$a = 1$ specialization, and the algebraic $k \to \infty$ comparison linking $\mathcal{C}_k(q)$ to
the $\phi$-denominator series $S(q, 1)$ (`twoColorFamilyC_term_mul_qPochhammer`).

## Main declarations

* `Papers.arxiv_2609_05961.twoColorFamilyCTruncated`,
  `Papers.arxiv_2609_05961.twoColorFamilyCAExtension`,
  `Papers.arxiv_2609_05961.twoColorFamilyGTruncated`,
  `Papers.arxiv_2609_05961.twoColorFamilyHTruncated`
* `Papers.arxiv_2609_05961.twoColorFamilyCAExtension_one`,
  `Papers.arxiv_2609_05961.twoColorFamilyC_term_mul_qPochhammer`

## Source correspondence

* `q_supercongruences_2color_mock_v3.tex`,
  `\label{conj:broader}`: `twoColorFamilyCTruncated`, `twoColorFamilyCAExtension`,
  `twoColorFamilyGTruncated`, `twoColorFamilyHTruncated`,
  `twoColorFamilyCAExtension_one`, `twoColorFamilyC_term_mul_qPochhammer`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05961

section BroaderTwoColor

variable {K : Type*} [Field K]

/-- Truncated partial sum of the broader two-color sequence
$\mathcal{C}_k(q) := \sum_{n \ge 0} q^{2n} \frac{(q; q^2)_n^2}{(-q^2; q^2)_n (-q^{2k}; q^2)_n}$
(`eq:Ck`). -/
def twoColorFamilyCTruncated (q : K) (m k : ℕ) : K :=
  ∑ j ∈ Finset.range (m + 1),
    q ^ (2 * j) * TauCeti.qPochhammer q (q ^ 2) j ^ 2 /
      (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) j *
        TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j)

/-- Unapplied definitional expansion of `twoColorFamilyCTruncated`. -/
theorem twoColorFamilyCTruncated_def (q : K) (m k : ℕ) :
    twoColorFamilyCTruncated q m k =
      ∑ j ∈ Finset.range (m + 1),
        q ^ (2 * j) * TauCeti.qPochhammer q (q ^ 2) j ^ 2 /
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) j *
            TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j) := by
  simp [twoColorFamilyCTruncated]

/-- Natural $a$-extension of the truncated $\mathcal{C}_k(q)$ sum (`conj:broader`), obtained by
replacing $(q; q^2)_j^2$ with $(aq, q/a; q^2)_j$. -/
def twoColorFamilyCAExtension (q a : K) (m k : ℕ) : K :=
  ∑ j ∈ Finset.range (m + 1),
    q ^ (2 * j) *
      (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
      (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) j *
        TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j)

/-- Unapplied definitional expansion of `twoColorFamilyCAExtension`. -/
theorem twoColorFamilyCAExtension_def (q a : K) (m k : ℕ) :
    twoColorFamilyCAExtension q a m k =
      ∑ j ∈ Finset.range (m + 1),
        q ^ (2 * j) *
          (TauCeti.qPochhammer (a * q) (q ^ 2) j * TauCeti.qPochhammer (q * a⁻¹) (q ^ 2) j) /
          (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) j *
            TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j) := by
  simp [twoColorFamilyCAExtension]

/-- Evaluating `twoColorFamilyCAExtension q 1 m k` recovers `twoColorFamilyCTruncated q m k`. -/
@[simp, grind =]
theorem twoColorFamilyCAExtension_one (q : K) (m k : ℕ) :
    twoColorFamilyCAExtension q 1 m k = twoColorFamilyCTruncated q m k := by
  rw [twoColorFamilyCAExtension_def, twoColorFamilyCTruncated_def]
  refine Finset.sum_congr rfl fun j _hj ↦ ?_
  rw [one_mul, inv_one, mul_one, ← sq (TauCeti.qPochhammer q (q ^ 2) j)]

/-- Truncated partial sum of the broader two-color sequence
$\mathcal{G}_k(q) := \sum_{n \ge 0} q^{2n}
\frac{(q; q^2)_n (-q; q^2)_n}{(q^2; q^2)_n (-q^{2k}; q^2)_n}$ (`eq:Gk`). -/
def twoColorFamilyGTruncated (q : K) (m k : ℕ) : K :=
  ∑ j ∈ Finset.range (m + 1),
    q ^ (2 * j) * (TauCeti.qPochhammer q (q ^ 2) j * TauCeti.qPochhammer (-q) (q ^ 2) j) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
        TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j)

/-- Unapplied definitional expansion of `twoColorFamilyGTruncated`. -/
theorem twoColorFamilyGTruncated_def (q : K) (m k : ℕ) :
    twoColorFamilyGTruncated q m k =
      ∑ j ∈ Finset.range (m + 1),
        q ^ (2 * j) * (TauCeti.qPochhammer q (q ^ 2) j * TauCeti.qPochhammer (-q) (q ^ 2) j) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j) := by
  simp [twoColorFamilyGTruncated]

/-- Truncated partial sum of the broader two-color sequence
$\mathcal{H}_k(q) := \sum_{n \ge 0} q^{2n}
\frac{(q; q^2)_n (-q; q^2)_n}{(q^2; q^2)_n (q^{2k}; q^2)_n}$ (`eq:Hk`). -/
def twoColorFamilyHTruncated (q : K) (m k : ℕ) : K :=
  ∑ j ∈ Finset.range (m + 1),
    q ^ (2 * j) * (TauCeti.qPochhammer q (q ^ 2) j * TauCeti.qPochhammer (-q) (q ^ 2) j) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
        TauCeti.qPochhammer (q ^ (2 * k)) (q ^ 2) j)

/-- Unapplied definitional expansion of `twoColorFamilyHTruncated`. -/
theorem twoColorFamilyHTruncated_def (q : K) (m k : ℕ) :
    twoColorFamilyHTruncated q m k =
      ∑ j ∈ Finset.range (m + 1),
        q ^ (2 * j) * (TauCeti.qPochhammer q (q ^ 2) j * TauCeti.qPochhammer (-q) (q ^ 2) j) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ (2 * k)) (q ^ 2) j) := by
  simp [twoColorFamilyHTruncated]

/-- Termwise $k \to \infty$ comparison between $\mathcal{C}_k(q)$ (`eq:Ck`) and the
$\phi$-denominator series $S(q)$ (`eq:S`): multiplying the `j`-th summand of
$\mathcal{C}_k(q)$ by $q (-q^{2k}; q^2)_j$ recovers the `j`-th summand of $S(q, 1)$ whenever
$(-q^{2k}; q^2)_j \ne 0$. -/
theorem twoColorFamilyC_term_mul_qPochhammer (q : K) (j k : ℕ)
    (hkDen : TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j ≠ 0) :
    (q * TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j) *
      (q ^ (2 * j) * TauCeti.qPochhammer q (q ^ 2) j ^ 2 /
        (TauCeti.qPochhammer (-(q ^ 2)) (q ^ 2) j *
          TauCeti.qPochhammer (-(q ^ (2 * k))) (q ^ 2) j)) =
      phiTruncatedTerm q 1 j := by
  rw [phiTruncatedTerm_def, one_mul, inv_one, mul_one, ← sq (TauCeti.qPochhammer q (q ^ 2) j),
    pow_succ q (2 * j)]
  field_simp [hkDen]

end BroaderTwoColor

end Papers.arxiv_2609_05961
