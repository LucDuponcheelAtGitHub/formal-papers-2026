# Formalization of `arXiv:2609.06309`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Abraham Lobsenz, *Density one for lattice point visibility along polynomials with at least two distinct roots* (`arXiv:2609.06309`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record source-statement discrepancies identified while formalizing Abraham Lobsenz, *Density one for lattice point visibility along polynomials with at least two distinct roots* (`arXiv:2609.06309`, compiled source `main_XIV.tex`), together with Lean 4 counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Euler product formula in Remark 2 (Sharpness) (`main_XIV.tex:114–125`)

#### Source statement

In Section 1, Remark 2 (Sharpness) (`main_XIV.tex`, lines 118–123) writes every nonconstant integer polynomial with a single complex root in the form $c(ux + v)^d$ with $c \in \mathbb{Z} \setminus \{0\}$, $u, d \in \mathbb{Z}_{>0}$, $v \in \mathbb{Z}$, and $\gcd(u, v) = 1$, and cites `[LP, §1, equation (7)]` for the formula

$$D\bigl(c(ux+v)^d\bigr) = \prod_{\substack{p\text{ prime}\\ p \nmid u}} \left(1 - \frac{1}{p^{d+1}}\right) < 1.$$

#### Discrepancy and mathematical cause

1. **Counterexample at $u = 3$ ($F(x) = 3x + 1$):** For $c = 1$, $u = 3$, $v = 1$, and $d = 1$, all standing hypotheses of Remark 2 (Sharpness) hold, yet the literal Euler product equality fails. Specifically, for every integer $a \ge 2$ and $h \ge 1$, the point $(a, h)$ is visible along $3x + 1$ if and only if $\gcd(3a + 1, h) \le 2$ (`Papers.arxiv_2609_06309.isVisible_three_mul_X_add_one_iff`): when $\gcd(3a + 1, h) = 2$, the only possible reduced ratio $r/s$ with $1 \le r < s$ and $s \mid 2$ is $r/s = 1/2$, and $2(3b + 1) = 3a + 1$ has no integer solutions modulo $3$. Consequently, pairs $(a, h)$ with $2 \parallel 3a + 1$ and $2 \parallel h$ remain visible rather than blocked, so the $p = 2$ local exclusion takes place modulo $4$ instead of modulo $2$:

   $$D(3x + 1) = \left(1 - \frac{1}{4^2}\right) \prod_{\substack{p \ge 5\text{ prime}}} \left(1 - \frac{1}{p^2}\right) = \frac{5}{4} \prod_{\substack{p\text{ prime}\\ p \nmid 3}} \left(1 - \frac{1}{p^2}\right) \ne \prod_{\substack{p\text{ prime}\\ p \nmid 3}} \left(1 - \frac{1}{p^2}\right).$$

2. **Validity for $u \in \{1, 2\}$ and preservation of the qualitative sharpness conclusion:** When $u \in \{1, 2\}$ and $\gcd(u, v) = 1$, every prime $p \nmid u$ satisfies $p > u$, so any prime $p \nmid u$ dividing both $ua + v$ and $h$ produces a smaller positive blocking point when $a$ is sufficiently large, and the quoted Euler product formula holds verbatim. Furthermore, for all $c \ne 0$, $u, d \ge 1$, and $v \in \mathbb{Z}$, the modulus $(u + 1)$ does produce a positive-density family of invisible pairs (without requiring primality of $u + 1$), so the strict inequality $D(F) < 1$ and the sharpness of Theorem 1—including in degree one—hold unconditionally without invoking the Euler product formula.

#### Lean 4 formalization and verification

All claims above are proved in `Papers/arxiv_2609_06309/Sharpness.lean` and `Papers/arxiv_2609_06309/SharpnessLinear.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Standing-hypothesis non-vacuity check:** `Papers.arxiv_2609_06309.sharpness_counterexample_hypotheses` verifies that `c = 1, u = 3, v = 1, d = 1` gives a degree-one polynomial `3 * X + 1` with `gcd(3, 1) = 1` and exactly one complex root.
* **Exact visibility characterization and density for `3 X + 1`:** `Papers.arxiv_2609_06309.isVisible_three_mul_X_add_one_iff` and `Papers.arxiv_2609_06309.hasVisibilityDensity_three_mul_X_add_one`.
* **Counterexample refutations:** `Papers.arxiv_2609_06309.not_hasVisibilityDensity_three_mul_X_add_one_eulerProduct` (`¬ HasVisibilityDensity (C 1 * (C 3 * X + C 1) ^ 1) (∏' p, eulerFactor 3 1 p)`) and `Papers.arxiv_2609_06309.visibilityDensity_three_mul_X_add_one_ne_eulerProduct`.
* **Adjusted formulations:**
  * `Papers.arxiv_2609_06309.hasVisibilityDensity_linear_pow_of_u_le_two`: proves the exact Euler product density formula for `c (u X + v)^d` when `u ∈ {1, 2}` and `Int.gcd u v = 1` (covering `X` via `hasVisibilityDensity_X`).
  * `Papers.arxiv_2609_06309.lt_one_of_hasVisibilityDensity_of_card_roots_le_one`, `Papers.arxiv_2609_06309.not_hasVisibilityDensity_one_of_card_roots_le_one`, and `Papers.arxiv_2609_06309.not_hasVisibilityDensity_one_of_natDegree_eq_one`: prove unconditionally that every integer polynomial with at most one distinct complex root (including every degree-one polynomial) fails to have visibility density `1`.

### 2. Minor formalization note

* **Explicit GCD cutoff bound (`main_XIV.tex:172–207, 322–323`):** Section "Formalization" notes that the author's original Lean development used a coarser GCD cutoff bound, whereas the paper proves Lemma 3 directly via large-prime and small-prime-power tail bounds. Here `Papers.arxiv_2609_06309.exists_gcdCutoff_bound` formalizes Lemma 3 as stated in `main_XIV.tex`.

## Source & Attribution

- **Title**: *Density one for lattice point visibility along polynomials with at least two distinct roots*
- **Author(s)**: Abraham Lobsenz
- **Copyright**: Copyright © 2026 Abraham Lobsenz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.06309 (`arXiv:2609.06309v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Statement Notes

* **Compiled source**: `main_XIV.tex` (`arXiv:2609.06309`, 0 figures).
* **Full paper formalization**: Formalizes every definition, construction, intermediate lemma, theorem, and sharpness remark in Sections 1–5 of the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical shared carriers (`ℤ[X]`, `ℝ[X]`, `ℂ[X]`, `ZMod p`, `ProbabilityTheory.HasAsymptoticDensity`, `Dynamics.upperNaturalDensity`, `Irrational`, `Metric.diam`).
* **Remark 2 (Sharpness) Euler product discrepancy (repaired with counterexample)**: The qualitative conclusion of Remark 2 (Sharpness) (`main_XIV.tex:114–125`)—that zero, constant, and single-root integer polynomials fail to have visibility density `1`, including in degree one—holds unconditionally (`not_hasVisibilityDensity_one_of_card_roots_le_one`, `not_hasVisibilityDensity_one_of_natDegree_eq_one`). However, the Euler product formula `D(c(ux+v)^d) = ∏_{p ∤ u} (1 - p^{-(d+1)})` cited at `main_XIV.tex:118–123` holds for `u ∈ {1, 2}` (`hasVisibilityDensity_linear_pow_of_u_le_two`) but fails for `u ≥ 3`, as refuted at `F = 3 X + 1` (`not_hasVisibilityDensity_three_mul_X_add_one_eulerProduct`), whose exact density is `(5 / 4) ∏_{p ∤ 3} (1 - p^{-2})` (`hasVisibilityDensity_three_mul_X_add_one`). See `## Formalization Notes`.

## Module Map

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_06309.lean` | Umbrella export of all formalization modules | Entire paper |
| `Papers/arxiv_2609_06309/Visibility.lean` | `IsVisible`, `IsInvisible`, `Blocks`, `visibleSet`, `invisibleSet`, `HasVisibilityDensity`, `visibilityDensity`, partition identities, `F ↦ -F` invariance, zero/constant densities, single-root factorization, `tprod_eulerFactor_lt_one` | Section 1 (Introduction, Equations (1)–(2), Remark 2) and Section 2 (`F ↦ -F`) |
| `Papers/arxiv_2609_06309/GcdCutoff.lean` | Record threshold `exists_record_threshold`, `gcdCutoff`, reduced-ratio reduction `finite_ratio_of_invisible`, large-prime bound `card_exists_large_prime_dvd_gcdCutoff_le`, GCD cutoff `exists_gcdCutoff_bound` | Section 2 (Arithmetic reduction, Equations (3)–(4)) and Section 3 (The GCD cutoff, Lemma 3, Equation (5)) |
| `Papers/arxiv_2609_06309/FixedRatioSparsity.lean` | `ratioSet`, asymptotic linear approximation `asymptotic_linear_approx`, irrational spacing case `hasAsymptoticDensity_ratioSet_zero_of_irrational`, rational diameter-contraction case, and `hasAsymptoticDensity_ratioSet_zero` | Section 4 (Fixed ratios are sparse, Lemma 4, Equation (6), Remark 5) |
| `Papers/arxiv_2609_06309/MainTheorem.lean` | Finite union `boundedGcdRatioSet` and main theorems `hasVisibilityDensity_one`, `visibilityDensity_eq_one`, `invisibleSet_card_div_sq_tendsto_zero`, `invisibleSet_card_isLittleO`, `hasVisibilityDensity_one_of_two_roots`, non-vacuity witness `hasVisibilityDensity_one_X_sq_sub_one` | Section 1 (Theorem 1) and Section 5 (Completion of the proof) |
| `Papers/arxiv_2609_06309/Sharpness.lean` | Constant scaling invariance, explicit blocking along `c(ux+v)^d`, unconditional sharpness `< 1` for `≤ 1` complex root and degree `1`, Euler product positivity, and 2D CRT prime-exclusion density criterion | Section 1, Remark 2 (Sharpness) (`main_XIV.tex:114–125`) |
| `Papers/arxiv_2609_06309/SharpnessLinear.lean` | Exact Euler product densities for `u ∈ {1, 2}` (`hasVisibilityDensity_linear_pow_of_u_le_two`, `hasVisibilityDensity_X`), exact visibility characterization and density `(5/4) ∏_{p ∤ 3} (1 - p^{-2})` for `3 X + 1`, counterexample `not_hasVisibilityDensity_three_mul_X_add_one_eulerProduct`, and non-vacuity check `sharpness_counterexample_hypotheses` | Section 1, Remark 2 (Sharpness) (`main_XIV.tex:114–125`) |

## Main Declarations

* `Papers.arxiv_2609_06309.hasVisibilityDensity_one` (Theorem 1): For every nonzero `F : ℤ[X]` with at least two distinct complex roots, `HasVisibilityDensity F 1`.
* `Papers.arxiv_2609_06309.visibilityDensity_eq_one`, `Papers.arxiv_2609_06309.invisibleSet_card_div_sq_tendsto_zero`, `Papers.arxiv_2609_06309.invisibleSet_card_isLittleO`, `Papers.arxiv_2609_06309.hasVisibilityDensity_one_of_two_roots`: Equivalent formulations of the main theorem (with non-vacuity check `hasVisibilityDensity_one_X_sq_sub_one`).
* `Papers.arxiv_2609_06309.exists_gcdCutoff_bound` (Lemma 3): Uniform tail density bound for `γ_F(a, h) > M`.
* `Papers.arxiv_2609_06309.hasAsymptoticDensity_ratioSet_zero` (Lemma 4): Natural density zero for `A_q(F)` for every `q ∈ (0, 1)` (with `hasAsymptoticDensity_ratioSet_zero_of_irrational` isolating the degree-`≥ 2` positive-leading-coefficient irrational case of Remark 5).
* `Papers.arxiv_2609_06309.not_hasVisibilityDensity_one_of_card_roots_le_one`, `Papers.arxiv_2609_06309.not_hasVisibilityDensity_one_of_natDegree_eq_one`: Unconditional sharpness of the two-root hypothesis.
* `Papers.arxiv_2609_06309.hasVisibilityDensity_linear_pow_of_u_le_two`, `Papers.arxiv_2609_06309.hasVisibilityDensity_three_mul_X_add_one`, `Papers.arxiv_2609_06309.not_hasVisibilityDensity_three_mul_X_add_one_eulerProduct`: Adjusted formulation and counterexample for the Euler product formula in Remark 2 (Sharpness).

## Related formalizations

- **Companion Lean formalization (Abraham Lobsenz)** ([https://github.com/abelobsenz/polynomial-visibility-lean](https://github.com/abelobsenz/polynomial-visibility-lean)) — Original Lean formalization referenced in arXiv:2609.06309; this Lean 4 package is an independent AI-generated formalization from the paper.
