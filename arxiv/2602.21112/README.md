# Potential Relation Between the Riemann Zeta Function and the Polynomial Function $F$ (`arXiv:2602.21112`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *Potential Relation Between the Riemann Zeta Function and the Polynomial Function $F$ of the Generalized Erdős--Straus Conjecture, Subject to its Analytic Continuation* by Philemon Urbain Mballa (`arXiv:2602.21112`, submitted 2026-02-24).

## Formalization Notes

The following discrepancies and boundary conditions were identified while formalizing `main.tex` (`arXiv:2602.21112`, submitted 2026-02-24).

### 1. Discrete Equivalence Converse in Section 1

- **Source location**: `main.tex`, Section 1 (lines 63–66).
- **Note**: Section 1 states an unconditional equivalence between a positive integer Egyptian fraction decomposition $\frac{k}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ and the existence of positive integers $x, t \in \mathbb{N}^*$ such that $F_{x,t}^{(k)}(n) = m^2$ for some $m \in \mathbb{N}$ (together with $n < kx$ for positive roots). While the implication from $F_{x,t}^{(k)}(n) = m^2$ (with $x, t > 0$ and $n < kx$) to $\frac{k}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}$ holds unconditionally (`hasThreeTermEgyptianRep_of_intQuadRep`), the converse requires the additional divisibility condition $(2(kx - n)) \mid (y + z)$ so that $t = \frac{y + z}{2(kx - n)}$ is an integer (`hasIntQuadRep_iff_exists_even_ratio`).
- **Counterexample & Sharp Formulation**: At $(k, n) = (5, 2)$, the decomposition $\frac{5}{2} = \frac{1}{1} + \frac{1}{1} + \frac{1}{2}$ holds in positive integers, yet $F_{x,t}^{(5)}(2) \neq m^2$ for every choice of $x, t \in \mathbb{N}^*$ and $m \in \mathbb{N}$ (`quadParam_five_two_ne_sq`, `hasThreeTermEgyptianRep_five_two_and_not_hasIntQuadRep` in `QuadParam.lean`). In addition, omitting $n < kx$ allows negative roots $y = -12, z = -4$ at $(k, n, x, t, m) = (4, 6, 1, 4, 4)$ (`quadParam_four_one_four_six_neg_roots`). The sharp threshold bridge to Sierpiński's conjecture (`sierpinskiConjecture_of_threshold_hasIntQuadRep`) therefore handles small values such as $n = 2$ separately.

### 2. Discriminant in $t$ and Root Positivity in Section 2

- **Source location**: `main.tex`, Section 2 (lines 128 and 134–139).
- **Note**:
  1. Line 128 remarks that setting $m_s(n) = 0$ yields a positive discriminant in $t$ and a double root $t$ for any chosen $x > 0$. When $kx = n^s$, the quadratic coefficient $(kx - n^s)^2$ in $t$ vanishes identically, so $F_{x,t}^{(k)}(n^s) = -2n^s x t < 0$ for all $t > 0$ and no real solution exists (`quadParam_neg_of_mul_eq_rpow`, `not_isRealPerfectSquare_two_half` at $(k, n, s, x) = (2, 1, 2, 1/2)$ in `RealSeries.lean`). When $kx \neq n^s$, the equation $F_{x,t}^{(k)}(n^s) = 0$ has two distinct roots $t = 0$ and $t = \frac{2n^s x}{(kx - n^s)^2}$ (`quadParam_eq_zero_t_roots_distinct`); the double root occurs in the quadratic equation $V^2 - 2t(kx - n^s)V + 2n^s x t = 0$ in $V$ (`quadParam_eq_zero_iff_roots_eq`).
  2. Lemma 1 (lines 134–139) establishes the reciprocal identity $\frac{k}{n^s} = \frac{1}{x} + \frac{1}{y_s(n)} + \frac{1}{z_s(n)}$ whenever $F_{x,t}^{(k)}(n^s) = m_s(n)^2$ with $x, t > 0$ (`real_inv_decomp_of_quadParam`), while strict positivity $y_s(n), z_s(n) > 0$ additionally requires $n^s < kx$ (`real_quadRoot_pos_of_quadParam`).

### 3. Gamma Pole Exclusions in the Symmetric Functional Equation of Section 5

- **Source location**: `main.tex`, Section 5 (Remark 1, line 213).
- **Note**: The symmetric functional equation $\pi^{-s/2}\Gamma(s/2)G_k(s) = k\,\pi^{-(1-s)/2}\Gamma((1-s)/2)\zeta(1-s)$ requires excluding the poles of $\Gamma(s/2)$ at $s \in \{-2, -4, -6, \dots\}$ and the poles of $\Gamma((1-s)/2)$ at $s \in \{1, 3, 5, \dots\}$ (`analytic_continuation_symmetric_functional_eq` in `AnalyticContinuation.lean`).

## Source & Attribution

- **Title**: *Potential Relation Between the Riemann Zeta Function and the Polynomial Function $F$ of the Generalized Erdős--Straus Conjecture, Subject to its Analytic Continuation*
- **Author(s)**: Philemon Urbain Mballa
- **Copyright**: Copyright © 2026 Philemon Urbain Mballa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21112 (`arXiv:2602.21112v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and remarks across Sections 1–6 of `main.tex` (`arXiv:2602.21112`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms:

- **Unconditional Sections 1–3**: The quadratic parametrization $F_{x,t}^{(k)}(u) = t^2(kx - u)^2 - 2uxt$, its Viète quadratic polynomial, discrete integer Egyptian fraction representability, the admissible domain $\mathcal{D}_{x,t}^{(k)}$, the real-variable $n^s$ reciprocal decomposition, explicit double-root and distinct-root canonical real families, and the series identity $G_k(s) = k\,\zeta(s)$ for $s > 1$ (and $\mathrm{Re}(s) > 1$) are proved unconditionally.
- **Conditional Sections 4–5**: Following the source preprint, the meromorphic/analytic continuation results for $G_k(s)$ to $\mathbb{C} \setminus \{1\}$ are formalized as conditional theorems assuming an analytic continuation $\tilde{G}_k$ on $\mathbb{C} \setminus \{1\}$ that agrees with $G_k$ on $\mathrm{Re}(s) > 1$ or on the real ray $(1, \infty)$, together with explicit entire nowhere-vanishing and meromorphic parameter families.

## Module Structure & Source Correspondence

| Module | Source Section (`main.tex`) | Mathematical Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2602_21112.lean`](Papers/arxiv_2602_21112/) | Sections 1–6 | Top-level umbrella re-exporting all paper modules |
| [`QuadParam.lean`](Papers/arxiv_2602_21112/QuadParam.lean) | Section 1 & Section 5 | Quadratic parameter $F_{x,t}^{(k)}(u)$, root formulas $y, z$, Viète polynomial $V^2 - 2t(kx - u)V + 2uxt$, general field decomposition, discrete representability `HasIntQuadRep` and divisibility characterization $(2(kx - n)) \mid (y + z)$, bridges to the Erdős–Straus, Sierpiński, and Schinzel conjectures, admissible domain $\mathcal{D}_{x,t}^{(k)}$ properties, and Section 1 counterexamples |
| [`RealSeries.lean`](Papers/arxiv_2602_21112/RealSeries.lean) | Section 2 & Section 3 | Real perfect squares (`Definition 1`), real reciprocal decomposition (`Lemma 1`), positivity under $n^s < kx$, existence of positive real solutions for $kx \neq n^s$ and boundary obstruction at $kx = n^s$, double-root and distinct-root canonical real families, series $G_k(s)$ (`Definition 2`), and $G_k(s) = k\,\zeta(s)$ for $s > 1$ (`Theorem 1`) and $\mathrm{Re}(s) > 1$ |
| [`AnalyticContinuation.lean`](Papers/arxiv_2602_21112/AnalyticContinuation.lean) | Sections 4, 5 & 6 | Holomorphy and meromorphy inheritance through $F_{x,t}^{(k)}(n^s)$ and $y_s(n), z_s(n)$, meromorphic constant-$x$ double-root family, divergence of individual ungrouped series $\sum 1/x_0$, entire nowhere-vanishing extensions of the canonical families (`complexDecompSeries_canon_eq`, `complexDecompSeries_distinct_eq`), conditional continuation uniqueness $\tilde{G}_k(s) = k\,\zeta(s)$ on $\mathbb{C} \setminus \{1\}$ (`Corollary 1`), non-vacuity witness (`analytic_continuation_nonvacuity_witness`), simple pole with residue $k$ at $s = 1$ (`Remark 1`), asymmetric and symmetric functional equations (`Remark 1`), zero coincidence with $\zeta(s)$, equivalence with `RiemannHypothesis`, and critical-strip reflection symmetry |
