# Blaschke Products and Unwinding in Higher Dimensions (`arXiv:2603.07258`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Blaschke-nD.tex`
of Ronald R. Coifman and Jacques Peyrière, *Blaschke products and unwinding in higher dimensions*,
`arXiv:2603.07258`.

### 1. Sign factor in the 1D Blaschke quotient (Section 2, Remark, line 127)

- **Compiled statement**: For $d = 1$ and $P(z) = \prod_{j=1}^k (1 - \overline{a_j} z)$ with
  $|a_j| < 1$, line 127 writes
  $$\frac{P^*(z)}{P(z)} = \prod_{1 \le j \le k} \frac{a_j - z}{1 - \overline{a_j} z}.$$
- **Note**: By the definition $P^*(z) = z^k \overline{P}(z^{-1})$ (line 102), each factor
  contributes $z(1 - a_j z^{-1}) = z - a_j$ rather than $a_j - z$, so the exact identity differs by
  $(-1)^k$ (matching the paper's own formula (1) on line 60 and Section 5.1 on line 284).
  For example, when $k = 1$, $a_1 = 1/2$, and $z = 0$, $P^*(0)/P(0) = -1/2$ while
  $(a_1 - 0)/(1 - \overline{a_1} \cdot 0) = 1/2$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2603_07258.remark_d1_sign_counterexample`
    (`Papers/arxiv_2603_07258/BlaschkeProducts.lean`).
  - Amended theorem: `Papers.arxiv_2603_07258.admissiblePoly_one_normalized_blaschkeFun`
    (`Papers/arxiv_2603_07258/BlaschkeProducts.lean`), proving
    $P^*(z)/P(z) = \prod_{j=1}^k \frac{z - a_j}{1 - \overline{a_j} z}$ for normalized
    $P(z) = \prod_{j=1}^k (1 - \overline{a_j} z)$ with $0 < |a_j| < 1$.

### 2. Degree-$(1, \dots, 1)$ orthogonal complement for $d \ge 3$ (Section 4, lines 271–273)

- **Compiled statement**: Lines 271–273 state that when $\deg P = (1, 1, \dots, 1)$, the space
  $\mathsf{H}^2_2 \ominus B \mathsf{H}^2_2$ consists of functions of the form
  $(\sum_{j=1}^d f_j(z_j)) / P(z)$.
- **Note**: For $d = 2$ this is exact (and matches the subscript $\mathsf{H}^2_2$ in line
  272), since omitting one variable leaves a single variable. For $d \ge 3$, however, Lemma 1
  characterizes $f/P \in (B \mathsf{H}^2_d)^\perp$ by $\widehat{f}(m) = 0$ for all
  $m \succeq (1, \dots, 1)$, i.e., every nonzero Fourier coefficient of $f$ has at least one zero
  coordinate. Consequently $f$ is a sum $\sum_{j=1}^d f_j(\hat{z}_j)$ of functions depending on
  $d - 1$ variables (omitting $z_j$), which strictly contains sums of single-variable functions
  $\sum_{j=1}^d f_j(z_j)$. For instance, in $d = 3$ with
  $P(z_1, z_2, z_3) = (2 - z_1)(2 - z_2)(2 - z_3)$, the element $(z_1 z_2)/P$ lies in
  $\mathsf{H}^2_3 \ominus B \mathsf{H}^2_3$ but cannot be written as $(\sum_{j=1}^3 f_j(z_j))/P$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2603_07258.deg_one_single_var_sum_counterexample_d3`
    (`Papers/arxiv_2603_07258/MalmquistTakenaka.lean`).
  - Repaired characterizations:
    `Papers.arxiv_2603_07258.mem_orthogonal_blaschkeSubspace_deg_one_d2_iff`
    (exact $d = 2$ single-variable form) and
    `Papers.arxiv_2603_07258.mem_orthogonal_blaschkeSubspace_of_multiDeg_one_iff`
    (general-$d$ $(d-1)$-variable form) in `Papers/arxiv_2603_07258/MalmquistTakenaka.lean`.

### 3. Two-dimensional Möbius tensor-product projection formulas (Section 5.1.1, lines 304–315)

- **Compiled statement**: For $B(z_1, z_2) = \frac{z_1 - a_1}{1 - \overline{a_1} z_1}
  \frac{z_2 - a_2}{1 - \overline{a_2} z_2}$, line 306 writes the projection onto $B \mathsf{H}^2_2$ as
  $$\frac{1 - |a_2|^2}{1 - \overline{a_2} z_2}\left(f(z_1, a_2) - \frac{1 - |a_1|^2}{1 - \overline{a_1} z_1} f(a_1, a_2)\right),$$
  and lines 312–314 write the projection onto $\mathsf{H}^2_2 \ominus B \mathsf{H}^2_2$ as
  $$\frac{1 - |a_2|^2}{1 - \overline{a_2} z_2} f(z_1, a_2) + \frac{(1 - |a_1|)^2(1 - |a_2|)^2}{(1 - \overline{a_1} z_1)(1 - \overline{a_1} z_1)} f(a_1, a_2) + \frac{1 - |a_1|^2}{1 - \overline{a_1} z_1} f(a_1, z_2).$$
- **Note**: Letting $Q_j$ denote the orthogonal projection onto
  $\mathsf{H}^2_2 \ominus B_{a_j} \mathsf{H}^2_2$ ($j = 1, 2$), the two projections commute, so the
  projection onto $B \mathsf{H}^2_2$ is $(I - Q_1)(I - Q_2) = I - Q_1 - Q_2 + Q_1 Q_2$ (whereas line
  306 evaluates $Q_2(I - Q_1)$) and the projection onto $\mathsf{H}^2_2 \ominus B \mathsf{H}^2_2$ is
  $Q_1 + Q_2 - Q_1 Q_2$, i.e.,
  $$\frac{1 - |a_1|^2}{1 - \overline{a_1} z_1} f(a_1, z_2) + \frac{1 - |a_2|^2}{1 - \overline{a_2} z_2} f(z_1, a_2) - \frac{(1 - |a_1|^2)(1 - |a_2|^2)}{(1 - \overline{a_1} z_1)(1 - \overline{a_2} z_2)} f(a_1, a_2)$$
  (which also agrees with the general-$d$ inclusion-exclusion formula in Section 5.1.2, line 325).
  Line 313 has three typographical slips: a $+$ sign instead of $-$, $(1 - |a_j|)^2$ instead of
  $(1 - |a_j|^2)$, and a repeated denominator factor $(1 - \overline{a_1} z_1)(1 - \overline{a_1} z_1)$
  instead of $(1 - \overline{a_1} z_1)(1 - \overline{a_2} z_2)$. Both literal formulas fail on
  $a_1 = a_2 = 1/2$, $f = 1$, $z = (0, 0)$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2603_07258.counterexample_twoD_proj_blaschkeSubspace_literal`
    and `Papers.arxiv_2603_07258.counterexample_twoD_proj_orthogonal_literal`
    (`Papers/arxiv_2603_07258/OrthogonalProjections.lean`).
  - Amended theorems:
    `Papers.arxiv_2603_07258.evalPolydisk_starProjection_tensorMobiusSubspace_two`,
    `Papers.arxiv_2603_07258.evalPolydisk_starProjection_tensorMobiusSubspace_orthogonal_two`,
    and the general-$d$ formula
    `Papers.arxiv_2603_07258.evalPolydisk_starProjection_tensorMobiusSubspace_orthogonal`
    (`Papers/arxiv_2603_07258/OrthogonalProjections.lean`).

### 4. Adaptive unwinding recursion and compactness topology (Section 6.2, lines 441 and 444)

- **Compiled statement**: In the adaptive unwinding procedure on a compact subset
  $\mathscr{K} \subset \mathscr{P}_d$, line 441 selects
  $P_n := \operatorname{argmin}\{\|\mathrm{proj}(f_n, (P^*/P)\mathsf{H}^2_d)\| : P \in \mathscr{K}\}$,
  line 442 sets $U_n = \mathrm{proj}(f_n, ((P_n^*/P_n)\mathsf{H}^2_d)^\perp)$, and line 444 updates
  $f_{n+1} = f_n - U_n$ before concluding $f = \sum_{n \ge 0} U_n B_n$ (line 456).
- **Discrepancies**:
  1. **Missing division in line 444**: Unlike Section 6.1 (line 417), line 444 omits division by
     $P_n^*/P_n$. Without dividing, $f_1 = f_0 - U_0 \in (P_0^*/P_0)\mathsf{H}^2_d$ is already
     orthogonal to $((P_0^*/P_0)\mathsf{H}^2_d)^\perp$; for a singleton
     $\mathscr{K} = \{1 - \frac{1}{2} z\}$ and $f = 1$ in $d = 1$, this yields $U_n = 0$ for all
     $n \ge 1$, so $\sum_{n \ge 0} U_n B_n = U_0 \ne f$. With the corrected update
     $f_{n+1} = (f_n - U_n)/(P_n^*/P_n)$ (matching Section 6.1), the proof gives pairwise
     orthogonality and $f = \sum_{n \ge 0} U_n B_n$ in $\mathsf{H}^2_d$.
  2. **Topology on $\mathscr{P}_d$ for compactness in line 441**: The reciprocal map $P \mapsto P^*$
     depends on the multidegree $\deg P$, which is discontinuous under coefficientwise convergence
     when a leading coefficient vanishes. Specifically, for $d = 1$ the sequence
     $P_n(z) = 1 + \frac{1}{2} z + \frac{1}{n+5} z^2 \in \mathscr{P}_1$ converges coefficientwise to
     $P_\infty(z) = 1 + \frac{1}{2} z \in \mathscr{P}_1$, making
     $\mathscr{K} = \{P_n : n \ge 0\} \cup \{P_\infty\}$ compact in the coefficient topology, yet
     for $f = 1$ we have $\|\mathrm{proj}(1, (P_n^*/P_n)\mathsf{H}^2_1)\| = |\alpha(P_n)| = \frac{1}{n+5} \to 0$
     while $\|\mathrm{proj}(1, (P_\infty^*/P_\infty)\mathsf{H}^2_1)\| = |\alpha(P_\infty)| = \frac{1}{2} > 0$,
     so no minimizer exists in $\mathscr{K}$. Equipping $\mathscr{P}_d$ with the
     multidegree-stratified topology (where $\deg P$ is locally constant, as when $\mathscr{K}$ is a
     compact subset of fixed-multidegree polynomials) makes $P \mapsto P^*/P$, $|\alpha(P)|$, and
     the projection norm continuous, ensuring that the `argmin` in line 441 (and the `argmax` in
     Section 6.3, line 467) always exists on any nonempty compact $\mathscr{K}$.
- **Formalization**:
  - Counterexamples: `Papers.arxiv_2603_07258.counterexample_adaptiveUnwinding_literal_update` and
    `Papers.arxiv_2603_07258.counterexample_adaptiveUnwinding_degree_drop`
    (`Papers/arxiv_2603_07258/Unwindings.lean`).
  - Amended theorems: `Papers.arxiv_2603_07258.exists_argmin_norm_starProjection` and
    `Papers.arxiv_2603_07258.adaptiveUnwinding_hasSum`
    (`Papers/arxiv_2603_07258/Unwindings.lean`).

### 5. Missing normalization factor $\nu(P_n)$ in the less-greedy series (Section 6.3, lines 472–478)

- **Compiled statement**: Line 468 defines $a_n = \langle f, \frac{\nu(P_n)}{P_n} B_n \rangle$, and
  line 472 writes the resulting series as $S = \sum_{n \ge 0} a_n \frac{B_n}{P_n}$, then remarks in
  lines 475–478 that in $d = 1$ with $\mathscr{K} = \{P\}$ and $\deg P = 1$ this orthogonal series
  represents $f$.
- **Note**: The orthonormal basis elements from Corollary 1 are $\frac{\nu(P_n)}{P_n} B_n$,
  so the orthogonal expansion with coefficients $a_n = \langle f, \frac{\nu(P_n)}{P_n} B_n \rangle$
  is $\sum_{n \ge 0} a_n \frac{\nu(P_n)}{P_n} B_n$. Omitting $\nu(P_n)$ in line 472 still produces a
  convergent series in $\mathsf{H}^2_d$ (since $\nu(P_n)^{-1}$ is bounded on compact $\mathscr{K}$),
  but when $d = 1$, $\mathscr{K} = \{P\}$ with $P(z) = 1 - \frac{1}{2} z$, and $f = 1$, the literal
  series converges to $\nu(P)^{-1} f = \frac{2}{\sqrt{3}} \cdot 1 \ne 1$, whereas the normalized
  series $\sum_{n \ge 0} a_n \frac{\nu(P)}{P} B^n$ converges unconditionally to $f$ for every
  $f \in \mathsf{H}^2_1$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2603_07258.counterexample_lessGreedy_literal_missing_nu`
    (`Papers/arxiv_2603_07258/Unwindings.lean`).
  - Amended theorems: `Papers.arxiv_2603_07258.lessGreedyNormalized_summable`,
    `Papers.arxiv_2603_07258.lessGreedyLiteral_summable`,
    `Papers.arxiv_2603_07258.lessGreedy_singleton_not_complete`, and
    `Papers.arxiv_2603_07258.lessGreedy_singleton_oneD_complete`
    (`Papers/arxiv_2603_07258/Unwindings.lean`).

## Source & Attribution

- **Title**: *Blaschke products and unwinding in higher dimensions*
- **Author(s)**: Ronald R. Coifman, Jacques Peyrière
- **Copyright**: Copyright © 2026 Ronald R. Coifman, Jacques Peyrière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.07258 (`arXiv:2603.07258v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, theorems, lemmas, corollaries, examples, and
unwinding expansions of Ronald R. Coifman and Jacques Peyrière, *Blaschke products and unwinding in
higher dimensions* (`arXiv:2603.07258`, source `Blaschke-nD.tex`).

All definitions and theorems live inside `namespace Papers.arxiv_2603_07258` and are proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Sections | Main formalized content |
| --- | --- | --- |
| `Papers/arxiv_2603_07258/Defs.lean` | §2 | Polydisk $\mathbb{D}^d$ and distinguished boundary $\mathbb{T}^d$, Hardy space $H^2_d$ (`HardyMultidisk.HardySpace (Fin d) ℂ`) and its isometric `L²(𝕋^d)` bridge, admissible polynomials $\mathscr{P}_d$ (`AdmissiblePoly d`), reciprocal polynomials $P^*$, Blaschke quotients $P^*/P$, and $\alpha(P)$, $\beta(P)$ with $|\alpha(P)| < 1$. |
| `Papers/arxiv_2603_07258/TorusOperators.lean` | §2–§3 | Boundary symbols on $\mathbb{T}^d$, bounded multiplication operators on $H^2_d$ for $P$, $P^{-1}$, and $P^*/P$, normalization $\nu(P) = \|P^{-1}\|^{-1}$, partial Blaschke products $B_n$, and decreasing shift-invariant subspaces $B_n H^2_d$. |
| `Papers/arxiv_2603_07258/BlaschkeProducts.lean` | §2 Remark, §3 | 1D factorization remark (`admissiblePoly_one_factorization`, `admissiblePoly_one_normalized_blaschkeFun`), Theorem 1 (`blaschkeProduct_converges_iff`, `normPartialBlaschke_tendsto_of_summable`, `tendstoLocallyUniformlyOn_zero_of_not_summable`), and Theorem 2 (`iInf_partialBlaschkeSubspace_eq_bot`, `eq_zero_of_forall_mem_partialBlaschkeSubspace`). |
| `Papers/arxiv_2603_07258/MalmquistTakenaka.lean` | §4 | Lemma 1 (`invPolyMulOp_mem_orthogonal_blaschkeSubspace_iff`), Corollary 1 (`orthonormal_malmquistTakenakaSystem`), infinite dimensionality of $B_n H^2_d \ominus B_{n+1} H^2_d$ and non-completeness of the Malmquist–Takenaka system for $d \ge 2$, and characterization of $H^2_d \ominus B H^2_d$ for multidegree $(1, \dots, 1)$. |
| `Papers/arxiv_2603_07258/ProjectionKernels.lean` | §5.2, §5.2.1 | Szegő kernel and orthogonal projection kernels onto $B H^2_d$ and $(B H^2_d)^\perp$ (`evalPolydisk_eq_integral_szegoKernel`, `evalPolydisk_starProjection_blaschkeSubspace`, `evalPolydisk_starProjection_blaschkeSubspace_orthogonal`), and the degree-$(1,1)$ generating-function example (`evalPolydisk_degOneOne_proj_exact`, `evalPolydisk_degOneOne_proj_maple`, `evalPolydisk_degOneOne_mul_proj_eq_phi1_add_phi2`). |
| `Papers/arxiv_2603_07258/MobiusProjections.lean` | §5.1 | 1D and single-coordinate Möbius shifts, 1-dimensionality of $H^2_1 \ominus B_a H^2_1$, orthonormal basis $\frac{\sqrt{1-|a|^2}}{1-\bar a z}$, and explicit projection formula (`evalPolydisk_orthProj_mobius`). |
| `Papers/arxiv_2603_07258/OrthogonalProjections.lean` | §5.1.1–§5.1.2 | Tensor products of 2 and $d$ Möbius functions via commuting projections and inclusion-exclusion (`starProjection_tensorMobiusSubspace_orthogonal`, `evalPolydisk_starProjection_tensorMobiusSubspace_orthogonal`). |
| `Papers/arxiv_2603_07258/FirstUnwinding.lean` | §6.1 | First unwinding expansion (`firstUnwinding_telescoping`, `firstUnwinding_pairwise_orthogonal`, `firstUnwinding_hasSum`), multidegree-stratified topology on $\mathscr{P}_d$, continuity of $\alpha$, $B$, $P^{-1}$, $\nu$, and projection norms, and divergence of $\sum (1 - |\alpha(P_n)|)$ on compact $K \subset \mathscr{P}_d$. |
| `Papers/arxiv_2603_07258/Unwindings.lean` | §6.2–§6.3 | Adaptive unwinding (`exists_argmin_norm_starProjection`, `adaptiveUnwinding_hasSum`) and less-greedy unwinding (`exists_argmax_lessGreedy`, `lessGreedyNormalized_summable`, `lessGreedyLiteral_summable`, `lessGreedy_singleton_not_complete`, `lessGreedy_singleton_oneD_complete`). |
| `Papers/arxiv_2603_07258.lean` | All | Top-level umbrella re-exporting all nine leaf modules. |

## Scope and Notes

- Every mathematical claim in Sections 2–6 of `Blaschke-nD.tex` is formalized under standard Lean
  axioms.
- Five small discrepancies in the compiled preprint source (a sign factor in the Section 2 1D
  remark, the $d \ge 3$ scope of the Section 4 multidegree-$(1,\dots,1)$ remark, algebraic typos in
  the Section 5.1.1 2D projection formulas, the missing division by $P_n^*/P_n$ and degree-drop
  compactness subtlety in Section 6.2, and the omitted $\nu(P_n)$ normalization factor in the
  Section 6.3 series) are documented with compiling counterexamples and proved repairs in
  `## Formalization Notes`.
- The paper's closing "Last remark" (informal historical comparison noting 1D inner–outer
  factorization and the Weiss–Weiss algorithm) is prose commentary with no new theorem statement.
