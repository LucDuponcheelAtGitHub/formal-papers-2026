# Formalization of `arXiv:2605.01637v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gorgi Pavlov's preprint *"The Banach-Butterfly Invariant:
Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions"* (`arXiv:2605.01637v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero external axioms.

## Formalization Notes

The notes below record four statement discrepancies observed in the compiled LaTeX source
`bbt_paper.tex` (`arXiv:2605.01637v1`), together with compiling
Lean counterexamples under all standing assumptions and their sharp amended theorems.

### 1. Fixed-Sum Maximizer of $\mu$ on $[0, 1]^n$ for $I > 1$

- **Source location**: Section 3.3, Theorem 3.8(ii) (`bbt_paper.tex:288`).
- **Source statement**: For fixed total influence $I = \sum_{\ell=1}^n x_\ell$ of an influence
  vector $\mathbf{x} = (\mathrm{Inf}_1(f), \dots, \mathrm{Inf}_n(f)) \in [0, 1]^n$, the paper states
  that $\mu$ is minimized at the uniform vector $(I/n, \dots, I/n)$ and *"maximized when influences
  are maximally concentrated on a single coordinate"*.
- **Note**: Because Boolean coordinate influences lie in $[0, 1]$, any single-coordinate-supported
  vector in $[0, 1]^n$ has sum at most $1$. Whenever $I \in (1, n]$ (for example, $2$-variable parity
  with $\mathbf{x} = (1, 1)$ and $I = 2$), no vector in $[0, 1]^n$ supported on a single coordinate
  exists with coordinate sum $I$.
- **Compiling counterexample & adjusted formulation (`Papers/arxiv_2605_01637/ContractionSchur.lean`)**:
  - `no_single_coord_unitCube_of_one_lt_sum` and `parity_fin2_unitCube_no_single_coord` exhibit
    two-variable parity (`walshChar Finset.univ` on `Fin 2 → Bool`) as a Boolean-valued function
    with $I(f) = 2 > 1$ for which no single-coordinate vector in $[0, 1]^2$ realizes sum $I(f)$.
  - `bbtVectorMu_le_singleCoordProfile` proves single-coordinate maximization on $[0, \infty)^n$
    (and hence on $[0, 1]^n$ for $I \le 1$), while `bbtVectorMu_le_boxPackedProfile` and
    `bbtVectorMu_lt_boxPackedProfile_iff` establish that on $[0, 1]^n$ for every $I \in [0, n]$,
    $\mu$ is uniquely maximized (up to coordinate permutation) by the greedy box-packed profile
    `boxPackedProfile n I` $= (\min(1, \max(0, I - \ell)))_{\ell=0}^{n-1} =
    (1, \dots, 1, I - \lfloor I \rfloor, 0, \dots, 0)$.

### 2. Tribes Width Parameterization $w = \lceil \log_2 n \rceil$ vs. Canonical Tribes

- **Source location**: Section 3.3, Corollary 3.9(iv) (`bbt_paper.tex:309–313`).
- **Source statement**: Corollary 3.9(iv) parameterizes Tribes as *"OR of ANDs with width
  $w = \lceil \log_2 n \rceil$"* and concludes $I(f) = \Theta(\log n)$ and
  $\log_2 \mu(f) = -\Theta(\log n)$.
- **Note**: In a disjoint OR-of-ANDs on $n$ Boolean variables with literal width
  $w = \lceil \log_2 n \rceil$, there are at most $\lfloor n / w \rfloor \le n / \log_2 n$ tribes and
  every coordinate has influence at most $2 / 2^w \le 2 / n$, so the total influence satisfies
  $I(f) \le n \cdot (2/n) = 2$ and $-\log_2 \mu(f) \le 2$ for every $n \ge 2$ rather than growing
  as $\Theta(\log n)$. The Ben-Or–Linial tribes family with $I = \Theta(\log n)$ (O'Donnell, *Analysis
  of Boolean Functions*, Exercise 2.15) uses width $w$ on $n_w = w \cdot 2^w$ variables (where
  $w = \log_2 n_w - \log_2 \log_2 n_w + o(1)$), so that $2^{-w} = w / n_w$.
- **Compiling counterexample & adjusted formulation (`Papers/arxiv_2605_01637/ContractionSchur.lean`)**:
  - `totalInf_disjointOrOfAnds_clog_le`, `neg_log2_bbtInvariant_disjointOrOfAnds_clog_le`, and
    `not_isTheta_disjointOrOfAnds_clog` prove that `disjointOrOfAnds n (Nat.clog 2 n)` is
    Boolean-valued with $I(f) \le 2$ and $-\log_2 \mu(f) \le 2$ for all $n \ge 2$, disproving
    $\Theta(\log n)$ scaling.
  - `isTheta_totalInf_tribesFinFun` and `isTheta_neg_log2_bbtInvariant_tribesFinFun` prove the
    exact $\Theta(\log n_w)$ scaling on the canonical Ben-Or–Linial tribes family
    `tribesFinFun w` (`BooleanFunction.tribesFun w`) in dimension $n_w = w \cdot 2^w$.

### 3. Exact Count of $n = 3$ Function Pairs Separated Beyond Total Influence

- **Source location**: Section 5, Theorem 5.4 (`bbt_paper.tex:414`) and
  Abstract (`bbt_paper.tex:57`).
- **Source statement**: *"At $n = 3$: there are 122 pairs of functions with identical total influence
  but distinct margin products."*
- **Note**: Exhaustive enumeration over all $256$ Boolean functions $f: \{-1, +1\}^3 \to
  \{-1, +1\}$ yields the following distribution of $(I(f), \log_2 \mu(f))$:
  - $I(f) = 1$: $24$ functions with $\log_2 \mu = -2/3$ and $6$ functions with $\log_2 \mu = -1/2$,
    giving $24 \times 6 = 144$ unordered $2$-element separated pairs ($288$ ordered pairs);
  - $I(f) = 2$: $24$ functions with $\log_2 \mu = -7/6$ and $6$ functions with $\log_2 \mu = -1$,
    giving $24 \times 6 = 144$ unordered $2$-element separated pairs ($288$ ordered pairs);
  - All remaining total-influence values ($0, 3/4, 5/4, 3/2, 7/4, 9/4, 3$) determine $\mu(f)$
    uniquely.
  Thus there are $144 + 144 = 288$ unordered $2$-element separation pairs (and $576$ ordered
  separation pairs), not $122$.
- **Compiling counterexample & adjusted formulation (`Papers/arxiv_2605_01637/RationalSeparation.lean`)**:
  - `card_ordered_separation_pairs_fin3` establishes exact ordered count $576$,
    `card_unordered_separation_pairs_fin3` establishes exact unordered count $288$, and
    `card_unordered_separation_pairs_fin3_ne_122` proves the unordered pair count is not $122$.

### 4. Equality Case of the Lower Clarkson Inequality for $2 < p < \infty$

- **Source location**: Appendix B (`bbt_paper.tex:919, 922`).
- **Source statement**: After listing the lower Clarkson inequality $|a + b|^p + |a - b|^p \ge
  2(|a|^p + |b|^p)$ for $2 \le p \le \infty$, line 922 states: *"Equality in the second case is
  attained at $|a| = |b|$, giving the maximizer at $(2^{-1/p}, 2^{-1/p})$."*
- **Note**: For $2 < p < \infty$, the lower Clarkson inequality $|a + b|^p + |a - b|^p \ge
  2(|a|^p + |b|^p)$ attains equality if and only if $ab = 0$, and is strict at $|a| = |b| \neq 0$:
  specifically, at $a = b = 2^{-1/p}$ we have $2(|a|^p + |b|^p) = 2 < 2^{p-1} = |a + b|^p + |a - b|^p$.
  Equality along $|a| = |b|$ holds instead in the *upper* Clarkson inequality
  $|a + b|^p + |a - b|^p \le 2^{p - 1}(|a|^p + |b|^p)$, which is the inequality governing
  $\|A\|_{p \to p} = 2^{1 - 1/p}$ at maximizer $(2^{-1/p}, 2^{-1/p})$.
- **Compiling counterexample & adjusted formulation (`Papers/arxiv_2605_01637/ButterflyNorms.lean`)**:
  - `clarkson_lower_strict_at_equal_nonzero` exhibits $a = b = 2^{-1/p} > 0$ with
    $2(|a|^p + |a|^p) = 2 < 2^{p - 1} = |a + a|^p + |a - a|^p$ for every $p > 2$.
  - `clarkson_two_mul_le_eq_iff` characterizes equality in the lower inequality ($ab = 0$), and
    `clarkson_upper_eq_iff` characterizes equality in the upper inequality ($|a| = |b|$).

## Source & Attribution

- **Title**: *The Banach-Butterfly Invariant: Influence-Adaptive Walsh Geometry for Ternary Polynomial Threshold Functions*
- **Author(s)**: Gorgi Pavlov
- **Copyright**: Copyright © 2026 Gorgi Pavlov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01637 (`arXiv:2605.01637v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Content

Every mathematical definition, lemma, proposition, theorem, corollary, algorithm specification, and
exact finite-universe computation in the compiled source `bbt_paper.tex`
(`arXiv:2605.01637v1`) is formalized on canonical Boolean Fourier analysis, majorization, and normed
space carriers in `Mathlib`, `TauCeti`, and `PaperLib`:

- **Walsh–Hadamard Butterfly & Ternary PTF Foundations (`Defs.lean`)**: coordinate and total
  influence bounds (`coordInf_mem_Icc`, `totalInf_mem_Icc`), $H_n = H_1^{\otimes n}$ factorization
  and orthogonality $H_n^2 = 2^n I$, sparse butterfly layer cascade
  $B_{n-1} \cdots B_0 = H_n$ (`butterflyCascade_full_eq_walshHadamardSquare`), ternary PTF unit-margin
  integrality (`isTernaryPTF_iff_one_le_margin`), odd-support parity
  (`walshEval_mod_two_eq_card_maskSupport_mod_two`), adaptive Banach exponents
  $p_\ell(f) = 1 + \mathrm{Inf}_\ell(f) \in [1, 2]$, and the BBT contraction invariant $\mu(f)$.
- **Operator Norms, Clarkson Equality Analysis & Cancellation (`ButterflyNorms.lean`)**: scalar
  Clarkson inequalities for $1 \le p \le 2$ and $2 \le p < \infty$ together with full equality
  characterizations (`clarkson_le_two_mul_eq_iff`, `clarkson_upper_eq_iff`,
  `clarkson_two_mul_le_eq_iff`), exact $\ell_p \to \ell_p$ butterfly operator norms
  $\|A\|_{p \to p} = \max(2^{1/p}, 2^{1-1/p})$ (`norm_butterflyCLM`) and inverse contraction norms
  $\|A^{-1}\|_{p \to p} = 2^{-1+1/p}$ (`norm_butterflyInvCLM_of_le_two`), sparse layer norm
  propagation (`butterflyLayerInv_norm_le_bbt`), and pair/layer cancellation indices
  (`pairCancellation`, `layerCancellationIndex`).
- **Contraction Bounds, Schur-Convexity & Scaling (`ContractionSchur.lean`)**: coarse bounds
  $2^{-I(f)} \le \mu(f) \le 2^{-I(f)/2}$ (`bbtInvariant_coarse_bounds`), Jensen tightening
  (`log2_bbtInvariant_ge_jensen`), Schur–Ostrowski strict Schur-concavity of $\Phi$ and strict
  Schur-convexity of $\mu$ (`bbtPhi_lt_of_majorizedBy`, `bbtVectorMu_gt_of_majorizedBy`,
  `bbtInvariant_gt_of_influence_majorized`), fixed-sum uniform minimization and concentration
  maximization on $[0, \infty)^n$ and $[0, 1]^n$ (`bbtVectorMu_uniform_le`,
  `bbtVectorMu_le_singleCoordProfile`, `bbtVectorMu_le_boxPackedProfile`), and exact/asymptotic
  scaling classifications across parity, odd majority (`PaperLib.Analysis.BooleanFunction.Majority`),
  dictator, Ben-Or–Linial tribes, and AND/OR families.
- **Rational Separation & Multi-Start Repair (`RationalSeparation.lean`)**: dyadic rationality of
  $\widehat{f}(S)$ and $\mathrm{Inf}_\ell(f)$, $\mathbb{Q}$-algebraicity of $2^{1/p_\ell}$ and
  $\mu(f)$, explicit degree-$35$ witness at $n = 3$ (`minpoly_natDegree_bbtInvariant_deg35Witness`),
  rational non-polynomiality of $\log_2 \mu$ (`log2_bbtInvariant_eq_mvPolynomial_div`,
  `not_exists_mvPolynomial_log2_bbt`), irrationality/non-rationality of $\mu$
  (`irrational_bbtInvariant_single_char`, `not_exists_rat_mvPolynomial_bbtInvariant`), separation
  beyond total influence (`exists_same_totalInf_ne_bbtInvariant`, `separation_witness_fin3_3_and_15`,
  exact $n = 3$ pair counts `card_ordered_separation_pairs_fin3` and
  `card_unordered_separation_pairs_fin3`), and multi-start greedy repair soundness plus equivalence
  of Strategy 3 with sorted Walsh–Fourier rounding (`isTernaryPTF_of_multiStartRepair_eq_some`,
  `topKSignedMask_fullViolationGradient_eq_fourierCoeff`).
- **NPN Equivalence & Ternary PTF Universality for $n \le 4$ (`NPNClasses.lean`,
  `Universality.lean`)**: the NPN transformation group `NPNTransform n` of order $2 \cdot 2^n \cdot n!$,
  equivariant influence/invariant/PTF transport (`bbtInvariant_npnActFun`,
  `hasTernaryPTF_of_npnEquiv`), exact NPN orbit enumerations at $n = 3$ ($14$ classes,
  `card_npnClasses_fin3`) and $n = 4$ ($222$ classes, `card_npnClasses_fin4`), and unconditional
  ternary Walsh-threshold universality with odd-support sparsity bounds through $n \le 4$
  (`exists_odd_le_nine_ternaryPTF_of_le_four`, `hasTernaryPTF_of_le_four`).

### Non-Theorem Empirical Content

Sections 7.1 (HiGHS MILP support-distribution regressions and runtime notes), 8 (numerical plots,
empirical cancellation correlations, algebraic degree histograms at $n = 3$, MILP minimum-support
regressions and Spearman $\rho$ statistics at $n = 4$ and $n = 5$, the $616{,}126$-class $n = 5$
orbit-marking timing report, and the summary of empirical W2A16 LLM perplexity measurements from the
companion application manuscript), and the four open problems in Section 8.9 are non-theorem
experimental reports or open questions in the source preprint and are not claimed as formalized
theorems.

## Module Structure

- `Papers/arxiv_2605_01637.lean`: root umbrella importing all six paper modules.
- `Papers/arxiv_2605_01637/Defs.lean`: hypercube influence, Walsh–Hadamard butterfly factorization,
  ternary PTF predicates, margin integrality, parity, and BBT definitions.
- `Papers/arxiv_2605_01637/ButterflyNorms.lean`: Clarkson inequalities, butterfly $\ell_p$ operator
  norms, inverse contraction, sparse layer propagation, and cancellation indices.
- `Papers/arxiv_2605_01637/ContractionSchur.lean`: contraction bounds, Jensen tightening,
  Schur-convexity, fixed-sum extremal profiles, and canonical family scaling laws.
- `Papers/arxiv_2605_01637/RationalSeparation.lean`: dyadic rationality, $\mathbb{Q}$-algebraicity,
  degree-$35$ witness, rational vs. polynomial separation, $n = 3$ pair enumeration, and multi-start
  repair / sorted Fourier rounding.
- `Papers/arxiv_2605_01637/NPNClasses.lean`: `NPNTransform n` group action, invariance, PTF mask
  transport, orbit-counting theorem, and $14$-class enumeration at $n = 3$.
- `Papers/arxiv_2605_01637/Universality.lean`: $222$-class NPN enumeration at $n = 4$ and
  unconditional ternary PTF universality with odd-support sparsity certificates through $n \le 4$.
- `## Formalization Notes`: source statement discrepancies paired with compiling
  counterexamples and sharp amended theorems.
- Reusable upstream library promotion:
  - `PaperLib/Analysis/BooleanFunction/Majority.lean`: odd majority Boolean function
    $\mathrm{Maj}_{2k+1}$, Rademacher sign representation, symmetry/oddness/balance/variance, exact
    central-binomial coordinate and total influences, and $\Theta(\sqrt{2k+1})$ asymptotics.

## Verification

All modules compile under `lake build`, `lake exe runLinter`, `lake exe module-system`, and
`lake exe axioms` with zero errors, zero warnings, zero `sorry`, and only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
