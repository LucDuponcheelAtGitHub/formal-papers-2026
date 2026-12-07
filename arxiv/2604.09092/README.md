# A Counter-Example Linked to Gaussian Convex Hulls (`arXiv:2604.09092`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Youri Davydov, *A counter-example linked to Gaussian convex
hulls* (`arXiv:2604.09092`, submitted `2026-04-10`, `math.PR`).

## Formalization Notes

Compiled source audited: `Contrexample-engl.tex` (Youri Davydov,
*A counter-example linked to Gaussian convex hulls*, `arXiv:2604.09092v1`, submitted `2026-04-10`,
updated `2026-04-13`, lines 1–440 up to `\end{document}`; `arxiv_metadata.json` is not present in
the staged source directory, and `formalization.yaml` and all submodule headers pin
`arXiv:2604.09092v1` matching `submitted_date: 2026-04-10` and `updated_date: 2026-04-13`).

### Note

1. **Concluding Remark on uniform second moments and relative compactness (`Contrexample-engl.tex`, `arXiv:2604.09092`, lines 375–376)**:
   - **Original remark**: *"If the second moments of the norms of the initial vectors $\{X_k\}$ are
     uniformly bounded, then by changing slightly the reasoning above and using Fernique's theorem
     (\cite{F}, Theorem 1.3.3), we obtain relative compactness of the sequence
     $\{\frac{1}{b(n)} W_n\}$. So in that case, the limit set for $\{\frac{1}{b(n)} W_n\}$ can only
     be a compact set."*
   - **Discrepancy in infinite-dimensional separable Banach spaces**: Under the paper's standing
     setting of independent centered Gaussian random elements $\{X_k\}$ in a separable Banach space
     $\mathbb{B}$ (`line 194`), uniform boundedness $\sup_k \mathbf{E}\|X_k\|^2 \le M < \infty$
     combined with Fernique's theorem yields a uniform quadratic-exponential moment bound
     $\mathbf{E}[\exp(\gamma(M)\|X_k\|^2)] \le K$ (`ProbabilityTheory.exists_uniform_fernique_bound`)
     and hence almost-sure containment of $\{b(n)^{-1} W_n\}$ in a fixed closed ball
     $\overline{B}(0, R)$ (`ProbabilityTheory.ae_exists_smul_sampleConvexHullIcc_subset_closedBall`).
     When $\mathbb{B}$ is finite-dimensional, closed balls are compact, so $\{b(n)^{-1} W_n\}$ is
     almost surely relatively compact by Blaschke's selection theorem. In infinite-dimensional
     separable Banach spaces, however, closed balls are not compact, and $\{b(n)^{-1} W_n\}$ need
     not be relatively compact: on $\mathbb{B} = \ell^2(\mathbb{N}, \mathbb{R})$ with standard
     orthonormal basis $\{e_k\}_{k \in \mathbb{N}}$ and independent standard Gaussian random
     variables $\{\omega_k\}_{k \in \mathbb{N}}$, the sequence $X_k(\omega) = \omega_k e_k$ consists
     of mutually independent centered Gaussian elements satisfying $\mathbf{E}\|X_k\|^2 = 1$ for
     every $k$, yet with probability $1$ an infinite subsequence of normalized sample vectors lies
     in mutually orthogonal directions at pairwise distance $> 1 / 4$, so the union
     $\bigcup_n b(n)^{-1} W_n$—and therefore the sequence $\{b(n)^{-1} W_n\}$ in the Hausdorff
     metric—is almost surely not totally bounded and does not have compact closure.
   - **Lean counterexample**: `ProbabilityTheory.orthoGaussianSeq_counterexample` (together with
     `ProbabilityTheory.ae_not_totallyBounded_orthoGaussianSeq`,
     `ProbabilityTheory.ae_not_isCompact_closure_orthoGaussianSeq`,
     `ProbabilityTheory.ae_not_totallyBounded_orthoGaussianSeq_succ`, and
     `ProbabilityTheory.ae_not_isCompact_closure_orthoGaussianSeq_succ`) in
     [`UniformMomentCompactness.lean`](Papers/arxiv_2604_09092/UniformMomentCompactness.lean).
   - **Amended statements**:
     - *Finite-dimensional relative compactness*:
       `ProbabilityTheory.ae_isCompact_closure_sampleConvexHullBody_of_finiteDimensional` and
       `ProbabilityTheory.ae_isCompact_sampleConvexHullBody_succ_of_finiteDimensional` in
       [`UniformMomentCompactness.lean`](Papers/arxiv_2604_09092/UniformMomentCompactness.lean).
     - *Unconditional compactness of any Hausdorff limit set*: Even without relative compactness of
       the sequence $\{b(n)^{-1} W_n\}$ in infinite dimensions, the Remark's final conclusion—that
       any Hausdorff limit set $V$ of $\{b(n)^{-1} W_n\}$ must be compact (and convex)—holds
       unconditionally in *every* Banach space because each $b(n)^{-1} W_n$ is the convex hull of a
       finite set and hence compact (`ConvexBody.isCompact_and_convex_of_tendsto_hausdorffEDist`,
       `ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc`, and
       `ProbabilityTheory.isCompact_convex_of_ae_hausdorffEDist_sampleConvexHullIcc` in
       [`UniformMomentCompactness.lean`](Papers/arxiv_2604_09092/UniformMomentCompactness.lean)).

### Proof-Step & Notation Notes (Main Theorem Unaffected)

- **Choice of countable dense unit-sphere sequence when $0 \notin \mathrm{int}(V)$ (`Contrexample-engl.tex`, lines 246–247 and 303–305)**:
  In the proof of Theorem 1, `lines 246–247` choose a countable dense subset $\{s_k\}$ of the unit
  sphere in $\mathbb{B}$ and set $a_k = \sup\{t > 0 \mid t s_k \in V\}$, and `lines 303–305` infer
  $M_V(x^*) = \sup_j \{a_j \langle s_j, x^* \rangle\}$. When $0 \in \mathrm{int}(V)$, every
  countable dense sequence on the unit sphere satisfies this identity
  (`ConvexBody.supportFun_eq_sSup_radialFun_mul_of_zero_mem_interior`). When $0 \notin
  \mathrm{int}(V)$—for instance for the horizontal segment $V = [-e_0, e_0] \subseteq \mathbb{R}^2$,
  or for *every* compact set $V$ in an infinite-dimensional Banach space—an arbitrary countable
  dense subset $\{s_k\}$ of the unit sphere can miss $V \setminus \{0\}$ completely so that
  $a_k = 0$ for all $k$ while $M_V(e_0^*) = 1$
  (`ConvexBody.exists_denseRange_sphere_radialFun_unitSegment_eq_zero` in
  [`GaussianConvexHull.lean`](Papers/arxiv_2604_09092/GaussianConvexHull.lean)). Interleaving an arbitrary countable dense
  sequence of the unit sphere with the unit normalizations of a countable dense subset of
  $V \setminus \{0\}$ produces a countable dense unit-sphere sequence $\{s_k\}$ for which
  $M_V(x^*) = \sup_j \{a_j \langle s_j, x^* \rangle\}$ holds for every centrally symmetric convex
  body $V \subseteq \mathbb{B}$ (`ConvexBody.exists_denseRange_sphere_supportFun_eq_sSup_radialFun_mul`),
  so **Theorem 1 holds unconditionally as stated**
  (`ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHullIcc` and
  `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHullIcc_of_symm`).
- **Minor index typos in Section 2 (`Contrexample-engl.tex`, lines 248, 312–316, 350)**:
  - `line 248` writes $X_k = a_k \xi_k s_k$ and $\sigma_j^2 := |a_k|^2$ in place of the
    block-indexed assignment $X_k = a_m \xi_k s_m$ for $k \in T_m$ used throughout `lines 267–273`
    and `309–327` (`ProbabilityTheory.davydovSeq_of_mem_dyadicBlock`).
  - `lines 312–316` write $j \in \bigcup_j T_j$ inside $\max_{k \le n,\, k \in T_j}$ and write
    "for any $p > 1$" for the scale ratio $b(n p) / b(n) \to 1$ applied to densities $p_j \in (0, 1]$
    (`ProbabilityTheory.tendsto_gaussianHullScale_mul_div` holds for all $p > 0$).
  - `line 350` (Lemma 2, quoting Davydov–Paulauskas Lemma 2.7) writes "$(B_n)$ is a.s. totally
    bounded" in place of the sequence $(K_n)_{n \ge 0}$ introduced in `line 349`
    (`ProbabilityTheory.exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae`).

## Source & Attribution

- **Title**: A counter-example linked to Gaussian convex hulls
- **Author**: Youri Davydov
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under CC0
  1.0 Universal (`2026-04-10`)
- **Source**: <https://arxiv.org/abs/2604.09092v1> (`arXiv:2604.09092v1`, `math.PR`; submitted
  `2026-04-10`, updated `2026-04-13`; staged at `Contrexample-engl.tex` — `arxiv_metadata.json` is
  not present in the staged source directory, and `formalization.yaml` and all submodule headers
  pin revision `v1`)
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication (CC0 1.0),
  <https://creativecommons.org/publicdomain/zero/1.0/> (legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint and this formalization are provided as-is,
  without warranties or representations of any kind (see Section 4(b) of CC0 1.0,
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: This package (`Papers/arxiv_2604_09092/`, `README.md`, and
  `## Formalization Notes`) is an AI-generated Lean 4 formalization adapted
  from the source preprint, translating the mathematical definitions, lemmas, main theorem, and
  concluding remark analysis into Lean 4. No endorsement by or affiliation with the original author
  is implied.

## Mathematical Scope

- **Compiled source coverage**: Covers all definitions, intermediate lemmas, the main Banach-space
  theorem, and the concluding remark in `Contrexample-engl.tex`
  (lines 1–440 up to `\end{document}`):
  1. **Normalized sample closed convex hulls & support-function convergence** (Section 1,
     Section 2, thickening/distance bounds, and Lemma 2): Hausdorff distance on
     `ConvexBody B` via the dual unit sphere $S^*(0, 1)$, closed convex hull of two convex bodies
     and support-function maximum law without finite-dimensionality assumptions, thickened compact
     envelopes and total boundedness, countable dual-sphere separation on separable Banach spaces,
     and almost-sure Hausdorff convergence from almost-sure pointwise support-function convergence.
  2. **Scalar Gaussian subsequence extremes & dyadic positive-density partitions** (Section 1
     normalization scale, Section 2 tail summability, and support-function bounds): normalization
     scale $b(t) = \sqrt{2 \ln t}$ and multiplicative scale ratio $b(t p) / b(t) \to 1$, natural
     asymptotic density and the explicit $2$-adic valuation partition of $\mathbb{N}$ with densities
     $p_k = 2^{-(k + 1)}$ summing to $1$, quadratic-exponential moments $\mathbf{E}[\exp(\gamma
     \xi^2)] < \infty$ for $\gamma < 1 / 2$, polynomial Chernoff tail summability, almost-sure
     subsequence extreme limits $\max_{k < n,\, k \in T} \xi_k / \sqrt{2 \ln n} \to 1$ along
     positive-density subsets $T \subseteq \mathbb{N}$, and the Kolmogorov product measure
     `ProbabilityTheory.stdGaussianSeqMeasure` on $\mathbb{N} \to \mathbb{R}$.
  3. **Unconditional Banach-space realization theorem & Hilbert-cube witness** (Section 2,
     Theorem 1): for *every* separable real Banach space $\mathbb{B}$ and *every* nonempty compact
     convex centrally symmetric set $V \subseteq \mathbb{B}$, existence on
     $(\mathbb{N} \to \mathbb{R}, \mathrm{stdGaussianSeqMeasure})$ (and over any probability space
     carrying i.i.d. standard Gaussians) of mutually independent centered Gaussian random vectors
     $(X_k)$ satisfying $\sup_n \mathbf{E}\|X_n\|^2 < \infty$ and
     $b(n)^{-1} W_n \to V$ almost surely in the Hausdorff metric, instantiated concretely in
     infinite dimensions on the Hilbert cube in $\ell^2(\mathbb{N}, \mathbb{R})$.
  4. **Quantitative uniform Fernique inequality & Remark analysis** (`lines 375–376`): universal
     exponential-square moment bound $\mathbf{E}[\exp(\gamma(M)\|X\|^2)] \le K$ for centered
     Gaussian vectors with $\mathbf{E}\|X\|^2 \le M$, finite-dimensional relative compactness of
     $\{b(n)^{-1} W_n\}$, an explicit orthonormal Gaussian counterexample on
     $\ell^2(\mathbb{N}, \mathbb{R})$ showing that relative compactness of the sequence
     $\{b(n)^{-1} W_n\}$ fails almost surely in infinite dimensions under bounded second moments
     alone, and an unconditional proof that any Hausdorff limit set $V$ of $\{b(n)^{-1} W_n\}$ in an
     arbitrary Banach space is nevertheless compact and convex (see `## Formalization Notes`).

## Module Mapping

| Module | Compiled source (`Contrexample-engl.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`SupportConvergence.lean`](Papers/arxiv_2604_09092/SupportConvergence.lean) | Lines 194, 253–260, 285–302, 347–363, 375–376 (thickening/distance bounds and Lemma 2) | `ConvexBody.dist_eq_sSup_sphere_abs_supportFun_sub`, `ConvexBody.convexHullUnion`, `ConvexBody.supportFun_convexHullUnion`, `ProbabilityTheory.sampleConvexHull`, `ProbabilityTheory.sampleConvexHullIcc`, `ProbabilityTheory.sampleConvexHullBody`, `ProbabilityTheory.supportFun_smul_sampleConvexHullBody`, `ConvexBody.totallyBounded_of_eventually_subset_cthickening`, `ProbabilityTheory.eventually_smul_sampleConvexHullIcc_subset_cthickening`, `ConvexBody.exists_countable_sphere_separating`, `ProbabilityTheory.exists_convexBody_tendsto_ae_of_supportFun_tendsto_ae`, `ConvexBody.isCompact_and_convex_of_tendsto_hausdorffDist` |
| [`GaussianSubsequence.lean`](Papers/arxiv_2604_09092/GaussianSubsequence.lean) | Lines 198, 205, 242, 265, 276–283, 315–337 (scale `b(t)`, tail summability, and subsequence extremes) | `ProbabilityTheory.gaussianHullScale`, `ProbabilityTheory.tendsto_gaussianHullScale_mul_div`, `Nat.HasAsymptoticDensity`, `Nat.dyadicBlock`, `Nat.hasSum_dyadicDensity`, `Nat.hasAsymptoticDensity_dyadicBlock`, `ProbabilityTheory.integrable_exp_mul_sq_gaussianReal_zero_one`, `ProbabilityTheory.measureReal_abs_gt_gaussianHullScale_le`, `ProbabilityTheory.summable_measureReal_abs_gt_gaussianHullScale`, `ProbabilityTheory.subseqMax`, `ProbabilityTheory.tendsto_subseqMax_div_gaussianHullScale_ae`, `ProbabilityTheory.tendsto_max_abs_div_gaussianHullScale_ae`, `ProbabilityTheory.stdGaussianSeqMeasure` |
| [`GaussianConvexHull.lean`](Papers/arxiv_2604_09092/GaussianConvexHull.lean) | Lines 226–372 (Theorem 1 and proof) | `Convex.sSup_pos_smul_mem_eq_radialFun`, `ConvexBody.supportFun_eq_sSup_radialFun_mul_of_zero_mem_interior`, `ConvexBody.exists_denseRange_sphere_radialFun_unitSegment_eq_zero`, `ConvexBody.exists_denseRange_sphere_supportFun_eq_sSup_radialFun_mul`, `ProbabilityTheory.davydovSeq`, `ProbabilityTheory.summable_measureReal_infDist_davydovSeq_gt`, `ProbabilityTheory.tendsto_supportFun_davydovSeq_ae`, `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHull_of_iid`, `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHullIcc`, `ProbabilityTheory.exists_indep_gaussian_tendsto_sampleConvexHullIcc_of_symm`, `ConvexBody.hilbertCube`, `ProbabilityTheory.exists_indep_gaussian_tendsto_hilbertCube` |
| [`UniformMomentCompactness.lean`](Papers/arxiv_2604_09092/UniformMomentCompactness.lean) | Lines 375–376 (concluding Remark and Fernique analysis) | `ProbabilityTheory.uniformFerniqueGamma`, `ProbabilityTheory.uniformFerniqueBound`, `ProbabilityTheory.exists_uniform_fernique_bound`, `ProbabilityTheory.ae_eventually_norm_le_mul_gaussianHullScale`, `ProbabilityTheory.ae_isCompact_closure_sampleConvexHullBody_of_finiteDimensional`, `ProbabilityTheory.orthoGaussianSeq`, `ProbabilityTheory.orthoGaussianSeq_counterexample`, `ConvexBody.isCompact_and_convex_of_tendsto_hausdorffEDist`, `ProbabilityTheory.isCompact_convex_of_tendsto_hausdorffEDist_sampleConvexHullIcc` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2604_09092.SupportConvergence \
  Papers.arxiv_2604_09092.GaussianSubsequence \
  Papers.arxiv_2604_09092.GaussianConvexHull \
  Papers.arxiv_2604_09092.UniformMomentCompactness
lake exe module-system Papers.arxiv_2604_09092.SupportConvergence \
  Papers.arxiv_2604_09092.GaussianSubsequence \
  Papers.arxiv_2604_09092.GaussianConvexHull \
  Papers.arxiv_2604_09092.UniformMomentCompactness
lake exe axioms --module Papers.arxiv_2604_09092.SupportConvergence \
  --module Papers.arxiv_2604_09092.GaussianSubsequence \
  --module Papers.arxiv_2604_09092.GaussianConvexHull \
  --module Papers.arxiv_2604_09092.UniformMomentCompactness
```
