# Sharp Bounds for Non-Adaptive Randomized Approximation of High-Dimensional Vectors

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of the paper `arXiv:2608.00148` by Robert J. Kunsch
and Marcin Wnuk (compiled TeX title: *"Sharp bounds for non-adaptive randomized approximation of
high-dimensional noisy vectors"*). No external axioms, megatheorems, or open-conjecture hypotheses
are assumed anywhere in the development.

## Source & Attribution

- **Title**: *Sharp bounds for non-adaptive randomized approximation of high-dimensional vectors*
  (compiled TeX title: *Sharp bounds for non-adaptive randomized approximation of high-dimensional
  noisy vectors*)
- **Author(s)**: Robert J. Kunsch, Marcin Wnuk
- **Copyright**: Copyright © 2027 Robert J. Kunsch, Marcin Wnuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.00148 (`arXiv:2608.00148v2`); DOI:
  https://doi.org/10.1016/j.jco.2026.102100; Journal of Complexity (Rank #170)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $\ell_p^m$ denote $\mathbb{R}^m$ equipped with the $\ell_p$-norm for $1 \le p \le \infty$. The
paper determines the exact asymptotic order of the $n$-th minimal randomized non-adaptive Monte
Carlo error

$$e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)$$

and the inverse $\varepsilon$-complexity
$n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon, \ell_p^m \hookrightarrow \ell_q^m)$ in the
noisy-vector regime $2 \le p < q \le \infty$:

1. **Error rates (`nthMinimalError_asymp`)**: For every $2 \le p < q \le \infty$ and
   $0 < \alpha < 1$, there exists a dimension threshold $m_0$ such that for all $m > m_0$ and
   integers $1 \le n \le m^\alpha$,
   $$e^{\mathrm{ran},\mathrm{nonada}}(n, \ell_p^m \hookrightarrow \ell_q^m)
     \asymp_{p,q,\alpha}
     \min\left\{1,\;
       \left(\frac{m^{1 - 2/p} \cdot \log m}{n}\right)^{\frac{1}{2}(1 - p/q)}\right\}.$$
2. **Information complexity (`epsComplexity_asymp`)**: For every $2 \le p < q \le \infty$ and
   $0 < \beta < 1/p - 1/q$, there exist $m_0$ and an explicit precision threshold
   $\varepsilon_0 \in (0, 1)$ (`complexityEpsZero`) such that for all $m > m_0$ and
   $\varepsilon \in [m^{-\beta}, \varepsilon_0]$,
   $$n^{\mathrm{ran},\mathrm{nonada}}(\varepsilon, \ell_p^m \hookrightarrow \ell_q^m)
     \asymp_{p,q,\beta}
     \varepsilon^{-\frac{2/p}{1/p - 1/q}} \cdot m^{1 - 2/p} \cdot \log m.$$

Both directions of these two-sided equivalences are proved unconditionally in Lean with standard
axioms:
- **Lower bounds**: Proved via Bakhvalov's principle (`bakhvalov_lower_bound`) applied to a
  truncated mixture (`truncatedMixtureMeasure`) of shifted $m$-dimensional Gaussian distributions
  centered on rescaled $k$-sparse ternary sign vectors $W_k^m \subseteq \{-1, 0, 1\}^m$, combining
  Euclidean cap-volume comparison (`half_volume_closedBall_le_inter_closedBall`), orthonormal row
  reduction and Fubini conditioning (`identify_center_error_prob_ge`), Gaussian norm expectations
  and Lipschitz concentration (`Gaussian.lean`), and Gilbert–Varshamov sparse packing bounds
  (`Coding.lean`).
- **Upper bounds**: Where the paper cites `[KW24c, Theorem 4.4]` for the matching upper bounds in
  $2 \le p < q \le \infty$, `UpperBound.lean` constructs an explicit denoised Rademacher linear
  sketching algorithm (`upperBoundAlg`) with coordinatewise soft thresholding (`softThreshold`) and
  proves the non-asymptotic error and complexity upper bounds from scratch.

## Module Structure & Section Mapping

| Module | Source Sections (`paper4.tex`) | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_00148.lean` | Umbrella | Re-exports all six modules of the formalization. |
| `Papers/arxiv_2608_00148/Defs.lean` | §1 (`eq:emu`, `eq:Bakhvalov`), §3 (Remark 3.2) | Sequence spaces `LpSpace p m`, embeddings `lpEmbed`, sharp $\ell_p^m \hookrightarrow \ell_2^m$ norm bounds, deterministic and randomized non-adaptive algorithms (`DetNonadaAlg`, `RanNonadaAlg`), $n$-th minimal error `nthMinimalError`, $\varepsilon$-complexity `epsComplexity`, exact boundary values at $n = 0$ and $n \ge m$, and Bakhvalov's lower bound principle. |
| `Papers/arxiv_2608_00148/Gaussian.lean` | Appendix A (`eq:GaussianExBound`, `eq:GaussianExBoundoo`, `lem:GaussianConcentration`, `eq:gauss-without-inner-ball`, `eq:P(\|Z\|>sqrt(n)/2`, `lem:truncationprob`) | Standard multivariate Gaussian measures `stdGaussianLp` on $\ell_p^m$, two-sided $\ell_p$- and $\ell_\infty$-norm moment bounds, Gaussian concentration for Lipschitz norms, inner-ball complement probability bounds, and mixture truncation tail estimates. |
| `Papers/arxiv_2608_00148/Coding.lean` | Appendix B (`eq:W_k`, `lem:Gilbert-Varshamov`, `lem:SsubsetW`, `cor:U(v)`, Remark B.4) | $k$-sparse ternary vectors `sparseTernarySet`, coordinate orthogonality and second moments, $q$-ary Gilbert–Varshamov codebooks, separated sparse subsets, and $\ell_q^m$-ball packing ratios over $W_k^m$. |
| `Papers/arxiv_2608_00148/AverageCase.lean` | §2.1–§2.3 (`eq:Xdef`, `eq:deltalim`, `eq:emuvsmutilde`, `fig:ball-intersection`, `eq:vol(LcapBrho)`, `lem:identify_I`, `lem:avgLB`) | Truncated Gaussian mixtures over $W_k^m$, ball-cap intersection volume inequality, arbitrary-reconstruction center-identification error bound, and the non-asymptotic average-case lower bound (`avgError_truncatedMixtureMeasure_gt`, `nthMinimalError_gt_of_avgLB`). |
| `Papers/arxiv_2608_00148/UpperBound.lean` | §1 & §3 (cited `[KW24c, Theorem 4.4]` upper bounds) | Explicit Rademacher linear sketching with coordinatewise soft thresholding (`rademacherSoftAlg`, `upperBoundAlg`) and non-asymptotic upper bounds (`nthMinimalError_le_upper`, `epsComplexity_le_upper`). |
| `Papers/arxiv_2608_00148/MainResult.lean` | §1 (`eq:MainResult`), §3 (`thm:Main`, `eq:eps>precise`, `eq:n(eps,m)`, `eq:e(n)def`, `eq:nu(e(n))`, `eq:e(n)asymp`) | Non-asymptotic complexity lower bound `epsComplexity_gt_nu`, inversion of $\nu(\varepsilon)$, main two-sided asymptotic error and complexity theorems (`nthMinimalError_asymp`, `epsComplexity_asymp`, `main_nonadaptive_randomized_bounds`), and concrete intended-domain witnesses (`exists_intendedDomain_witness_finite_q`, `exists_intendedDomain_witness_top_q`). |

## Formalization Conventions & Proof Notes

- **Unified exponent carrier**: Sequence spaces $\ell_p^m$ are modeled via Mathlib's canonical
  `PiLp p (fun _ : Fin m ↦ ℝ)` (`LpSpace p m` for $p \in [0, \infty]$), uniformly covering both
  finite exponents $1 \le p < \infty$ and $p = \infty$ (`⊤ : ℝ≥0∞`) without case-splitting the
  ambient space type.
- **Natural-number indexing**: In `paper4.tex`, $\mathbb{N}$ denotes $\{1, 2, \dots\}$, whereas
  Lean's `ℕ` starts at `0`. Positivity assumptions (`0 < m`, `0 < n`, `0 < k`) are stated explicitly
  where needed, and the degenerate regimes $n = 0$ and $n \ge m$ are characterized explicitly in
  `Defs.lean`.
- **Extended-real and extended-natural guards**: Worst-case information cardinality takes values in
  `ℕ∞` (`RanNonadaAlg.worstCard`), and worst-case / average-case errors are defined first via
  `⨆` and Lebesgue integration in `ℝ≥0∞` (`errorENNReal`, `nthMinimalErrorENNReal`,
  `avgErrorENNReal`) before projecting via `ENNReal.toReal`, avoiding unguarded `sSup` or
  non-integrable Bochner defaults. In `DetNonadaAlg`, reconstruction maps
  $\varphi : \mathbb{R}^n \to \ell_q^m$ are arbitrary functions subject only to Borel measurability
  of the composite algorithm $x \mapsto \varphi(N(x))$, while in Lemma 2.1
  (`identify_center_error_prob_ge`), $\varphi$ has no measurability condition at all.
- **Proof detail in Lemma 2.2 (`avgError_truncatedMixtureMeasure_gt`)**: With noise scale
  $\sigma = \frac{1}{4\sqrt{p}} m^{-1/p}$, the exact inverse square is
  $\sigma^{-2} = 16 p m^{2/p}$ (an intermediate display in the proof of Lemma 2.2 writes
  $2\sqrt{p} m^{1/p}$ for $\sigma^{-1}$, omitting a factor of $4$ in $\sigma^{-2}$). Using the
  sharper sparse-ball ratio $(\lfloor m/k \rfloor / 2)^{k/2}$ established in
  `card_sparseTernarySet_div_card_sparseBall_ge_strong` absorbs that factor of $4$, so the stated
  constants $\frac{1}{54p}$ and $\frac{1}{256}$ in Lemma 2.2 hold verbatim.
