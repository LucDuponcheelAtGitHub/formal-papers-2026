# Towards a Mathematical Theory of Superposition (`arXiv:2608.27540v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Towards a mathematical theory of superposition* by Michael I. Ivanitskiy, John Jasper, Emily J. King, and Dustin G. Mixon (`arXiv:2608.27540v1`, `stat.ML` / `math.CO` / `cs.IT`, 2026).

## Formalization Notes

The notes below record a mathematical statement discrepancy identified while formalizing Michael I. Ivanitskiy, John Jasper, Emily J. King, and Dustin G. Mixon, *Towards a mathematical theory of superposition* (`arXiv:2608.27540v1`, `superposition.tex`), together with the corresponding Lean 4 counterexample and amended formulations.

### 1. Section 5, Proposition 10: Omitted Regime Bound $d \le n$ (or Clipping at $n$)

- **Source location**: `arXiv:2608.27540v1` (`superposition.tex`, Section 5 `\section{Proof of Theorem~\ref{thm:maingaussian}}`, Proposition 10 `\label{prop:randkW1}`, lines 682–689, and proof step on line 704).
- **Source statement**:
  > Suppose $W \in \mathbb{R}^{d \times n}$ has i.i.d. $N(0, 1)$ entries. Then for any $\delta > 0$,
  > $$k'(W) \geq \left\lfloor \frac{1}{2}\sqrt{\frac{d}{\log(2n^2/\delta)}} \right\rfloor$$
  > with probability at least $1 - \delta$.
- **Note**: Unlike Theorem 8 (`\label{thm:maingaussian}`, line 666) and Proposition 11 (`\label{prop:randkW2}`, line 743), both of which explicitly assume $n \ge d \ge 100$, Proposition 10 states $W \in \mathbb{R}^{d \times n}$ without requiring $d \le n$. In line 704 of the proof, the event $\{k'(W) < k\}$ is rewritten as
  $$\left\{\exists i \in [n] \text{ s.t. } \Sigma^{(k-1)}\!\left(|\langle w_i, w_j \rangle|\right)_{j \in [n] \setminus \{i\}} \ge \|w_i\|^2\right\},$$
  which is equivalent to $k'(W) < k$ only when $k \le n$, because $W^\top W$ is an $n \times n$ matrix and only possesses $k \times k$ principal submatrices for $0 \le k \le n$ (so $k'(W) \le n$ identically).

  When $d$ is sufficiently large relative to $n$, the unclipped floor exceeds $n$: for $d = 1000$, $n = 2$, and $\delta = 1/2 \in (0, 1)$,
  $$\left\lfloor \frac{1}{2}\sqrt{\frac{1000}{\log(2 \cdot 2^2 / (1/2))}} \right\rfloor = \left\lfloor \frac{1}{2}\sqrt{\frac{1000}{\log 16}} \right\rfloor \ge 9 > 2 \ge k'(W)$$
  for every $W \in \mathbb{R}^{1000 \times 2}$, so the event has probability $0 < 1/2 = 1 - \delta$. Formalized as `Papers.arxiv_2608_27540.prop_randkW1_unbounded_d_counterexample` in [`GaussianDictionary.lean`](Papers/arxiv_2608_27540/GaussianDictionary.lean).
- **Amended statements**: In [`GaussianDictionary.lean`](Papers/arxiv_2608_27540/GaussianDictionary.lean), we prove both:
  1. `Papers.arxiv_2608_27540.prop_randkW1_min`, establishing $\min\!\big(n,\, \lfloor \frac{1}{2}\sqrt{d / \log(2n^2/\delta)} \rfloor\big) \le k'(W)$ with probability at least $1 - \delta$ for arbitrary dimensions $(d, n)$ (with $n > 0$ and $0 < \delta < 2n^2$), and
  2. `Papers.arxiv_2608_27540.prop_randkW1`, establishing the unclipped bound $\lfloor \frac{1}{2}\sqrt{d / \log(2n^2/\delta)} \rfloor \le k'(W)$ with probability at least $1 - \delta$ whenever $d \le n$ (which holds in particular throughout Theorem 8, where $n \ge d \ge 100$).

## Source & Attribution

- **Title**: *Towards a mathematical theory of superposition*
- **Author(s)**: Michael I. Ivanitskiy, John Jasper, Emily J. King, Dustin G. Mixon
- **Copyright**: Copyright © 2026 Michael I. Ivanitskiy, John Jasper, Emily J. King, Dustin G. Mixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27540 (`arXiv:2608.27540v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, lemma, proposition, theorem, corollary, and remark across Sections 1–6 of `arXiv:2608.27540v1` is formalized and proved inside `namespace Papers.arxiv_2608_27540` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses:

- **Sections 1–2 (Frames, sparsity, color simplex ETF, and positive homogeneity)**: Tight-frame painless reconstruction, dictionary coherence and the Welch–Rankin lower bound, centeredness via $\mathbbm{1} \in \ker(W^\top W)$, positive homogeneity of $\mathrm{ReLU}(W^\top W x + b)$ under $(W, b) \mapsto (\sqrt{\alpha}\,W, \alpha b)$, and the two-dimensional `(2, 3)` RGB color simplex ETF (`colorETF`) exhibiting general non-uniqueness (dark red vs. medium salmon) alongside `2`-sparse uniqueness.
- **Section 3 (Random support model)**: For i.i.d. $\mathrm{Bernoulli}(p)$ feature vectors $x \in \{0, 1\}^n$ (`bernoulliVecMeasure`), centered bias $b_i = -\frac{1}{2}\|w_i\|^2 - p \sum_{j \neq i} \langle w_i, w_j \rangle$, and estimator $\hat{x} = 2\,\mathrm{ReLU}(W^\top W x + b)$, Theorem 1 (`thm_randvec_support`, `thm_randvec_support_and_linf`) establishes high-probability exact support recovery and simultaneous $\ell^\infty$ approximation $\|\hat{x} - x\|_\infty \le \delta$ via Bernstein's inequality, together with the unit-norm centered tight-frame specialization of Remark 2 (`unit_tightFrame_params`, `randSupportBias_of_isCentered`).
- **Section 4 (Worst-case support model)**: Exact computable characterization of the worst-case superposition sparsity threshold $k(W)$ (`kSuperpos`) in terms of top-$k$ positive and top-$(k-1)$ negative off-diagonal inner-product sums (`le_kSuperpos_iff_topKSum`, Lemma 4), comparison with the strict-diagonal-dominance threshold $k'(W)$ (`kDiagDom`) and Tropp's Babel function (`le_kDiagDom_iff_topKSum`, `le_kDiagDom_iff_babelFun_lt_one`), the unconditional factor-of-two sandwich $\lfloor k'(W)/2 \rfloor \le k(W) \le k'(W)$ (`kDiagDom_div_two_le_kSuperpos_and_le`, Proposition 6), and upper-bound saturation $k(W) = k'(W)$ when off-diagonal inner products are nonpositive (`kSuperpos_eq_kDiagDom_of_inner_nonpos`, Lemma 7).
- **Section 5 (Gaussian random dictionaries)**: Self-contained proofs of the Laurent–Massart $\chi^2(d)$ lower and upper exponential tail bounds, the half-normal median bound $\sqrt{2}\,\mathrm{erf}^{-1}(1/2) \ge 2/3$, Gaussian column-projection laws on `TauCeti.Probability.stdGaussianMatrix d n`, the high-probability lower and upper bounds on $k'(W)$ (`prop_randkW1_min`, `prop_randkW1`, `prop_randkW2`, Propositions 10–11; see `## Formalization Notes` for the $d \le n$ condition in Proposition 10), and the `90%`-probability two-sided bound of Theorem 8 (`thm_maingaussian`).
- **Section 6 (Real equiangular tight frames)**: Exact formula $k'(W) = \lceil 1/\mu \rceil$ (`lem_kDiagDom_etf`, Lemma 12), switching normalization degree $k_{\mathrm{SRG}} = \frac{n}{2} - 1 - \frac{n/d - 2}{2\mu}$, Gram row sign-balance bounds (`prop_ETFevensp`, `rem_numpm`, `cor_numpm2`, Proposition 13, Remark 14, Corollary 15), self-contained proofs under standard Lean axioms of both the real `(2, 4)` Gerzon nonexistence bound (`not_isETF_two_four`) and Lemmens–Seidel odd-integer reciprocal-coherence integrality (`inv_coherence_odd_int_of_isETF`), lower-bound saturation $k(W) = \lfloor k'(W)/2 \rfloor$ and closed-form $k'(W) = \lceil \sqrt{d(n-1)/(n-d)} \rceil$ for all real `(d, n)`-ETFs with $n > d + 1$ (`thm_lowersat`, `thm_mainETF`, Theorems 16 & 9), and an explicit `(3, 6)` icosahedral ETF witness (`icosahedralETF`).

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella | [`Papers/arxiv_2608_27540.lean`](Papers/arxiv_2608_27540/) | Re-exports all modules below in `namespace Papers.arxiv_2608_27540` |
| Sections 1.2, 2.2, 4 (Definitions, painless reconstruction, Welch–Rankin bound) | [`Defs.lean`](Papers/arxiv_2608_27540/Defs.lean) | `reluVec`, `relu_superposition_smul`, `sparsity`, `indicatorVec`, `coherence`, `minSqNorm`, `IsCentered`, `isCentered_iff_gram_mulVec_one`, `painless_reconstruction`, `welch_rankin_bound`, `topKSum`, `babelFun`, `kSuperpos`, `kDiagDom` |
| Section 3 (`Theorem 1`, `Remark 2`, lines 380–483) | [`RandomSupport.lean`](Papers/arxiv_2608_27540/RandomSupport.lean) | `bernoulliVecMeasure`, `randSupportBias`, `randSupportEst`, `gram_mulVec_add_randSupportBias_apply`, `measureReal_abs_sum_centered_ge_le`, `thm_randvec_support`, `thm_randvec_support_and_linf`, `unit_tightFrame_params`, `randSupportBias_of_isCentered`, `exists_randvec_nonvacuity_witness`, `exists_centered_unit_tightFrame_witness` |
| Sections 1.1 & 4 (`Lemma 4`, `Proposition 6`, `Lemma 7`, `(2,3)` color ETF) | [`WorstCaseSupport.lean`](Papers/arxiv_2608_27540/WorstCaseSupport.lean) | `worstCaseBias`, `worstCaseBias_recovers_support`, `le_kSuperpos_iff_topKSum`, `le_kDiagDom_iff_topKSum`, `le_kDiagDom_iff_babelFun_lt_one`, `kDiagDom_div_two_le_kSuperpos_and_le`, `kSuperpos_eq_kDiagDom_of_inner_nonpos`, `colorETF`, `isETF_colorETF`, `colorETF_nonunique_general`, `colorETF_injective_two_sparse`, `kDiagDom_colorETF`, `kSuperpos_colorETF` |
| Section 5 (Laurent–Massart tails, half-normal median, Gaussian projections) | [`GaussianConcentration.lean`](Papers/arxiv_2608_27540/GaussianConcentration.lean) | `chiSquared_sub_le_neg_two_sqrt_le_exp`, `chiSquared_sub_ge_two_sqrt_add_two_le_exp`, `halfNormalMedian`, `foldedNormal_cdf_halfNormalMedian`, `two_thirds_le_halfNormalMedian`, `hasLaw_norm_frameCol_sq`, `stdGaussianMatrix_col_proj_event_eq` |
| Sections 4 & 5 (`Theorem 8`, `Proposition 10`, `Proposition 11`, lines 665–802) | [`GaussianDictionary.lean`](Papers/arxiv_2608_27540/GaussianDictionary.lean) | `prop_randkW1_min`, `prop_randkW1`, `prop_randkW1_unbounded_d_counterexample`, `prop_randkW2`, `thm_maingaussian`, `thm_maingaussian_hundred` |
| Section 6 (`Lemma 12`, `Proposition 13`, `Remark 14`, `Corollary 15`, lines 807–931) | [`ETFSignBalance.lean`](Papers/arxiv_2608_27540/ETFSignBalance.lean) | `negOffDiagCount`, `posOffDiagCount`, `lem_kDiagDom_etf`, `kDiagDom_eq_ceil_inv_of_isETF`, `kSRG`, `negOffDiagCount_eq_kSRG_of_row_pos`, `exists_switching_row_pos`, `prop_ETFevensp`, `rem_numpm`, `simplexETF_balance_bound_eq`, `simplexETF_exists_neg_gram_switching`, `cor_numpm2` |
| Sections 4 & 6 (`Theorem 9`, `Theorem 16`, Gerzon & Lemmens–Seidel, `(3,6)` ETF) | [`ETFDictionary.lean`](Papers/arxiv_2608_27540/ETFDictionary.lean) | `not_isETF_two_four`, `inv_coherence_odd_int_of_isETF`, `thm_lowersat`, `thm_mainETF`, `icosahedralETF`, `isETF_icosahedralETF`, `kDiagDom_icosahedralETF`, `kSuperpos_icosahedralETF` |
