# A counter-example to persistence in generalised preferential attachment trees (`arXiv:2604.15007v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tejas Iyer**, *"A counter-example to persistence in generalised preferential attachment trees"* (`arXiv:2604.15007v1`).

## Source & Attribution

- **Title**: *A counter-example to persistence in generalised preferential attachment trees*
- **Author(s)**: Tejas Iyer
- **Copyright**: Copyright © 2026 Tejas Iyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15007 (`arXiv:2604.15007v1`); DOI: https://doi.org/10.1214/26-ecp809; Electronic Communications in Probability (Rank #142)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All definitions, intermediate arguments, and theorems of `main.tex` (`arXiv:2604.15007v1`, DOI `10.1214/26-ecp809`) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved preprint hypotheses. In particular, both the bounded-degree genealogy finiteness lemma (`ae_finite_words_bounded_pureBirthLaw`, cited in the paper from Iyer–Lodewijks) and the explosion of the Galganov–Ilienko benchmark pure-birth process (`isExplosiveCMJ_pureBirthLaw_galganovIlienkoRate`, cited in the paper from Galganov–Ilienko) are proved completely in Lean 4.

Every project-specific declaration lives inside `namespace Papers.arxiv_2604_15007`, built on the canonical recursive-tree and Crump–Mode–Jagers (CMJ) probability carriers `RecursiveParentSeq`, `preferentialAttachmentLaw`, `pureBirthLaw`, `cmjLaw`, `cmjChronParent`, and `IsExplosiveCMJ`:

1. **Persistent hubs and the explosive divergent-reciprocal criterion (`Papers/arxiv_2604_15007/PersistentHub.lean`)**:
   - `IsPersistentHub` and `HasPersistentHub` formalize persistent hubs in the generalised preferential attachment tree trajectory `RecursiveParentSeq`, alongside measurability (`measurableSet_isPersistentHub`, `measurableSet_hasPersistentHub`) and concrete positive/negative deterministic trajectory benchmarks (`hasPersistentHub_const_zero`, `not_hasPersistentHub_staircase`).
   - `exists_le_recursiveOutDegreeInf_of_hasPersistentHub` shows that on a locally finite recursive tree with a persistent hub, all asymptotic vertex out-degrees are uniformly bounded above.
   - `ae_finite_words_bounded_pureBirthLaw` proves by exponential tilting and Tonelli/geometric-series bounds that under `cmjLaw (pureBirthLaw f)` (`f > 0`), almost surely only finitely many Ulam–Harris individuals with bounded child indices can be born by any finite horizon `T`.
   - `ae_not_hasPersistentHub_of_not_summable_inv_of_isExplosiveCMJ` concludes that whenever `f > 0`, `∑_{j=0}^∞ 1/f(j) = ∞`, and `pureBirthLaw f` is CMJ-explosive, almost surely the generalised preferential attachment tree has no persistent hub.
2. **Galganov–Ilienko explosive pure-birth construction (`Papers/arxiv_2604_15007/GalganovIlienko.lean`)**:
   - Defines block parameters $d_{m+1} = 4^{(m+1)^2}$ (`dBlock`), $\alpha_{m+1} = 2^{2^{(m+1)^3}}$ (`alphaBlock`), block start positions `blockStart`, block index lookup `blockIdx`, general lead-block sequences `blockSeq`, and the Galganov–Ilienko sequence `galganovIlienkoRate` (`1, α₁, …, α₁, 1, α₂, …, α₂, …`).
   - Proves `isExplosiveCMJ_pureBirthLaw_galganovIlienkoRate` via unit-exponential scaling, Gamma lower-tail bounds on small-block indices, Markov's inequality on large-block indices, and Iyer's generational-cohort explosion criterion (`isExplosiveCMJ_of_tendsto_div_mul`).
3. **Counter-example to persistence under square-reciprocal summability (`Papers/arxiv_2604_15007/Counterexample.lean`)**:
   - Defines `counterexampleRate = blockSeq (fun m ↦ (m : ℝ) + 1)` ($1, \alpha_1, \dots, \alpha_1, 2, \alpha_2, \dots, \alpha_2, \dots$), proves positivity (`counterexampleRate_pos`), divergence of reciprocals (`not_summable_inv_counterexampleRate`), convergence of squared reciprocals (`summable_inv_sq_counterexampleRate`), and the exact block decomposition (`tsum_inv_sq_counterexampleRate`).
   - Proves rate monotonicity of pure-birth CMJ explosion (`isExplosiveCMJ_pureBirthLaw_mono`), deduces explosion for `pureBirthLaw counterexampleRate` (`isExplosiveCMJ_pureBirthLaw_counterexampleRate`), and establishes the main theorem `counterexample_no_persistent_hub` (Theorem `\label{thm:counter-example}`) together with the CMJ branching corollary `ae_not_hasPersistentHub_cmjChronParent_counterexampleRate`.

For a minor proof-display discrepancy on line 161 of `main.tex`, see [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2604_15007/PersistentHub.lean`: `IsPersistentHub`, `HasPersistentHub`, measurability, deterministic star/staircase benchmarks, `ae_finite_words_bounded_pureBirthLaw`, and `ae_not_hasPersistentHub_of_not_summable_inv_of_isExplosiveCMJ`.
- `Papers/arxiv_2604_15007/GalganovIlienko.lean`: `dBlock`, `alphaBlock`, `blockStart`, `blockIdx`, `blockSeq`, `galganovIlienkoRate`, and `isExplosiveCMJ_pureBirthLaw_galganovIlienkoRate`.
- `Papers/arxiv_2604_15007/Counterexample.lean`: `counterexampleRate`, reciprocal divergence, square-reciprocal summability and exact block decomposition, `isExplosiveCMJ_pureBirthLaw_mono`, `counterexample_no_persistent_hub`, and `ae_not_hasPersistentHub_cmjChronParent_counterexampleRate`.
- `Papers/arxiv_2604_15007.lean`: top-level umbrella module exporting `PersistentHub`, `GalganovIlienko`, and `Counterexample`.
- Upstream canonical carriers used: `PaperLib.Probability.CrumpModeJagers.{RecursiveTree, Basic, Explosion, PureBirth, Chronological, Poissonization}`.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
(`arXiv:2604.15007v1`, DOI `10.1214/26-ecp809`).

### 1. Missing exponent in the squared-reciprocal block sum (`Section 2`, line 161)

- **Compiled source location**: `main.tex`, Section 2, Proof of
  Theorem `\label{thm:counter-example}`, line 161.
- **Discrepancy**: After defining $f$ by blocks $(1, \alpha_1, \dots, \alpha_1, 2, \alpha_2, \dots,
  \alpha_2, \dots)$ with $d_k = 4^{k^2}$ copies of $\alpha_k = 2^{2^{k^3}}$ in each block $k \ge 1$,
  line 161 writes
  $$\sum_{j=0}^{\infty} \frac{1}{f(j)^2} = \sum_{k=1}^{\infty} \frac{1}{k^2} + \sum_{k=1}^{\infty} \frac{4^{k^2}}{2^{2^{k^3}}} < \infty.$$
  Because each of the $d_k$ interior entries in block $k$ equals $\alpha_k = 2^{2^{k^3}}$, its
  contribution to $\sum_{j=0}^\infty f(j)^{-2}$ is $\alpha_k^{-2} = (2^{2^{k^3}})^{-2}$ rather
  than $\alpha_k^{-1} = (2^{2^{k^3}})^{-1}$. Since $\alpha_k \ge 4 > 1$ for every $k \ge 1$, every
  interior block term is strictly smaller than printed, so the stated equality fails strictly ($<$
  rather than $=$). Both series converge, so the `< \infty` conclusion of Theorem
  `\label{thm:counter-example}` is unaffected.
- **Formalization and strict comparison**:
  - `Papers.arxiv_2604_15007.tsum_inv_sq_counterexampleRate` (`Papers/arxiv_2604_15007/Counterexample.lean`)
    proves the exact block decomposition
    $$\sum_{j=0}^{\infty} \frac{1}{f(j)^2} = \sum_{m=0}^{\infty} \frac{1}{(m+1)^2} + \sum_{m=0}^{\infty} \frac{d_{m+1}}{\alpha_{m+1}^2}.$$
  - `Papers.arxiv_2604_15007.tsum_inv_sq_counterexampleRate_lt_printed` (`Papers/arxiv_2604_15007/Counterexample.lean`)
    proves the strict inequality against the printed right-hand side:
    $$\sum_{j=0}^{\infty} \frac{1}{f(j)^2} < \sum_{m=0}^{\infty} \frac{1}{(m+1)^2} + \sum_{m=0}^{\infty} \frac{d_{m+1}}{\alpha_{m+1}}.$$

*(Minor typographical notes that do not affect the formalization: line 118 starts the sum at
$j = 1$ whereas lines 132 and 135 start at $j = 0$; line 132 omits `< \infty` in the informal prose
motivation while Theorem `\label{thm:counter-example}` on line 135 states it explicitly; and the
third underbrace on line 159 prints `\alpha_2, \cdots, \alpha_3` instead of `\alpha_3, \cdots,
\alpha_3`.)*
