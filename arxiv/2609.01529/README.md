# Formalization of `arXiv:2609.01529v2` — *Multiplicative comparisons of Rényi entropies for weighted Bernoulli sums*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Jiange Li, *Multiplicative comparisons of
Rényi entropies for weighted Bernoulli sums* (`arXiv:2609.01529v2`), verified in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s or external megatheorem
axioms.

## Formalization Notes

No mathematical or statement-level divergences from the source paper. All definitions, lemmas,
theorems, open-conjecture formulations, and quantitative remarks in `arXiv:2609.01529v2` are
formalized in standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: Multiplicative comparisons of Rényi entropies for weighted Bernoulli sums
- **Author(s)**: Jiange Li
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under the
  CC0 1.0 Universal Public Domain Dedication (`Copyright © 2026 Jiange Li` waived under CC0 1.0).
- **Source**: https://arxiv.org/abs/2609.01529 (`arXiv:2609.01529v2`, 2026-09-19; LaTeX source in
  `main.tex`).
- **Source Paper License**: Creative Commons CC0 1.0 Universal (CC0 1.0) Public Domain Dedication —
  https://creativecommons.org/publicdomain/zero/1.0/ (legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any kind;
  see Section 4(b) of the CC0 1.0 legal code
  (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2609.01529.lean` and
  `Papers/arxiv-2609.01529/` together with `README.md` constitute an AI-generated
  formalization adapted from the preprint above. No endorsement by or affiliation with the original
  author is implied.

## Mathematical Scope

All mathematical definitions, lemmas, theorems, quantitative remarks, and open-conjecture
formulations in the compiled source (`main.tex`) are formalized in
standard Lean axioms:

- **Discrete Rényi entropies and background comparisons (Section 1.1)**: real-valued discrete Rényi
  entropies $H_\alpha(p)$ across $\alpha \in [0, \infty]$ (`InformationTheory.pmfRenyiEntropyReal`,
  `InformationTheory.renyiEntropyRVReal`), endpoint limits as $\alpha \to 0^+$, $\alpha \to 1$, and
  $\alpha \to \infty$, order antotonicity, supercritical multiplicative comparison
  $H_\alpha(X) \le \frac{1 - 1/\beta}{1 - 1/\alpha} H_\beta(X)$ for $1 < \alpha < \beta \le \infty$
  (Eq. (1.1)), and impossibility of universal subcritical multiplicative
  bounds on $0 \le \alpha < \beta \le 1$ via $\mathrm{Bern}(q)$ as $q \to 0^+$.
- **Madiman–Jain–Sah–Sawhney conjecture and sharpness of the constant $2$ (Conjecture 1.1 &
  Remark 1.2)**: the open conjecture $H_0(S_w) \le 2 H_\infty(S_w)$ is defined
  as a `Prop` predicate `ProbabilityTheory.WeightedBernoulliEntropyConjecture` in
  `PaperLib.Probability.Combinatorics.SubsetSumEntropy` (no paper theorem assumes this
  conjecture), alongside the block-lacunary binomial construction proving $\lim_{k \to \infty}
  H_0(S_w) / H_\infty(S_w) = 2$ so no constant $c < 2$ can hold universally.
- **Largest-fiber modulo-$2$ coupling and positive-order comparison (Section 2 & Theorem 1.4)**:
  Lemma 2.1 for independent random vectors $X$ (uniform on
  $\{0, 1\}^n$) and $Y$ (uniform on a largest fiber $B = \{x : \langle w, x \rangle = \tau\}$) with
  $Z = X \oplus Y$, the conditional moment doubling inequalities (Eqs. (2.5)–(2.6)), and Theorem 1.4 establishing
  $H_\alpha(S_w) \le C_\alpha H_\infty(S_w)$ for all $\alpha > 0$ and $w \in \mathbb{R}^n$ in both
  canonical distribution and general probability-space random-variable forms.
- **Dissociated multisets, abelian-group biased Bernoullis, and logarithmic zeroth-order bounds
  (Section 3, Theorems 1.5, 3.1, 3.5, 3.6, & Remark 1.6)**: multiset additive dissociativity
  (Definition 3.2) and its equivalence with distinct submultiset sums,
  maximal dissociated $\{-1, 0, 1\}$-representations (Lemma 3.4),
  Theorem 3.6 for independent heterogeneous biased Bernoulli
  sums in arbitrary additive commutative groups $G$, Theorem 3.5,
  Theorem 3.1, Theorem 1.5, Section 1.3
  Minkowski-sum injectivity, and Remark 1.6 (Eq. (1.5)) establishing
  $\rho(w) \ge e^{-\varepsilon n} \implies |\mathcal{R}(w)| \le e^{\delta(\varepsilon) n}$ with
  $\delta(\varepsilon) = O(\varepsilon \log(1/\varepsilon))$.

Expository prose remarks without standalone formal claims — Remark 1.3 (literature survey on
log-concave entropies), Remark 1.7 (motivational summary of how $\delta(\varepsilon)$ enters the
external randomized bin-packing runtime analysis of Nederlof, Pawlewicz, Swennenhuis, and
Węgrzycki), and Section 4 (open problems on biased couplings and $q$-ary sums) — are not separate
Lean theorems.

## Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1.1 Background, Eq. `(1.1)`, Conj. 1.1, Rmk. 1.2 | `PaperLib/Probability/Combinatorics/SubsetSumEntropy.lean` | `pmfRenyiEntropyReal`, `renyiEntropyRVReal`, `pmfRenyiEntropyReal_ofReal_le_div_mul`, `not_exists_const_pmfRenyiEntropyReal_le_of_lt_of_le_one`, `WeightedBernoulliEntropyConjecture`, `tendsto_ratio_entropy_blockLacunaryWeight`, `forall_lt_two_exists_weightedBernoulliSum_gt` |
| Sec. 1.3 Minkowski coupling & Sec. 2 Lemma 2.1, Eqs. `(2.1)`–`(2.6)` | `Papers/arxiv-2609.01529/LargestFiberCoupling.lean` | `IsUniformZeroOneVec`, `subsetSumPMFApply`, `subsetSumRange`, `maxPointProb`, `largestFiber`, `xorBoolVec`, `largestFiberCoupling_uniform_and_indep`, `largestFiberCoupling_likelihood_bounds`, `largestFiberCoupling_partialSums_and_pushforward`, `sum_subsetSumPMFApply_rpow_le_avg_maskWeight`, `card_add_nsmul_eq_mul_of_injOn_inner_of_mem_levelSet` |
| Sec. 1.2 & Sec. 2 Theorem 1.4, Eq. `(2.7)` | `Papers/arxiv-2609.01529/PositiveOrderComparison.lean` | `dyadicDoublingSteps`, `renyiPositiveOrderConst`, `pmfRenyiEntropyReal_half_weightedBernoulliSum_le`, `pmfRenyiEntropyReal_le_two_mul_top_of_half_le`, `pmfRenyiEntropyReal_weightedBernoulliSum_le`, `renyiEntropyRVReal_weightedBernoulliSum_le` |
| Sec. 3 Def. 3.2, Lemma 3.4, Thm. 3.5, Thm. 3.6 | `Papers/arxiv-2609.01529/DissociatedZeroOrder.lean` | `Multiset.IsAddDissociated`, `Multiset.isAddDissociated_iff_nodup_powerset_sum`, `Multiset.IsMaximalAddDissociated`, `Multiset.IsMaximalAddDissociated.exists_coeff_sum_eq`, `IsBernoulliRV`, `renyiEntropyRVReal_zero_le_mul_top_abelian`, `pmfRenyiEntropyReal_zero_le_logb_mul_top` |
| Sec. 1.2 Thm. 1.5, Rmk. 1.6 (Eq. `(1.5)`), & Sec. 3 Thm. 3.1 | `Papers/arxiv-2609.01529/ZeroOrderComparison.lean` | `pmfRenyiEntropyReal_zero_le_interp`, `pmfRenyiEntropyReal_zero_le_two_add_logb_mul_top`, `zeroOrderComparisonFactor`, `pmfRenyiEntropyReal_zero_le_zeroOrderComparisonFactor_mul_top`, `renyiEntropyRVReal_zero_le_zeroOrderComparisonFactor_mul_top`, `subsetSumEntropyDelta`, `card_subsetSumRange_le_exp_subsetSumEntropyDelta`, `isBigO_subsetSumEntropyDelta` |
| Top-level paper umbrella | `Papers/arxiv-2609.01529.lean` | Re-exports all four paper modules (`Papers.arxiv_2609_01529`) |
