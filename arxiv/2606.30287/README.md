# On the Probability a Weighted Bernoulli Sum Exceeds Its Mean

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Aleksa Milojević and Benny Sudakov
- **Source**: `arXiv:2606.30287v1` (2026-06-29; `main.tex`)
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero custom or external axioms

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *On the Probability a Weighted Bernoulli Sum Exceeds Its Mean*
- **Author(s)**: Aleksa Milojevic, Benny Sudakov
- **Copyright**: Copyright © 2026 Aleksa Milojevic, Benny Sudakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.30287 (`arXiv:2606.30287`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Overview

This directory formalizes Aleksa Milojević and Benny Sudakov, *On the Probability a Weighted
Bernoulli Sum Exceeds Its Mean* (`arXiv:2606.30287v1`), under standard Lean axioms:

- **Open conjectures formulated as `Prop` predicates**:
  - **Conjecture 1**: `ProbabilityTheory.WeightedBernoulliMeanBoundAt` (pointwise at $p \in [0, 1]$) and `ProbabilityTheory.WeightedBernoulliMeanConjecture` (for all $0 \le p \le 1/3$), proved equivalent to the general statement over arbitrary probability spaces `(Ω, P)` and mutually independent `Ber((1 : ℝ), 0, p)` random variables.
  - **Conjecture 2**: `Finset.ManickamMiklosSinghiAt` and `Finset.ManickamMiklosSinghiConjecture` (in `PaperLib.Combinatorics.SetFamily.ManickamMiklosSinghi`).
  - **Conjecture 3**: `Finset.RestrictedMMSAt`, `Finset.RestrictedMMSVariantAt`, and `Finset.RestrictedMMSVariantConjecture`, capturing zero-sum vectors with at most $C$ nonnegative entries and mutually equal negative entries.
- **Unconditionally proved theorems and implications**:
  - **Theorem 4**: proved unconditionally as the implication from `Finset.RestrictedMMSVariantAt c` ($c > 0$) to `ProbabilityTheory.WeightedBernoulliMeanBoundAt p` for all $p < 1/c$ (and up to the closed endpoint $p \le 1/c$), and from `Finset.RestrictedMMSVariantConjecture` ($n \ge (3 + o(1))k$) to `ProbabilityTheory.WeightedBernoulliMeanConjecture` ($0 \le p \le 1/3$), via the random one-hot-column $0/1$-matrix and uniform $k$-subset coupling (**Claim 1** and **Claim 2**) together with coordinatewise monotone Bernoulli coupling and rational approximation from below.
  - **Proposition 5**: exact evaluations for $w = (1/3, 1/3, 1/3)$ on $(1/3, 1/2)$ ($\mathbb{P}[X \ge p] = p(3p - 2p^2) < p$) and $w = (1/2, 1/2)$ on $(1/2, 1)$ ($\mathbb{P}[X \ge p] = p^2 < p$), paired with an unconditional proof at $p = 1/2$, yielding the sharp characterization `WeightedBernoulliMeanBoundAt p ↔ (p : ℝ) = 1 / 2` on $(1/3, 1)$ and refuting `Finset.RestrictedMMSVariantAt c` for every $0 < c < 3$.
  - **Supporting combinatorial and boundary results**: the Alon–Emek–Feldman–Tennenholtz coupling bound at $p = 1/n$ for all integers $n \ge 1$ (including $p = 1/3$), the Bier–Manickam divisibility theorem ($k \mid n$) and cubic-root counterexample construction ($(\alpha - 1)^3 = \alpha^2$, $\alpha \in (3.1478, 3.148)$) for the Manickam–Miklós–Singhi conjecture, the conditional corollary `ManickamMiklosSinghiConjecture → ∀ p ≤ 1/4, WeightedBernoulliMeanBoundAt p`, and the Section 3 rescaling equivalence $Z_i = (w_i / p) v_i$ at the boundary $\sum_{i=1}^m \mu_i = 1$ of Samuels' problem.
  - **Historical literature note**: quantitative bounds on the classical Manickam–Miklós–Singhi conjecture cited in the introduction's survey paragraph (such as Tyomkyn's, Alon–Huang–Sudakov's $33 k^2$, and Pokrovskiy's $10^{46} k$ bounds) are external background results and are not formalized here.

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Module & Main Declarations |
|:--- |:--- |:--- |
| Section 1, lines 126–130 | Weighted Bernoulli sum $X = \langle w, v \rangle \in [0, 1]$, $\mathbb{E}[X] = p$, tightness at $m = 1$ | `Papers.arxiv_2606_30287.WeightedBernoulli`: `bernoulliVecMeasure`, `ae_weightedSum_mem_Icc`, `integral_weightedSum_eq`, `measureReal_weightedSum_ge_eq_of_fin_one` |
| Section 1, Conjecture 1 (, lines 131–134) | Lower bound $\mathbb{P}[\langle v, w \rangle \ge p] \ge p$ for $0 \le p \le 1/3$ | `Papers.arxiv_2606_30287.WeightedBernoulli`: `WeightedBernoulliMeanBoundAt`, `WeightedBernoulliMeanConjecture`, `weightedBernoulliMeanBoundAt_iff_forall_hasLaw`, `weightedBernoulliMeanConjecture_iff_real` |
| Section 1, line 138 | Unconditional $p = 1/n$ coupling bound (`[AEFT13]`) | `Papers.arxiv_2606_30287.RandomMatrixCoupling`: `weightedBernoulliMeanBoundAt_inv_natCast`, `weightedBernoulliMeanBoundAt_third`, `inv_natCast_le_measureReal_weightedSum` |
| Section 1, Conjecture 2 (, lines 144–149) | Classical Manickam–Miklós–Singhi conjecture ($n \ge 4k$) | `PaperLib.Combinatorics.SetFamily.ManickamMiklosSinghi`: `nonnegSumPowersetCard`, `ManickamMiklosSinghiAt`, `ManickamMiklosSinghiConjecture` |
| Section 1, lines 151–160 | Bier–Manickam $k \mid n$ theorem and $(\alpha - 1)^3 = \alpha^2$ counterexample family for $c \in (3, \alpha)$ | `PaperLib.Combinatorics.SetFamily.ManickamMiklosSinghi`: `manickamMiklosSinghiAt_of_dvd`, `bierManickamAlpha`, `card_nonnegSumPowersetCard_bierManickamVec`, `choose_sub_three_lt_choose_pred_iff`, `exists_not_manickamMiklosSinghiAt_of_rat_mem_Ioo` |
| Section 1, Conjecture 3 (, lines 163–166) | Restricted MMS variant (at most $C$ nonnegative entries, equal negative entries, $n \ge (3 + \varepsilon)k$) | `Papers.arxiv_2606_30287.RandomMatrixCoupling`: `Finset.RestrictedMMSAt`, `Finset.RestrictedMMSVariantAt`, `Finset.RestrictedMMSVariantConjecture` |
| Section 1, Theorem 4 (, lines 168–172) | Restricted MMS at slope $c$ implies Conjecture 1 for $p < 1/c$; $(3 + o(1))k$ implies $p \le 1/3$; MMS implies $p \le 1/4$ | `Papers.arxiv_2606_30287.RandomMatrixCoupling`: `weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt`, `le_measureReal_weightedSum_of_restrictedMMSVariantAt`, `weightedBernoulliMeanConjecture_of_restrictedMMSVariantConjecture`, `le_measureReal_weightedSum_of_restrictedMMSVariantConjecture`, `weightedBernoulliMeanBoundAt_of_manickamMiklosSinghiConjecture` |
| Section 2, Claim 1 & Claim 2 (lines 180–207) | Random one-hot-column $0/1$-matrix coupling, distributional identity $Y \stackrel{d}{=} \langle w, v \rangle$, shifted row-sum bound $\mathbb{P}[Y \ge p] \ge p$, monotone Bernoulli coupling, rational limit | `Papers.arxiv_2606_30287.RandomMatrixCoupling`: `oneHotColMatrix`, `subsetRowSum`, `matrixSubsetMeasure`, `identDistrib_subsetRowSum_weightedSum`, `div_le_measureReal_subsetRowSum_of_restrictedMMSAt`; `Papers.arxiv_2606_30287.WeightedBernoulli`: `measureReal_weightedSum_ge_mono`, `weightedBernoulliMeanBoundAt_of_forall_rat_lt` |
| Section 2, Proposition 5 (, lines 209–219) | Failure for all $p \in (1/3, 1) \setminus \{1/2\}$ and validity at $p = 1/2$ | `Papers.arxiv_2606_30287.Counterexamples`: `measureReal_uniformThreeWeights_ge_eq`, `measureReal_uniformThreeWeights_ge_lt`, `measureReal_uniformTwoWeights_ge_eq`, `measureReal_uniformTwoWeights_ge_lt`, `weightedBernoulliMeanBoundAt_half`, `not_weightedBernoulliMeanBoundAt_of_mem_Ioo_ne_half`, `exists_weights_measureReal_lt_of_mem_Ioo_ne_half`, `weightedBernoulliMeanBoundAt_iff_eq_half_of_mem_Ioo` |
| Section 3, lines 225–241 | Samuels' candidate product $Q_t$ and boundary rescaling $a_i = w_i / p$ at $\sum_i \mu_i = 1$ | `Papers.arxiv_2606_30287.WeightedBernoulli`: `samuelsCandidate`, `integral_div_mul_bernoulli_eq`, `sum_integral_div_mul_bernoulli_eq_one`, `weightedSum_ge_iff_rescaled_ge_one`, `rescaled_ge_one_iff_lt_one_le_one_sub`, `weightedSum_ge_iff_rescaled_lt_one_le_one_sub` |
