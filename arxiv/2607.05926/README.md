# Erdős--Falconer distance conjecture from an analytic perspective (`arXiv:2607.05926`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint *Erdős--Falconer distance conjecture from an analytic perspective* by Le Quang Ham and Dung The Tran.

## Source & Attribution

- **Title**: *Erdős--Falconer distance conjecture from an analytic perspective*
- **Author(s)**: Le Quang Ham, Dung The Tran
- **Copyright**: Copyright © 2026 Le Quang Ham, Dung The Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05926 (`arXiv:2607.05926v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Conditional Scope

All theorems, propositions, lemmas, and corollaries of `arXiv:2607.05926` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Notice the logical separation of layers in the paper itself:

1. **Conditional $q^m$ cross-distance theorem**: [`kloosterman_L1_distance`](Papers/arxiv_2607_05926/Transfer.lean) (Theorem 1.2) proves for any $\alpha \in \mathbb{R}$ (with the preprint focusing on $0 < \alpha < 1/2$) that *assuming* the open Kloosterman $L^1$ anti-concentration conjecture [`KloostermanL1Conjecture α`](Papers/arxiv_2607_05926/Defs.lean) (Conjecture 1.1), for every $m \ge 1$ there exists $C_{m,\alpha} > 0$ such that
   $$\min\{|E|, |F|\} \ge C_{m,\alpha} q^m \implies |\Delta_Q^\times(E, F)| > \alpha(q - 1)$$
   for all $E, F \subseteq \mathbb{F}_q^{2m}$ in odd characteristic.
2. **Unconditional quantitative transfer & baseline thresholds**: [`quantitative_transfer`](Papers/arxiv_2607_05926/Transfer.lean) (Proposition 1.3; proved in Lean for arbitrary $\alpha \in \mathbb{R}$) unconditionally converts any $q^{-\theta}$-level uniform Kloosterman $L^1$ lower bound into a $q^{m+\theta}$ distance threshold. Combining this with the unconditional second-moment and cubic-moment bounds [`prop_theta_half`](Papers/arxiv_2607_05926/KloostermanMoments.lean) and [`prop_theta_third`](Papers/arxiv_2607_05926/KloostermanCubic.lean) yields Corollary 1.4 unconditionally:
   - [`cor_unconditional_half`](Papers/arxiv_2607_05926/KloostermanCubic.lean): threshold $q^{m + 1/2}$ for every $0 < \alpha < 1$.
   - [`cor_unconditional_third`](Papers/arxiv_2607_05926/KloostermanCubic.lean): threshold $q^{m + 1/3}$ for every $0 < \alpha < 1/2$.
3. **Model regimes and endpoint obstructions**: [`prop_concentrated_measures`](Papers/arxiv_2607_05926/KloostermanMoments.lean) proves the $1/(4A)$ lower bound for measures supported on at most $A\sqrt{q}$ points; [`prop_coset_unions`](Papers/arxiv_2607_05926/KloostermanMoments.lean) proves $\Phi_U(\lambda) \ge \sqrt{(d - r)/(rd)}$ for unions of $r < d$ cosets of a subgroup $H \le \mathbb{F}_q^\times$ of index $d$; [`not_kloostermanL1Conjecture_one`](Papers/arxiv_2607_05926/KloostermanMoments.lean) disproves a $q$-independent positive lower bound at full support ($\alpha = 1$); and [`prop_near_full_tendsto`](Papers/arxiv_2607_05926/KloostermanMoments.lean) shows vanishing along moving supports whose densities tend to $1$.

## Section-to-Module Mapping

| Source Section / Label | Module | Lean Declarations |
|:--- |:--- |:--- |
| §1 | [`Defs.lean`](Papers/arxiv_2607_05926/Defs.lean) | `IsProbOn`, `uniformWeight`, `kloostermanL1Avg`, `KloostermanL1Conjecture`, `distanceSet`, `nonzeroDistanceSet` |
| §2 defs | [`Defs.lean`](Papers/arxiv_2607_05926/Defs.lean) | `epsSign`, `freqSphere`, `unnormalizedFourier`, `selfDistVar`, `overlapRatio`, `zeroCrossDistVar`, `crossDistVar`, `freqGramMatrix` |
| §2 | [`Preliminaries.lean`](Papers/arxiv_2607_05926/Preliminaries.lean) | `zero_incidence_bound_one`, `zero_incidence_bound` |
| §2 | [`Preliminaries.lean`](Papers/arxiv_2607_05926/Preliminaries.lean) | `sum_freqSphere_addChar` |
| §2 | [`Preliminaries.lean`](Papers/arxiv_2607_05926/Preliminaries.lean) | `freqGramMatrix_posSemidef`, `gramSelfEntry_re_nonneg`, `norm_gramCrossEntry_sq_le` |
| §2 | [`Preliminaries.lean`](Papers/arxiv_2607_05926/Preliminaries.lean) | `gramSelfEntry_eq`, `gramCrossEntry_eq`, `gram_kloosterman_expansion` |
| §3 | [`Transfer.lean`](Papers/arxiv_2607_05926/Transfer.lean) | `kloosterman_separation_of_lowerBound`, `claim_kloosterman_separation` |
| §1 & §3 | [`Transfer.lean`](Papers/arxiv_2607_05926/Transfer.lean) | `quantitative_transfer_balanced`, `quantitative_transfer`, `kloosterman_L1_distance_balanced_iff`, `kloosterman_L1_distance` |
| §4 (`\eqref{eq:K-autocorrelation-discussion}`, `\eqref{eq:second-moment-discussion}`) | [`KloostermanMoments.lean`](Papers/arxiv_2607_05926/KloostermanMoments.lean) | `sum_erase_zero_kloosterman_mul_eq`, `sum_erase_zero_kloosterman_sq` |
| §4.1 | [`KloostermanMoments.lean`](Papers/arxiv_2607_05926/KloostermanMoments.lean) | `prop_concentrated_measures`, `cosetUnion`, `prop_coset_unions`, `prop_coset_unions_of_le` |
| §4.2 | [`KloostermanMoments.lean`](Papers/arxiv_2607_05926/KloostermanMoments.lean) | `prop_full_support_eval`, `prop_full_support`, `not_kloostermanL1Conjecture_one`, `prop_near_full_bound`, `prop_near_full_tendsto` |
| §4.3 | [`KloostermanMoments.lean`](Papers/arxiv_2607_05926/KloostermanMoments.lean) | `prop_theta_half` |
| §4.4 | [`KloostermanCubic.lean`](Papers/arxiv_2607_05926/KloostermanCubic.lean) | `kloostermanMatrix`, `kloostermanMatrix_mulVec_one`, `kloostermanMatrix_sq`, `abs_sum_kloosterman_cube_le`, `centered_cubic_lower_bound`, `prop_theta_third_exact`, `prop_theta_third` |
| §1 & concrete witnesses | [`KloostermanCubic.lean`](Papers/arxiv_2607_05926/KloostermanCubic.lean) | `cor_unconditional_half`, `cor_unconditional_third`, `witness_zmod_five_balanced_gram`, `witness_zmod_seven_coset_and_matrix` |
| Umbrella export | [`../arxiv-2607.05926.lean`](Papers/arxiv_2607_05926/) | Publicly exports all modules above |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_05926'
lake exe axioms --module 'Papers.arxiv_2607_05926'
```
