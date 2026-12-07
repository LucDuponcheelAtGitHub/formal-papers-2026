# Secret Sharing at the Shannon Ceiling (`arXiv:2608.17047v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christopher Williamson, *Secret Sharing at the Shannon Ceiling* (`arXiv:2608.17047v1`, 18 August 2026), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Secret Sharing at the Shannon Ceiling*
- **Author(s)**: Christopher Williamson
- **Copyright**: Copyright © 2026 Christopher Williamson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17047v1 (`arXiv:2608.17047v1`, dated 18 August 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For every integer $k \ge 3$ (giving $n = 3k \ge 9$ participants), the paper constructs an explicit matching-selector access structure $\Gamma_k$ on three cyclically indexed classes $\{X_i, Y_i, h_i : i \in \mathbb{Z}_k\}$ in which each helper $h_s$ selects the perfect matching $M_s = \{\{Y_i, X_{i+s}\} : i \in \mathbb{Z}_k\}$, and a coalition is authorized if and only if it contains some $h_s$ together with at least one endpoint of every edge in $M_s$.

Using only elementary Shannon inequalities and averaging over the $4k^2$-element affine-and-swap symmetry group $\mathcal{G}$ of $\Gamma_k$, every finite perfect secret-sharing scheme realizing $\Gamma_k$ satisfies:

$$\sum_{i=0}^{k-1} \bigl(H(X_i) + H(Y_i)\bigr) \ge k(k+1) H(S),$$

$$\tau(\Gamma_k) \ge k(k+2) = \frac{n^2}{9} + \frac{2n}{3} = \Omega(n^2), \qquad \sigma(\Gamma_k) \ge \frac{k+1}{2} = \frac{n}{6} + \frac{1}{2} = \Omega(n),$$

together with the corresponding alphabet-size and fixed-length binary bit-length lower bounds.

The formalization builds directly on the finite Shannon entropy, mutual information, conditional mutual information, monotone `AccessStructure`, `AccessScheme`, and generic secret-sharing construction (`genericUniformAccessScheme`) from `CslibFrontier` and `Mathlib`. Universal existence of a perfect scheme for every finite monotone access structure with $\emptyset \notin \Gamma$ ensures that the infima $\tau(\Gamma_k)$ and $\sigma(\Gamma_k)$ are taken over genuinely nonempty families and furnishes a concrete non-vacuity witness for every $k \ge 3$.

## Modules

- [`Papers/arxiv_2608_17047.lean`](Papers/arxiv_2608_17047/): public entrypoint re-exporting all modules of the formalization.
- [`Papers/arxiv_2608_17047/EntropyScheme.lean`](Papers/arxiv_2608_17047/EntropyScheme.lean): finite entropy-based perfect secret-sharing schemes (`PerfectScheme`), standard conditional entropy and conditional mutual information identities Eqs. (1)–(3), Lemma 1, bridge from `Cslib.Crypto.Protocols.SecretSharing.AccessScheme`, universal existence via `genericUniformAccessScheme`, and complexity measures `totalComplexity` ($\tau$) and `maxComplexity` ($\sigma$).
- [`Papers/arxiv_2608_17047/MatchingSelector.lean`](Papers/arxiv_2608_17047/MatchingSelector.lean): participant set `Participant k` ($\mathcal{P}_k$), matching-selector access structure `matchingSelectorAccess k` ($\Gamma_k$), non-wrapping ranges `xRange`, `yRange`, `hRange`, the $4k^2$-element symmetry group `Sym k` ($\mathcal{G}$), authorization invariance, faithful permutation action for $k \ge 3$, orbit averages `[A]`, and the singleton average identity Eq. (19).
- [`Papers/arxiv_2608_17047/Certificate.lean`](Papers/arxiv_2608_17047/Certificate.lean): the $4k$-term entropy certificate `certB` ($\mathcal{B} = \mathcal{H} + \mathcal{C}$), authorization checks for the $k + 1$ dealer applications, symmetry-shifted lower bounds Eqs. (7) and (8), the seven averaged orbit expansions Eqs. (9)–(11) and (12)–(16), full ledger cancellation `Av(B) = 2[X_0]` Eq. (18), and Theorem 2.
- [`Papers/arxiv_2608_17047/Complexity.lean`](Papers/arxiv_2608_17047/Complexity.lean): helper share lower bounds, Corollary 3 for $\tau(\Gamma_k)$ and $\sigma(\Gamma_k)$ in both $k$ and $n = 3k$ forms, asymptotic $\Omega(n^2)$ and $\Omega(n)$ `IsBigO` theorems, the abstract `Fin n` theorem for all multiples $n \ge 9$ of $3$, alphabet-size bounds Eqs. (20) and (21), fixed-length binary bit-length bounds, a direct `AccessScheme` corollary, and non-vacuity witnesses.

## Source Correspondence (`csirmaz_improvement.tex`, `arXiv:2608.17047v1`)

| Source item (`csirmaz_improvement.tex`) | Lean declaration (`Papers.arxiv_2608_17047.*`) |
| :--- | :--- |
| Section 2, Eqs. (1)–(3) (L114–118) | `PerfectScheme.condEntropy_eq_sub`, `PerfectScheme.condMutualInfo_eq_sub`, `PerfectScheme.condMutualInfo_eq_four` |
| Lemma 1 (L128–140) | `PerfectScheme.dealer_condEntropy_ge`, `PerfectScheme.dealer_condMutualInfo_ge` |
| Section 3, $\mathcal{P}_k$ and $\Gamma_k$ (L185–207) | `Participant`, `matchingSelectorAccess`, `Participant.card_eq` |
| Section 4, certificate $\mathcal{B} = \mathcal{H} + \mathcal{C}$ & Eq. (7) (L227–268) | `certB`, `certH`, `certC`, `certB_ge` (at `g = 1`) |
| Section 5, group $\mathcal{G}$, Eqs. (D)–(W) & Eq. (8) (L272–362) | `Sym`, `Sym.card_eq`, `Sym.toPerm_injective`, `Sym.authorized_image_iff`, `orbitAvg_image`, `certB_ge` |
| Section 6, Eqs. (9)–(16), Eq. (18) & Eq. (19) (L381–718) | `groupAvg_certC1`–`groupAvg_certC3`, `groupAvg_certH1`–`groupAvg_certH4`, `groupAvg_certB_eq`, `orbitAvg_singleton_X0` |
| Theorem 2, Eq. (6) (L210–216) | `charged_share_entropy_sum_ge`, `charged_share_entropy_range_sum_ge` |
| Corollary 3 (L744–753) | `totalComplexity_matchingSelector_ge`, `totalComplexity_matchingSelector_ge_n`, `maxComplexity_matchingSelector_ge`, `maxComplexity_matchingSelector_ge_n`, `totalComplexity_isBigO`, `maxComplexity_isBigO` |
| Abstract, $n \ge 9$ with $3 \mid n$ (L34–44) | `exists_accessStructure_fin_shannon_ceiling` |
| Section 7, Eqs. (20)–(21) & bit lengths (L775–803) | `alphabet_total_ratio_ge`, `alphabet_max_ratio_ge`, `bitlength_total_ge`, `bitlength_max_ge`, `binary_total_length_ge`, `binary_max_length_ge` |

## Formalization Notes

- **Lemma 1(2) generality:** In `PerfectScheme.dealer_condMutualInfo_ge`, the hypothesis $a \ne b$ stated in Lemma 1(2) of `csirmaz_improvement.tex` (`arXiv:2608.17047v1`, L135) is not required for the four-term conditional mutual information expansion or conclusion ($I(a; a \mid A) = H(a \mid A) \ge H(S)$), so the formalized theorem omits it and strictly generalizes the stated lemma.
- **Universe polymorphism of $\tau(\Gamma)$ and $\sigma(\Gamma)$:** The infima `totalComplexity.{u, v}` and `maxComplexity.{u, v}` are quantified over finite secret types in `Type u` and share families in `Party → Type v`. Because `exists_perfectScheme.{u, v}` constructs a realizing scheme in arbitrary universes whenever $\emptyset \notin \Gamma$, both infima are over nonempty sets in every universe pair.
