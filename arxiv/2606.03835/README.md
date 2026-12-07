# Formalizing all indexed mathematics as a benchmark for general reasoning, with the example of implementing dilatations of categories

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: A. Mayeux
- **arXiv**: [`arXiv:2606.03835v2`](https://arxiv.org/abs/2606.03835) (`cs.DB`, 2026)
- **Lean 4 formalization**: `Papers.arxiv_2606_03835`

## Overview and Scope

This directory contains a Lean 4 formalization of the mathematical content of Section 5 (*Categorical Algebra in Lean*) of A. Mayeux, *Formalizing all indexed mathematics as a benchmark for general reasoning, with the example of implementing dilatations of categories* (`arXiv:2606.03835v2`), building directly on Mathlib's localization construction (`CategoryTheory.Localization.Construction`) and sieves (`CategoryTheory.Sieve`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Sections 1–4 and Subsection 5.6 of the paper discuss research motivation, corpus-scale formalization estimates, and organizational proposals rather than mathematical theorems; all mathematical definitions, constructions, properties, and Theorem 5.9 from Subsections 5.1–5.5 are formalized completely without `sorry`:

1. **Centers and localization (`Papers/arxiv_2606_03835/Center.lean`)**:
   - `Papers.arxiv_2606_03835.Center`: a center $\{[N_i, d_i]\}_{i \in I}$ in a category $\mathcal{C}$, pairing each morphism $d_i : \operatorname{dom}(d_i) \to \operatorname{cod}(d_i)$ with a sieve $N_i$ over $\operatorname{cod}(d_i)$ (Subsection 5.4, Definition 5.7).
   - `Papers.arxiv_2606_03835.centerMorphismProperty`, `CenterLocalization`, `localizationFunctor`, and `CenterQuiver`: the localized category $\mathcal{C}[\Sigma^{-1}]$, localization functor $L : \mathcal{C} \to \mathcal{C}[\Sigma^{-1}]$, and localization quiver $\mathcal{G}$ (Subsections 5.3–5.4, Definitions 5.1–5.5), together with the universal property of localization (Proposition 5.6; `localizationLift`, `localizationLift_fac`, `localizationLift_uniq`).
   - `Papers.arxiv_2606_03835.isSieveBoundedBy_iff`: characterization of the sieve inclusion $S^{\mathcal{D}}_{F(N)} \subseteq S^{\mathcal{D}}_{F(d)}$ via factorizations $F(n) = u \circ F(d)$ (Subsections 5.1–5.2).

2. **Prescribed $\{[N_i, d_i]\}_{i \in I}$-fractions (`Papers/arxiv_2606_03835/Fraction.lean`)**:
   - `Papers.arxiv_2606_03835.Fraction` (Subsection 5.5, Definition 5.8): a sequence of $k \ge 0$ steps $X_r \xrightarrow{n_r} Y_r = \operatorname{cod}(d_{i_r}) \xrightarrow{l_{d_{i_r}}} \operatorname{dom}(d_{i_r}) = X_{r+1}$ with $n_r \in N_{i_r}$, followed by a final arrow $a : X_k \to X_{k+1}$ in $\mathcal{C}$.
   - `Papers.arxiv_2606_03835.invInPath`, `fractionInPathSingle`, `fractionInPathSeq`, `fractionInPathLast`, `fractionInPathFull`, and `fractionInLocFull`: realization of a `Fraction` as a path in `LocQuiver` and as a morphism in $\mathcal{C}[\Sigma^{-1}]$.
   - `Papers.arxiv_2606_03835.IsPrescribedFraction`: predicate characterizing morphisms in $\mathcal{C}[\Sigma^{-1}]$ represented by a `Fraction`, proved closed under identities (`isPrescribedFraction_id`), morphisms of $\mathcal{C}$ (`isPrescribedFraction_of_hom`), elementary fractions $d_i^{-1} \circ n$ (`isPrescribedFraction_elementary`), and composition (`isPrescribedFraction_comp`), with structural induction (`isPrescribedFraction_induction`).

3. **Dilatation category and universal property (`Papers/arxiv_2606_03835/Dilatation.lean`)**:
   - `Papers.arxiv_2606_03835.Dilatation`, `dilatationFunctor`, and `dilatationToLocalization`: the dilatation category $\mathcal{C}'$, the canonical functor $\Theta : \mathcal{C} \to \mathcal{C}'$ (identity on objects), and the faithful inclusion $\mathcal{C}' \to \mathcal{C}[\Sigma^{-1}]$ (Subsections 5.1 and 5.5).
   - `Papers.arxiv_2606_03835.dilatationFraction` and `dilatation_existsUnique_fraction`: for every $i \in I$ and every $n : X \to \operatorname{cod}(d_i)$ in $N_i$, the unique morphism $b : \Theta(X) \to \Theta(\operatorname{dom}(d_i))$ in $\mathcal{C}'$ satisfying $b \gg \Theta(d_i) = \Theta(n)$ (Subsection 5.1).
   - `Papers.arxiv_2606_03835.dilatationLift`, `dilatationLift_fac`, `dilatationLift_uniq`, and `dilatation_universal_property` (**Theorem 5.9**): for any $\Sigma$-regular functor $F : \mathcal{C} \to \mathcal{D}$ (i.e., $\mathcal{D} \to \mathcal{D}[F(\Sigma)^{-1}]$ is faithful) satisfying $S^{\mathcal{D}}_{F(N_i)} \subseteq S^{\mathcal{D}}_{F(d_i)}$ for all $i \in I$, there exists a unique functor $F' : \mathcal{C}' \to \mathcal{D}$ with $\Theta \ggg F' = F$.

4. **Specializations and concrete witness (`Papers/arxiv_2606_03835/Examples.lean`)**:
   - `Papers.arxiv_2606_03835.dilatationTopEquiv`: when $N_i = \top$ for all $i \in I$, $\mathcal{C}' \simeq \mathcal{C}[\Sigma^{-1}]$.
   - `Papers.arxiv_2606_03835.dilatationBotEquiv`: when $N_i = \bot$ for all $i \in I$ and $L : \mathcal{C} \to \mathcal{C}[\Sigma^{-1}]$ is faithful, $\mathcal{C} \simeq \mathcal{C}'$.
   - `Papers.arxiv_2606_03835.triangleCenter`, `triangleCenter_universal_witness`, and `triangleCenter_no_hom_two_one`: an explicit 3-object poset category witness jointly satisfying all hypotheses of Theorem 5.9 and exhibiting a dilatation strictly intermediate between $\mathcal{C}$ and $\mathcal{C}[\Sigma^{-1}]$.

## Source-to-Module Mapping

| Source Reference (`Mayeux-final-IntelliSys.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Subsections 5.1–5.2 | `Papers/arxiv_2606_03835/Center.lean` | `isSieveBoundedBy_iff`, `localizationFunctor_inverts_mor` |
| Subsections 5.3–5.4 (Definitions 5.1–5.5, Proposition 5.6, Definition 5.7) | `Papers/arxiv_2606_03835/Center.lean` | `Center`, `isCenterMor`, `centerMorphismProperty`, `CenterLocalization`, `localizationFunctor`, `CenterQuiver`, `localizationLift` |
| Subsection 5.5, Definition 5.8 | `Papers/arxiv_2606_03835/Fraction.lean` | `Fraction`, `invInPath`, `fractionInPathSingle`, `fractionInPathSeq`, `fractionInPathLast`, `fractionInPathFull`, `fractionInLocFull`, `IsPrescribedFraction` |
| Subsections 5.1 and 5.5, Theorem 5.9 | `Papers/arxiv_2606_03835/Dilatation.lean` | `Dilatation`, `dilatationFunctor`, `dilatationToLocalization`, `dilatationFraction`, `dilatation_existsUnique_fraction`, `dilatationLift`, `dilatation_universal_property` |
| Section 5 boundary cases & witness | `Papers/arxiv_2606_03835/Examples.lean` | `dilatationTopEquiv`, `dilatationBotEquiv`, `triangleCenter`, `triangleCenter_universal_witness`, `triangleCenter_no_hom_two_one` |

## Source & Attribution

- **Title**: *Formalizing all indexed mathematics as a benchmark for general reasoning, with the example of implementing dilatations of categories*
- **Author(s)**: A. Mayeux
- **Copyright**: Copyright © 2026 A. Mayeux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.03835 (`arXiv:2606.03835v2`); arXiv cs.DB (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
