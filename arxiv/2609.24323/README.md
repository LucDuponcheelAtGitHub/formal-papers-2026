# Derivation Algebras of Three-Dimensional Leibniz Algebras: A Complete Description

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Derivation Algebras of Three-Dimensional Leibniz Algebras: A Complete Description*
- **Author(s)**: Leonid A. Kurdachenko, Oleksandr O. Pypka, Mykola M. Semko
- **Copyright**: Copyright © 2026 Leonid A. Kurdachenko, Oleksandr O. Pypka, Mykola M. Semko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24323 (`arXiv:2609.24323v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the results of `arXiv:2609.24323` (`derivation_algebras_3d_leibniz.tex`) over an arbitrary field $\mathbb{F}$, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Characteristic-subspace invariance & the sixteen-type classification** (`Defs.lean`, `Classification.lean`): invariance of the Leibniz kernel $\mathrm{Leib}(L)$, derived ideal $[L, L]$, left center $\zeta^{\mathrm{left}}(L)$, right center $\zeta^{\mathrm{right}}(L)$, and two-sided center $\zeta(L)$ under all derivations (`invariant_characteristic_submodules`); parameter isomorphism equivalences for $L_3(\alpha)$, $L_5(\beta)$, $L_8(\lambda)$, $L_{14}(\rho)$, and $L_{16}(\beta, \gamma)$; alternate basis presentations from Remark 2.2 (`tableL2Alt`, `tableL7Alt`, `tableL13Alt`, `tableL14OneAlt`, `tableL15Alt`); and the exhaustive classification of three-dimensional non-Lie left Leibniz algebras over arbitrary fields (`exists_leibnizEquiv_canonical`).
- **Nilpotent types with one-dimensional Leibniz kernel** (`NilpotentBasic.lean`, `NilpotentChar2.lean`): explicit $3 \times 3$ matrix realizations, dimensions, canonical parameter bases, Lie bracket tables, and internal semidirect/direct decompositions for $L_1$, $L_2$, $L_3(\alpha)$ ($\alpha \ne 0, -1$), $L_4$, $L_5(\beta)$ ($X^2 + \beta$ root-free), and $L_6(\delta)$, including the five-dimensional characteristic-two enhancements for $L_4$ and $L_5(\beta)$ (Theorems 3.1–3.4).
- **Non-nilpotent types with one-dimensional Leibniz kernel** (`OneDimKernel.lean`): explicit matrix realizations, dimensions, canonical bases, $( \mathbb{F} u \rtimes \mathbb{F} v ) \oplus \mathbb{F} w$ and $\mathbb{F} u \rtimes \mathbb{F} v$ decompositions, parameter independence for $\mathrm{Der}(L_8(\lambda))$ and $\mathrm{Der}(L_{10}(r))$, and the explicit shift derivation on $L_9$ (Theorems 4.1–4.3 and Remark 4.2).
- **Types with two-dimensional Leibniz kernel** (`TwoDimKernel.lean`, `MainTheorem.lean`): explicit matrix realizations, dimensions, canonical bases, abelian and $( \mathbb{F} v \rtimes \mathbb{F} u ) \oplus \mathbb{F} w$ decompositions for $L_{12}$, $L_{13}$, $L_{14}(\rho)$ ($\rho \ne 1$), $L_{15}$, and $L_{16}(\beta, \gamma)$, the Lie isomorphism $\mathfrak{gl}_2(\mathbb{F}) \simeq \mathrm{Der}(L_{14}(1))$ (Theorem 5.1), the characteristic-two dimension increase for $L_{15}$ and $L_{16}(\beta, 0)$ (Theorem 5.2 and Remark 5.3), cyclic one-generation of $L_{16}(\beta, \gamma)$ (Remark 5.4), and the Main Theorem (`main_theorem`, Theorem 1.1 and Table 2).

## Module Map

- `Papers/arxiv_2609_24323.lean`: root umbrella importing all paper modules.
- `Papers/arxiv_2609_24323/Defs.lean`: structure-constant tables `L₁`–`L₁₆(β, γ)`, `StdLeibniz3`, characteristic-submodule invariance, and basis/splitting helpers.
- `Papers/arxiv_2609_24323/SemidirectHelpers.lean`: matrix derivation characterizations and direct/semidirect Lie-algebra splitting constructions.
- `Papers/arxiv_2609_24323/Classification.lean`: parameter equivalences and the sixteen-type exhaustion theorem (`exists_leibnizEquiv_canonical`).
- `Papers/arxiv_2609_24323/NilpotentBasic.lean`: alternate `L₂` presentation and derivation Lie algebras of `L₁`, `L₂`, `L₃(α)`, and `L₆(δ)`.
- `Papers/arxiv_2609_24323/NilpotentChar2.lean`: derivation Lie algebras and characteristic-two dimension jumps for `L₄` and `L₅(β)`.
- `Papers/arxiv_2609_24323/OneDimKernel.lean`: alternate `L₇` presentation, `L₉` shift derivation, and derivation Lie algebras of `L₇`–`L₁₁`.
- `Papers/arxiv_2609_24323/TwoDimKernel.lean`: alternate presentations for `L₁₃`, `L₁₄(1)`, `L₁₅` and derivation Lie algebras of `L₁₂`–`L₁₆(β, γ)`.
- `Papers/arxiv_2609_24323/MainTheorem.lean`: `L₁₆(β, γ)` remarks, twenty-one-row summary table (`SummaryDerivationDescription`), and `main_theorem`.
