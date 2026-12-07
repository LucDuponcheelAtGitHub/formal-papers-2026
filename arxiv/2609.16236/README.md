# A Proof of the Fong–Tsui Conjecture (`arXiv:2609.16236`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohamed Amine Aouichaoui, Fuad Kittaneh, and Yicen Ma, *A proof of the Fong--Tsui conjecture* (`arXiv:2609.16236`), proving that every bounded linear operator $T \in \mathcal{B}(\mathcal{H})$ on a complex Hilbert space satisfying $|T| \leq |\operatorname{Re} T|$ is self-adjoint.

## Formalization Notes

Source: Mohamed Amine Aouichaoui, Fuad Kittaneh, and Yicen Ma, *A proof of the Fong--Tsui conjecture* (`arXiv:2609.16236`, `Fong_Tsui_conjecture_proof.tex`).

None.

## Source & Attribution

- **Title**: *A proof of the Fong--Tsui conjecture*
- **Author(s)**: Mohamed Amine Aouichaoui, Fuad Kittaneh, Yicen Ma
- **Copyright**: Copyright © 2026 Mohamed Amine Aouichaoui, Fuad Kittaneh, Yicen Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.16236 (`arXiv:2609.16236v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and proofs in `Fong_Tsui_conjecture_proof.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Continuous-time operator Lyapunov equation** (`PaperLib.Analysis.InnerProductSpace.LyapunovEquation`): proves exponential decay $\|e^{-tH}\| \leq e^{-\delta t}$ for self-adjoint $H \geq \delta I$ ($\delta > 0$), Bochner integrability on $(0, \infty)$, the integral formula $Z = \int_0^\infty e^{-tH} R e^{-tH}\,dt$ solving $HZ + ZH = R$, uniqueness, self-adjointness and positivity preservation, and the implication $Z = Z^*, HZ + ZH \leq 0 \implies Z \leq 0$.
- **Quadratic-commutator inequality** (`Papers.arxiv_2609_16236.Inequality`): formalizes Lemma 2.1 (`\label{lem:inequality}`, `quadratic_commutator_eq_zero`), showing that $H = H^* \geq \delta I$ ($\delta > 0$), $X = X^*$, $F \geq 0$, and $X^2 + i[H, X] + HF + FH \leq 0$ imply $X = F = 0$.
- **Quadratic modulus inequality** (`Papers.arxiv_2609_16236.Quadratic`): formalizes Theorem 2.2 (`\label{thm:quadratic}`, `quadratic_modulus_eq_zero`), showing that self-adjoint $A, B$ and positive $K$ satisfying $K \leq \alpha |A|$ ($0 < \alpha < 2$) and $B^2 + i[A, B] + |A|K + K|A| \leq K^2$ satisfy $B = K = 0$.
- **Fong–Tsui conjecture** (`Papers.arxiv_2609_16236.Main`): formalizes Theorem 1.1 (`\label{thm:main}`, `fong_tsui`), deducing `IsSelfAdjoint T` from `CFC.abs T ≤ CFC.abs (ℜ T : E →L[ℂ] E)` by applying `quadratic_modulus_eq_zero` with $A = \operatorname{Re} T$, $B = \operatorname{Im} T$, $K = |\operatorname{Re} T| - |T|$, and $\alpha = 1$.

## Module Map

| Module | Source correspondence | Main declarations |
|:--- |:--- |:--- |
| `PaperLib.Analysis.InnerProductSpace.LyapunovEquation` | Section 2, Eqs. `(2.1)`–`(2.2)` (Bhatia–Rosenthal 1997, Thm. 9.2) | `ContinuousLinearMap.lyapunovIntegral`, `lyapunovIntegral_spec`, `lyapunov_unique`, `lyapunovIntegral_nonneg`, `nonpos_of_isSelfAdjoint_of_lyapunov_nonpos` |
| `Papers.arxiv_2609_16236.Inequality` | Section 2, Lemma 2.1 | `sq_add_commutator_identity`, `commutator_add_commutator_identity`, `quadratic_commutator_eq_zero` |
| `Papers.arxiv_2609_16236.Quadratic` | Section 2, Theorem 2.2 | `quadratic_modulus_eq_zero` |
| `Papers.arxiv_2609_16236.Main` | Section 1, Theorem 1.1 | `fong_tsui`, `fong_tsui_nontrivial_witness` |
| `Papers.arxiv_2609_16236` | Root export module | Re-exports `Inequality`, `Quadratic`, and `Main` |
