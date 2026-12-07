# Measuring Learned Equivariance: An Information Theoretic Approach (`arXiv:2610.17269v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Claire Schlesinger, Wolfgang Gatterbauer, and Robin Walters, *Measuring Learned Equivariance: An Information Theoretic Approach* (`arXiv:2610.17269v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Measuring Learned Equivariance: An Information Theoretic Approach*
- **Author(s)**: Claire Schlesinger, Wolfgang Gatterbauer, Robin Walters
- **Copyright**: Copyright © 2026 Claire Schlesinger, Wolfgang Gatterbauer, Robin Walters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.17269 (`arXiv:2610.17269v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All formal mathematical definitions, lemmas, and propositions in Sections 3–4 and Appendix A of `arXiv:2610.17269v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Normalized Mutual Information & Mutual Determinism (Section 3.1, Appendix A Lemma 1)**: defines $\mathrm{NMI}_P(U, V) = \frac{2 I_P(U; V)}{H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(V)}$ on finite discrete random variables, proves symmetry and range bounds $0 \le \mathrm{NMI}_P(U, V) \le 1$, and proves $\mathrm{NMI}_P(U, V) = 1 \iff H_{P,\mathbb{R}}(U \mid V) = 0 \land H_{P,\mathbb{R}}(V \mid U) = 0$ under non-degenerate marginal entropy $0 < H_{P,\mathbb{R}}(U) + H_{P,\mathbb{R}}(V)$.
- **Equivariance & Discrete MIME Criterion (Sections 3.2 and 4.1, Proposition 1)**: defines pointwise and global $G$-equivariance, $G$-invariance, and squared equivariance error, and proves that $\mathrm{NMI}_P(f(X), f(\rho_X(g) X)) < 1$ rules out $G$-equivariance of $f$ at $g$.
- **HSIC, CKA, Extremal Alignment & Orthogonal CKALE Criterion (Sections 3.3–3.4, Section 4.2 Proposition 2, Appendix A Lemma 2)**: defines the centering matrix $H = I_n - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n^\top$, centered Gram matrices $\tilde{K} = H K H$, feature/linear/RBF kernel Gram matrices, $\mathrm{HSIC}(K_X, K_Y)$, and $\mathrm{CKA}(K_X, K_Y) \in [0, 1]$; proves that for non-degenerate centered Gram matrices $\mathrm{CKA}(K_X, K_Y) = 1 \iff \exists c > 0,\, \tilde{X} = c\,\tilde{Y}$; proves orthogonal invariance of linear and RBF kernels as well as positive isotropic scaling invariance of linear CKA; and proves that $\mathrm{CKA}(K_{f(\mathbf{X})}, K_{f(\rho_X(g)\mathbf{X})}) < 1$ rules out $G$-equivariance of $f$ at $g$ when $\rho_Y(g)$ is orthogonal.
- **Concrete Equivariance & Detection Witnesses (Sections 4.1–4.2)**: proves $C_4$-equivariance of $2 \times 2$ quadrant summation on $4 \times 4$ images and provides non-degenerate equivariant and non-equivariant instantiations for both MIME (on $4$-bit circular states) and CKALE (under $90^\circ$ rotations on $\mathbb{R}^2$).

The empirical neural network training experiments and numerical tables in Section 5 and Appendices B–C (`tab:mi-proof` through `tab:cka-blind`, `fig:lee-vs-cka`, `fig:sweep-effects`) are outside the scope of this formalization.

## Module Map

| Paper Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1 (Eqs. 1–2) | `Papers/arxiv_2610_17269/Basic.lean` | `normalizedMutualInfoRV`, `normalizedMutualInfoRV_symm`, `normalizedMutualInfoRV_nonneg`, `normalizedMutualInfoRV_le_one` |
| Section 3.2 | `Papers/arxiv_2610_17269/Basic.lean` | `IsEquivariantAt`, `IsEquivariant`, `IsInvariant`, `equivarianceError` |
| Section 4.1 (Proposition 1) | `Papers/arxiv_2610_17269/Basic.lean` | `mime_normalizedMutualInfoRV_eq_one_of_isEquivariantAt`, `mime_not_isEquivariantAt_of_lt_one` |
| Appendix A (Lemma 1) | `Papers/arxiv_2610_17269/Basic.lean` | `condEntropyRVReal_eq_zero_of_normalizedMutualInfoRV_eq_one`, `normalizedMutualInfoRV_eq_one_iff` |
| Sections 3.3–3.4 (Eqs. 3–4) | `Papers/arxiv_2610_17269/KernelAlignment.lean` | `centeringMatrix`, `centeredGram`, `kernelGramMatrix`, `linearKernel`, `rbfKernel`, `hsic`, `cka`, `cka_nonneg`, `cka_le_one` |
| Appendix A (Lemma 2) | `Papers/arxiv_2610_17269/KernelAlignment.lean` | `cka_eq_one_iff` |
| Section 4.2 (Proposition 2) | `Papers/arxiv_2610_17269/KernelAlignment.lean` | `IsOrthogonallyInvariantKernel`, `ckale_cka_eq_one_of_isEquivariantAt`, `ckale_not_isEquivariantAt_of_lt_one`, `cka_linearKernel_orthogonal_smul` |
| Sections 4.1–4.2 (Examples) | `Papers/arxiv_2610_17269/Examples.lean` | `isEquivariant_quadrantSum`, `mime_equivariant_witness_eq_one`, `mime_non_equivariant_witness_lt_one`, `ckale_equivariant_witness_eq_one`, `ckale_non_equivariant_witness_lt_one` |
| Root Export | `Papers/arxiv_2610_17269.lean` | Umbrella export importing `Basic`, `KernelAlignment`, and `Examples` |
