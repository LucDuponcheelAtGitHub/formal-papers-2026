# Fixed-Lowering $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence Locality (`arXiv:2608.09962`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every mathematical definition, theorem, proposition, lemma, corollary, and worked example in Kyle Singh, *Fixed-lowering $\mathfrak{sl}_2$-triples for Laurent-shift operators: exact stencil endpoints and recurrence locality* (`arXiv:2608.09962`, `main-3.tex`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fixed-Lowering $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence Locality*
- **Author(s)**: Kyle Singh
- **Copyright**: Copyright © 2026 Kyle Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09962 (`arXiv:2608.09962v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source Section | Content |
| --- | --- | --- |
| `Papers.arxiv_2608_09962.LaurentShiftAlg` | Section 2 (Proposition 2.1, Lemma 2.2) | Laurent shift algebra $\mathcal{A} = \mathbb{K}[x]\langle S, S^{-1}\rangle / (Sx - (x+1)S)$, Ore extension isomorphism $\mathcal{A} \simeq_{\mathbb{K}} R[X; -\partial_D]$, CCR $[D, X] = 1$, and polynomial action faithfulness. |
| `Papers.arxiv_2608_09962.SeriesFaithfulness` | Section 2 (Lemma 2.2, Lemma 2.3) | Faithfulness of the $\mathbb{K}[[D]]$-action on $\mathbb{K}[x]$ and kernel characterization $\ker(\mathrm{ev}_0) = D R$ in $R = \mathbb{K}[S, S^{-1}]$. |
| `Papers.arxiv_2608_09962.FixedLoweringClass` | Section 2 (Theorem 2.4) | Classification of fixed-lowering $\mathfrak{sl}_2$-triples $(H, E, 1 - S)$ via unique parameters $(g, \lambda) \in R \times \mathbb{K}$ and CCR-preserving shear automorphisms $\sigma_g$. |
| `Papers.arxiv_2608_09962.StencilEndpoints` | Section 3 (Theorem 3.1–Proposition 3.6) | Exact lattice endpoints $\nu_\pm(H)$ and $\nu_\pm(E)$, one-sided stencil layers $\mathcal{L}_m$, $\mathcal{L}_0$/$\mathcal{L}_1$ descriptions, and Cartan recognition/reconstruction from $R_H$. |
| `Papers.arxiv_2608_09962.Eigenbasis` | Section 4 (Theorem 4.1–Theorem 4.4) | Similarity operator $U_g = \exp(G(D))$, monic eigenbasis $p_n = U_g x^{\underline{n}}$, exponential generating function, classified difference equations, and $\Delta$-Appell recognition. |
| `Papers.arxiv_2608_09962.RecurrenceFiltration` | Section 5.1 (Lemma 5.1–Theorem 5.4) | Intersection $\mathbb{K}[S, S^{-1}] \cap \mathbb{K}[D] = \mathbb{K}[S]$, uniform lower bandwidth $r$, degree-side recurrence $x p_n = \dots$, and endpoint–bandwidth equivalences. |
| `Papers.arxiv_2608_09962.AsymptoticTail` | Section 5.2 (Theorem 5.5) | Asymptotic tail polynomial $P_g(t)$, eventual nonvanishing of lag-$k$ recurrence coefficients when $p < -1$, and recovery of the lowest Laurent term $c_p S^p$. |
| `Papers.arxiv_2608_09962.DOrthogonality` | Section 5.3 (Corollary 5.6, Corollary 5.7, $B_g$ equation, two-sided remark) | Stencil–bandwidth filtration, generalized Favard theorem ($d \ge 1$), nested loci and exact regular $d$-orthogonal $\Delta$-Appell locus, degree-side operator $B_g$, and two-sided complement. |
| `Papers.arxiv_2608_09962.CharlierLocus` | Section 6 (Theorem 6.1, Corollary 6.2) | Equivalence of positive Borel orthogonality with infinite support and all finite moments, $g(S) = -a + (a+\beta)S^{-1}$ ($a > 0$), and $g \in \mathcal{L}_1$ with $c_0 < 0$, plus translated Poisson measure uniqueness via Hamburger moment determinacy. |
| `Papers.arxiv_2608_09962.Examples` | Section 7 (Examples 1–6) | All six worked examples from Section 7, including minimal and Charlier triples, positive powers, the complete 6-term quadratic band raising operator $E$, infinite-tail negative powers, and mixed two-sided shear. |
| `Papers.arxiv_2608_09962` | Umbrella | Publicly re-exports all modules of the formalization. |

## Formalized Results

1. **Ore Structure and Fixed-Lowering Classification** (`LaurentShiftAlg.lean`, `SeriesFaithfulness.lean`, `FixedLoweringClass.lean`): Constructs the Laurent shift algebra $\mathcal{A}$ via the Ore extension $R[X; -\partial_D]$, proves faithfulness of the $\mathcal{A}$- and $\mathbb{K}[[D]]$-actions on $\mathbb{K}[x]$, characterizes $\ker(\mathrm{ev}_0) = DR$, and classifies every fixed-lowering $\mathfrak{sl}_2$-triple $(H, E, 1 - S)$ over $\mathbb{K}$ (`[Field K] [CharZero K]`) by a unique shear $g(S) \in \mathbb{K}[S, S^{-1}]$ and spectral parameter $\lambda \in \mathbb{K}$.
2. **Stencil Endpoints, Layers, and Recognition** (`StencilEndpoints.lean`): Establishes the exact endpoint formulas $\nu_-(H) = \min(-1, p)$, $\nu_+(H) = \max(0, q+1)$, $\nu_-(E) = \min(-2, 2p)$, $\nu_+(E) = \max(-1, 2q+1)$, characterizes the one-sided layers $\mathcal{L}_m$, $\mathcal{L}_0$, and $\mathcal{L}_1$, and proves intrinsic reconstruction of $(g, \lambda, E)$ from $R_H = H - (2x - 2x S^{-1})$.
3. **Eigenbasis, Difference Equations, and Sequence Recognition** (`Eigenbasis.lean`): Defines $U_g = \exp(G(D))$ as a linear automorphism of $\mathbb{K}[x]$, proves $p_n = U_g x^{\underline{n}}$ is the unique monic eigenbasis for $H$ with $\mathfrak{sl}_2$-ladder actions and EGF $e^{G(z)}(1+z)^x$, derives the general finite-order difference equation, and proves the $\Delta$-Appell recognition criterion $A'(z)/A(z) \in \mathbb{K}[z, (1+z)^{-1}]$.
4. **Degree Recurrence, Asymptotic Tail, and $d$-Orthogonality** (`RecurrenceFiltration.lean`, `AsymptoticTail.lean`, `DOrthogonality.lean`): Proves the exact degree-side recurrence in terms of Taylor coefficients $h_k$ of $h(D) = S g(S)$, links finite bandwidth to $\nu_-(H) = -1$, $\nu_-(E) = -2$, and $r = \nu_+(H)$, characterizes the infinite-bandwidth tail polynomial $P_g$ when $p < -1$, proves both directions of the generalized Favard theorem for $d \ge 1$, identifies $\mathcal{L}_d \setminus \mathcal{L}_{d-1}$ with the regular $d$-orthogonal $\Delta$-Appell locus, and formalizes the spectral difference operator $B_g$.
5. **Positive Orthogonality on the Charlier Locus** (`CharlierLocus.lean`): Over $\mathbb{R}$, establishes the equivalence between positive orthogonality with respect to a finite-moment, infinite-support Borel measure, the locus $g(S) = -a + (a+\beta)S^{-1}$ ($a > 0$), and the half-plane $c_0 < 0$ in $\mathcal{L}_1$, identifies $p_n(x) = C_n(x + a + \beta; a)$, reduces the Cartan eigenvalue equation to the classical Charlier difference equation, and proves uniqueness of the translated Poisson measure up to a positive scalar via Hamburger moment determinacy.
6. **Worked Examples** (`Examples.lean`): Formally verifies all six examples in Section 7, including non-orthogonality in $\mathcal{L}_0$, three-point Charlier operators, the explicit 6-term $E$ in Example 4, the infinite recurrence expansion in Example 5, and opposite-endpoint separation in Example 6.

## Scope Notes

- All 22 core results (`Proposition`, `Lemma`, `Theorem`, `Corollary`, `Definition`) and all 6 Section 7 examples in `main-3.tex` (`arXiv:2608.09962`) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Table 1 summarizes the locus correspondences already proved theorem-by-theorem in `DOrthogonality.lean` and `CharlierLocus.lean`, and Section 8 (`Conclusion and outlook`) contains expository remarks and open directions for future work (`F = -(S - S^{-1})/2`) without mathematical theorem claims.
