# The Relation Between Non-Exchangeability and Radial Asymmetry of Copulas

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: The relation between non-exchangeability and radial asymmetry of copulas
- **Authors**: Damjana Kokol Bukovšek, Tomaž Košir, Blaž Mojškerc, and Matjaž Omladič
- **Copyright**: Copyright © 2026 Damjana Kokol Bukovšek, Tomaž Košir, Blaž Mojškerc, and Matjaž Omladič (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2610.16631 (formalized version: `arXiv:2610.16631v1`, October 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2610_16631.lean` and `Papers/arxiv_2610_16631/`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2610.16631v1` by translating the mathematical definitions, statements, and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete, unconditional Lean 4 formalization of `arXiv:2610.16631v1` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms and no open-conjecture assumptions.

Let $\mathscr{C}$ (`ProbabilityTheory.Copula`) denote the space of bivariate copulas $C : [0, 1]^2 \to [0, 1]$, let $C^T(u, v) = C(v, u)$ (`Copula.swap`) be the transposed copula, and let $\widehat{C}(u, v) = u + v - 1 + C(1 - u, 1 - v)$ (`Copula.survival`) be the survival copula. The $L_\infty$ measure of non-exchangeability and the $L_\infty$ measure of radial asymmetry are
\[
  \mu_T(C) = \max_{(u, v) \in [0, 1]^2} \bigl|C(u, v) - C(v, u)\bigr|, \qquad
  \mu_R(C) = \max_{(u, v) \in [0, 1]^2} \bigl|C(u, v) - \widehat{C}(u, v)\bigr|.
\]
The main result (`Papers.arxiv_2610_16631.copulaAsymmetrySet_eq_asymmetryHexagon`, Theorem 3.1) determines the exact joint region
\[
  \Omega_{R, T} = \bigl\{ (\mu_R(C), \mu_T(C)): C \in \mathscr{C} \bigr\},
\]
proving that $\Omega_{R, T}$ equals the non-convex hexagon $\mathcal{A}\mathcal{B}\mathcal{C}\mathcal{D}\mathcal{E}\mathcal{F}$ (`Papers.arxiv_2610_16631.asymmetryHexagon`) with vertices
\[
  \mathcal{A}(0, 0), \quad \mathcal{B}\Bigl(\frac{1}{3}, 0\Bigr), \quad \mathcal{C}\Bigl(\frac{1}{3}, \frac{1}{6}\Bigr), \quad \mathcal{D}\Bigl(\frac{3}{10}, \frac{1}{5}\Bigr), \quad \mathcal{E}\Bigl(\frac{1}{3}, \frac{1}{3}\Bigr), \quad \mathcal{F}\Bigl(0, \frac{1}{4}\Bigr),
\]
equivalently characterized by $0 \le r \le \frac{1}{3}$, $0 \le t \le \frac{1}{4} r + \frac{1}{4}$, and $(t \le \frac{1}{2} - r \lor t \ge 4r - 1)$, with Lebesgue area $\frac{17}{180}$, equal to $85\%$ of the area of $[0, \frac{1}{3}]^2$.

## Section-to-Module Mapping

Paper-specific declarations live in namespace `Papers.arxiv_2610_16631`; reusable copula theory from `PaperLib` lives in namespace `ProbabilityTheory`.

| Paper section & results (`arXiv:2610.16631v1`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| §1 Introduction: reflections $C^{\sigma_1}, C^{\sigma_2}$, dihedral $D_4$ group action, exchangeability, radial symmetry, $D_4$-symmetry | `PaperLib/Probability/Copula/Symmetry.lean` | `Copula.reflectFst`, `Copula.reflectSnd`, `Copula.dihedralHom`, `Copula.dihedralHom_injective`, `Copula.IsExchangeable`, `Copula.IsRadiallySymmetric`, `Copula.IsDihedralSymmetric` |
| §2 Preliminaries: compactness of $\mathscr{C}$, $\mu_T(C)$, $\mu_R(C)$, Proposition 2.3 for $d_T$ and $d_R$, shuffles of $M$ | `PaperLib/Probability/Copula/Symmetry.lean`, `PaperLib/Probability/Copula/Asymmetry.lean`, `PaperLib/Probability/Copula/Shuffle.lean` | `Copula.isCompact_range_toContinuousMap`, `Copula.nonExchangeability`, `Copula.radialAsymmetry`, `maxNonExchangeabilityFun_eq`, `maxRadialAsymmetryFun_eq`, `UnitPartition`, `Copula.shuffleM` |
| §3 The main result: $\Omega_{R, T}$, hexagon $\mathcal{A}\mathcal{B}\mathcal{C}\mathcal{D}\mathcal{E}\mathcal{F}$, Theorem 3.1, triangles $\Delta_r^1$–$\Delta_r^4$, Lemma 3.2, Lemma 3.3 | `Papers/arxiv_2610_16631/Defs.lean`, `Papers/arxiv_2610_16631/Realizations.lean` | `copulaAsymmetrySet`, `asymmetryHexagon`, `mem_asymmetryHexagon_iff`, `asymmetryTriangle1`–`asymmetryTriangle4`, `pairwise_disjoint_asymmetryTriangle`, `mem_asymmetryTriangle_of_abs_sub_swap_eq`, `mem_asymmetryTriangle_of_abs_sub_survival_eq`, `min_add_sub_le_avg`, `copulaAsymmetrySet_eq_asymmetryHexagon` |
| §4 The bounds: Proposition 4.1, Proposition 4.2, Proposition 4.3, Theorem 4.4 | `Papers/arxiv_2610_16631/Bounds.lean` | `nonExchangeability_le_quarter_radialAsymmetry_add_quarter`, `four_mul_radialAsymmetry_sub_one_le_nonExchangeability`, `nonExchangeability_le_half_sub_radialAsymmetry`, `mem_asymmetryHexagon_of_copula` |
| §5 Realizations: Propositions 5.1–5.4 (boundary edges $\mathcal{B}\mathcal{C}$, $\mathcal{C}\mathcal{D}$, $\mathcal{D}\mathcal{E}$, $\mathcal{E}\mathcal{F}$), Proposition 5.5 (radial convexity), Theorem 5.6 | `Papers/arxiv_2610_16631/Shuffles.lean`, `Papers/arxiv_2610_16631/Realizations.lean` | `copulaBC`, `copulaCD`, `copulaDE`, `copulaEF`, `copulaEF7`, `exists_copula_of_mem_segment_BC`, `exists_copula_of_mem_segment_CD`, `exists_copula_of_mem_segment_DE`, `exists_copula_of_mem_segment_EF`, `exists_copula_smul`, `exists_copula_of_mem_asymmetryHexagon` |
| §6 Concluding remarks: non-convexity, conditional ranges, planar area $\frac{17}{180}$ ($85\%$ of $[0, \frac{1}{3}]^2$) | `Papers/arxiv_2610_16631/Defs.lean`, `Papers/arxiv_2610_16631/Realizations.lean` | `not_convex_copulaAsymmetrySet`, `volume_copulaAsymmetrySet`, `volume_copulaAsymmetrySet_eq_ratio`, `setOf_nonExchangeability_of_radialAsymmetry_le`, `setOf_nonExchangeability_of_radialAsymmetry_ge`, `setOf_radialAsymmetry_of_nonExchangeability` |

## Verification

Build and check from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2610_16631
```
