# Two-Colored Generalized Frobenius Partitions and Minimal-Excludant Sums over Bipartitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rong Chen, Kang-Yu Wang, and Yi-Ning Wang,
*Two-colored generalized Frobenius partitions and minimal-excludant sums over bipartitions*
(`arXiv:2606.19696`, compiled source `cpsi2_mex2_paper_revised_v14.tex`).

## Formalization Notes

Compiled source: `cpsi2_mex2_paper_revised_v14.tex`
(`arXiv:2606.19696`).

None.

## Source & Attribution

- **Title**: *Two-colored generalized Frobenius partitions and minimal-excludant sums over bipartitions*
- **Author(s)**: Rong Chen, Kang-Yu Wang, Yi-ning Wang
- **Copyright**: Copyright © 2026 Rong Chen, Kang-Yu Wang, Yi-ning Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.19696 (`arXiv:2606.19696v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every definition, lemma, theorem, and corollary in the compiled source
paper completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms and no `sorry` placeholders. All partition and Young-diagram constructions are
built on canonical `Nat.Partition`, `YoungDiagram`, `Nat.Partition.mex`, `YoungDiagram.staircase`,
and `PowerSeries` types.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1: $(k,a)$-colored Frobenius partitions, $c\psi_{k,a}(n)$, $C\Psi_{k,a}(q)$, $c\phi_k(n)$, $C\Phi_k(q)$ | `Papers/arxiv_2606_19696/Defs.lean` | `ColoredFrobeniusPartition`, `cpsi`, `CPsi`, `cphi`, `CPhi` |
| Section 2.2: bipartitions, $p(m)$, $p_2(m)$, $\operatorname{mex}_2(\pi)$, $\sigma\operatorname{mex}(n)$, $\sigma\operatorname{mex}_2(n)$, $E_2(n)$ | `Papers/arxiv_2606_19696/Defs.lean` | `pInt`, `sigmaMex`, `Bipartition`, `p2`, `p2Int`, `mex2`, `sigmaMex2`, `E2` |
| Section 3.1: one-color Durfee-rectangle identity $c\psi_{1,\frac12+y}(N) = p(N - \frac{y(y+1)}{2})$ | `Papers/arxiv_2606_19696/DurfeeRect.lean` | `shiftedDurfee`, `ofDurfeeRectDecomp`, `oneColorFrobeniusEquivPartition`, `cpsi_one_eq_pInt` |
| Section 3.1: $c\psi_{2,0}(n) = \sum_{d \in \mathbb{Z}} p_2(n - d(d+1))$ and $c\psi_{2,1}(n) = \sum_{d \in \mathbb{Z}} p_2(n - d^2)$ | `Papers/arxiv_2606_19696/FrobeniusSide.lean` | `cpsi_two_int_eq_finsum_p2Int`, `cpsi_two_zero_eq_finsum_p2Int`, `cpsi_two_one_eq_finsum_p2Int` |
| Section 3.2: $2\sigma\operatorname{mex}_2(n) = \sum_{d \in \mathbb{Z}} p_2(n - d(d+1))$ and $2\sigma\operatorname{mex}_2(n) - E_2(n) = \sum_{d \in \mathbb{Z}} p_2(n - d^2)$ | `Papers/arxiv_2606_19696/MexSide.lean` | `staircasePartition`, `ell`, `phiEquiv`, `psiPlusEquiv`, `psiMinusEquiv`, `two_mul_sigmaMex2_eq_finsum_p2Int`, `two_mul_sigmaMex2_sub_E2_eq_finsum_p2Int` |
| Section 3.2: $c\psi_{2,0}(n) = 2\sigma\operatorname{mex}_2(n)$ and $c\psi_{2,1}(n) = 2\sigma\operatorname{mex}_2(n) - E_2(n)$ | `Papers/arxiv_2606_19696/Main.lean` | `cpsi_two_zero_eq_two_mul_sigmaMex2`, `cpsi_two_one_eq_two_mul_sigmaMex2_sub_E2`, `cpsi_two_one_add_E2`, `small_values_witness`, `nontrivial_objects_witness` |
| Umbrella export | `Papers/arxiv_2606_19696.lean` | Re-exports all modules above |
