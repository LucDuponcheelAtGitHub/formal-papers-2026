# A Problem on Sumset Sizes of Sets of Lattice Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Melvyn B. Nathanson**, *A problem on sumset sizes of sets of lattice points* (`arXiv:2607.20571`).

## Source & Attribution

- **Title**: *A problem on sumset sizes of sets of lattice points*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2026 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20571 (`arXiv:2607.20571v1`, dated 2026-07-21); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems in this formalization are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions:

- **Sumsets, sumset-size ranges, and Theorem 1 (`SumsetSizes.lean`)**:
  - Unrestricted $h$-fold sumsets (`hFoldSumset`, bridged to pointwise `h • A`) and restricted $h$-fold sumsets of pairwise distinct elements (`restrictedSumset` and `finsetRestrictedSumset`) on additive structures.
  - Ranges of sumset sizes $\mathcal{R}_X(h, k)$ (`sumsetSizeRange`) and restricted sumset sizes $\widehat{\mathcal{R}}_X(h, k)$ (`restrictedSumsetSizeRange`) over $k$-element subsets of an additive commutative semigroup $X$, together with monotonicity under injective additive homomorphisms and subsemigroup embeddings (`sumsetSizeRange_subset_of_addSubsemigroup_equiv`, `restrictedSumsetSizeRange_subset_of_addSubsemigroup_equiv`).
  - The $g$-adic linear projection $\varphi_g(x_1, \dots, x_n) = \sum_{i=1}^n x_i g^{i-1}$ on $\mathbb{R}^n$ (`gAdicLinearMap`) and on $\mathbb{Z}^n$ (`gAdicIntHom`), injectivity on discrete lattice cubes $[0, m]^n \cap \mathbb{Z}^n$ when $g > m$ (`injOn_gAdicIntHom_latticeCube`, `injOn_gAdicLinearMap_realLatticeCube`) with sharpness counterexamples at $g = m$, sumset commutation identities $\varphi_g(hA) = h\varphi_g(A)$ and $\varphi_g(\widehat{hA}) = \widehat{h\varphi_g(A)}$, and the additive $h$-Freiman isomorphism property (`isAddFreimanIso_gAdicIntHom`, `isAddFreimanIso_gAdicLinearMap`).
  - Theorem 1: $\mathcal{R}_{\mathbb{Z}}(h, k) = \mathcal{R}_{\mathbb{Z}^n}(h, k)$ (`sumsetSizeRange_int_eq_lattice`) and $\widehat{\mathcal{R}}_{\mathbb{Z}}(h, k) = \widehat{\mathcal{R}}_{\mathbb{Z}^n}(h, k)$ (`restrictedSumsetSizeRange_int_eq_lattice`) for all $n \ge 1$, together with sharpness at $n = 0$ for $k \ge 2$.
- **Interval cutoffs, $\ell^\infty$-diameter, cube bounds, and Problem 3 (`DiameterBounds.lean`)**:
  - Finiteness of $\mathcal{R}_X(h, k)$ and $\widehat{\mathcal{R}}_X(h, k)$ (`sumsetSizeRange_finite`, `restrictedSumsetSizeRange_finite`), bounded interval and cube sumset-size sets (`intervalSumsetSizes`, `intervalRestrictedSumsetSizes`, `cubeSumsetSizes`, `cubeRestrictedSumsetSizes`), and existence of finite cutoffs $N$, $\widehat{N}$, and $M$ realizing the full sumset-size ranges (Problem 1, `\label{lattice:N}` and `\label{lattice:N-hat}`).
  - Minimal positive cutoffs $N(h, k)$ (`minIntervalBound`), $\widehat{N}(h, k)$ (`minRestrictedIntervalBound`), $N_n(h, k)$ (`minCubeBound`), and $\widehat{N}_n(h, k)$ (`minRestrictedCubeBound`), `IsLeast` characterizations over positive integers and (for $k \ge 2$) over all integers $\mathbb{Z}$ (Problem 2), dimension antitonicity, and $g$-adic Freiman upper bounds (`minIntervalBound_le_gAdic_sum`, `minRestrictedIntervalBound_le_gAdic_sum`).
  - $\ell^\infty$-norm and `Metric.diam` characterizations on $\mathbb{R}^n$ (`norm_pi_eq_sup'_abs`, `diam_eq_sSup_norm_sub`), translation of bounded subsets of diameter at most $d$ into $[0, d]^n$ (`exists_vadd_subset_Icc_of_diam_le`, `exists_vadd_subset_Icc_diam`), and equivalence between $\ell^\infty$-diameter $\le d$ and integer lattice translation into $\{0, \dots, d\}^n$ (`diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube`).
  - Problem 3 (`CubeBoundLeRoot`, formalizing $N_n(h, k) \le N(h, k)^{1/n}$): verified positively for $k = 2$ across all $n \ge 1$ and $h$ (`cubeBoundLeRoot_two_right`), and disproved as a universal inequality via arithmetic-progression rigidity of minimum sumset size (`sub_one_le_minCubeBound`, `exists_not_cubeBoundLeRoot`) and the exact computation $N(2, 3) = 3$, $N_n(2, 3) = 2$ for every $n \ge 2$ (`not_cubeBoundLeRoot_two_three`).
- **Open computational and estimation problems**:
  - General closed-form formulas or sharp asymptotic estimates for $N(h, k)$, $\widehat{N}(h, k)$, and $N_n(h, k)$ across arbitrary $(h, k)$ are posed as open research questions in Problems 1–3 of the source preprint; their exact mathematical definitions, existence and minimality theorems, bidirectional bounds, and exact values at $k = 2$ and $(h, k) = (2, 3)$ are formalized.

## Section-to-Module Mapping

| Source Location (`Sumset_sizes_of_sets_of_lattice_points.tex`, `arXiv:2607.20571`) | Lean Module | Key Declarations (`Papers.arxiv_2607_20571.*`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2607_20571.lean` | Re-exports `SumsetSizes` and `DiameterBounds` |
| Lines 73–112 ($h$-fold and restricted sumsets, $\mathcal{R}_X(h, k)$, $\widehat{\mathcal{R}}_X(h, k)$, subsemigroup embeddings) | `Papers/arxiv_2607_20571/SumsetSizes.lean` | `hFoldSumset`, `restrictedSumset`, `finsetRestrictedSumset`, `sumsetSizeRange`, `restrictedSumsetSizeRange`, `sumsetSizeRange_subset_of_addSubsemigroup_equiv`, `restrictedSumsetSizeRange_subset_of_addSubsemigroup_equiv`, `sumsetSizeRange_int_subset_lattice` |
| Lines 114–184 (Theorem 1 `\label{lattice:theorem:Z}`, Eqs. `\label{lattice:sumset-1}`–`\label{lattice:sumset-2}`, Freiman isomorphism remark) | `Papers/arxiv_2607_20571/SumsetSizes.lean` | `gAdicLinearMap`, `gAdicIntHom`, `latticeCubeFinset`, `realLatticeCube`, `injOn_gAdicIntHom_latticeCube`, `image_gAdicLinearMap_hFoldSumset`, `image_gAdicLinearMap_restrictedSumset`, `isAddFreimanIso_gAdicIntHom`, `isAddFreimanIso_gAdicLinearMap`, `sumsetSizeRange_int_eq_lattice`, `restrictedSumsetSizeRange_int_eq_lattice` |
| Lines 188–216 (finiteness of ranges, Problem 1 `\label{lattice:N}`–`\label{lattice:N-hat}`, Problem 2) | `Papers/arxiv_2607_20571/DiameterBounds.lean` | `sumsetSizeRange_finite`, `restrictedSumsetSizeRange_finite`, `intervalSumsetSizes`, `intervalRestrictedSumsetSizes`, `exists_int_intervalSumsetSizes_eq`, `exists_int_intervalRestrictedSumsetSizes_eq`, `minIntervalBound`, `minRestrictedIntervalBound`, `isLeast_int_minIntervalBound`, `isLeast_int_minRestrictedIntervalBound` |
| Lines 219–255 ($\ell^\infty$-norm, diameter, cube translation, Problem 3) | `Papers/arxiv_2607_20571/DiameterBounds.lean` | `norm_pi_eq_sup'_abs`, `diam_eq_sSup_norm_sub`, `exists_vadd_subset_Icc_diam`, `diam_intToRealVec_le_iff_exists_vadd_subset_latticeCube`, `cubeSumsetSizes`, `minCubeBound`, `minIntervalBound_le_gAdic_sum`, `CubeBoundLeRoot`, `cubeBoundLeRoot_two_right`, `sub_one_le_minCubeBound`, `exists_not_cubeBoundLeRoot`, `minIntervalBound_two_three`, `minCubeBound_two_three`, `not_cubeBoundLeRoot_two_three` |

See `## Formalization Notes` for formalization notes status (`None.`).
