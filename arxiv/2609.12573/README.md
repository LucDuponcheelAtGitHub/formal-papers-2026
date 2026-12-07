# Formalization of *Quantum entropy and the Bannai--Ito multiplicity conjecture* (`arXiv:2609.12573`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantum entropy and the Bannai--Ito multiplicity conjecture*
- **Author(s)**: Gary Greaves, Haoran Zhu
- **Copyright**: Copyright © 2026 Gary Greaves, Haoran Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12573 (`arXiv:2609.12573v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory contains a Lean 4 formalization of Gary Greaves and Haoran Zhu, *Quantum entropy and the Bannai--Ito multiplicity conjecture* (`arXiv:2609.12573`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero external megatheorem axioms:

- **Reusable Upstream Prerequisites (`PaperLib`)**:
  - `PaperLib.Combinatorics.AssociationScheme.QPolynomial`: Krein parameter associativity, $Q$-polynomial primitive idempotent bases (`IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial`), Delsarte's triangle property (Theorem 5.16), and concrete $Q$-polynomial / ordering-sensitivity witnesses on `completeSchemeIdempotent` and $H(2, 2)$ (`cycleFourSchemeIdempotent`).
  - `PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity`: finite random-unitary twirling and isometric invariance of Umegaki relative entropy, quantum data processing for partial traces, Lieb–Ruskai strong subadditivity (`Matrix.PosSemidef.strongSubadditivity`, `Matrix.IsDensityMatrix.strongSubadditivity`), Schmidt purification and weak monotonicity (`Matrix.IsDensityMatrix.weakMonotonicity`, `Matrix.IsDensityMatrix.weakMonotonicity_swap`), and orthogonal-projector subspace entropy.
- **Section 2 (`Q-polynomial association schemes`)**: Real primitive idempotents `realIdempotent`, complex and real rank-multiplicity identities (`rank_idempotent_eq_multiplicity`, `rank_realIdempotent`), real Krein expansion (`realIdempotent_hadamard_eq`), Krein symmetry and reciprocity (Proposition 2.1, `krein_symm_and_reciprocity`), and Delsarte's triangle property (Proposition 2.2, `qPolynomial_triangle`).
- **Section 3.1 (`Construction of the projection matrices`)**: Diagonal embedding $D_t$ and multi-factor Hadamard compression $D_t^{\mathsf{T}} (M_1 \otimes \cdots \otimes M_t) D_t = M_1 \circ \cdots \circ M_t$ (Lemma 3.1, `transpose_diagEmbed_mul_kroneckerFamily_mul`), Hadamard-power Krein coefficients $c_k^{(t)}$ with nonnegativity, upper vanishing, and strict diagonal positivity $c_t^{(t)} > 0$ (Corollary 3.2, `hadamardPow_properties`), construction of the symmetric idempotent projection matrices $\mathsf{P}_t$ of rank and trace $m_t$ (`projMatrix`, `rank_projMatrix_eq_multiplicity`), and coordinate permutation invariance of $\mathsf{P}_t$ (Lemma 3.3, `isCoordinateInvariant_projMatrix`).
- **Section 3.2 (`Partial traces`)**: Multipartite subset partial trace $\mathrm{Tr}_J(K)$ and tail partial trace $\mathrm{Tr}_s(K)$ (`partialTraceSubset`, `partialTraceTail`), iterated partial traces $\mathrm{Tr}_a(\mathrm{Tr}_b(K)) = \mathrm{Tr}_{a+b}(K)$ (`partialTraceTail_partialTraceTail`), and the recursive telescoping identity $\mathrm{Tr}_{t-r}(\mathsf{P}_t) = (m_t / m_r)\,\mathsf{P}_r$ (Theorem 3.4, `partialTraceTail_projMatrix`).
- **Section 3.3 & Section 1 (`Density matrices, entropy, and main multiplicity inequalities`)**: Partial-trace preservation of positive semidefiniteness and trace (Lemma 3.5, `partialTraceRight_posSemidef_and_trace`), tripartite density matrix `tripartiteProjDensity`, block-subset entropy identity $S_J = \log m_j$ (`blockSubsetEntropy_eq_log_multiplicity`), Theorem 1.1 (`main_multiplicity_inequalities`, `main_rank_inequalities`), log-concavity (`isLogConcaveFin_multiplicity`), Corollary 1.2 resolving the 1984 Bannai--Ito unimodality conjecture (`bannai_ito_multiplicity_unimodal`, `bannai_ito_rank_unimodal`), Corollary 1.3 resolving Stanton's conjecture (`stanton_multiplicity_inequalities`, `stanton_rank_inequalities`), and the four-class nonexistence criterion $m_2^2 < m_1 m_3$ (`not_isQPolynomial_of_multiplicity_two_sq_lt`).

## Module Structure

- [`Papers/arxiv_2609_12573.lean`](Papers/arxiv_2609_12573/): Root entry point importing all formalization modules.
- [`Papers/arxiv_2609_12573/Defs.lean`](Papers/arxiv_2609_12573/Defs.lean): Real primitive idempotents, Krein identities (Propositions 2.1–2.2), and multi-factor Hadamard compression (Lemma 3.1).
- [`Papers/arxiv_2609_12573/Projections.lean`](Papers/arxiv_2609_12573/Projections.lean): Hadamard-power Krein expansions (Corollary 3.2), projection matrices $\mathsf{P}_t$, rank/trace identities, and coordinate permutation invariance (Lemma 3.3).
- [`Papers/arxiv_2609_12573/PartialTrace.lean`](Papers/arxiv_2609_12573/PartialTrace.lean): Multipartite and tail partial traces, Theorem 3.4 ($\mathrm{Tr}_{t-r}(\mathsf{P}_t) = \frac{m_t}{m_r}\mathsf{P}_r$), and Lemma 3.5.
- [`Papers/arxiv_2609_12573/Main.lean`](Papers/arxiv_2609_12573/Main.lean): Normalized projection density states, tripartite quantum entropy proof of Theorem 1.1, log-concavity, Corollary 1.2 (Bannai--Ito conjecture), Corollary 1.3 (Stanton's conjecture), parameter nonexistence criterion, and concrete scheme witnesses.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2609.12573`) | Lean 4 Declarations (`Papers.arxiv_2609_12573`) |
|:--- |:--- |
| Theorem 1.1, Eqs. (1.1)–(1.2) | `multiplicity_mul_ge_of_ssa`, `multiplicity_mul_ge_of_wm`, `main_multiplicity_inequalities`, `main_rank_inequalities` |
| Log-concavity of multiplicities (Abstract & p. 2) | `isLogConcaveFin_multiplicity` |
| Corollary 1.2 (Bannai--Ito conjecture) | `bannai_ito_multiplicity_unimodal`, `bannai_ito_rank_unimodal` |
| Corollary 1.3 (Stanton's conjecture) | `multiplicity_le_of_le_of_add_le`, `stanton_multiplicity_inequalities`, `stanton_rank_inequalities` |
| Four-class parameter nonexistence criterion ($m_2^2 < m_1 m_3$) | `not_isQPolynomial_of_multiplicity_two_sq_lt` |
| Eq. (2.1) (Krein expansion) | `realIdempotent_hadamard_eq` |
| Proposition 2.1 | `krein_symm_and_reciprocity` |
| Proposition 2.2 (Delsarte Theorem 5.16) | `qPolynomial_triangle` (via `IsAssociationScheme.IsPrimitiveIdempotentBasis.IsQPolynomial.*`) |
| Lemma 3.1 | `diagEmbed`, `hadamardFamily`, `hadamardPow`, `transpose_diagEmbed_mul_kroneckerFamily_mul`, `transpose_diagEmbed_mul_kroneckerPow_mul` (on `Matrix.piKronecker` and `Matrix.kroneckerPower`) |
| Corollary 3.2 & Eq. (3.1) | `hadamardPowCoeff`, `hadamardPowCoeff_succ`, `hadamardPow_properties` |
| Eqs. (3.2)–(3.3) (Rank, trace, and $\alpha_t$ recursion) | `projNorm`, `projNorm_succ`, `projFactorG`, `projFactorF`, `projMatrix`, `projMatrix_isSymm`, `projMatrix_mul_self`, `trace_projMatrix_eq_multiplicity`, `rank_projMatrix_eq_multiplicity` |
| Eq. (3.4) & Lemma 3.3 | `coordAct`, `IsCoordinateInvariant`, `isCoordinateInvariant_projMatrix` |
| Eqs. (3.5)–(3.7) (Partial traces) | `partialTraceSubset`, `partialTraceTail`, `partialTraceTail_partialTraceTail` |
| Theorem 3.4 | `partialTraceTail_one_projFactorF_mul_transpose`, `partialTraceTail_one_projMatrix`, `partialTraceTail_projMatrix` |
| Lemma 3.5 | `partialTraceRight_posSemidef_and_trace`, `isDensityMatrix_partialTraceRight` |
| Section 3.3, Eqs. (3.8)–(3.9) ($S_J = \log m_j$) | `normalizedProjMatrix`, `tripartiteProjDensity`, `tripartite_strongSubadditivity_and_weakMonotonicity`, `blockSubsetEntropy`, `blockSubsetEntropy_eq_log_multiplicity` |

## Formalization Notes

None.
