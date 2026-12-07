# A Short Note on the SWAP Fidelity (`arXiv:2608.00906v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Reza Rajaei, *A Short Note on the SWAP Fidelity* (`arXiv:2608.00906v1`, submitted 2026-08-02, updated 2026-08-04).

## Formalization Notes

Notes on Reza Rajaei, *A Short Note on the SWAP Fidelity* (`arXiv:2608.00906v1`, submitted 2026-08-02, updated 2026-08-04, `main.tex`).

### 1. Dimension $N = 1$ Boundary in Theorem 1

- **Source location**: Introduction (`main.tex`, line 40, *"for any $N$"*) and Section *Main Theorem* (Theorem 1, lines 142–144; proof perturbation $J$, lines 159–160).
- **Note**: Theorem 1 asserts without a dimension restriction that every matrix $A \in \Gamma^Q(\rho^A, \rho^B)$ achieving the maximum of $F_S(\rho^A, \rho^B)$ has determinant zero. While $N = 0$ is excluded tacitly because $\Omega_0$ is empty ($\mathrm{Tr}(0) = 0 \ne 1$), $N = 1$ satisfies every standing assumption of the note: $\Omega_1 = \{(1)\}$ is nonempty, taking $\rho^A = \rho^B = (1) \in \Omega_1$ yields the unique feasible coupling $\Gamma^Q((1), (1)) = \{(1)\}$, and $A = (1)$ maximizes $F_S((1), (1)) = 1$ with $\det(A) = 1 \ne 0$. In the proof, the perturbation $J$ defined at entries $(N, N^2 - N + 1)$ and $(N^2 - N + 1, N)$ collapses at $N = 1$ to the single diagonal entry $(1, 1)$ of the sole block $X_{11}$, which fails to preserve the partial traces (`partialTraceLeft J = 1 ≠ 0`, `partialTraceRight J = 1 ≠ 0`).
- **Lean counterexample**: `Papers.arxiv_2608_00906.swapFidelityMaximizer_det_ne_zero_fin_one`, `Papers.arxiv_2608_00906.swapPerturbation_fin_one_partialTraceLeft_ne_zero`, and `Papers.arxiv_2608_00906.swapPerturbation_fin_one_partialTraceRight_ne_zero` in `Papers/arxiv_2608_00906/MainTheorem.lean`.
- **Amended formalization**: Assuming `[Nontrivial m]` (equivalently $N \ge 2$ on `Fin N`), Theorem 1 and its proof hold verbatim (`Papers.arxiv_2608_00906.det_eq_zero_of_isMaxOn_quantumCouplingSet`, `Papers.arxiv_2608_00906.det_eq_zero_of_eq_swapFidelity`, `Papers.arxiv_2608_00906.det_eq_zero_of_isMaxOn_blockFeasibleSet`, `Papers.arxiv_2608_00906.det_eq_zero_of_eq_swapFidelity_fin`, and `Papers.arxiv_2608_00906.exists_maximizer_and_det_eq_zero`).

### 2. Partial-Trace Order Between Introduction and Block Characterization (Notation Note)

- **Source location**: Introduction (lines 45 and 52) versus *A Few Observations* (conditions (i)–(ii), lines 114–124).
- **Clarification**: Under the convention $\mathrm{Tr}_A((X_{ij})) = \sum_{i=1}^N X_{ii}$ (`Matrix.partialTraceLeft`) and $\mathrm{Tr}_B((X_{ij})) = (\mathrm{Tr}(X_{ij}))_{i,j}$ (`Matrix.partialTraceRight`), the Introduction sets $\mathrm{Tr}_A(\rho^{AB}) = \rho^B$ and $\mathrm{Tr}_B(\rho^{AB}) = \rho^A$, whereas conditions (i)–(ii) write $\rho^A = \sum_{i=1}^N X_{ii}$ and $\rho^B = (\mathrm{Tr}(X_{ij}))_{i,j}$, i.e., membership in $\Gamma^Q(\rho^B, \rho^A)$. As noted on line 52 of `main.tex`, $F_S(\rho^A, \rho^B) = F_S(\rho^B, \rho^A)$ (`Papers.arxiv_2608_00906.swapFidelity_comm`), so the maximum value and singularity of maximizers agree identically under both orderings (`Papers.arxiv_2608_00906.swapFidelity_eq_sSup_blockFeasibleSet`, `Papers.arxiv_2608_00906.det_eq_zero_of_isMaxOn_blockFeasibleSet`).

## Source & Attribution

- **Title**: A Short Note on the SWAP Fidelity
- **Author**: Reza Rajaei (University of Oklahoma)
- **Source**: `arXiv:2608.00906v1` ([https://arxiv.org/abs/2608.00906v1](https://arxiv.org/abs/2608.00906v1)), `arXiv math.FA (2026)`, submitted `2026-08-02`, updated `2026-08-04`
- **Copyright**: Copyright © 2026 Reza Rajaei (retained by the author under the license)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2608_00906.lean`, `Papers/arxiv_2608_00906/*.lean`, and `README.md`) is an AI-generated adaptation derived from `main.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Reza Rajaei or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Generality**: Results are formalized over an arbitrary `[RCLike 𝕜]` scalar field (specializing directly to `ℂ` as in the source note) and finite index types `m`, with explicit `Fin N` and `Fin (N * N)` specializations via `finProdFinEquiv`.
- **Dimension $N = 1$ boundary (`## Formalization Notes`)**: The main singularity theorem (`det(A) = 0`) holds for all $N \ge 2$ (`[Nontrivial m]`). For $N = 1$, the unique feasible matrix $A = (1) \in \Gamma^Q((1), (1))$ attains $F_S((1), (1)) = 1$ with $\det(A) = 1 \ne 0$; see `## Formalization Notes`.
- **Partial-trace convention**: The Introduction writes $\Gamma^Q(\rho^A, \rho^B) = \{\rho^{AB} \in \Omega_{N^2} \mid \mathrm{Tr}_A(\rho^{AB}) = \rho^B,\, \mathrm{Tr}_B(\rho^{AB}) = \rho^A\}$, whereas conditions (i)–(ii) in *A Few Observations* take $\sum_{i=1}^N X_{ii} = \rho^A$ and $(\mathrm{Tr}(X_{ij}))_{i,j} = \rho^B$. The formalization keeps `partialTraceLeft` as $\mathrm{Tr}_A$ (`∑ i, X i i`) and `partialTraceRight` as $\mathrm{Tr}_B$ (`X.map Matrix.trace`), proves $F_S(\rho^A, \rho^B) = F_S(\rho^B, \rho^A)$ directly via SWAP conjugation (`Papers.arxiv_2608_00906.swapFidelity_comm`), and proves both the $\Gamma^Q$ and block-matrix characterizations.

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire note | `Papers.arxiv_2608_00906` | Re-exports `Defs`, `Observations`, `MainTheorem` |
| Introduction (SWAP operator, $\Gamma^Q$, $F_S$, compactness, symmetry) | Lines 39–53 | `Papers.arxiv_2608_00906.Defs` | `Papers.arxiv_2608_00906.swapOperator`, `Papers.arxiv_2608_00906.toMatrix_tensorProduct_comm_eq_swapOperator`, `Papers.arxiv_2608_00906.quantumCouplingSet`, `Papers.arxiv_2608_00906.isCompact_quantumCouplingSet`, `Papers.arxiv_2608_00906.swapFidelity`, `Papers.arxiv_2608_00906.exists_isMaxOn_swapFidelity`, `Papers.arxiv_2608_00906.swapFidelity_comm` |
| *A Few Observations* (block partial traces, SWAP matrix, $\mathrm{Tr}(SA)$, block characterization) | Lines 56–136 | `Papers.arxiv_2608_00906.Defs`, `Papers.arxiv_2608_00906.Observations` | `Papers.arxiv_2608_00906.swapOperator_fin_two`, `Papers.arxiv_2608_00906.partialTraceRight_comp`, `Papers.arxiv_2608_00906.partialTraceLeft_comp`, `Papers.arxiv_2608_00906.trace_swapOperator_mul_comp`, `Papers.arxiv_2608_00906.trace_swapOperator_mul_comp_fin_two`, `Papers.arxiv_2608_00906.blockFeasibleSet`, `Papers.arxiv_2608_00906.swapFidelity_eq_sSup_blockFeasibleSet`, `Papers.arxiv_2608_00906.exists_isMaxOn_blockFeasibleSet` |
| *Main Theorem* (positive eigenvalues, perturbation $J$, $\det(A) = 0$, $N = 2$ example, Bell witness, $N = 1$ counterexample) | Lines 137–193 | `Papers.arxiv_2608_00906.MainTheorem` | `Papers.arxiv_2608_00906.eigenvalues_pos_of_posSemidef_of_det_ne_zero`, `Papers.arxiv_2608_00906.exists_pos_posDef_add_smul`, `Papers.arxiv_2608_00906.swapPerturbation`, `Papers.arxiv_2608_00906.swapPerturbation_fin_two`, `Papers.arxiv_2608_00906.trace_swapOperator_mul_add_smul_swapPerturbation_fin_two`, `Papers.arxiv_2608_00906.det_eq_zero_of_isMaxOn_quantumCouplingSet`, `Papers.arxiv_2608_00906.det_eq_zero_of_isMaxOn_blockFeasibleSet`, `Papers.arxiv_2608_00906.exists_maximizer_and_det_eq_zero`, `Papers.arxiv_2608_00906.bellState_isMaxOn_swapFidelity`, `Papers.arxiv_2608_00906.swapFidelityMaximizer_det_ne_zero_fin_one` |
