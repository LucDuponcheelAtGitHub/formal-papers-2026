# Efficient generation of Gaussian random fields on metric graphs via domain decomposition and mass matrix lumping (`arXiv:2605.02670v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, finite element discretization, mass lumping, Neumann–Neumann domain decomposition, tridiagonal Thomas solver, preconditioned conjugate gradient (PCG) algorithm, and Balakrishnan quadrature pipeline from Kovács, Molnár, and Száraz (`arXiv:2605.02670v1`, submitted `2026-05-04`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following minor formula discrepancies and notation conventions appear in the compiled LaTeX source `main.tex` (`arXiv:2605.02670v1`, submitted `2026-05-04`) and are documented and resolved in the formalization:

1. **Lower summation index sign in Equation (3) (`main.tex`, line 154)**:
   - *Source formula*: Equation (3) writes the quadrature sum over $l = K^-$ to $K^+$, whereas the unnumbered display on line 165 and Phase 5 on line 422 write $\sum_{l = -K^-}^{K^+}$.
   - *Formalization note*: Under the Section 4.1 truncation definitions $K^- = \lceil \pi^2 / (4 k^2 \beta) \rceil$ and $K^+ = \lceil \pi^2 / (4 k^2 (1 - \beta)) \rceil$ (`main.tex`, line 433), for $\beta = 3/8$ and $k = 1$ one has $K^+ \le 4 < 6 \le K^-$, so the un-negated integer interval $[K^-, K^+]$ is empty (`Papers.arxiv_2605_02670.MetricGraph.not_balakrishnanPaper_unnegated_lower_limit_nonempty`). The quadrature operator `balakrishnanPaperOp` uses the intended symmetric interval $[-K^-, K^+]$.

2. **Effective quadrature step and exponential sign convention between Equation (3) (`main.tex`, line 154) and Equation (4) (`main.tex`, lines 160–162)**:
   - *Source formula*: Equation (3) writes step size $k$ and shifted resolvents $(L + e^{y_l} I)^{-1}$ with $y_l = l k$, whereas Equation (4) defines $c_{\mathrm{const}} = \frac{\pi}{2 k \sin(\pi \beta)}$, $c_I^{(l)} = c_{\mathrm{const}} e^{-2\beta y_l}$, and $c_L^{(l)} = c_I^{(l)} e^{2 y_l}$.
   - *Formalization note*: Algebraically, $(c_I^{(l)} I + c_L^{(l)} L)^{-1} = \frac{\sin(\pi \beta)}{\pi} (2k) e^{(1 - \beta)(-2 y_l)} (L + e^{-2 y_l} I)^{-1}$, which corresponds to effective log-step $2k$ and reversed summation orientation (`Papers.arxiv_2605_02670.MetricGraph.balakrishnanPaperOp_eq_balakrishnanDirectOp`). The convergence bound `norm_maternNegRpowAction_sub_balakrishnanPaperOp_le` states the exact exponential rate $O(e^{-\pi^2 / (2k)})$ matching Equation (4) and the Section 4.1 choice $k = -1 / (\beta \ln h)$.

3. **Unit lower bidiagonal factor in the Thomas LU factorization (`ThomasAlgorithm.lean`; `main.tex`, line 285)**:
   - *Source formula*: Line 285 of `main.tex` writes $L = \mathrm{diag}(d_{II,\mathrm{lo}}^{\prime (l,e)}, -1)$ as shorthand for the lower bidiagonal factor.
   - *Formalization note*: To match the forward substitution recurrence $y_1 = W_{I,1}$, $y_i = W_{I,i} - d'_{II,\mathrm{lo},i} y_{i-1}$ (`main.tex`, lines 317–318) and the factorization $A_{II} = LU$, `thomasLower` is formalized as the unit lower bidiagonal matrix $L = I + \mathrm{subdiag}(d_{II,\mathrm{lo}}^{\prime (l,e)})$ with unit diagonal entries $L_{i,i} = 1$.

4. **Scatter operator $\mathscr{S}_e$ vs. restriction operator $\mathscr{C}_e$ in Equation (36) (`NeumannNeumannPCG.lean`; `main.tex`, line 391)**:
   - *Source formula*: Equation (36) (`eq:induced_displacements`, `main.tex`, line 391) writes $w_\Gamma^{(l)} = \sum_{e \in E} \mathscr{C}_e(\mathrm{diag}(1/d_{\mathrm{left}}, 1/d_{\mathrm{right}}) \delta_\Gamma^{(l,e)})$ using the restriction symbol $\mathscr{C}_e$.
   - *Formalization note*: Since $\delta_\Gamma^{(l,e)} \in \mathbb{R}^2$ is a local endpoint vector being routed to the global vertex space $\mathbb{R}^{|V|}$, the intended operator is the local-to-global scatter-add operator $\mathscr{S}_e : \mathbb{R}^2 \to \mathbb{R}^{|V|}$ (`edgeBoundaryScatter`), as formalized in `neumannNeumannStep` and `neumannNeumannStep_eq_sum_localScaled`.

5. **Local-to-global scatter operator $\mathscr{S}_e$ in the Neumann–Neumann preconditioner $M_{NN}^{-1}$ (`NeumannNeumannPCG.lean`; `main.tex`, line 396)**:
   - *Source formula*: Line 396 of `main.tex` writes the Neumann–Neumann preconditioner operator as $D_\Gamma^{-1} \bigl(\sum_{e \in E} (S^{(l,e)})^{-1}\bigr) D_\Gamma^{-1}$.
   - *Formalization note*: This abbreviates the local-to-global boundary scatter-add sum $D_\Gamma^{-1} \bigl(\sum_{e \in E} \mathscr{S}_e((S^{(l,e)})^{-1})\bigr) D_\Gamma^{-1}$, where each $2 \times 2$ local inverse Schur complement $(S^{(l,e)})^{-1}$ is scattered to the global interface vertex space $V$ by `edgeBoundaryMatrixScatter` ($\mathscr{S}_e$), as formalized in `neumannNeumannPreconditionerInv`.

6. **Zeroth-order $\kappa^2 c_L^{(l)} M$ term in the FEM–Balakrishnan operators (`QuadraturePipeline.lean`; `main.tex`, lines 143, 170, 174, 252–258, 432)**:
   - *Source formula*: Equation (1) (`main.tex:143`) defines $L = \kappa^2 - \Delta$ ($\kappa > 0$, with $\kappa = 1$ in Section 4.1, line 432), so the continuous quadrature-step operator $(c_I^{(l)} I + c_L^{(l)} L)$ on line 170 expands as $(c_I^{(l)} + \kappa^2 c_L^{(l)}) I + c_L^{(l)} (-\Delta)$. However, Equation (5) (`main.tex:174`) literally writes $A^{(l)} = c_I^{(l)} M + c_L^{(l)} G$ using the pure Laplacian gradient stiffness matrix $G$ (`main.tex:252–258`, Eqs. (17)–(21)), omitting the zeroth-order $+\kappa^2 c_L^{(l)} M$ reaction contribution (which corresponds to $\kappa = 0$ in the discrete system).
   - *Formalization note*: `galerkinMatrix_weightedMaternForm` proves that restricting the continuous Matérn quadrature bilinear form `weightedMaternForm G κ cI cL` to the $P_1$ hat basis produces `femLinearMatrix G n hn (cI + κ ^ 2 * cL) cL`, while `femLinearMatrix_ne_galerkin_weightedMaternForm_path2` witnesses the strict discrepancy at $\kappa = 1$ on `path2MetricGraph`. Accordingly, `globalFemBalakrishnanOp` and `globalFemLumpedBalakrishnanOp` (together with the end-to-end equivalence theorems, white-noise laws, and `exists_joint_metricGraph_grf_dd_witness`) are parameterized by `κ : ℝ` via the shifted mass weight `balakrishnanMaternCI κ β k l := balakrishnanPaperCI β k l + κ ^ 2 * balakrishnanPaperCL β k l`, and `globalFemBalakrishnanOp_zero_eq` / `globalFemLumpedBalakrishnanOp_zero_eq` record that $\kappa = 0$ recovers the literal Eq. (5)/(7) formula.

7. **Explicit mesh subdivision and graph non-degeneracy hypotheses (`Assembly.lean`, `NeumannNeumannPCG.lean`, `QuadraturePipeline.lean`)**:
   - *Source context*: The paper's finite element stencil formulas, domain-decomposition block factorizations, and Phase 5 post-processing formulas implicitly assume non-degenerate subdivisions ($n_e$ large enough for interior nodes and distinct endpoint neighbors), non-isolated vertices, and simple (self-loop-free) edges when filtering incident edges as a subset of $E$.
   - *Formalization note*: The Lean formalization makes the sharp minimal hypothesis explicit per theorem: `1 ≤ n e` whenever positive mesh sizes $h_e = L_e / n_e$ are needed; `2 ≤ n e` where local condensed RHS entries (`edgeCondensedRhs_zero`, `edgeCondensedRhs_one`) require nonempty edge interiors or where multigraph vertex stencils (`consistentMassMatrix_vertex_self`, `graphStiffnessMatrix_vertex_self`) separate source and target endpoints on self-loops; `3 ≤ n e` where Phase 5 boundary updates (`edgeInternalRecoveryRhs_zero`, `edgeInternalRecoveryRhs_last`) distinguish the first (`0`) and last (`n e - 2`) interior nodes; `∀ v, Nonempty (G.IncidHalfEdge v)` for positive definiteness of mass matrices, Schur complements, and `neumannNeumannPreconditionerInv`; and `∀ e, G.src e ≠ G.tgt e` where vertex stencils are written as filtered edge sums (`consistentMassMatrix_vertex_self_filter`, `consistentMassMatrix_vertex_interior_adj`, `graphStiffnessMatrix_vertex_self_filter`, `graphStiffnessMatrix_vertex_interior_adj`).

## Source & Attribution

- **Title**: *Efficient generation of Gaussian random fields on metric graphs via domain decomposition and mass matrix lumping*
- **Author(s)**: Mihály Kovács, Gyula Molnár, Máté András Száraz
- **Copyright**: Copyright © 2026 Mihály Kovács, Gyula Molnár, Máté András Száraz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02670v1 (`arXiv:2605.02670v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Lean Code License**: Apache License 2.0 (see `formalization.yaml`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Continuous metric-graph Whittle–Matérn SPDE (§2.1–2.3, §4.1)**: Neumann–Kirchhoff Laplacian and coercive Matérn bilinear forms on $H^1(\Gamma)$, Weyl-type quadratic eigenvalue lower bound $\lambda_k \ge c k^2$, trace-class covariance $L^{-2\beta}$ for $\beta > 1/4$, centered full-support Matérn Gaussian measure on $L^2(\Gamma)$, finite-dimensional Gaussian marginals, Balakrishnan resolvent integral representation, and exponential convergence of the sinc-quadrature approximation.
- **$P_1$ finite element discretization & mass lumping (§2.4–2.5, §3.1–3.2)**: uniform edge subdivisions, global continuous $P_1$ hat basis, consistent and row-sum lumped mass matrices, stiffness matrix, closed-form stencil formulas, universal $1/3$ spectral equivalence between consistent and lumped mass matrices (with sharp cell constant), positive definiteness, Cholesky factorization, and discrete white-noise pushforward laws $\mathcal{N}(0, M)$ and $\mathcal{N}(0, M^{\mathrm{lumped}})$.
- **Neumann–Neumann domain decomposition, Thomas algorithm & PCG (§2.6, §3.3–3.4)**: interface–interior block partition and global Schur complement $S^{(l)}$, tridiagonal Thomas LU factorization and forward/backward substitution with strict diagonal-dominance pivot positivity, local edge Schur complements $S^{(l, e)}$, matrix-free Dirichlet gradient equivalence $\nabla J_2 \equiv \nabla J_1$, Neumann–Neumann preconditioner $M_{NN}^{-1} = D_\Gamma^{-1} (\sum_{e \in E} \mathscr{S}_e((S^{(l, e)})^{-1})) D_\Gamma^{-1}$, symmetric positive definiteness of $M_{NN}^{-1}$, and PCG convergence bounds.
- **Post-processing, end-to-end equivalence & theoretical rates (§3.5, §4)**: internal nodal recovery, quadrature accumulation, exact algebraic equivalence between the full domain-decomposition + Thomas + PCG + post-processing pipeline and the global FEM–Balakrishnan solution $\sum_{l=-K^-}^{K^+} (A_\kappa^{(l)})^{-1} W$, theoretical strong rate $2\beta - 1/2$ and covariance rate $\min(4\beta - 1/2, 2)$ (including benchmark values and step-size subdominance), and a concrete multi-edge instantiation. Empirical C++/OpenMP instruction-count and RSS memory benchmarks in Section 4.3 are hardware measurements rather than mathematical theorems.

## Module Structure

- `Papers/arxiv_2605_02670/MetricGraphSPDE.lean` & `MetricGraphSPDE/`:
  - `MaternOperator.lean`: Neumann–Kirchhoff Laplacian, coercive Matérn forms, and $H^2(\Gamma)$ strong domain equivalence.
  - `EigenbasisWeyl.lean`: Laplacian/Matérn eigenvalues, orthonormal eigenbasis, Weyl quadratic lower bound, and trace-class summability for $\beta > 1/4$.
  - `GaussianField.lean`: trace-class covariance operator $L^{-2\beta}$, Matérn Gaussian measure on $L^2(\Gamma)$, full support, and finite-dimensional marginals.
  - `BalakrishnanQuadrature.lean`: Balakrishnan integral representation, quadrature coefficients $(c_{\mathrm{const}}, c_I^{(l)}, c_L^{(l)})$, exponential convergence bounds, and quadrature-limit witnesses.
- `Papers/arxiv_2605_02670/FEMDiscretization.lean` & `FEMDiscretization/`:
  - `Mesh.lean`: uniform edge subdivision counts, local mesh sizes, global nodal index `GraphMeshNode`, and global continuous $P_1$ hat basis.
  - `Assembly.lean`: consistent and lumped mass matrices, stiffness matrix, exact 1D $P_1$ cell integration, edge-sum assembly, and closed-form stencil formulas.
  - `WhiteNoise.lean`: positive definiteness, universal $1/3$ spectral equivalence with sharp cell constant, Cholesky factorization, and consistent/lumped white-noise laws.
- `Papers/arxiv_2605_02670/DomainDecomposition.lean` & `DomainDecomposition/`:
  - `SchurComplement.lean`: global interface–interior block partition, global Schur complement $S^{(l)}$, symmetry and positive definiteness, edge-wise block-diagonal interior inverse, and exact block Schur elimination.
  - `ThomasAlgorithm.lean`: tridiagonal Thomas LU factorization, forward/backward substitution, strict diagonal-dominance pivot positivity, local edge operators $A^{(l, e)}$, local Schur complement $S^{(l, e)}$, and permutation $P A^{(l, e)} P^T$ into tridiagonal form.
  - `NeumannNeumannPCG.lean`: local-to-global scatter/restriction assembly of $g_\Gamma^{(l)}$ and $S^{(l)}$, matrix-free Dirichlet gradient equivalence, Neumann–Neumann preconditioner $M_{NN}^{-1}$, positive definiteness, and PCG convergence bounds.
- `Papers/arxiv_2605_02670/QuadraturePipeline.lean`: Phase 5 internal nodal recovery, quadrature accumulation, Matérn Galerkin match and Eq. (5) omission witness, end-to-end algebraic equivalence with global FEM–Balakrishnan solves, discrete white-noise pushforward laws, Section 4 theoretical convergence rates, and concrete multi-edge joint instantiation.
- `## Formalization Notes`: formalization notes on statement discrepancies and explicit hypotheses in the source preprint.
