# A Reduced-Order Model for Parametrized Optimal Transport Problems (`arXiv:2604.09325v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A reduced-order model for parametrized Optimal Transport problems* by
Elise Bonnet-Weill, Virginie Ehrlacher, and Luca Nenna (`arXiv:2604.09325v1`).

## Formalization Notes

The notes below record statement and algorithmic discrepancies encountered while formalizing
Elise Bonnet-Weill, Virginie Ehrlacher, and Luca Nenna, *A reduced-order model for parametrized
Optimal Transport problems* (`arXiv:2604.09325v1`, compiled source `main.tex`). Each numbered item
below corresponds to an equation or algorithm step whose literal printed expression disagrees with
the intended mathematical statement under the paper's standing assumptions
($\mathcal{N}_x, \mathcal{N}_y, K_x, K_y \in \mathbb{N}^*$, nonnegative cost matrix $\mathbf{C}$,
probability marginals $\{\boldsymbol{\mu}_k\}, \{\boldsymbol{\nu}_l\}$, and parameters in
$\mathcal{A}$), and is paired with a compiling Lean 4 counterexample on genuine carriers together with the amended statement proved in `namespace Papers.arxiv_2604_09325`.

---

### 1. Kronecker Block Order in the Standard-Form Constraint Matrix (`\label{eq: A}`, Section 2.1, `main.tex` lines 154–159 of `arXiv:2604.09325v1`)

- **Printed statement**: Casting $\mathbf{\Pi} \in \mathbb{R}^{\mathcal{N}_x \times \mathcal{N}_y}$
  as $\boldsymbol{\pi} \in \mathbb{R}^{\mathcal{N}_x \mathcal{N}_y}$ by stacking its columns and
  requiring $\mathbf{A} \boldsymbol{\pi} = \binom{\boldsymbol{\mu}(\boldsymbol{\alpha})}{\boldsymbol{\nu}(\boldsymbol{\alpha})} \in \mathbb{R}^{\mathcal{N}_x + \mathcal{N}_y}$
  in `\label{eq: primal}`, Equation `\label{eq: A}` defines
  $$\mathbf{A} = \begin{pmatrix} \mathbb{1}_{\mathcal{N}_x}^T \otimes \mathbf{Id}_{\mathcal{N}_y} \\ \mathbf{Id}_{\mathcal{N}_x} \otimes \mathbb{1}_{\mathcal{N}_y}^T \end{pmatrix}.$$
- **Note**: Under the standard Kronecker product and column-major vectorization
  (`Matrix.vecCol`), $\mathbb{1}_{\mathcal{N}_x}^T \otimes \mathbf{Id}_{\mathcal{N}_y}$ has
  $\mathcal{N}_y$ rows (summing entries strided by $\mathcal{N}_y$) and
  $\mathbf{Id}_{\mathcal{N}_x} \otimes \mathbb{1}_{\mathcal{N}_y}^T$ has $\mathcal{N}_x$ rows.
  When $\mathcal{N}_x \ne \mathcal{N}_y$, the block row dimensions $(\mathcal{N}_y, \mathcal{N}_x)$
  do not match $(\mathcal{N}_x, \mathcal{N}_y)$, and multiplying the column-stacked vector of a
  feasible coupling $\mathbf{\Pi}$ by the printed matrix does not recover
  $\binom{\boldsymbol{\mu}(\boldsymbol{\alpha})}{\boldsymbol{\nu}(\boldsymbol{\alpha})}$ (contrast
  line 899 in the proof of `\label{lemma: compactness}`, which uses row sums in the upper
  $\mathcal{N}_x$ entries).
- **Lean counterexample**: `Papers.arxiv_2604_09325.erratum_eq_A_kronecker_counterexample`
  (`Papers/arxiv_2604_09325/HighFidelity.lean`) on $\mathcal{N}_x = 2, \mathcal{N}_y = 3$ with
  probability vectors $p = (1/3, 2/3)$, $q = (1/2, 1/3, 1/6)$ and coupling $\mathbf{P} = p \otimes q$.
- **Formalized statement**: `Papers.arxiv_2604_09325.otConstraintMatrix` stacks
  $\mathbb{1}_{\mathcal{N}_y}^T \otimes \mathbf{Id}_{\mathcal{N}_x}$ over
  $\mathbf{Id}_{\mathcal{N}_y} \otimes \mathbb{1}_{\mathcal{N}_x}^T$; exact primal and dual
  equivalence with `\label{eq: primal matrix}` and `\label{eq: dual}` is proved in
  `Papers.arxiv_2604_09325.isPrimalFeasible_otConstraintMatrix_vecCol_iff` and
  `Papers.arxiv_2604_09325.isDualFeasible_otConstraintMatrix_sumElim_iff`.

---

### 2. Infimum in Place of Supremum in the Reduced Dual Display (`\label{eq: RD}`, Section 3.2, `main.tex` lines 634–640 of `arXiv:2604.09325v1`)

- **Printed statement**: While `\label{eq: RD1}` (`main.tex` lines 576–592) defines the reduced dual
  value $J_R(\boldsymbol{\alpha})$ as a supremum, the boxed standard-form reduced dual display
  `(RD_α)` (`\label{eq: RD}`, line 635) writes
  $$J_R(\boldsymbol{\alpha}) := \inf_{\substack{\mathbf{a} \in \mathbb{R}^N, \mathbf{b} \in \mathbb{R}^M \\ \widehat{\mathbf{A}}^T \binom{\mathbf{a}}{\mathbf{b}} \le \widehat{\mathbf{c}}}} \langle \mathbf{a}, \widehat{\boldsymbol{\mu}}(\boldsymbol{\alpha}) \rangle + \langle \mathbf{b}, \widehat{\boldsymbol{\nu}}(\boldsymbol{\alpha}) \rangle.$$
- **Note**: When the dual reduced subspaces $\mathcal{U}, \mathcal{V}$ contain the constant
  vector $\mathbb{1}$ as specified in Section 3.1 (`main.tex` lines 525–526), shifting
  $\widehat{\boldsymbol{\varphi}}$ by $-t \mathbb{1}_{\mathcal{N}_x}$ as $t \to +\infty$ preserves
  dual feasibility while sending the dual objective to $-\infty$. Consequently, the feasible dual
  objective values are unbounded below and their infimum disagrees with $I_R(\boldsymbol{\alpha})$,
  contradicting the strong duality equality $J_R(\boldsymbol{\alpha}) = I_R(\boldsymbol{\alpha})$
  invoked in Section 3.3 (line 930) and Section 4.1 (line 1248).
- **Lean counterexample**: `Papers.arxiv_2604_09325.erratum_eq_RD_inf_counterexample`
  (`Papers/arxiv_2604_09325/ReducedModel.lean`) on $\mathcal{N}_x = \mathcal{N}_y = 2$,
  $K_x = K_y = 1$ with probability marginals, nonnegative cost, optimal high-fidelity primal
  snapshot $\boldsymbol{\pi}_*$, and constant-augmented optimal dual bases `dualBasisWithOnes`.
- **Formalized statement**: `Papers.arxiv_2604_09325.reducedDualVal` defines $J_R(\boldsymbol{\alpha})$
  via `sSup`, matching `\label{eq: RD1}`
  (`Papers.arxiv_2604_09325.reducedDualSubspaceVal_eq_reducedDualVal`) and satisfying strong
  duality (`Papers.arxiv_2604_09325.reducedPrimalVal_eq_reducedDualVal_of_exists_optimal`).

---

### 3. Reversed Subtraction Signs in the Combined $c$-Transform Error Estimator (Section 4.1, `main.tex` line 1295 of `arXiv:2604.09325v1`)

- **Printed statement**: After deriving the individual upper bounds
  $I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha}) \le \langle \widehat{\boldsymbol{\psi}}_*(\boldsymbol{\alpha}) - \widehat{\boldsymbol{\varphi}}_*^c(\boldsymbol{\alpha}), \boldsymbol{\nu}(\boldsymbol{\alpha}) \rangle$
  (`main.tex` line 1280) and
  $I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha}) \le \langle \widehat{\boldsymbol{\varphi}}_*(\boldsymbol{\alpha}) - \widehat{\boldsymbol{\psi}}_*^{\bar{c}}(\boldsymbol{\alpha}), \boldsymbol{\mu}(\boldsymbol{\alpha}) \rangle$
  (`main.tex` line 1288), the combined bound on line 1295 writes
  $$I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha}) \le \min\left( \langle \widehat{\boldsymbol{\varphi}}_*^c(\boldsymbol{\alpha}) - \widehat{\boldsymbol{\psi}}_*(\boldsymbol{\alpha}), \boldsymbol{\nu}(\boldsymbol{\alpha}) \rangle,\; \langle \widehat{\boldsymbol{\psi}}_*^{\bar{c}}(\boldsymbol{\alpha}) - \widehat{\boldsymbol{\varphi}}_*(\boldsymbol{\alpha}), \boldsymbol{\mu}(\boldsymbol{\alpha}) \rangle \right).$$
- **Note**: Reversing the order of subtraction in both inner products negates the maximum of
  the two individual upper bounds (`Papers.arxiv_2604_09325.literalEq41ErrorEst_eq_neg_max`),
  yielding a strictly negative right-hand side whenever
  $I(\boldsymbol{\alpha}) < I_R(\boldsymbol{\alpha})$
  (`Papers.arxiv_2604_09325.literalEq41ErrorEst_lt_zero_of_hfPrimalVal_lt`).
- **Lean counterexamples**:
  - `Papers.arxiv_2604_09325.erratum_cTransform_sign_gramSchmidt_counterexample`
    (`Papers/arxiv_2604_09325/GaussianBenchmark.lean`): $\mathcal{N}_x = \mathcal{N}_y = 3$,
    $K_x = K_y = 2$, 1D quadratic cost `quadCost1D 3 3`, linearly independent probability marginals,
    high-fidelity optimal transport snapshots at all four extreme points of $\mathcal{A}$,
    Gram–Schmidt dual bases `gramSchmidtMatrix`, and interior parameter
    $\boldsymbol{\alpha} = (1/2, 1/2;\, 1/2, 1/2)$, where
    $I(\boldsymbol{\alpha}) \le 2/9 < 2/3 = I_R(\boldsymbol{\alpha})$ and `literalEq41ErrorEst < 0`.
  - `Papers.arxiv_2604_09325.erratum_eq_41_sign_counterexample`
    (`Papers/arxiv_2604_09325/ErrorEstimation.lean`): minimal two-snapshot witness on `Fin 2`.
- **Formalized statement**: `Papers.arxiv_2604_09325.cTransformErrorEst` takes the minimum of the
  two unreversed upper bounds, certifying both $I_R(\boldsymbol{\alpha}) - I(\boldsymbol{\alpha}) \le
  \mathrm{cTransformErrorEst}$
  (`Papers.arxiv_2604_09325.reducedPrimalVal_sub_hfPrimalVal_le_cTransformErrorEst`) and
  $|I(\boldsymbol{\alpha}) - I_R(\boldsymbol{\alpha})| \le \mathrm{cTransformErrorEst}$
  (`Papers.arxiv_2604_09325.abs_hfPrimalVal_sub_reducedPrimalVal_le_cTransformErrorEst`).

---

### 4. Residual Argmax and Reduced-Index Definitions in Offline EIM (`\label{alg: EIM}` and Fast $c$-Transform, Section 4.1, `main.tex` lines 1344 and 1363–1375 of `arXiv:2604.09325v1`)

- **Printed statement**: Line 1344 defines the scalar right-hand side of the online EIM system as
  $\widehat{\boldsymbol{\varphi}}^{\mathrm{Fast-C}}_{*j} := \arg\min_{i \in I^{\mathrm{eim}}} (\mathbf{C}_{i,j} - \widehat{\boldsymbol{\varphi}}_{*i}(\boldsymbol{\alpha}))$;
  in Algorithm 2, step 11 (line 1363) selects
  $j_{m^{\mathrm{eim}}} = \arg\max_{1 \le j \le \mathcal{N}_y} |\mathbf{g}^{m^{\mathrm{eim}}}_j|$
  before dividing in step 12 (line 1365) by
  $(\mathbf{g}^{m^{\mathrm{eim}}} - \mathcal{I}_{m^{\mathrm{eim}}-1}[\mathbf{g}^{m^{\mathrm{eim}}}])_{j_{m^{\mathrm{eim}}}}$;
  and steps 16–17 (lines 1373–1374) write $\mathbf{C}_{i, j_{m_2}} - \mathbf{g}^{m_1}_{j_{m_2}}$ and
  $I^{\mathrm{eim}} \leftarrow \{i_{m_1, m_2}\}$.
- **Note**: In standard greedy EIM (Barrault, Maday, Nguyen, and Patera, 2004), the new
  interpolation point $j_{m^{\mathrm{eim}}}$ maximizes the magnitude of the interpolation residual
  $\mathbf{g}^{m^{\mathrm{eim}}} - \mathcal{I}_{m^{\mathrm{eim}}-1}[\mathbf{g}^{m^{\mathrm{eim}}}]$.
  Maximizing $|\mathbf{g}^{m^{\mathrm{eim}}}_j|$ directly can repeat an already-selected magic point
  $j_l$ ($l < m^{\mathrm{eim}}$), at which the residual vanishes identically
  (`Papers.arxiv_2604_09325.eimResidual_apply_magic`), making the normalization denominator in
  step 12 equal to zero even on linearly independent $c$-transform snapshots. Likewise, line 1344
  requires `\min` rather than `\arg\min` to supply real values to line 1338, and steps 16–17 require
  minimizing $\mathbf{C}_{i, j_{m_2}} - \widehat{\boldsymbol{\varphi}}_{m_1, i}$ and accumulating
  the union over $(m_1, m_2)$ into $I^{\mathrm{eim}}$.
- **Lean counterexample**: `Papers.arxiv_2604_09325.erratum_alg_EIM_step11_counterexample`
  (`Papers/arxiv_2604_09325/GaussianBenchmark.lean`), exhibiting two linearly independent discrete
  $c$-transforms $\mathbf{g}_1 = (3, 2)$ and $\mathbf{g}_2 = (4, 3)$ of high-fidelity dual-optimal
  Kantorovich potentials on `Fin 2` for which maximizing $|\mathbf{g}_j|$ at the second step repeats
  index $0$ with vanishing residual denominator `eimResidual s₁.1 s₁.2 g₁ 0 = 0`.
- **Formalized statement**: `Papers.arxiv_2604_09325.eimGreedyStep` and
  `Papers.arxiv_2604_09325.eimOfflinePrefix` maximize the residual magnitude
  (`Papers.arxiv_2604_09325.isEIMTriangularBasis_eimGreedyStep`,
  `Papers.arxiv_2604_09325.isEIMTriangularBasis_eimOfflinePrefix`),
  `Papers.arxiv_2604_09325.eimSourceIndexSet` unions the source minimizers across all
  snapshot-magic-point pairs (`Papers.arxiv_2604_09325.eimSourceIndexSet_inf'_eq_univ_inf'`), and
  `Papers.arxiv_2604_09325.fastDiscreteCTransform` evaluates the reduced-index minimum over
  $I^{\mathrm{eim}}$ (`Papers.arxiv_2604_09325.fastDiscreteCTransform_eimSourceIndexSet_eq`).

---

### Minor Notation and Typographical Notes

The following localized typographical conventions in `arXiv:2604.09325v1` are resolved directly in
the corresponding Lean definitions and theorem statements:
- **Section 2.2**: Remark `\label{rmk : bar $c$-transform continuity}` writes $\boldsymbol{\psi}^c$
  for $\boldsymbol{\psi}^{\bar{c}}$; Proposition `\label{prop: contiuity with respect to alpha}`
  (line 415) prints $\min(K_x + K_y)$ in place of $\min(K_x, K_y)$ (cf. Section 4.2, line 1406) with
  its proof ending mid-sentence (`Papers.arxiv_2604_09325.abs_hfDualVal_sub_le` proves the sharp
  $2\max(K_x, K_y) + 3\min(K_x, K_y)$ bound).
- **Sections 3.2–3.4**: `\label{eq: RDD}` omits hats on $\widehat{\mathbf{U}}^T, \widehat{\mathbf{V}}^T$;
  `\label{corollary: GS rk K0}` and `\label{corollary: GS satisfies rank condition}` print
  $(\boldsymbol{\mu}_0 \mid \dots \mid \boldsymbol{\mu}_{K_x})$ while indexing the $K_x$ generators
  by $1 \le k \le K_x$ in the proof matrices.
- **Section 5.1–5.3**: In Section 5.1 (lines 1446–1458), the Gaussian normalization sums start at
  $0$ for $1$-indexed grid points, the denominator exponent of $\boldsymbol{\nu}_0^j$ omits the
  leading minus sign, and line 1458 repeats $m_0^\nu$ for $m_1^\nu = 1/2$
  (`Papers.arxiv_2604_09325.discreteGaussianMarginal` normalizes over the $N$-point grid so
  `ProbabilityTheory.IsProbDist` holds). In Section 5.2 (line 1631), the first-line denominator of $\mathbf{T}_{*i}$
  includes an extra factor $j$ that is removed on the second line (line 1633, formalized in
  `Papers.arxiv_2604_09325.barycentricFloorMap_reconstructed`). In Section 5.3 (line 1654), the
  discrete Monge objective omits the source weight $\boldsymbol{\mu}_i$ relaxed by
  $\langle \mathbf{\Pi}, \mathbf{C} \rangle$ in `\label{eq: color transfer}`
  (`Papers.arxiv_2604_09325.colorTransferPrimalVal_le_monge_cost`).

## Source & Attribution

- **Title**: *A reduced-order model for parametrized Optimal Transport problems*
- **Authors / Creators**: Elise Bonnet-Weill, Virginie Ehrlacher, and Luca Nenna
- **Source**: [https://arxiv.org/abs/2604.09325](https://arxiv.org/abs/2604.09325) (`arXiv:2604.09325v1`, 2026-04-10); arXiv math.NA (2026)
- **Copyright**: Copyright © 2026 Elise Bonnet-Weill, Virginie Ehrlacher, Luca Nenna (retained under the Creative Commons license; no separate copyright notice appears in the compiled LaTeX source)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as described in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2604_09325.lean` and `Papers/arxiv_2604_09325/*.lean`) together with `README.md` are an AI-generated formalization in Lean 4 adapted from the `arXiv:2604.09325v1` preprint.
- **Non-Endorsement**: This adaptation does not imply any endorsement by the original authors or licensors.

## Mathematical Scope

All theorems and definitions reside in `namespace Papers.arxiv_2604_09325` and are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
imported `megatheorem` axioms, and zero open-conjecture assumptions.

- **Formalized content**: Every mathematical definition, lemma, proposition, corollary, algorithm,
  and error estimator in `arXiv:2604.09325v1`:
  - **Notations & Section 2**: Frobenius inner product, $\ell_1$ and $\ell_\infty$ norms,
    parametrized probability marginals over $\mathcal{A}$, standard-form high-fidelity primal
    $(P_{\boldsymbol{\alpha}})$ and dual $(D_{\boldsymbol{\alpha}})$ linear programs, strong duality
    $I(\boldsymbol{\alpha}) = J(\boldsymbol{\alpha})$, discrete $c$- and $\bar{c}$-transforms,
    uniform Kantorovich potential bounds, and quantitative Lipschitz continuity on $\mathcal{A}$.
  - **Section 3**: Finitely generated nonnegative primal reduced cones $\mathcal{W}_+$, dual reduced
    subspaces $\mathcal{U}, \mathcal{V}$ with constant-vector augmentation, primal-then-dual and
    dual-then-primal semi-reduced linear programs, commutation of primal and dual reductions,
    polyhedral and extreme-point structure of $\mathcal{A}$ ($\#\mathcal{A}_{\mathrm{ext}} =
    K_x K_y$), feasibility transfer from extreme points, compactness and primal/dual attainment,
    low-rank constraint bounds, equivalence between $(RP_{\boldsymbol{\alpha}})$ and
    $(R_P P_{\boldsymbol{\alpha}})$ under rank preservation, and Algorithm 1 (Gram–Schmidt dual
    bases) satisfying the rank condition.
  - **Section 4**: Certified upper and two-sided $c$-transform a posteriori error bounds,
    offline–online pairing decompositions, fast reduced-index $c$-transforms, Algorithm 2 (offline
    greedy Empirical Interpolation Method and source-index set construction), online EIM pairing with
    exactness and perturbation stability bounds, and continuity-based a posteriori error estimation
    over finite training sets.
  - **Section 5 (mathematical constructions)**: Section 5.1 discretized 1D grid, quadratic cost,
    normalized discrete Gaussian marginals, linear independence for distinct means, and an
    end-to-end joint intended-domain witness at $\mathcal{N}_x = \mathcal{N}_y = 100$; Section 5.2
    matrix-free assembly of $\widehat{\mathbf{W}}^T \mathbf{c}$ and $\mathbf{A}\widehat{\mathbf{W}}$
    plus $O(R \mathcal{N}_x)$ online barycentric floor transport map reconstruction; and Section 5.3
    3D RGB color transfer, discrete Monge pushforward ill-posedness, Kantorovich relaxation, strong
    duality, and Lipschitz continuity in palette weights.
- **Outside formal scope**: Empirical numerical experiments in Section 5 (Python
  `scipy.optimize.linprog` and Sinkhorn wall-clock runtime comparisons, random-parameter test curves,
  empirical multiplicative error-correction ratios, and rendered image figures).
- **Statement discrepancies**: See `## Formalization Notes` for four statement/algorithm
  discrepancies in `arXiv:2604.09325v1` accompanied by compiling standing-assumption counterexamples
  and repaired Lean theorems.

## Section-to-Module Mapping

| Source section (`arXiv:2604.09325v1`) | Module | Principal results formalized |
|:--- |:--- |:--- |
| Notations & Section 2 | `Papers/arxiv_2604_09325/HighFidelity.lean` | Frobenius scalar product, $\ell_1$/$\ell_\infty$ norms, `ProbabilityTheory.IsProbDist` & `TauCeti` couplings, `otConstraintMatrix`, $(P_{\boldsymbol{\alpha}})$ / $(D_{\boldsymbol{\alpha}})$ strong duality, discrete $c$- and $\bar{c}$-transforms, uniform Kantorovich potential bounds, parameter Lipschitz continuity |
| Sections 3.1 & 3.2 | `Papers/arxiv_2604_09325/ReducedModel.lean` | `primalReducedCone`, `dualSubspaceU`/`dualSubspaceV`, `dualBasisWithOnes`, primal-then-dual and dual-then-primal semi-reduced LPs, standard-form $(RP_{\boldsymbol{\alpha}})$ and $(RD_{\boldsymbol{\alpha}})$, commutation of reductions, reduced strong duality |
| Section 3.3 (polytope & extreme points of $\mathcal{A}$) | `Papers/arxiv_2604_09325/ParamPolytope.lean` | Half-space matrix polyhedron & `Convex.IsPolytope` for $\mathcal{A}$, `paramExtremePt`, `extremePoints_paramSet` of cardinality $K_x K_y$, extreme-point convex decomposition of marginals |
| Sections 3.4 & 4.1 (linear algebra, Gram–Schmidt & EIM) | `Papers/arxiv_2604_09325/BasisLinearAlgebra.lean` | Rank-preserving matrix factorizations (`B = B E F`) and composition stability, Algorithm 1 (`gramSchmidtVec`, `gramSchmidtMatrix`, full-rank upper-triangular pairing), Algorithm 2 (`IsEIMTriangularBasis`, `eimGreedyStep`, `eimOfflinePrefix`, `eimSourceIndexSet`) |
| Sections 3.3 & 3.4 (feasibility, compactness & rank equivalence) | `Papers/arxiv_2604_09325/ExistenceRank.lean` | Extreme-point feasibility transfer, column convex-combination characterization, compactness under constant-vector augmentation, reduced primal/dual attainment, rank bounds $\le K_x, K_y$, $(RP_{\boldsymbol{\alpha}}) \equiv (R_P P_{\boldsymbol{\alpha}})$ under rank preservation and Gram–Schmidt dual bases |
| Section 4 | `Papers/arxiv_2604_09325/ErrorEstimation.lean` | `cTransformErrorEst` upper & two-sided error bounds, offline–online pairing decompositions, `fastDiscreteCTransform`, `fastEIMCTransformPairing` exactness & residual stability, `continuityPointErrorEst` & `continuityTrainErrorEst` |
| Section 5.1 & Section 4.1 witnesses | `Papers/arxiv_2604_09325/GaussianBenchmark.lean` | 1D grid `grid1DPoint`, `quadCost1D`, `discreteGaussianMarginal` (`ProbabilityTheory.IsProbDist` & linear independence), $\mathcal{N}_x = \mathcal{N}_y = 100$ end-to-end joint witness `gaussian1D_benchmark_N100_joint_witness`, standing-assumption counterexamples for Section 4.1 |
| Sections 5.2 & 5.3 | `Papers/arxiv_2604_09325/HighDimTransfer.lean` | Matrix-free ROM cost and constraint assembly, $O(R \mathcal{N}_x)$ `barycentricFloorMap_reconstructed`, 3D `ColorGrid` & `colorTransferCost`, discrete Monge emptiness witness, Kantorovich relaxation, strong duality, and Lipschitz continuity |
| Umbrella export | `Papers/arxiv_2604_09325.lean` | Re-exports all eight modules of the formalization |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2604_09325'
```
