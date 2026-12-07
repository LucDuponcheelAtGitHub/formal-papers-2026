# Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing (`arXiv:2608.04133v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, reductions, structural characterizations, exact and sampling-based optimization algorithms, and Integrated Sensing and Communication (ISAC) formulation in:

> Angelos Gkekas, Alexandros I. Papadopoulos, Petros Andreas Pantazopoulos, Antonios Lalas, Konstantinos Votis, and Christos Liaskos,
> *Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing*,
> `arXiv:2608.04133v1` (2026).

All formalized theorems and proofs are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source `main.tex` (`arXiv:2608.04133v1`, *Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing*) during formal verification in Lean 4.

### 1. Modulus `(mod π)` instead of `(mod 2π)` in Algorithm 2 (Section 3.3, lines 359–360)

- **Source location**: `main.tex` (`arXiv:2608.04133v1`), Section 3.3, Algorithm 2, lines 359–360.
- **Note**: Lines 3–4 of Algorithm 2 append
  $$\arg(\mathbf{a}_k) + \frac{\pi}{2} \pmod{\pi}, \qquad \arg(\mathbf{a}_k) - \frac{\pi}{2} \pmod{\pi}$$
  to the boundary-angle list $\Theta$. Because $(\arg(\mathbf{a}_k) + \pi/2)$ and $(\arg(\mathbf{a}_k) - \pi/2)$ differ by $\pi$, reducing modulo $\pi$ collapses both orthogonal rays of $\mathbf{a}_k$ into a single angle in $[0, \pi)$, producing at most $K$ angles in $[0, \pi)$ instead of $2K$ angles in $[0, 2\pi)$. Consequently, the loop over $j \in \{1, \dots, \textsc{Length}(\Theta)/2\}$ inspects only $\lfloor K/2 \rfloor$ sectors (zero sectors when $K = 1$) and can miss all globally optimal sectors.
- **Counterexample (`erratum1_modPi_suboptimal` in `Papers/arxiv_2608_04133/PlanarAlgorithm.lean`)**: Take $K = 2$ nonzero planar vectors $\mathbf{a}_1 = (2, 1)$ and $\mathbf{a}_2 = (2, -1)$ in $\mathbb{R}^2$. Modulo $\pi$, $\Theta = [\pi/2 - \arctan(1/2),\, \pi/2 + \arctan(1/2)]$ has length $2$, so Algorithm 2 evaluates only the single midpoint $\theta = \pi/2$ ($\mathbf{v} = (0, 1)$), yielding $\mathbf{x} = (+1, -1)$ with norm $\|(0, 2)\| = 2$. However, $\mathbf{x}^* = (+1, +1)$ achieves $\|(4, 0)\| = 4 > 2$.
- **Formalization**: Reduce boundary angles modulo $2\pi$ onto $[0, 2\pi)$ (`mod2Pi`, `orthAnglePlus`, `orthAngleMinus` in `Papers/arxiv_2608_04133/PlanarSectors.lean`). With `(mod 2π)`, $\Theta$ contains $2K$ distinct angles for pairwise linearly independent nonzero vectors, and evaluating the first $\textsc{Length}(\Theta)/2 \le K$ sector midpoints is proved globally optimal in `fastExactPlanarAlgorithm_isBinaryMax` (`Papers/arxiv_2608_04133/PlanarAlgorithm.lean`).

### 2. Omitted Target Reflection Factor $\alpha$ in Section 4.2 (Eq. (33), line 504)

- **Source location**: `main.tex` (`arXiv:2608.04133v1`), Section 4.2, Eq. (33), line 504.
- **Note**: In Eq. (24) (line 438) and Eq. (31) (line 494), the target-reflected signal component at the true target location $\boldsymbol{\psi}_t = \boldsymbol{\psi}_t^{\text{real}}$ is $\mathbf{r}_{\text{sen}} = \alpha \, \mathbf{r}_{\text{exp},\text{sen}}(\boldsymbol{\psi}_t^{\text{real}})$, where $\alpha \in \mathbb{C}$ is the target reflection coefficient. Under the noiseless assumption $\mathbf{w} = \mathbf{0}$ at $\boldsymbol{\psi}_t = \boldsymbol{\psi}_t^{\text{real}}$, Eq. (32) (line 498) evaluates to
  $$\eta = \frac{\Re\!\left(\mathbf{r}_{\text{exp},\text{sen}}^\dagger \mathbf{r}_{\text{sen}}\right)}{\|\mathbf{r}_{\text{exp},\text{sen}}\|} = \frac{\Re\!\left(\alpha \|\mathbf{r}_{\text{exp},\text{sen}}\|^2\right)}{\|\mathbf{r}_{\text{exp},\text{sen}}\|} = \Re(\alpha)\,\|\mathbf{r}_{\text{exp},\text{sen}}\|.$$
  Eq. (33) (line 504) instead writes $\eta = \|\mathbf{r}_{\text{exp},\text{sen}}\|^2 / \|\mathbf{r}_{\text{exp},\text{sen}}\| = \|\mathbf{r}_{\text{exp},\text{sen}}\|$, omitting the factor $\Re(\alpha)$.
- **Counterexample (`erratum2_sensingConfidence_ne_norm` and `sec5ISACModel_erratum2_eval` in `Papers/arxiv_2608_04133/ISAC.lean`)**: For any non-vanishing $\mathbf{r}_{\text{exp},\text{sen}}(\boldsymbol{\psi}_t^{\text{real}}, \mathbf{x}) \neq \mathbf{0}$ and any $\alpha \in \mathbb{C}$ with $\Re(\alpha) \neq 1$—for instance, $\alpha = 0.8$ in the Section 5.2 simulation setup (`sec5ISACModel`)—the noiseless confidence at $\boldsymbol{\psi}_t^{\text{real}}$ equals $0.8\,\|\mathbf{r}_{\text{exp},\text{sen}}\| \neq \|\mathbf{r}_{\text{exp},\text{sen}}\|$.
- **Formalization**: `sensingConfidence_noiseless_at_realTarget` establishes the exact identity $\eta = \Re(\alpha)\,\|\mathbf{r}_{\text{exp},\text{sen}}(\boldsymbol{\psi}_t^{\text{real}}, \mathbf{x})\|$, and `sensingConfidence_argmax_iff_norm_argmax` proves that whenever $\Re(\alpha) > 0$ (and $\mathbf{r}_{\text{exp},\text{sen}} \neq \mathbf{0}$), maximizing $\eta$ over all binary configurations (`BinaryConfig m.base.ris.numCells`) remains equivalent to maximizing $\|\mathbf{r}_{\text{exp},\text{sen}}\|$ (with the $S_2$-restricted equivalence following immediately from `sensingConfidence_noiseless_at_realTarget`).

## Source & Attribution

- **Title**: *Geometry-Informed Optimization of Binary RIS Configurations for Communication and Sensing*
- **Author(s)**: Angelos Gkekas, Alexandros I. Papadopoulos, Petros Andreas Pantazopoulos, Antonios Lalas, Konstantinos Votis, Christos Liaskos
- **Copyright**: Copyright © 2026 Angelos Gkekas, Alexandros I. Papadopoulos, Petros Andreas Pantazopoulos, Antonios Lalas, Konstantinos Votis, Christos Liaskos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04133 (`arXiv:2608.04133v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Coverage

- **Formalized mathematical content**: Every definition, structural reduction, lemma, algorithm, and proof in Sections 2, 3, and 4 of `main.tex` (`arXiv:2608.04133v1`), together with concrete non-vacuity instantiations from the `K = 3` planar arrangement (`Fig. 1`) and the 3D geometries in Section 5 (`sec5RISGrid`, `sec5SISOChannelModel`, `sec5ISACModel`).
- **Formalization notes**: Two minor typographical discrepancies in `arXiv:2608.04133v1` (`(mod π)` instead of `(mod 2π)` in Algorithm 2, and omission of the target reflection factor `α` in Eq. (33) for `η` in Section 4.2) are documented in `## Formalization Notes` with formal Lean counterexamples and amended theorems.
- **Numerical simulation plots**: Empirical Monte Carlo curves and Bayesian-optimization simulation data plotted in Section 5 (`Fig. 3` and `Fig. 4`, sourced from `CSV_files/*.csv`) are empirical numerical experiments rather than mathematical theorems; the underlying 3D system geometries and channel definitions used in those experiments are instantiated as non-vacuity witnesses.

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2608_04133` and are re-exported by `Papers/arxiv_2608_04133.lean`:

- **`Papers/arxiv_2608_04133/SystemModel.lean`** (Section 2, Eqs. (1)–(11), & Section 5 geometry):
  - `BinaryConfig`, `binaryConfigEquivReal`, `card_binaryConfig`: binary RIS phase shifts `{+1, -1}^N` modeled via `Fin N → ℤˣ` (Eq. (5)), equivalence with `±1`-valued real vectors, and cardinality `2 ^ N`.
  - `signedSum`, `IsBinaryMax`, `exists_isBinaryMax`: signed vector sums and existence of global norm maximizers.
  - `Point3D`, `crossVec`, `RISGrid`, `RISGrid.cellCoords`, `RISGrid.cellPos`, `RISGrid.cellPos_sub_center_orth_normal`, `RISGrid.cellPos_injective`: 3D planar `N₁ × N₂` RIS grid (Eqs. (1)–(4)) with `N₁`-major indexing, unit normal/tangent/bitangent frame, planarity, and cell-center injectivity.
  - `channel`, `vecKron`, `RISChannelModel`, `RISChannelModel.csiClean`, `RISChannelModel.csiReceived`: normalized scalar free-space propagation channel (Eq. (6)), vector Kronecker product (Eqs. (7)–(9)), received CSI observation (Eq. (10)), SNR definition (Eq. (11)), and non-vanishing theorems.
  - `sec5RISGrid`, `sec5SISOChannelModel`: Section 5 3D RIS and SISO channel instantiation with non-vanishing direct and RIS channel vectors.

- **`Papers/arxiv_2608_04133/ProblemReduction.lean`** (Section 3.1, Eqs. (12)–(14)):
  - `complexToRealSignal`, `RISChannelModel.complexToReal`, `eq6_complex_to_real_iff`: Step 1 real linear isometry equivalence identifying `EuclideanSpace ℂ (Fin nT × Fin nR)` with `EuclideanSpace ℝ (Fin (2 * (nT * nR)))` (Eq. (12)).
  - `homogenizeVectors`, `extendConfig`, `recoverInhomogeneousMax`, `eq7_homogenize_maximizer`, `eq7_extend_maximizer`: Step 2 homogenization by appending the direct-channel vector with an auxiliary sign variable `x_{N+1} ∈ {+1, -1}` (Eq. (13)).
  - `nonzeroCount`, `nonzeroVectors`, `restrictToNonzero`, `extendFromNonzero`, `eq9_nonzero_reduction_iff`, `eq9_nonzero_extend_iff`: Step 3 zero-vector filtering and order-preserving re-indexing onto `Fin K` with `K ≤ N + 1` (Eq. (14)).
  - `csiClean_reduction_to_canonical`, `exists_csiClean_maximizer_via_canonical`: end-to-end reduction from `RISChannelModel` to canonical homogeneous nonzero signed-vector norm maximization.

- **`Papers/arxiv_2608_04133/GeometricStructure.lean`** (Section 3.2, `Lemma 1`, Eqs. (15)–(17), & `Algorithm 1`):
  - `realSgn`, `inducedConfig`, `IsStructurallyAdmissible`: projection-sign rule `x_k = sgn(a_k · v)` and structural admissibility with positive-scaling and antipodal-negation properties.
  - `flipConfig`, `norm_signedSum_flipConfig_sq`, `norm_signedSum_lt_flipConfig`: single-coordinate sign-flip perturbation identities (Eqs. (15)–(17)).
  - `lemma_essential_x`, `isBinaryMax_isStructurallyAdmissible`, `signedSum_ne_zero_of_isBinaryMax`: `Lemma 1` proving that every global maximizer `x*` satisfies `⟪a k, signedSum a x*⟫_ℝ ≠ 0` and `x* = inducedConfig a (signedSum a x*)`.
  - `informedSamplingStep`, `informedSampling`, `norm_informedSampling_ge_sample`, `informedSampling_isStructurallyAdmissible`, `informedSampling_isBinaryMax_of_aligned`: geometry-informed sampling algorithm (`Algorithm 1`), structural admissibility of its output, and optimality recovery whenever a sampled direction aligns positively with an optimal signed sum.

- **`Papers/arxiv_2608_04133/PlanarSectors.lean`** (Section 3.3, Eqs. (18)–(19), & `Fig. 1`):
  - `Point2D`, `dirVec2D`, `toComplex2D`, `polarAngle`, `inner_dirVec2D`: 2D Euclidean plane, unit direction vectors `(cos θ, sin θ)`, polar angles, and cosine inner-product reduction.
  - `mod2Pi`, `orthLine2D`, `orthAnglePlus`, `orthAngleMinus`, `orthAnglePair`, `disjoint_orthAnglePair_iff_linearIndependent`: orthogonal lines `l_k = { p | ⟪a_k, p⟫ = 0 }`, boundary angle pairs `arg(a_k) ± π/2 (mod 2π)`, and disjointness characterization via linear independence.
  - `sectorBoundarySet`, `card_sectorBoundarySet_le`, `card_sectorBoundarySet_eq_two_mul_iff`, `sectorBoundarySet_antipodal`, `inducedConfig_dirVec2D_eq_on_Ioo`, `norm_signedSum_inducedConfig_dirVec2D_add_pi`: `≤ 2K` boundary count (with equality iff pairwise linearly independent), antipodal symmetry, constancy of induced configurations on boundary-free open sectors, and antipodal norm invariance.
  - `fig1Vectors`, `card_sectorBoundarySet_fig1Vectors`: `K = 3` arrangement from `Fig. 1` producing `6` distinct boundary angles.

- **`Papers/arxiv_2608_04133/PlanarAlgorithm.lean`** (Section 3.3, Eqs. (18)–(19), & `Algorithm 2`):
  - `sortedBoundaryAngles`, `length_sortedBoundaryAngles_even`, `sortedBoundaryAngles_half_add_pi`, `exists_sector_Ioo_covering`: sorted unique boundary angles `Θ` and antipodal half-circle sector covering.
  - `planarSectorMidpoint`, `planarSectorDirections`, `fastExactPlanarAlgorithm`, `fastExactPlanarAlgorithm_eval_count`, `fastExactPlanarAlgorithm_isStructurallyAdmissible`, `fastExactPlanarAlgorithm_isBinaryMax`: exact planar algorithm (`Algorithm 2`, Eqs. (18)–(19)) evaluating `(Length Θ) / 2 ≤ K` sector midpoints and recovering a structurally admissible global maximizer in polynomial time.
  - `fastExactPlanarAlgorithm_fig1Vectors_isBinaryMax`: exact optimality on `fig1Vectors` in `3` evaluations.
  - `buggyModPiPlanarAlgorithm`, `erratum1_modPi_suboptimal`: formalization and `K = 2` counterexample for the `(mod π)` boundary-angle typo in `Algorithm 2`.

- **`Papers/arxiv_2608_04133/ISAC.lean`** (Section 4, Eqs. (20)–(36), & Section 5.2, Eq. (37)):
  - `SensingRegion`, `ISACModel`, `ISACModel.expectedSensingSignal`, `ISACModel.sensingSignal`, `ISACModel.commSignal`, `ISACModel.isacTotalSignal`, `ISACModel.expectedTotalSignal`, `ISACModel.isacTotalSignal_sub_commSignal`: 3D sensing box `A` (Eq. (20)), target-reflected and direct channel decomposition (Eqs. (21)–(24), (28)–(31)), and subtraction of known communication CSI (Section 4.2).
  - `RISPartition`, `combineConfig`, `ISACModel.effectiveLOSSignal`, `isac_comm_reduction_to_canonical`: RIS element partitioning `(S₁, S₂)` and reduction of communication optimization over `S₁` (Eqs. (25)–(26)) to canonical homogeneous signed-vector norm maximization.
  - `ISACModel.sensingTemplate`, `ISACModel.sensingConfidence`, `sensingConfidence_noiseless_at_realTarget`, `erratum2_sensingConfidence_ne_norm`, `sensingConfidence_argmax_iff_norm_argmax`: matched-filter localization confidence `η` (Eq. (32)), exact evaluation `Re(α) * ‖r_{exp,sen}‖` at the true target (Eq. (33) formalization note analysis), and argmax equivalence when `0 < Re(α)`.
  - `ISACModel.sensingFixedOffset`, `expectedSensingSignal_combineConfig`, `isac_sensing_reduction_to_canonical`: reduction of sensing optimization over `S₂` with fixed `S₁` configuration (Eqs. (34)–(36)) to canonical homogeneous signed-vector norm maximization.
  - `sec5SensingRegion`, `sec5ISACModel`: concrete Section 5.2 ISAC benchmark witness (`8 × 8` RIS, `N_T = 1`, `N_R = 3`, `α = 0.8`, Eq. (37)) with proven non-vanishing target-reflection vectors.
