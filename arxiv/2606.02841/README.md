# Learning Coherent Representations: A Topological Approach to Interpretability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, proofs, coherence regularizer objective, and
interpretability metrics from `arXiv:2606.02841v1`.

## Formalization Notes

Two mathematical statements in `main.tex` (`arXiv:2606.02841v1`) do not hold as written under
the paper's standing assumptions. Both are repairable: for each item we provide a formal
counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together
with the sharp amended statement and all downstream results.

### 1. Existence of Linear/Affine Extensions on Convex Hulls (Definition 3.4 & Remark 3.5)

- **Location**: `main.tex`, Definition 3.4 (labeled `def:barycenters`,
  line 237) and Remark 3.5 (lines 240--243) in `arXiv:2606.02841v1`.
- **Source statement**: After defining $\tilde\phi : \mathcal{R} \to \mathrm{conv}(\mathcal{C})$ and
  $\tilde\psi : \mathcal{C} \to \mathrm{conv}(\mathcal{R})$, the paper writes: *"We extend these
  maps linearly to $\phi : \mathrm{conv}(\mathcal{R}) \to \mathrm{conv}(\mathcal{C})$ and
  $\psi : \mathrm{conv}(\mathcal{C}) \to \mathrm{conv}(\mathcal{R})$"*, and Remark 3.5 adds that
  the barycenters *"are well-defined, linear and have the closed form $\phi(r_i) = w^{(i)} M^T$ and
  $\psi(c_j) = v^{(j)} M$."*
- **Issue**: When the row vectors $\{r_i\}$ (or column vectors $\{c_j\}$) are affinely dependent, a
  point in $\mathrm{conv}(\mathcal{R})$ has multiple convex-combination representations, and because
  the normalization kernel $\sigma_R$ is nonlinear, the barycenters $\tilde\phi(r_i)$ need not
  respect those affine relations. Consequently, no affine map
  $\phi : \mathrm{conv}(\mathcal{R}) \to \mathrm{conv}(\mathcal{C})$ extending $\tilde\phi$ exists
  in general under the standing admissibility assumptions alone.
- **Formal counterexample**: In `Papers/arxiv_2606_02841/CoherentMatrices.lean`, the $3 \times 2$
  matrix `Papers.arxiv_2606_02841.noAffineExtCounterexampleMatrix`
  $= \begin{pmatrix} 1 & 0 \\ 0 & 2 \\ 1/2 & 1 \end{pmatrix}$ satisfies all standing admissibility
  assumptions (`isAdmissibleMatrix_noAffineExtCounterexampleMatrix`) with
  $r_2 = \frac{1}{2} r_0 + \frac{1}{2} r_1$, yet under $L^1$ normalization (`l1NormalizationKernel 2`)
  no affine extension `φ` exists
  (`Papers.arxiv_2606_02841.not_exists_isAffineRowBarycenterExt_noAffineExtCounterexampleMatrix`).
- **Formalization**: Requiring the convex-combination Lipschitz condition
  `IsBarycentricLipschitz M σR σC K` (for $K \ge 0$) forces well-definedness on all coinciding
  convex combinations and is formally proved *equivalent* to the existence of genuine $K$-Lipschitz
  affine extensions $\phi : \mathrm{conv}(\mathcal{R}) \to \mathrm{conv}(\mathcal{C})$ and
  $\psi : \mathrm{conv}(\mathcal{C}) \to \mathrm{conv}(\mathcal{R})$
  (`Papers.arxiv_2606_02841.isBarycentricLipschitz_iff_exists_affine_lipschitzOn`). All
  downstream claims (Proposition 3.10 and Theorem 3.12) hold without weakening and are proved both
  via `IsBarycentricOneLipschitz` and directly for genuine `LipschitzOnWith 1` affine extensions
  (`Papers.arxiv_2606_02841.coherent_vietorisRips_areInterleaved_of_affineExt`).

### 2. $K$-Lipschitz Generalization of Theorem 3.12 (Remark 3.13)

- **Location**: `main.tex`, Remark 3.13 (lines 328--330) in
  `arXiv:2606.02841v1`.
- **Source statement**: *"The result generalizes immediately to $K$-Lipschitz barycentric maps,
  yielding a $K\epsilon^{1/2}$-interleaving."*
- **Issue**: Both branches $K > 1$ and $0 \le K < 1$ fail under the literal $K\epsilon^{1/2}$
  additive interleaving formula:
  1. When $K > 1$, the forward Lipschitz inequality yields
     $\|\Phi(r_1) - \Phi(r_2)\|_2 \le 2(K t + \epsilon^{1/2})$, which scales the filtration parameter
     $t$ multiplicatively by $K$ rather than shifting it additively by $K\epsilon^{1/2}$. Even when
     $\epsilon = 0$ (so $K\epsilon^{1/2} = 0$), an additive $0$-interleaving need not exist.
  2. When $0 \le K < 1$, the snapping and covering bounds in Propositions 3.9 and 3.10 still
     contribute $\epsilon^{1/2}$ (not $K\epsilon^{1/2}$), so even when $K = 0$ and $\epsilon > 0$
     an additive $0$-interleaving need not exist.
- **Formal counterexamples**: In `Papers/arxiv_2606_02841/InterleavingTheorem.lean`:
  1. For $K > 1$, the $2 \times 4$ matrix `Papers.arxiv_2606_02841.remarkCounterexampleMatrix`
     $= \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 \end{pmatrix}$ under $L^1$ normalization
     satisfies all standing and local hypotheses: it is admissible
     (`isAdmissibleMatrix_remarkCounterexampleMatrix`), $0$-coherent
     (`isEpsCoherent_remarkCounterexampleMatrix`), and $\sqrt{2}$-Lipschitz
     (`isBarycentricLipschitz_remarkCounterexampleMatrix`). Nevertheless,
     `Papers.arxiv_2606_02841.counterexample_remark_kLipschitz_interleaving` proves under standard
     Lean axioms that $\mathrm{VR}(\mathcal{R}, d_2)$ and $\mathrm{VR}(\mathcal{C}, d_2)$ admit no
     $\delta$-interleaving for any $\delta < 1 - \sqrt{2}/2$ (in particular, not for
     $\delta = K \epsilon^{1/2} = 0$).
  2. For $0 \le K < 1$, the $2 \times 2$ matrix
     `Papers.arxiv_2606_02841.remarkZeroLipschitzCounterexampleMatrix`
     $= \begin{pmatrix} 1 & 1 \\ 2 & 2 \end{pmatrix}$ under $L^1$ normalization is admissible
     (`isAdmissibleMatrix_remarkZeroLipschitzCounterexampleMatrix`), $(8/9)$-coherent
     (`isEpsCoherent_remarkZeroLipschitzCounterexampleMatrix`), and $0$-Lipschitz
     (`isBarycentricLipschitz_zero_remarkZeroLipschitzCounterexampleMatrix`), so
     $K\epsilon^{1/2} = 0$, yet
     `Papers.arxiv_2606_02841.counterexample_remark_kLipschitz_zero_interleaving` proves that
     $\mathrm{VR}(\mathcal{R}, d_2)$ and $\mathrm{VR}(\mathcal{C}, d_2)$ admit no
     $\delta$-interleaving for any $\delta < \sqrt{2}/4$ (in particular, not for $\delta = 0$).
- **Adjusted formulations**:
  1. For $0 \le K \le 1$, $K$-Lipschitz barycentric maps are $1$-Lipschitz and yield an additive
     $\epsilon^{1/2}$-interleaving
     (`Papers.arxiv_2606_02841.coherent_vietorisRips_areInterleaved_of_kLipschitz_le_one`).
  2. For $K \ge 1$, $K$-Lipschitz barycentric maps induce an affine $(K, \epsilon^{1/2})$-interleaving
     on non-negative filtration scales ($t \mapsto K t + \epsilon^{1/2}$, round-trip
     $t \mapsto K(K t + \epsilon^{1/2}) + \epsilon^{1/2}$):
     `Papers.arxiv_2606_02841.coherent_vietorisRips_areAffineInterleaved_of_kLipschitz`
     (instantiated on `remarkCounterexampleMatrix` in
     `Papers.arxiv_2606_02841.areAffineInterleaved_remarkCounterexampleMatrix`).

## Source & Attribution

- **Title**: *Learning Coherent Representations: A Topological Approach to Interpretability*
- **Author(s)**: Sigurd Gaukstad, Melvin Vaupel, Valdemar Kargård Olsen, Erik Hermansen, Benjamin Dunn
- **Copyright**: Copyright © 2026 Sigurd Gaukstad, Melvin Vaupel, Valdemar Kargård Olsen, Erik Hermansen, Benjamin Dunn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02841 (`arXiv:2606.02841v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, propositions, lemmas, theorems, algorithmic loss constructions, and
interpretability metrics in `arXiv:2606.02841v1` (Sections 2--4, Section 5.1, and Appendices A, C,
D, E, and F) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axiom extensions. Explicit `[NeZero m]`, `[NeZero n]`,
`[NeZero K]`, `2 ≤ K`, and positive-weight (`0 < a`) hypotheses make explicit the paper's
implicit positive matrix dimensions, multi-component counts, and non-zero activation denominators.
Two source discrepancies in Definition 3.4 / Remark 3.5 and Remark 3.13 are formally analyzed with
counterexamples and adjusted formulations (see `## Formalization Notes`):

1. **Core Definitions on Canonical Carriers** (`Defs.lean`):
   - Filtered simplicial complexes (`FilteredSimplicialComplex`), Vietoris--Rips complexes and
     filtrations (`vietorisRipsComplexAt`, `vietorisRipsFiltration`,
     `finsetVietorisRipsFiltration`), embedded Euclidean realizations
     (`euclideanVietorisRipsRealization`), simplicial contiguity (`AreContiguous`), and additive
     and affine interleavings (`InterleavingData`, `AreInterleaved`, `ContiguousInterleavingData`,
     `AffineInterleavingData`, `AreAffineInterleaved`, `ContiguousAffineInterleavingData`), built
     on canonical `TauCeti` and `PaperLib` simplicial complexes and realizations.
   - Admissible non-negative matrices (`IsAdmissibleMatrix`), row/column Euclidean vectors
     (`rowVec`, `colVec` in `EuclideanSpace ℝ (Fin _)`), probability simplex vectors (`IsProbVec`,
     bridged to Mathlib's canonical `Convexity.StdSimplex` via
     `isProbVec_iff_mem_range_stdSimplex`), continuous normalization kernels
     (`NormalizationKernel`), Fréchet barycenters and convex-hull affine extensions
     (`rowBarycenter`, `colBarycenter`, `IsAffineRowBarycenterExt`, `IsAffineColBarycenterExt`),
     locality, covering, coherence, and barycentric Lipschitz predicates (`IsEpsLocal`,
     `IsEpsCovered`, `IsEpsCoherent`, `IsBarycentricLipschitz`, `IsBarycentricOneLipschitz`).

2. **Topological Preliminaries, Interleaving Lemmas, and Dowker Complexes** (`Preliminaries.lean`,
   Section 2, Appendix C, and Appendix F):
   - Spanier's contiguity-to-homotopy lemma on geometric realizations
     (`contiguous_realizationMap_homotopic`, `contiguous_onVertexComplex_realizationMap_homotopic`).
   - The four-condition metric interleaving lemma (`metricAreInterleaved`,
     `finsetMetricAreInterleaved`) and its affine $(K, \delta)$-interleaving generalization on
     non-negative scales (`finsetMetricAreAffineInterleaved`).
   - Relational Dowker row and column complexes $D_R(A)$, $D_C(A)$ and witness subcomplex covers
     (`dowkerRowComplex`, `dowkerColComplex`, `dowkerColWitnessSubcomplex`,
     `iSup_dowkerColWitnessSubcomplex_eq`, `mem_dowkerRowComplex_iff_nonempty_inter`).

3. **Coherent Matrices, Fréchet Barycenters, and Derived Lipschitz Bounds**
   (`CoherentMatrices.lean`, Section 3, Appendix D, and Appendix E):
   - Concrete $L^1$, softmax, and squared-$L^1$ normalization kernels (`l1NormalizationKernel`,
     `softmaxNormalizationKernel`, `sqL1NormalizationKernel`).
   - Fréchet bias-variance decomposition, unique convex-hull argmin characterization, and variance
     simplification (`rowFrechetObjective_eq_add_sq_norm`,
     `isMinOn_rowFrechetObjective_colConvexHull`, `rowFrechetObjective_le_iff_eq`,
     `rowFrechetVar_eq_sum_sub_sq_norm`).
   - Exact equivalence between `IsBarycentricLipschitz` and the existence of genuine
     `LipschitzOnWith` affine extensions on `rowConvexHull` / `colConvexHull`
     (`isBarycentricLipschitz_iff_exists_affine_lipschitzOn`), plus a formal counterexample
     showing unconditional affine extension fails for affinely dependent rows
     (`not_exists_isAffineRowBarycenterExt_noAffineExtCounterexampleMatrix`, see `## Formalization Notes`).
   - Snapping barycentric maps (`rowSnappingMap`, `colSnappingMap`), the $\epsilon^{1/2}$ snapping
     distance bound under $\epsilon$-locality (`norm_rowBarycenter_sub_colVec_snapping_le`), and
     the $\epsilon^{1/2}$ round-trip bound under $\epsilon$-covering for both `rowRoundtrip` and
     any genuine affine extension (`norm_rowVec_sub_rowRoundtrip_le`,
     `norm_rowVec_sub_affineExt_rowBarycenter_le`).
   - Proposition E.1 derived Lipschitz constants (`norm_rowBarycenter_sub_le_of_kernelLipschitz`,
     `norm_colBarycenter_sub_le_of_kernelLipschitz`), canonical `PiLp 1` distance identification
     (`l1Dist_eq_dist_toLp_one`), and explicit non-vacuity for `softmaxNormalizationKernel 2`
     (`isKernelL2ToL1Lipschitz_softmax_two`).

4. **Main Interleaving Theorem, Remark 3.13 Analysis, and Non-Degenerate Witnesses**
   (`InterleavingTheorem.lean`, Section 3 Theorem 3.12, Remark 3.13, and Appendix D):
   - Theorem 3.12 (`coherent_vietorisRips_areInterleaved`,
     `coherent_vietorisRips_areInterleaved_of_snappingMaps`,
     `coherent_vietorisRips_areInterleaved_of_affineExt`).
   - Remark 3.13 formal counterexamples (`counterexample_remark_kLipschitz_interleaving` on
     `remarkCounterexampleMatrix` for $K > 1$ and
     `counterexample_remark_kLipschitz_zero_interleaving` on
     `remarkZeroLipschitzCounterexampleMatrix` for $0 \le K < 1$, disproving the literal additive
     $K\epsilon^{1/2}$-interleaving claim; see `## Formalization Notes`) and adjusted
     formulations for $0 \le K \le 1$ (`coherent_vietorisRips_areInterleaved_of_kLipschitz_le_one`)
     and $K \ge 1$ (`coherent_vietorisRips_areAffineInterleaved_of_kLipschitz`,
     `areAffineInterleaved_remarkCounterexampleMatrix`).
   - Concrete non-degenerate witnesses (`coherentWitnessMatrix` with $\epsilon = 3/2 > 0$,
     the identity matrix $I_n$ with $\epsilon = 0$, and the 2D softmax Proposition E.1 witness).

5. **Coherence Regularization Algorithm (`Coh`) and Interpretability Metrics**
   (`AlgorithmAndMetrics.lean`, Section 4, Appendix A, and Section 5.1):
   - Mean pairwise row and column distances (`meanPairwiseRowDist`, `meanPairwiseColDist`),
     scale-normalized variances and coverings (`normalizedRowVar`, `normalizedColVar`,
     `normalizedRowCov`, `normalizedColCov`), inner-product covering expansion identities
     (`rowCovering_eq_sq_norm_sub_two_inner_add_sum`,
     `colCovering_eq_sq_norm_sub_two_inner_add_sum`), thresholded excess (`thresholdExcess`),
     genuine worst-$k$ aggregation (`topKMean`, `topKMean_one_eq_max`, `topKMean_full_eq_mean`,
     `topKMean_eq_zero_iff`), coherence loss (`cohVarLoss`, `cohCovLoss`, `cohLoss`), the exact
     Algorithm 1 instantiation (`algCoh`), and full-range zero-loss characterizations for any
     $1 \le k_R \le m$ and $1 \le k_C \le n$ (`cohLoss_unitScale_eq_zero_iff_isEpsCoherent`,
     `algCoh_eq_zero_iff`).
   - Section 5.1 interpretability metrics: component purity score (`compScore`), Mean Resultant
     Length (`mrl`), doubled-angle Mean Resultant Length (`mrl180`), and $1\%$-threshold feature
     activity (`isFeatureActive`), with full range, concentration, and antipodal-pair proofs.

The empirical deep-learning experiments (autoencoder training on synthetic circles/spheres/tori and
rotated MNIST, BERT masked-language-model training on WikiText-2, UMAP visualizations, Ripser
persistence diagrams, and LLM feature classifications in Sections 5--7 and Appendices A--B) are
experimental evaluations and are outside the scope of mathematical formalization.

## Section-to-Module Mapping

| Source Section (`arXiv:2606.02841v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Core structures & predicates | `Papers.arxiv_2606_02841.Defs` | `FilteredSimplicialComplex`, `vietorisRipsFiltration`, `InterleavingData`, `AffineInterleavingData`, `IsAdmissibleMatrix`, `IsProbVec`, `NormalizationKernel`, `IsAffineRowBarycenterExt`, `IsEpsCoherent`, `IsBarycentricLipschitz` |
| Section 2, Appendix C, Appendix F | `Papers.arxiv_2606_02841.Preliminaries` | `contiguous_realizationMap_homotopic`, `metricAreInterleaved`, `finsetMetricAreInterleaved`, `finsetMetricAreAffineInterleaved`, `dowkerRowComplex`, `dowkerColComplex`, `iSup_dowkerColWitnessSubcomplex_eq` |
| Section 3, Appendix D, Appendix E | `Papers.arxiv_2606_02841.CoherentMatrices` | `l1NormalizationKernel`, `softmaxNormalizationKernel`, `sqL1NormalizationKernel`, `isMinOn_rowFrechetObjective_colConvexHull`, `isBarycentricLipschitz_iff_exists_affine_lipschitzOn`, `not_exists_isAffineRowBarycenterExt_noAffineExtCounterexampleMatrix`, `norm_rowBarycenter_sub_colVec_snapping_le`, `norm_rowVec_sub_rowRoundtrip_le`, `norm_rowBarycenter_sub_le_of_kernelLipschitz`, `isKernelL2ToL1Lipschitz_softmax_two` |
| Section 3 Theorem 3.12, Remark 3.13 & Appendix D | `Papers.arxiv_2606_02841.InterleavingTheorem` | `coherent_vietorisRips_areInterleaved`, `coherent_vietorisRips_areInterleaved_of_affineExt`, `counterexample_remark_kLipschitz_interleaving`, `counterexample_remark_kLipschitz_zero_interleaving`, `coherent_vietorisRips_areInterleaved_of_kLipschitz_le_one`, `coherent_vietorisRips_areAffineInterleaved_of_kLipschitz`, `areInterleaved_coherentWitnessMatrix`, `areInterleaved_one` |
| Section 4, Appendix A, Section 5.1 | `Papers.arxiv_2606_02841.AlgorithmAndMetrics` | `meanPairwiseRowDist`, `meanPairwiseColDist`, `rowCovering_eq_sq_norm_sub_two_inner_add_sum`, `topKMean`, `cohLoss`, `algCoh`, `cohLoss_unitScale_eq_zero_iff_isEpsCoherent`, `compScore`, `mrl`, `mrl180`, `isFeatureActive` |
