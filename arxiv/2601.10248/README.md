# Restoring Similarity in Randomized Krylov Methods (`arXiv:2601.10248`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Laura Grigori, Daniel Kressner, Nian Shao, and Igor Simunec,
> *Restoring Similarity in Randomized Krylov Methods with Applications to Eigenvalue Problems and
> Matrix Functions*,
> `arXiv:2601.10248v1`, *SIAM Journal on Scientific Computing*, 2026.

## Formalization Notes

The notes below record compiled-source statement discrepancies identified during the Lean 4
formalization of Laura Grigori, Daniel Kressner, Nian Shao, and Igor Simunec,
*Restoring Similarity in Randomized Krylov Methods with Applications to Eigenvalue Problems and
Matrix Functions* (`arXiv:2601.10248`, <https://arxiv.org/abs/2601.10248>, *SIAM J. Sci.
Comput.*, DOI <https://doi.org/10.1137/26m1841641>).

---

### 1. Swapped Individual Operator-Norm Factor Bounds in Equation (3.13)

- **Source location**: `eigenvalue.tex`, lines 278–285,
  Subsection 3.2.2, Equation (3.13), `arXiv:2601.10248`.
- **Printed statement**: Under the assumptions that $\Omega$ is an $\varepsilon$-subspace embedding
  ($0 < \varepsilon < 1$) for $\mathrm{range}([\underline{U}_m, \widehat{\underline{u}}_{m+1}])$
  (Definition 2.1) and that
  $(\Omega \underline{U}_m)^{\mathsf{H}} (\Omega \underline{U}_m) - I = \mathcal{O}(\mathbf{u})$
  (Equation (3.12)), Equation (3.13) writes (in the leading-order $\Omega$-orthonormal
  regime $(\Omega \underline{U}_m)^{\mathsf{H}} (\Omega \underline{U}_m) = I$):
  $$\|\underline{U}_m\| \le \sqrt{1 + \varepsilon}, \quad \|\underline{U}_m^\dagger\| \le 1 / \sqrt{1 - \varepsilon} \quad \Rightarrow \quad \kappa(\underline{U}_m) \le \kappa_\varepsilon := \sqrt{1 + \varepsilon} / \sqrt{1 - \varepsilon}.$$
- **Note**: By Definition 2.1, an
  $\varepsilon$-subspace embedding $\Omega$ on a subspace $\mathcal{W}$ containing
  $\mathrm{range}(\underline{U}_m)$ satisfies
  $$(1 - \varepsilon) \|\underline{U}_m x\|_2^2 \le \|\Omega \underline{U}_m x\|_2^2 \le (1 + \varepsilon) \|\underline{U}_m x\|_2^2$$
  for every $x \in \mathbb{C}^m$. When $\Omega \underline{U}_m$ has orthonormal columns
  ($\|\Omega \underline{U}_m x\|_2 = \|x\|_2$), dividing by $1 - \varepsilon$ and $1 + \varepsilon$
  gives
  $$\frac{1}{\sqrt{1 + \varepsilon}} \|x\|_2 \le \|\underline{U}_m x\|_2 \le \frac{1}{\sqrt{1 - \varepsilon}} \|x\|_2,$$
  so the singular values of $\underline{U}_m$ lie in
  $[1 / \sqrt{1 + \varepsilon},\, 1 / \sqrt{1 - \varepsilon}]$, and the singular values of its
  Moore–Penrose pseudoinverse $\underline{U}_m^\dagger$ lie in
  $[\sqrt{1 - \varepsilon},\, \sqrt{1 + \varepsilon}]$. Thus the sharp individual operator-norm
  bounds implied by Definition 2.1 are
  $$\|\underline{U}_m\| \le \frac{1}{\sqrt{1 - \varepsilon}}, \qquad \|\underline{U}_m^\dagger\| \le \sqrt{1 + \varepsilon},$$
  with the two right-hand sides interchanged relative to Equation (3.13). Because
  $$(1 + \varepsilon)(1 - \varepsilon) = 1 - \varepsilon^2 < 1 \implies \sqrt{1 + \varepsilon} < \frac{1}{\sqrt{1 - \varepsilon}}$$
  for every $\varepsilon \in (0, 1)$, the second printed inequality
  $\|\underline{U}_m^\dagger\| \le 1 / \sqrt{1 - \varepsilon}$ is strictly weaker than the sharp
  bound $\|\underline{U}_m^\dagger\| \le \sqrt{1 + \varepsilon}$ and remains true, whereas the
  first printed inequality $\|\underline{U}_m\| \le \sqrt{1 + \varepsilon}$ does not follow from the
  $\varepsilon$-subspace embedding property and fails whenever $\Omega$ contracts vectors in
  $\mathrm{range}(\underline{U}_m)$ by $\sqrt{1 - \varepsilon}$. Note that the condition-number
  conclusion $\kappa(\underline{U}_m) = \|\underline{U}_m\| \|\underline{U}_m^\dagger\| \le \kappa_\varepsilon$
  in Equation (3.13) and the $\mathcal{O}(\|A\| \kappa_\varepsilon^2 \mathbf{u})$ backward-error bound of
  Theorem 3.2 (Equation (3.16)) remain unaffected, because the product of the two factors is
  unchanged and $\|\underline{U}_m^\dagger\| \le \sqrt{1 + \varepsilon}$ is slightly tighter than
  $1 / \sqrt{1 - \varepsilon}$ in the estimate for $\|E\|$. Likewise, pairing the amended bound
  $\|\underline{U}_m\| \le 1 / \sqrt{1 - \varepsilon}$ with the repaired pseudoinverse factor
  $\|\underline{U}_m^\dagger \widehat{\underline{u}}_{m+1}\| = \mathcal{O}(\sqrt{1 + \varepsilon}\,\mathbf{u})$
  in Equation (3.14) preserves
  $\|\widehat{u}_{m+1} - \widehat{\underline{u}}_{m+1}\| = \mathcal{O}(\kappa_\varepsilon \mathbf{u})$
  and $\|E\| = \mathcal{O}(\|A\| \kappa_\varepsilon^2 \mathbf{u})$, whereas keeping the literal
  Equation (3.14) right-hand side $\mathcal{O}(\mathbf{u} / \sqrt{1 - \varepsilon})$ yields
  $\|\widehat{u}_{m+1} - \widehat{\underline{u}}_{m+1}\| = \mathcal{O}(\mathbf{u} / (1 - \varepsilon)) = \mathcal{O}(\kappa_\varepsilon^2 \mathbf{u})$
  while still preserving $\|E\| = \mathcal{O}(\|A\| \kappa_\varepsilon^2 \mathbf{u})$.
- **Compiling Lean counterexample**: In `Papers/arxiv_2601_10248/SubspaceConditioning.lean`:
  - `Papers.arxiv_2601_10248.sqrt_one_add_lt_one_div_sqrt_one_sub` proves
    $\sqrt{1 + \varepsilon} < 1 / \sqrt{1 - \varepsilon}$ for all $0 < \varepsilon < 1$.
  - `Papers.arxiv_2601_10248.erratum_counterexample_of_eps` (and its concrete $\varepsilon = 1/2$
    specialization `Papers.arxiv_2601_10248.erratum_counterexample_half`) constructs, on
    $n = 3$, $d = 3$, $m = 2$ over $\mathbb{C}$, the matrix
    $\Omega = \sqrt{1 - \varepsilon}\, I_3$, the scaled partial isometry
    $\underline{U}_2 = (1 / \sqrt{1 - \varepsilon}) \begin{bmatrix} I_2 \\ 0 \end{bmatrix} \in \mathbb{C}^{3 \times 2}$,
    and the unit vector $\widehat{\underline{u}}_3 = e_3 \in \mathbb{C}^3$, verifying all standing
    hypotheses simultaneously ($\Omega$ is an $\varepsilon$-subspace embedding on $\mathbb{C}^3$,
    $(\Omega \underline{U}_2)^{\mathsf{H}} (\Omega \underline{U}_2) - I_2 = 0$,
    $\|\widehat{\underline{u}}_3\|_2 = 1$, and
    $\underline{U}_2^\dagger \widehat{\underline{u}}_3 = 0$) while proving
    $\neg (\|\underline{U}_2\|_2 \le \sqrt{1 + \varepsilon})$.
  - `Papers.arxiv_2601_10248.erratum_dual_sharpness_of_eps` constructs the dual witness
    $\Omega = \sqrt{1 + \varepsilon}\, I_3$ showing that the true pseudoinverse bound
    $\|\underline{U}_2^\dagger\|_2 = \sqrt{1 + \varepsilon}$ is attained.
- **Sharp repaired Lean statements**: In `Papers/arxiv_2601_10248/SubspaceConditioning.lean` and
  `Papers/arxiv_2601_10248/BackwardStability.lean`:
  - `Papers.arxiv_2601_10248.l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram` and
    `Papers.arxiv_2601_10248.l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram` prove the
    general perturbed-Gram bounds $\|\underline{U}_m\|_2 \le \sqrt{1 + \delta} / \sqrt{1 - \varepsilon}$
    and $\|\underline{U}_m^\dagger\|_2 \le \sqrt{1 + \varepsilon} / \sqrt{1 - \delta}$ under
    $\|(\Omega \underline{U}_m)^{\mathsf{H}} (\Omega \underline{U}_m) - I\|_2 \le \delta < 1$, with
    $\delta = 0$ specializations
    `Papers.arxiv_2601_10248.l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one` and
    `Papers.arxiv_2601_10248.l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one` and
    condition-number bound
    `Papers.arxiv_2601_10248.matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one`.
  - `Papers.arxiv_2601_10248.backward_stability_of_stated_assumptions` formalizes Theorem 3.2
    verbatim under Equations (3.12)–(3.15) as written with the exact
    $\mathcal{O}(\|A\| \kappa_\varepsilon^2 \mathbf{u})$ backward error (Equation (3.16)), while
    `Papers.arxiv_2601_10248.backward_stability_of_subspaceEmbedding` (using the repaired
    $\mathcal{O}(\sqrt{1 + \varepsilon}\,\mathbf{u})$ factor in Equation (3.14), giving
    $\|\widehat{u}_{m+1} - \widehat{\underline{u}}_{m+1}\| = \mathcal{O}(\kappa_\varepsilon \mathbf{u})$)
    and `Papers.arxiv_2601_10248.backward_stability_of_subspaceEmbedding_assume3` (keeping the
    literal $\mathcal{O}(\mathbf{u} / \sqrt{1 - \varepsilon})$ bound in Equation (3.14), giving
    $\|\widehat{u}_{m+1} - \widehat{\underline{u}}_{m+1}\| = \mathcal{O}(\mathbf{u} / (1 - \varepsilon)) = \mathcal{O}(\kappa_\varepsilon^2 \mathbf{u})$)
    both derive the exact $\mathcal{O}(\|A\| \kappa_\varepsilon^2 \mathbf{u})$ backward-error bound
    directly from the $\varepsilon$-subspace embedding hypothesis and
    $\|(\Omega \underline{U}_m)^{\mathsf{H}} (\Omega \underline{U}_m) - I\|_2 \le \delta < 1$
    without assuming the swapped intermediate inequality.

## Source & Attribution

- **Title**: *Restoring Similarity in Randomized Krylov Methods with Applications to Eigenvalue Problems and Matrix Functions*
- **Authors / Creators**: Laura Grigori, Daniel Kressner, Nian Shao, and Igor Simunec
- **Copyright Notice**: Copyright © 2026 Laura Grigori, Daniel Kressner, Nian Shao, and Igor Simunec (retained under the Creative Commons license below)
- **Source Preprint & Journal Reference**: `arXiv:2601.10248` (<https://arxiv.org/abs/2601.10248>); *SIAM Journal on Scientific Computing*, DOI <https://doi.org/10.1137/26m1841641>
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical summary <https://creativecommons.org/licenses/by/4.0/> and full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the licensed source work is provided as-is and as-available, without warranties or representations of any kind.
- **Adaptation / Modification Notice**: All Lean 4 source files (`Papers/arxiv_2601_10248.lean` and `Papers/arxiv_2601_10248/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2601.10248`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement, sponsorship, or approval by the original authors or publishers.

## Scope

- **Formalized scope**: Every mathematical definition, algorithm step, lemma, theorem, corollary, counterexample claim, and mathematical identity in Sections 1–4 of `arXiv:2601.10248` (`intro.tex`, `algorithm.tex`, `eigenvalue.tex`, and `matrix-functions.tex`), plus the exact-arithmetic idempotence of randomized Gram–Schmidt (`RGS`/`RCGS2`) noted at the start of Section 5 (`numexp.tex`).
- **Out-of-scope empirical section**: Section 5 (`numexp.tex`, *Numerical experiments*) reports empirical MATLAB runtime benchmarks and convergence plots on synthetic random matrices and SuiteSparse matrices and contains no mathematical theorems.
- **Formalization notes**: One statement discrepancy in the individual factor bounds of Equation (3.13) is documented in `## Formalization Notes` alongside a compiling counterexample and sharp amended statements; the paper's condition-number bound $\kappa(\underline{U}_m) \le \kappa_\varepsilon$ and backward-stability bound $\mathcal{O}(\|A\| \kappa_\varepsilon^2 \mathbf{u})$ remain intact.

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2601_10248` and are exported via the umbrella module [`Papers/arxiv_2601_10248.lean`](Papers/arxiv_2601_10248/):

| Paper Section (`arXiv:2601.10248`) | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| **Section 2.1** (`algorithm.tex:1-63`): Arnoldi & Lanczos tridiagonal reduction (`(2.1)`), $\varepsilon$-subspace embeddings (Def. 2.1), $\Omega$-orthogonality, randomized Gram–Schmidt (`(2.2)`), randomized Arnoldi (`(2.3)`), and non-Hermitian / non-real-eigenvalue failure witnesses | [`Papers/arxiv_2601_10248/ArnoldiBasics.lean`](Papers/arxiv_2601_10248/ArnoldiBasics.lean) | `lanczos_tridiagonal_of_isArnoldiDecomp`, `isTridiagonal_of_isHermitian_of_isArnoldiDecomp`, `IsEpsSubspaceEmbedding`, `AreSketchedOrthogonal`, `IsSketchedOrthonormal`, `randGramSchmidtStep`, `randGramSchmidtStep_idempotent`, `IsRandArnoldiDecomp`, `exists_isRandArnoldiDecomp_nonreal_eigenvalue` |
| **Sections 2.2–2.3** (`algorithm.tex:64-193`): Orthogonal-residual & orthonormal Krylov decompositions (`(2.4)`–`(2.5)`), similarity restoration (Thm. 2.2), residual orthogonality, spectral inclusion in $W(A)$, FOM recovery, and similarity-restoring randomized Arnoldi (`(2.6)`–`(2.8)`, Algorithm 1) | [`Papers/arxiv_2601_10248/KrylovDecomposition.lean`](Papers/arxiv_2601_10248/KrylovDecomposition.lean) | `IsOrthKrylovDecomp`, `IsOrthonormalKrylovDecomp`, `IsOrthKrylovDecomp.similarity_and_associated_orthonormal_decomp`, `IsOrthonormalKrylovDecomp.eq_conj_of_isOrthKrylovDecomp_of_range_eq`, `IsOrthKrylovDecomp.eigenvalue_mem_numericalRange`, `IsOrthKrylovDecomp.fom_sol_eq_arnoldi_fom_sol`, `similarityCorrectionVec`, `correctedNextVec`, `correctedKrylovMatrix`, `IsRandArnoldiDecomp.isOrthKrylovDecomp_corrected` |
| **Sections 3.1–3.2** (`eigenvalue.tex:1-95`): Ordered block Schur partitioning (`(3.1)`, `(3.3)`), Rayleigh–Ritz eigenpair extraction, and Krylov–Schur restart compression (`(3.2)`–`(3.4)`) | [`Papers/arxiv_2601_10248/OrderedSchurCompression.lean`](Papers/arxiv_2601_10248/OrderedSchurCompression.lean) | `IsOrderedSchurPartition`, `exists_isOrderedSchurPartition`, `IsOrderedSchurPartition.charpoly_eq_mul`, `IsOrthKrylovDecomp.ritzResidual_eq_zero_of_isOrderedSchurPartition`, `IsOrthonormalKrylovDecomp.compress`, `compress_sketched`, `IsOrthKrylovDecomp.compress_of_isOrderedSchurPartition` |
| **Subsection 3.2** (`eigenvalue.tex:88-154,246-259`): Multi-step Krylov–Schur expansion subspaces (`(3.5)`–`(3.6)`, `(3.10)`) and trailing residual orthogonal projections | [`Papers/arxiv_2601_10248/KrylovExpansion.lean`](Papers/arxiv_2601_10248/KrylovExpansion.lean) | `IsKrylovExpansion`, `IsKrylovExpansion.range_eq_sup_krylovSubspace`, `IsKrylovExpansion.span_proj_nextVec_eq_pow`, `one_sub_orthonormal_mul_conjTranspose_eq`, `correctedKrylovMatrix_eq_self_of_orth` |
| **Subsection 3.2** (`eigenvalue.tex:115-154`): Optional sketched reorthogonalization (`(3.7)`, Algorithm 2), sketched orthonormality restoration, and range / Krylov-expansion invariance | [`Papers/arxiv_2601_10248/SketchedReorthogonalization.lean`](Papers/arxiv_2601_10248/SketchedReorthogonalization.lean) | `randGramSchmidtStep_fromCols_eq`, `isSketchedOrthonormal_optCorrection`, `range_optCorrection_eq`, `IsKrylovExpansion.optCorrection` |
| **Subsection 3.2.1** (`eigenvalue.tex:157-266`): Equivalence of Krylov decompositions (`(3.11)`, footnote 2), upper-triangular Sylvester uniqueness, one-cycle equivalence (Lem. 3.1, Fig. 3.1), and initial- / multi-cycle equivalence of Algorithm 2 with standard Krylov–Schur | [`Papers/arxiv_2601_10248/KrylovSchurEquivalence.lean`](Papers/arxiv_2601_10248/KrylovSchurEquivalence.lean) | `AreEquivalentKrylovDecomps`, `eq_zero_of_mul_eq_mul_of_isUpperTriangular`, `exists_unit_compressed_basis_eq`, `one_cycle_krylovSchur_equivalence_of_equivalent`, `lemma_aKD`, `initial_cycle_equivalence_of_same_start`, `multi_cycle_krylovSchur_equivalence`, `lemma_aKD_nonvacuity_witness_fin_three` |
| **Subsection 3.2.2** (`eigenvalue.tex:268-286`): Subspace conditioning (`(3.12)`–`(3.13)`), sharp $\varepsilon$-subspace embedding operator-norm bounds, and compiling counterexample & dual sharpness witness for `(3.13)` | [`Papers/arxiv_2601_10248/SubspaceConditioning.lean`](Papers/arxiv_2601_10248/SubspaceConditioning.lean) | `subspaceKappa`, `matrixCondNum`, `l2_opNorm_le_of_isSubspaceEmbedding_of_sketchedGram`, `l2_opNorm_pinv_le_of_isSubspaceEmbedding_of_sketchedGram`, `matrixCondNum_le_of_isSubspaceEmbedding_of_sketchedGram_eq_one`, `erratum_counterexample_of_eps`, `erratum_counterexample_half`, `erratum_dual_sharpness_of_eps` |
| **Subsection 3.2.2** (`eigenvalue.tex:268-337`): Backward stability of similarity-restoring Krylov decompositions (Thm. 3.2, `(3.14)`–`(3.16)`), perturbed Ritz-value similarity, and `Fin 3 × Fin 2` witness | [`Papers/arxiv_2601_10248/BackwardStability.lean`](Papers/arxiv_2601_10248/BackwardStability.lean) | `backwardStableVec`, `backwardErrorMatrix`, `backwardStableVec_backwardErrorMatrix_spec`, `backward_stability_of_stated_assumptions`, `backward_stability_of_subspaceEmbedding`, `backward_stability_of_subspaceEmbedding_assume3`, `ritz_similarity_of_backwardStable`, `backward_stability_ritz_values_of_subspaceEmbedding`, `backward_stability_nonvacuity_witness_fin_three` |
| **Section 4** (`matrix-functions.tex:1-40`): Riesz–Dunford holomorphic matrix functions on $W(A) \subseteq \mathcal{D}$, similarity equivariance, and polynomial agreement | [`Papers/arxiv_2601_10248/HolomorphicMatFun.lean`](Papers/arxiv_2601_10248/HolomorphicMatFun.lean) | `matFun`, `spectrum_toEuclideanCLM_subset_numericalRange`, `spectrum_toEuclideanCLM_conjTranspose_mul_mul_subset`, `matFun_conj`, `matFun_conj_inv`, `matFun_polynomial` |
| **Section 4** (`matrix-functions.tex:1-90`): Standard, basis-independent, sketched, and similarity-restoring randomized Arnoldi matrix-function approximations (`(4.1)`–`(4.4)`, Algorithm 3) and sketched numerical-range escape witnesses | [`Papers/arxiv_2601_10248/MatrixFunctions.lean`](Papers/arxiv_2601_10248/MatrixFunctions.lean) | `arnoldiMatFunApprox`, `basisMatFunApprox`, `basisMatFunApprox_eq_arnoldiMatFunApprox`, `sketchedMatFunApprox`, `exists_isSketchedOrthonormal_not_numericalRange_subset_fin_two`, `correctedRandMatFunApprox`, `IsOrthKrylovDecomp.correctedRandMatFunApprox_equiv`, `IsRandArnoldiDecomp.correctedRandMatFunApprox_eq_arnoldiMatFunApprox` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2601_10248
```
