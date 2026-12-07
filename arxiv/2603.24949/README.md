# An Operator-Theory Construction on Geometric Lattices (`arXiv:2603.24949v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Thomas Sinclair, *"An Operator-Theory Construction on Geometric Lattices"* (`arXiv:2603.24949v2`).

## Formalization Notes

The notes below document three statement discrepancies identified during formalization of Thomas Sinclair, *"An Operator-Theory Construction on Geometric Lattices"* (`arXiv:2603.24949v2`), together with compiling counterexamples on finite lattices satisfying all standing assumptions and repaired Lean 4 statements.

### 1. Corollary 4.7 (Resolvent Formula)

- **Source text**: Corollary 4.7 defines $G(t) := \langle \rho_0, (I - tJ)^{-1} \rho_0 \rangle = \sum_{k=0}^\infty t^k \langle \rho_0, J^k \rho_0 \rangle$ and states $G(t) = D_{r-1}(t)/D_r(t)$, where Proposition 4.6 defines $D_k(t) = \det(I - t J_k)$ using the *leading* (upper-left) $(k+1) \times (k+1)$ principal minor $J_k$.
- **Note**: By Cramer's rule, the $(0,0)$-cofactor of $I - tJ$ deletes row $0$ and column $0$, so the true $(0,0)$-resolvent is $\det(I - t J_{[1..r]}) / D_r(t)$, where $J_{[1..r]}$ is the *trailing* (lower-right) $r \times r$ principal minor. By contrast, $D_{r-1}(t)/D_r(t)$ equals the top-rank $(r,r)$-entry $((I - tJ)^{-1})_{r,r}$. When the Jacobi sequence is palindromic ($\beta_{r-1-k} = \beta_k$, as for Boolean lattices $\mathrm{B}_n$), the leading and trailing $r \times r$ minor determinants coincide; when $r = 2$ and $\beta_0^2 \neq \beta_1^2$, they differ for all $t \neq 0$ with $D_2(t) \neq 0$.
- **Compiling counterexamples & repair (`Papers/arxiv_2603_24949/RadialJacobi.lean`, `Papers/arxiv_2603_24949/ModularM3.lean`, `Papers/arxiv_2603_24949/ProjectiveGeometry.lean`)**:
  - Repaired $(0,0)$-resolvent: `jacobiResolvent_zero_eq_trailing_div_det` (together with `hasSum_jacobiResolvent_zero` for the convergent Neumann series and `inner_radialVec_zero_inverse_radialCompression` for `radialCompression L`).
  - $(r,r)$-resolvent identity for $D_{r-1}(t)/D_r(t)$: `jacobiResolvent_last_eq_leading_div_det`.
  - Palindromic equality criterion: `jacobiResolvent_zero_eq_leading_div_det_of_symm`.
  - General $r = 2$ separation (`jacobiResolvent_zero_ne_leading_of_sq_ne`) and explicit finite geometric lattice counterexamples at $t = 1/2$: on $M_3$ (`modularM3_resolvent_erratum_counterexample`) and on $\mathrm{PG}(1,2)$ (`projGeom_zmod2_fin2_resolvent_counterexample`), where $D_2(1/2) = 1/16 \neq 0$, the true $(0,0)$-resolvent and Neumann sum equal $4$, while $D_1(1/2)/D_2(1/2) = 13 \neq 4$ (also witnessed for $\beta = (1, 2, \dots)$ in `jacobiResolvent_zero_ne_leading_counterexample`).

### 2. Section 5.1 & Section 5.3 Resolvent Formulas

- **Source text**: Specializing Corollary 4.7, Section 5.1 writes
  $$G_{M_3}(t) := \langle \rho_0, (I - t J_{M_3})^{-1} \rho_0 \rangle = \frac{D_1(t)}{D_2(t)} = \frac{1 - \frac{3}{4}t^2}{1 - \frac{15}{4}t^2},$$
  and Section 5.3 writes $G_{\mathrm{PG}(r-1,q)}(t) = D^{(r,q)}_{r-1}(t)/D^{(r,q)}_r(t)$, where $D^{(r,q)}_k(t)$ is the leading $(k+1) \times (k+1)$ principal minor determinant.
- **Note**: For $\mathrm{PG}(r-1,q)$ with $r \ge 2$ and $q > 1$, the Jacobi coefficients $\beta_k = \frac{q^k}{2}\sqrt{[k+1]_q [r-k]_q}$ are non-palindromic ($\beta_0 \neq \beta_{r-1}$); in particular on $M_3 \cong \mathrm{PG}(1,2)$, $\beta_0 = \sqrt{3}/2 \neq \sqrt{3} = \beta_1$. Hence the leading-minor ratio gives the $(r,r)$-entry of $(I - tJ)^{-1}$ rather than the $(0,0)$-vacuum resolvent. On $M_3$, Cramer's rule gives $G_{M_3}(t) = (1 - 3t^2)/(1 - \frac{15}{4}t^2)$.
- **Compiling counterexamples & repair (`Papers/arxiv_2603_24949/ModularM3.lean`, `Papers/arxiv_2603_24949/ProjectiveGeometry.lean`)**:
  - On $M_3 = \mathrm{ModularM}\,(\mathrm{Fin}\,3)$: `m3_resolvent_zero_jacobiMatrix`, `m3_resolvent_zero_radialCompression`, and `m3_resolvent_zero_hamiltonian` prove the repaired $(0,0)$-resolvent $(1 - 3t^2)/(1 - \frac{15}{4}t^2)$ (since `radialSubspace` is invariant under `hamiltonian`); `m3_resolvent_top_jacobiMatrix`, `m3_resolvent_top_radialCompression`, and `m3_resolvent_top_hamiltonian` prove that $(1 - \frac{3}{4}t^2)/(1 - \frac{15}{4}t^2)$ is the $(2,2)$-resolvent; and `modularM3_resolvent_erratum_counterexample` establishes at $t = 1/2$ that $D_2(1/2) = 1/16 \neq 0$, the convergent Neumann series and $(0,0)$-resolvent both equal $4$, and $D_1(1/2)/D_2(1/2) = 13 \neq 4$.
  - On $\mathrm{PG}(r-1, q) = \mathrm{Submodule}\,F_q\,(\mathrm{Fin}\,r \to F_q)$: `jacobiResolvent_zero_projGeom` and `inner_radialVec_zero_inverse_radialCompression_projGeom` formalize the repaired trailing-minor $(0,0)$-resolvent, `jacobiResolvent_last_projGeom` identifies $D^{(r,q)}_{r-1}(t)/D^{(r,q)}_r(t)$ as the $(r,r)$-resolvent, and `projGeom_zmod2_fin2_resolvent_counterexample` proves $4 \neq 13$ at $t = 1/2$ on $\mathrm{PG}(1,2)$.

### 3. Remark 5.7: Affine Geometry $\mathrm{AG}(r, q)$ at $k = 0$

- **Source text**: Remark 5.7 considers the lattice $L = \mathrm{AG}(r, q)$ of affine subspaces of $\mathbb{F}_q^r$ with a bottom element adjoined, and states the radial coefficients
  $$\beta_k = \frac{(q-1)q^{k-1}}{2}\sqrt{q [k]_q [r-k+1]_q} = \frac{1}{2}(q-1)q^{k-\frac{1}{2}}\sqrt{[k]_q [r-k+1]_q}.$$
- **Note**: With a bottom element $\bot = \emptyset$ adjoined, the $0$-flats (points) lie at rank $1$ ($n_1 = q^r$), the $k$-flats lie at rank $k + 1$ ($0 \le k \le r$), and the lattice has rank $r + 1$ (`latticeRank_affineSubspace`), giving $r + 1$ Jacobi coefficients $\beta_0, \dots, \beta_r$. The displayed formula holds for the nonempty-flat transitions $1 \le k \le r$, whereas at $k = 0$ (the transition from $\bot$ to the $q^r$ points) the factor $[0]_q = 0$ makes the displayed expression equal $0$, while the true coefficient is $\beta_0 = \frac{1}{2}\sqrt{q^r} > 0$.
- **Compiling counterexample & repair (`Papers/arxiv_2603_24949/ProjectiveGeometry.lean`)**:
  - `jacobiBeta_affineGeom_zero` proves $\beta_0 = \frac{1}{2}\sqrt{q^r}$ for all $r \ge 0$ and finite fields $F_q$.
  - `jacobiBeta_affineGeom` and `jacobiBeta_affineGeom_rpow` prove both forms of the displayed formula for $1 \le k \le r$.
  - `affineGeom_zmod2_fin1_beta_zero_counterexample` proves on $\mathrm{AG}(1, 2) = \mathrm{AffineSubspace}\,(\mathrm{ZMod}\,2)\,(\mathrm{Fin}\,1 \to \mathrm{ZMod}\,2)$ (finite, atomistic, upper modular, of rank $2 > 0$) that $\beta_0 = \frac{1}{2}\sqrt{2} \neq 0$, whereas the Remark 5.7 expression evaluates to $0$ at $k = 0$.

## Source & Attribution

- **Title**: *An operator-theory construction on geometric lattices*
- **Author(s)**: Thomas Sinclair
- **Copyright**: Copyright © 2026 Thomas Sinclair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24949 (`arXiv:2603.24949v2`); arXiv math.CO, math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All formalizable definitions, lemmas, propositions, theorems, corollaries, examples, and mathematical remarks in Sections 2–6 of `arXiv:2603.24949v2` are formalized completely with zero `sorry`s. Section 7 contains three open concluding questions rather than theorem statements.
- **Source discrepancies & repairs**: Three statement discrepancies identified during formalization (the leading-vs-trailing minor index in Corollary 4.7 and its specializations in Sections 5.1 and 5.3, and the $k = 0$ boundary case of Remark 5.7 on $\mathrm{AG}(r, q)$) are documented with compiling genuine-carrier counterexamples and amended theorems in `## Formalization Notes`.
- **Namespace isolation**: All paper-local definitions, theorems, and scoped instances live inside `namespace Papers.arxiv_2603_24949`.

## Section-to-Module Map

| Source section | Module | Main mathematical content |
|:--- |:--- |:--- |
| Umbrella export | [Papers/arxiv_2603_24949.lean](Papers/arxiv_2603_24949/) | Re-exports all six modules under `Papers.arxiv_2603_24949` |
| Sections 2–3 | [Papers/arxiv_2603_24949/DiamondProduct.lean](Papers/arxiv_2603_24949/DiamondProduct.lean) | Rank grading (`rk`, `latticeRank`, `rk_covBy`), diamond product `diamondProd` on `EuclideanSpace ℝ L`, associativity on distributive and modular lattices (Proposition 2.5), squarefree ideal isomorphism on $\mathrm{B}_n$ (Example 2.4), $M_3$ table, nonassociativity on $U_{3,4}$ (`UniformMatroid34`, Remark 2.6), creation operators `creationOp`, symmetric Hamiltonian `hamiltonian`, orthogonal rank decomposition $V_k$, parity vanishing `vacuum_odd_moment_eq_zero` |
| Section 4 | [Papers/arxiv_2603_24949/RadialJacobi.lean](Papers/arxiv_2603_24949/RadialJacobi.lean) | Layer counts `layerCard`, orthonormal radial vectors `radialVec`, radial compression `radialCompression`, Jacobi coefficients `jacobiBeta` and cover-sum formula `jacobiBeta_eq_sum_covBy`, continuant recurrence `jacobiDetPoly_succ` / `jacobiDetEval_succ`, repaired trailing-minor $(0,0)$-resolvent `jacobiResolvent_zero_eq_trailing_div_det` and Neumann series `hasSum_jacobiResolvent_zero`, rank-transitive automorphism invariance `radialSubspace_invariant_of_rank_transitive`, moment reduction `vacuum_pow_moment_eq_jacobi_of_invariant` |
| Section 5.1 & Remark 4.8 | [Papers/arxiv_2603_24949/ModularM3.lean](Papers/arxiv_2603_24949/ModularM3.lean) | Combinatorics, invariance, Jacobi coefficients $\beta_0 = \sqrt{3}/2$, $\beta_1 = \sqrt{3}$, and matrix `m3ExplicitJacobiMatrix` on $M_3$; repaired $(0,0)$-resolvent $(1-3t^2)/(1-\frac{15}{4}t^2)$ vs $(2,2)$-resolvent, $t = 1/2$ counterexample `modularM3_resolvent_erratum_counterexample`; non-invariance witness `not_radialSubspace_invariant_boolProdModularM3` on $\mathrm{B}_1 \times M_3$ |
| Section 5.2 | [Papers/arxiv_2603_24949/BooleanLattice.lean](Papers/arxiv_2603_24949/BooleanLattice.lean) | Boolean lattice `Finset (Fin n)`, centered Krawtchouk coefficients `jacobiBeta_finset`, palindromic symmetry `jacobiBeta_finset_symm`, $\mathrm{B}_1/\mathrm{B}_2/\mathrm{B}_3$ evaluations, continuant recurrence, leading-minor $(0,0)$-resolvent `boolean_resolvent_eq_leading_div_det`, Walsh–Hadamard eigenbasis `walshBasis`, binomial moments, and spectral-sum resolvent `boolean_resolvent_eq_spectral_sum` |
| Section 5.3 & Remark 5.7 | [Papers/arxiv_2603_24949/ProjectiveGeometry.lean](Papers/arxiv_2603_24949/ProjectiveGeometry.lean) | $q$-numbers `qNumber`, projective geometry $\mathrm{PG}(r-1, q) = \mathrm{Submodule}\,F_q\,(\mathrm{Fin}\,r \to F_q)$, $q$-Hahn-type coefficients `jacobiBeta_projGeom`, $\mathrm{GL}_r(\mathbb{F}_q)$ radial invariance, continuant recurrence, repaired resolvent and $\mathrm{PG}(1,2)$ counterexample `projGeom_zmod2_fin2_resolvent_counterexample`; affine geometry $\mathrm{AG}(r, q)$ rank, layer counts $M_k(r,q)$, $\beta_0 = \frac{1}{2}\sqrt{q^r}$, $1 \le k \le r$ formulas, and $\mathrm{AG}(1,2)$ counterexample |
| Section 6 | [Papers/arxiv_2603_24949/ProductLattice.lean](Papers/arxiv_2603_24949/ProductLattice.lean) | Product geometric lattice instances, rank additivity `rk_prod`, tensor isometry `prodTensorIso`, Kronecker sum `hamiltonian_prod_kroneckerSum`, shuffle formula `shuffle_formula`, compactly supported vacuum spectral measure `vacuumSpectralMeasure`, Weierstrass uniqueness `eq_vacuumSpectralMeasure_of_moments`, convolution theorem `latticeVacuumMeasure_prod_eq_conv`, and $\mathrm{B}_1$ / $\mathrm{B}_1 \times \mathrm{B}_1$ benchmarks |

## Verification

Built and checked under Lean `v4.36.0` for `Papers.arxiv_2603_24949` with zero warnings, zero `sorry`s, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
