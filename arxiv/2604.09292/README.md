# Cross-Paradigm Models of Restricted Syndrome Decoding with Application to CROSS

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2604.09292v1`, exported via `Papers/arxiv_2604_09292.lean` inside
`namespace Papers.arxiv_2604_09292`.

## Formalization Notes

- **Title**: *Cross-Paradigm Models of Restricted Syndrome Decoding with Application to CROSS*
- **Authors**: Étienne Burle, Aleksei Udovenko
- **Source Version**: `arXiv:2604.09292v1` (PQCrypto 2026, DOI: `10.1007/978-3-032-22695-2_7`)

During the Lean 4 formalization of `arXiv:2604.09292v1`, two mathematical discrepancies in
intermediate statements were identified and resolved with machine-checked counterexamples and
adjusted formulations:

---

### 1. Section 3.2.1, Proposition 5 (Unlabeled, `main.tex:558–560`): Bi-Regular Permutations Alone Do Not Guarantee Systematic Form

#### Compiled Claim (`arXiv:2604.09292v1`, `main.tex:558–560`)
Let $\widetilde{\mathbf{H}} \in \mathbb{F}_q^{(2n-k)\times zn}$ be constructed as in Definition 5
(`def:regular`) from $\mathbf{H} \in \mathbb{F}_q^{(n-k)\times n}$ and distinct restriction values
$E = \{r_1, \dots, r_z\} \subseteq \mathbb{F}_q$. For any bi-regular permutation matrix
$\mathbf{P} \in \mathbb{F}_q^{zn\times zn}$ (Definition 6, `def:biregular`), $\widetilde{\mathbf{H}}\mathbf{P}$
can be put in systematic form $(\mathbf{I}_{2n-k} \mid \widetilde{\mathbf{H}}'')$ — equivalently, its
leading $(2n-k)\times(2n-k)$ submatrix $\widetilde{\mathbf{H}}_1$ inverted in the immediately
following Prange-style algorithm (`main.tex:563`) is nonsingular — using elementary row operations.

#### Analysis and Counterexample
By Definition 6 (`main.tex:551–555`), a bi-regular permutation reorders coordinates *within each*
length-$z$ block $(\mathbf{e}_1, \dots, \mathbf{e}_n)$ into
$(\mathbf{e}'_1, \dots, \mathbf{e}'_n, \mathbf{e}''_1, \dots, \mathbf{e}''_n, \mathbf{e}'''_1, \dots, \mathbf{e}'''_n)$,
selecting positions $p_1(i) \neq p_2(i)$ in block $i$, without permuting the $n$ blocks among
themselves. Subtracting the first $n$ block-indicator columns from the next $n-k$ columns yields
the exact determinant factorization (`det_regularHLeftSubmatrix` in
`Papers/arxiv_2604_09292/RegularModeling.lean`):
\[
  \det(\widetilde{\mathbf{H}}_1)
  \;=\; \det(\mathbf{H}_{*,\,1..n-k}) \cdot \prod_{j=1}^{n-k} \bigl(r_{p_2(j)} - r_{p_1(j)}\bigr).
\]
Since $r_{p_2(j)} \neq r_{p_1(j)}$ for all $j$, $\widetilde{\mathbf{H}}_1$ is invertible **if and
only if** the leading $(n-k)\times(n-k)$ submatrix $\mathbf{H}_{*,\,1..n-k}$ of $\mathbf{H}$ is
invertible (`isUnit_det_regularHLeftSubmatrix_iff`). Even when $\mathbf{H}$ has full row rank
$n-k$, all nonzero columns, and a unique restricted syndrome solution over a primitive-root
subgroup of an odd prime field, $\det(\mathbf{H}_{*,\,1..n-k})$ can vanish, making
$\det(\widetilde{\mathbf{H}}_1) = 0$ for *every* bi-regular permutation $\mathbf{P}$.

**Formalized counterexample** (`Papers/arxiv_2604_09292/RegularModeling.lean`): Over $\mathbb{F}_7$
(`ZMod 7`) with primitive $3$-rd root subgroup $E = \{1, 2, 4\}$ (`erratum1_isPrimitiveRoot_and_range`),
$n = 3$, $k = 1$, full-row-rank parity-check matrix
\[
  \mathbf{H} = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}
\]
with all columns nonzero (`erratum1_H_linearIndependent_row`, `erratum1_H_col_ne_zero`), and
syndrome $\mathbf{s} = (2, 1)^\top$ having unique restricted solution $\mathbf{e} = (1, 1, 1)^\top$
(`erratum1_unique_solution`), every bi-regular permutation $\mathbf{P}$ satisfies
$\det(\widetilde{\mathbf{H}}_1) = 0$ (`erratum1_det_eq_zero`), and no row matrix $\mathbf{Q}$ puts
the leading $5\times 5$ submatrix of $\widetilde{\mathbf{H}}\mathbf{P}$ into the identity matrix
(`erratum1_counterexample`).

#### Adjusted formulation (`Papers/arxiv_2604_09292/RegularModeling.lean`)
- `isUnit_det_regularHLeftSubmatrix_iff` and `systematicForm_of_isUnit_leftSubmatrix` establish the
  necessary and sufficient condition `IsUnit (H.submatrix id (Fin.castLE ...))` (which is always
  achievable on any full-row-rank $\mathbf{H}$ via a one-time block permutation from
  `exists_isUnit_submatrix_of_linearIndependent_row` in `PrelimReductions.lean`) under which every
  bi-regular permutation yields an invertible leading $(2n-k)\times(2n-k)$ block and row-reduces to
  systematic form.
- `linearIndependent_row_regularH` proves unconditionally that $\widetilde{\mathbf{H}}$ itself has
  full row rank $2n-k$ whenever $\mathbf{H}$ has linearly independent rows and $z \ge 2$.

---

### 2. Section 4.1, Proposition 8 (`prop:solBij`, `main.tex:750–767`): Non-Injectivity at $p = 2$

#### Compiled Claim (`arXiv:2604.09292v1`, `main.tex:750–767`)
Under the Section 4 standing assumption that $p$ is prime (`main.tex:679`) and that the regular
solution set $\widetilde{S}$ is nonempty, Proposition `prop:solBij` claims that
$\psi : \mathbf{u}^* \mapsto \mathbb{F}_p(\mathbf{y}^* - \mathbf{u}^*)$ is a bijection between the
closest-vector set $S^* \subseteq \mathcal{L}(\widetilde{\mathcal{C}})$ around $\mathbf{y}^*$ and
$\widetilde{S}$. In the injectivity proof (`main.tex:758–763`), from
$\mathbf{y}^* - \mathbf{u}_1^* = \mathbf{y}^* - \mathbf{u}_2^* + p\mathbf{k}$ with
$\mathbf{k} \in \mathbb{Z}^{zn} \setminus \{\mathbf{0}\}$, line `760` writes
$\|\mathbf{y}^* - \mathbf{u}_1^*\| \ge \|\mathbf{y}^* - \mathbf{u}_2^*\| + p\|\mathbf{k}\|$
rather than the reverse triangle inequality
$\|\mathbf{y}^* - \mathbf{u}_1^*\| \ge \bigl|p\|\mathbf{k}\| - \|\mathbf{y}^* - \mathbf{u}_2^*\|\bigr|$.

#### Analysis and Counterexample
When $p = 2$ and $\widetilde{\mathbf{e}} \in \widetilde{S}$ is a light-regular $\{0, 1\}$-vector of
Hamming weight $n$ with integer lift $\mathbf{e}^* = \mathbb{Z}(\widetilde{\mathbf{e}}) \in \{0, 1\}^{zn}$,
flipping the sign of the single nonzero entry $+1 \mapsto -1$ on any subset of the $n$ blocks shifts
$\mathbf{y}^* - \mathbf{e}^*$ by a vector in $2\mathbb{Z}^{zn} \subseteq \mathcal{L}(\widetilde{\mathcal{C}})$
while keeping Euclidean distance to $\mathbf{y}^*$ equal to $\sqrt{n}$ and preserving the modulo-$2$
image $\widetilde{\mathbf{e}}$. In particular, for $n \ge 1$, both
$\mathbf{u}_1^* = \mathbf{y}^* - \mathbf{e}^*$ and $\mathbf{u}_2^* = \mathbf{y}^* + \mathbf{e}^*$
lie in $S^*$, are distinct ($\mathbf{u}_2^* - \mathbf{u}_1^* = 2\mathbf{e}^* \neq \mathbf{0}$), and
satisfy $\psi(\mathbf{u}_1^*) = \psi(\mathbf{u}_2^*) = \widetilde{\mathbf{e}}$; more generally,
every $\widetilde{\mathbf{e}} \in \widetilde{S}$ has at least $2^n$ distinct preimages in $S^*$
(`sub_signedRegularLift_mem_cvpSolutions_and_map_eq`, `signedRegularLift_injective`,
`cvpToRegMap_not_injOn_of_prime_two` in `Papers/arxiv_2604_09292/CVPReduction.lean`).

**Formalized counterexample** (`Papers/arxiv_2604_09292/CVPReduction.lean`): Over $\mathbb{F}_2$
(`ZMod 2`) with $n = 2, k = 1, z = 2$, full-row-rank parity-check matrix
$\mathbf{H} = \begin{pmatrix} 1 & 1 \end{pmatrix}$ with nonzero columns
(`erratum2_H_linearIndependent_and_col_ne_zero`), $E = \{0, 1\}$, and $\mathbf{s} = (1)$, the
restricted and regular solution sets are nonempty (`erratum2_instance_valid`), and $\psi$ is not a
bijection from $S^*$ to $\widetilde{S}$ for any syndrome preimage $\widetilde{\mathbf{y}}$
(`erratum2_not_bijOn`).

#### Adjusted formulation (`Papers/arxiv_2604_09292/CVPReduction.lean`)
- **Bijection for all odd primes $p \neq 2$**: For every prime $p \neq 2$ (hence $p \ge 3$,
  including CROSS's $p = 127$), any nonzero integer coordinate shift by a multiple of $p$ on a
  $\{0, 1\}$-vector yields an entry of magnitude at least $p - 1 \ge 2$, forcing squared Euclidean
  norm strictly above $n$. Thus $\psi|_{S^*} : S^* \to \widetilde{S}$ is an exact bijection
  (`sub_eq_liftZModReal_cvpToRegMap_of_ne_two`, `cvpToRegMap_bijOn_cvpSolutions`, `cvpRegEquiv`,
  and `cvpResSDEquiv`).
- **Surjectivity and Theorem 2 (`st:ressd-to-cvp`) for all primes $p$**: Lemmas 2–4
  (`lem:EuclToHamm`, `lem:HammToEucl`, `lem:closestNorm`) and surjectivity
  $\psi(S^*) = \widetilde{S}$ (`cvpToRegMap_mapsTo_cvpSolutions`,
  `cvpToRegMap_surjOn_cvpSolutions`) hold for **all** primes $p$, including $p = 2$. Consequently,
  converting any CVP solver output via $\varphi^{-1} \circ \psi$ (`cvpToResSolver`) achieves the
  stated Theorem 2 success probability $\rho$ over every prime field $\mathbb{F}_p$
  (`cvpToRes_mapSolver_le_successProb`, `cvpToResSolver_successProb_eq`).

## Source & Attribution

- **Title**: *Cross-Paradigm Models of Restricted Syndrome Decoding with Application to CROSS*
- **Author(s)**: Étienne Burle, Aleksei Udovenko
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.09292 (`arXiv:2604.09292v1`); DOI: https://doi.org/10.1007/978-3-032-22695-2_7; PQCrypto 2026
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes all compiled mathematical definitions, constructions,
  lemmas, propositions, theorems, corollaries, exact probabilistic/combinatorial formulas, and
  CROSS-R-SDP algebraic parameter identities in `main.tex`
  (`arXiv:2604.09292v1`, Sections 2–5 and Appendix A).
- **Empirical / heuristic boundary**: Concrete bit-security benchmark sweeps and runtime tables
  under the Gaussian Heuristic (GH) and Geometric Series Assumption (GSA) (Tables 1–4 and 6,
  together with the sampled `Avg.`/`Max.` benchmark columns of Table 5) are numerical evaluations
  rather than mathematical theorems; their exact mathematical ingredients (code-lattice covolume
  $p^{n-k}$ and $p^{n-k-1}$, Euclidean ball volume, GH pure-CVP radius threshold equivalence, GSA
  root-Hermite identities, exact CROSS affine diameters in Table 5 (`tab:cross-ad`), and
  enumeration GSO projection bounds) are formalized.

## Module Map

| Module | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_09292/Defs.lean` | Sec. 2, Sec. 4 | Restricted and regular syndrome decoding (`resSDSolutions`, `regSDSolutions`, `IsRegular`, `IsLightRegular`), Euclidean lattice problems (`rowLattice`, `latticeVolume`, `svpSolutions`, `listSVPSolutions`, `cvpSolutions`, `listCVPSolutions`), modular integer lifts/projections (`liftZMod`, `liftZModReal`, `projZMod`), and randomized solver success-probability lifting (`solverSuccessProb`, `mapSolver`). |
| `Papers/arxiv_2604_09292/PrelimReductions.lean` | Sec. 2.1 | Generator/parity-check duality on `TauCeti.LinearCode`, invertible affine coordinate transformations (`affineShiftEquiv`, `affineShift_prob_preserve`), multiplicative randomization over primitive-root subgroups (`multRandEquiv`, `multRand_prob_preserve`, `map_uniformOfFinset_mul_eq`), multiplicative truncation (`multTrunc_prob_recover`, `hypergeom_coord_trunc_prob`), and information-set enumeration (`systematicResSDEquiv`, `invertibleSubmatrixResSDEquiv`). |
| `Papers/arxiv_2604_09292/RegularModeling.lean` | Sec. 3.1–3.2.1 | Column-expanded parity-check construction (`expandMatrix`, `regularH`, `regularS`), exact bijection and solver lifting between `ResSD` and `RegSD` (`resRegEquiv`, `resReg_liftSolver_successProb`), within-block linear dependence criterion (`nonempty_block_linearDep_iff`), bi-regular permutations (`BiregularPerm`, `det_regularHLeftSubmatrix`), and the Section 3.2.1 systematic-form counterexample and sharp characterization (`erratum1_counterexample`, `isUnit_det_regularHLeftSubmatrix_iff`, `systematicForm_of_isUnit_leftSubmatrix`). |
| `Papers/arxiv_2604_09292/RegularISD.lean` | Sec. 3.2.2–3.2.4 | Regular Prange ISD recovery and exact success probability $2^{-k}(2/z)^n$ (`prangeRecoverVec`, `IsPrangeGoodPerm`, `prange_good_perm_prob`, `prange_iter_gt_resSD_iter`), regular enumeration-based ISD candidate sets, expected merged list size, recovery, hypergeometric tail bounds $\ge 1/2$, and cost-ratio cancellation (`enumCandidateFinset`, `enum_expected_merged_list_card`, `enum_prob_ge_half`, `enum_complexity_ratio_eq`). |
| `Papers/arxiv_2604_09292/CodeLattice.lean` | Sec. 2.2, Sec. 4.0 | Euclidean closed-ball volume (`volume_real_closedBall_euclidean`), finiteness/existence of `List-CVP`, `List-SVP`, `CVP`, and `SVP` solutions (`finite_listCVPSolutions`, `nonempty_cvpSolutions`, `nonempty_svpSolutions_of_exists_ne_zero`), Construction-A code lattice (`codeLattice`), quotient equivalence $(\mathcal{L}(\mathcal{C})/p\mathbb{Z}^n) \simeq \mathcal{C}$ (`codeLatticeReducedEquiv`), and covolume $\mathrm{covol}(\mathcal{L}(\mathcal{C})) = p^{n-k}$ (`covolume_codeLattice`, `covolume_codeLattice_checkedBy`). |
| `Papers/arxiv_2604_09292/CVPReduction.lean` | Sec. 4.1–4.2 | Exact reduction from `ResSD` to `CVP` on $\mathcal{L}(\widetilde{\mathcal{C}}) \subseteq \mathbb{R}^{zn}$ (`regularCVPLattice`, `cvpToRegMap_mem_regSDSolutions_of_norm_le`, `hammToEucl`, `cvpClosestDist_regularCVPLattice_eq_sqrt`, `cvpToRegMap_surjOn_cvpSolutions`, `cvpToRegMap_bijOn_cvpSolutions` for $p \neq 2$, `erratum2_not_bijOn` at $p = 2$, and `cvpToResSolver_successProb_eq` for all primes $p$), plus Hybrid-BatchCVP block guessing (`batchGuessResSDEquiv`, `batchCVP_solution_iff`, `batchGuessBlocks_le_of_le_seventeen`). |
| `Papers/arxiv_2604_09292/DirectListCVP.lean` | Sec. 5.1–5.4 | Affine diameter $D_E$ (`affineDiameter`, `exists_affineShift_eq_affineDiameter`), direct `List-CVP` lattice reduction and linear-time candidate filtering (`directCVPLattice`, `exists_direct_listCVP_embedding`, `planted_listCVP_prob_eq_errorBallProb`, `multRand_listCVP_recover_prob_ge_errorBallProb`), deterministic affine-diameter `List-CVP` reduction and pure-`CVP` threshold (`affineDiameter_listCVP_reduction`, `cvpSolutions_eq_singleton_directCVPEmbed_of_lt_half`, `gh_pure_cvp_radius_lt_iff`), and unique minimization of expected squared Euclidean distance at the mean (`integral_sq_dist_min_at_restrictionMean`, `isMinOn_integral_sq_dist_iff_eq_restrictionMean`). |
| `Papers/arxiv_2604_09292/DirectListSVP.lean` | Sec. 5.1, 5.5–5.6, App. A | Direct `List-SVP` lattice reduction of covolume $p^{n-k-1}$ for all syndromes (`directSVPLattice`, `exists_direct_listSVP_embedding`, `multRand_listSVP_recover_prob_ge_errorBallProb`, `directSVPEmbed_mem_svpSolutions`), LLL/BKZ/HKZ basis properties, GSA root-Hermite identities, and orthogonal projection bounds (`isLovaszReduced_one_sub_iff`, `IsBKZReduced`, `IsHKZReduced.first_mem_svpSolutions`, `gsoOrthogonalProj_mem_projected_ball_of_mem_listCVPSolutions`), exact CROSS-R-SDP affine diameters $2^{z'-1}-1$ in Table 5 (`affineDiameter_crossTruncSet`), and joint non-vacuity of all main reductions on a concrete $\mathbb{F}_{127}$ instance (`crossWitness_joint_satisfiability`). |
