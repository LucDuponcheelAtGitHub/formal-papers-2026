# Formalization of `arXiv:2607.24295v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Camille Garnier, Julien Lavauzelle, Jade Nardi, and Ilaria Zappatore, *"New perspectives for code locality in the rank metric"* (`arXiv:2607.24295v1`, `paper.tex`), inside `namespace Papers.arxiv_2607_24295`.

## Formalization Notes

- **Paper**: Camille Garnier, Julien Lavauzelle, Jade Nardi, Ilaria Zappatore, *"New perspectives for code locality in the rank metric"*, `arXiv:2607.24295v1` (`paper.tex`).

All counterexamples below satisfy the standing assumptions of `arXiv:2607.24295v1` (finite fields, positive dimensions $m, n \ge 1$, standard orthonormal bilinear forms, and nonzero nondegenerate codes with $\mathrm{rowsupp}(\mathcal{C}) = U$ and $\mathrm{colsupp}(\mathcal{C}) = V$) and are formally verified in `Papers/arxiv-2607.24295/Errata.lean` under standard Lean axioms.

---

### 1. Full-Space Boundary ($d_R(\mathcal{C}) = 1$) in MRD Locality Corollaries (Subsections 4.5 & 4.6)

- **Source location**: `paper.tex:1168-1170` (Corollary 4.23 in Subsection 4.5) and `paper.tex:1275-1278` (Corollary 4.33 in Subsection 4.6; note also the ambient-space typo $S \subseteq \mathbb{F}_{q^m}^n$ for $S \subseteq \mathbb{F}_q^n$ in `paper.tex:1272`, Corollary 4.32).
- **Mathematical observation**: When $d_R(\mathcal{C}) = 1$, the full space $\mathcal{C} = \mathrm{Hom}(U, V)$ (dimension $k = m n$, so $k / m = n$) — respectively $\mathcal{C} = \mathbb{F}_{q^m}^n$ (dimension $k = n$ over $\mathbb{F}_{q^m}$) — is nondegenerate and Maximum Rank Distance (MRD), since $m n = \max(m, n)(\min(m, n) - 1 + 1)$ and $n = n - 1 + 1$. However, for any nonzero $u \in U$ and any subspace $S \le U$ with $u \notin S$, we have $\dim S < n$ and $\dim \pi_S(\mathrm{Hom}(U, V)) = m \dim S < m (\dim S + 1) = \dim \pi_{S \oplus \langle u \rangle}(\mathrm{Hom}(U, V))$, so $u$ admits no helper space of any dimension in $\mathrm{Hom}(U, V)$ (and similarly in $\mathbb{F}_{q^m}^n$). Note that Subsection 6.1 (`paper.tex:1523`) explicitly includes the strict inequality $k < n$ when applying Corollary 4.33 to Gabidulin codes.
- **Formal counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2607_24295.counterexample_cor_mrd_locality_top`: $\mathcal{C} = \top \subseteq \mathrm{Hom}(\mathbb{F}_2^2, \mathbb{F}_2^2)$ ($m = n = 2$, $k = 4$, $k / m = 2$) is nondegenerate and MRD, yet not $2$-rank locally recoverable.
  - `Papers.arxiv_2607_24295.counterexample_cor_vec_mrd_locality_top`: $\mathcal{C} = \top \subseteq \mathbb{F}_4^2$ ($n = k = 2$) is nondegenerate and MRD, yet not $2$-rank locally recoverable over $\mathbb{F}_2$.
- **Formalized refinement (`InformationSpacesAndMRD.lean`)**: The second clause — that every $(k/m)$-dimensional subspace $S \le U$ (resp. $k$-dimensional $S \le \mathbb{F}_q^n$) with $u \notin S$ is a helper space for $u$ — is proved unconditionally for all $k$ (vacuously at $k = m n$ resp. $k = n$), and the first clause ($r$-rank local recoverability with $r = k / m$ resp. $r = k$) is proved under $\mathcal{C} \neq \top$ (equivalently $k < m n$ resp. $k < n$, i.e., $d_R(\mathcal{C}) \ge 2$).

---

### 2. Left Block Multiplication and Locality $1$ in Example 4.16 (Subsection 4.3)

- **Source location**: `paper.tex:1003-1013` (Example 4.16).
- **Mathematical observation**: For $m, n \ge 1$ and $A \in \mathrm{GL}_m(\mathbb{F}_q)$, Example 4.16 states that $\mathcal{C}_A = \{ (M \mid A M) \mid M \in \mathbb{F}_q^{m \times n} \} \subseteq \mathbb{F}_q^{m \times 2n}$ has rank locality $1$ via the map $(C_1 \mid C_2) \mapsto (C_1 \mid A^{-1} C_2)$. Acting by $A^{-1}$ on only the right $m \times n$ block does not preserve matrix rank when $A$ is not a scalar multiple of $I_m$, and for $m \ge 3$, $n \ge 2$ the code $\mathcal{C}_A$ need not be $1$-rank locally recoverable.
- **Formal counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2607_24295.counterexample_ex_famille_not_rank_isometry`: over $\mathbb{F}_2$ with $m = 3, n = 2$ and cyclic permutation $A \in \mathrm{GL}_3(\mathbb{F}_2)$, exhibits $C_1, C_2 \in \mathbb{F}_2^{3 \times 2}$ with $\mathrm{rk}(C_1 \mid C_2) = 1$ and $\mathrm{rk}(C_1 \mid A^{-1} C_2) = 2$.
  - `Papers.arxiv_2607_24295.counterexample_ex_famille_localite_one`: for the same $A \in \mathrm{GL}_3(\mathbb{F}_2)$, proves that $\mathcal{C}_A \subseteq \mathbb{F}_2^{3 \times 4}$ is nondegenerate of dimension $6$, while $u = (1, 0, 0, 1)^\top \in \mathbb{F}_2^4$ does not have rank locality $1$ in $\mathcal{C}_A$.
- **Formalized refinement (`LocalityComparisonsAndHamming.lean`)**: Proves that $\mathcal{C}_A$ is $1$-rank locally recoverable whenever $n \le 1$ or $A^2 \in \langle I_m, A \rangle_{\mathbb{F}_q}$ (which covers all $m \le 2$ by Cayley–Hamilton as well as the optimal family $A^2 = \lambda I_m$ in Example 5.4, `paper.tex:1427-1439`).

---

### 3. Helper-Space Disjointness in Shortened Codes — Lemma 5.1 (Section 5)

- **Source location**: `paper.tex:1314-1335` (Lemma 5.1).
- **Mathematical observation**: Given an $r$-rank locally recoverable code $\mathcal{C} \subseteq \mathrm{Hom}(U, V)$ and a direct-sum decomposition $S \oplus S' = U$, the proof of Lemma 5.1 constructs $T = \mathrm{rowsupp}(\rho \circ \psi) \le S$ with $\dim T \le r$ and $\mathrm{rowsupp}(f_i \circ \psi) \le T$, and applies Proposition 4.10. Proposition 4.10 additionally requires $u \notin T$, which corresponds on the primal side to $u \notin W + S'$ for a helper space $W$ of $u$. Without $u \notin W + S'$, projections of helper vectors onto $S$ along $S'$ can be collinear with $u$, and $\mathrm{Short}(\mathcal{C}, S, S')$ can fail to be $r$-rank locally recoverable even when $\mathcal{C}$ is nondegenerate.
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_24295.counterexample_lemme_pour_singleton`: over $\mathbb{F}_3$ with $U = \mathbb{F}_3^3$, $V = \mathbb{F}_3^2$, the $2$-dimensional code $\mathcal{C} = \left\{ \begin{bmatrix} a & a & a \\ b & 0 & a \end{bmatrix} \;\middle|\; a, b \in \mathbb{F}_3 \right\}$ is nondegenerate and $1$-rank locally recoverable, $S = \langle e_1 \rangle$ and $S' = \langle e_2, e_3 \rangle$ satisfy $S \oplus S' = U$, and $\mathrm{Short}(\mathcal{C}, S, S')$ has dimension $1$ on the $1$-dimensional domain $S$, so it is not $1$-rank locally recoverable.
- **Formalized refinement (`SingletonBound.lean`)**: Proves `lemme_pour_singleton` under the sharp condition that every nonzero $u \in S$ admits a helper space $W$ in $\mathcal{C}$ of dimension at most $r$ with $u \notin W \sqcup S'$.

---

### 4. Singleton-Like Upper Bound for Homomorphism Rank LRCs — Theorem 5.2 (Section 5)

- **Source location**: `paper.tex:1338-1416` (Theorem 5.2).
- **Mathematical observation**: Theorem 5.2 relies on iterating Lemma 5.1 across $j_{\max} = \lceil k / (r m) \rceil - 1$ successive shortenings. Because a single coordinate-free rank LRC can recover many directions through asymmetric linear post-processing of overlapping helper spaces (as noted in `paper.tex:1077`), a nondegenerate $r$-rank LRC in $\mathrm{Hom}(U, V)$ can exceed $n - \lceil k/m \rceil + 2 - \lceil k/(rm) \rceil$ when helper spaces do not form uniform local subspaces or independent repair blocks.
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_24295.counterexample_thm_singleton_lrc`: over $\mathbb{F}_3$ with $U = \mathbb{F}_3^4$ ($n = 4$) and $V = \mathbb{F}_3^3$ ($m = 3$), the $7$-dimensional code
    $$\mathcal{C} = \left\{ \begin{bmatrix} a & a & a & a \\ b_1 & b_2 & b_3 & a \\ c_1 & c_2 & c_3 & a \end{bmatrix} \;\middle|\; a, b_i, c_i \in \mathbb{F}_3 \right\}$$
    is nondegenerate, has dimension $k = 7$ and minimum rank distance $d_R(\mathcal{C}) = 1$, and is $1$-rank locally recoverable, whereas $n - \lceil k/m \rceil + 2 - \lceil k/(rm) \rceil = 4 - \lceil 7/3 \rceil + 2 - \lceil 7/3 \rceil = 0 < 1$.
- **Formalized refinement (`SingletonBound.lean`)**: Proves the Singleton-like bound $d_R(\mathcal{C}) \le n - \lceil k/m \rceil + 2 - \lceil k/(rm) \rceil$ both under `HasUniformLocalSubspaces C r` (via subspace accumulation and domain shortening, which applies directly to all MRD codes, Example 5.4's optimal $\mathcal{C}_A$ with non-square $A^2 = \lambda I_m$, and Section 6's Tamo–Barg rank LRCs in Theorem 6.7) and under `HasIndependentRepairBlocks C r (⌈k/(rm)⌉₊ - 1)`. Note that Theorem 6.7 holds verbatim with zero extra hypotheses.

---

### 5. Singleton-Like Upper Bound for $\mathbb{F}_{q^m}$-Linear Vector Rank LRCs — Corollary 5.5 (Section 5)

- **Source location**: `paper.tex:1443-1451` (Corollary 5.5).
- **Mathematical observation**: Corollary 5.5 deduces $d_R(\mathcal{C}) \le n - k + 2 - \lceil k/r \rceil$ for $\mathbb{F}_{q^m}$-linear $r$-rank LRCs $\mathcal{C} \subseteq \mathbb{F}_{q^m}^n$ from Theorem 5.2 via $\Gamma(\mathcal{C})$. While for $r = 1$ every nonzero rank row-nondegenerate ($\mathcal{C} \neq \bot$) $\mathbb{F}_{q^m}$-linear $1$-rank LRC automatically satisfies uniform $2$-dimensional local subspace recovery (so Corollary 5.5 holds unconditionally at $r = 1$), for $r \ge 2$ asymmetric helper overlaps occur even for $\mathbb{F}_{q^m}$-linear nondegenerate codes.
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_24295.counterexample_cor_singleton_lrc_fqm`: for $\mathbb{F}_4 / \mathbb{F}_2$ ($\omega \in \mathbb{F}_4 \setminus \mathbb{F}_2$), the $\mathbb{F}_4$-linear code $\mathcal{C} = \{ (v_0, \omega v_0, v_1, v_2, v_3, v_4) \mid v \in \mathbb{F}_4^5 \} \subseteq \mathbb{F}_4^6$ ($n = 6, k = 5$) is nondegenerate in every $\mathbb{F}_2$-basis expansion, has $d_R(\mathcal{C}) = 1$, and is $2$-rank locally recoverable over $\mathbb{F}_2$, whereas $n - k + 2 - \lceil k/r \rceil = 6 - 5 + 2 - \lceil 5/2 \rceil = 0 < 1$.
- **Formalized refinement (`SingletonBound.lean`)**: Proves `cor_singleton_lrc_fqm` under `HasVecUniformLocalSubspaces F C r` for all $r \ge 1$, and proves `cor_singleton_lrc_fqm_one` unconditionally at $r = 1$ for every nonzero rank row-nondegenerate (`C ≠ ⊥`) $K$-linear $1$-rank LRC (`vec_row_nondegenerate_of_codeRowSupp_eq_top` bridges from nondegeneracy).

---

### 6. Monomial Condition for $L$-$q^{r+1}$-Partially Scattered Polynomials — Example 6.10 (Subsection 6.2)

- **Source location**: `paper.tex:1596` (within Example 6.10).
- **Mathematical observation**: When $(r + 1) \mid m$, `paper.tex:1596` states that a monomial $\tau^t$ ($1 \le t < m$ or general $t$) is $L$-$q^{r+1}$-partially scattered of index $0$ if and only if $t \mid r + 1$. Because evaluation of $\tau^t$ maps $y \mapsto y^{q^t}$, the ratio $y^{q^t - 1} = z^{q^t - 1}$ is invariant under $(y/z) \in \mathbb{F}_{q^{r+1}}$ precisely when $\gcd(q^t - 1, q^m - 1) = q^{\gcd(t, m)} - 1$ divides $q^{r+1} - 1$, which is equivalent to $\gcd(t, m) \mid r + 1$ rather than $t \mid r + 1$.
- **Formal counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2607_24295.counterexample_ex_desarguesian_monomial_partially_scattered`: over $\mathbb{F}_{2^4} / \mathbb{F}_2$ ($m = 4$, $r = 1$, $r + 1 = 2 \mid 4$), $\tau^3$ ($t = 3 < 4$) is $L$-$2^2$-partially scattered of index $0$ since $\gcd(3, 4) = 1 \mid 2$, even though $3 \nmid 2$.
- **Formalized refinement (`TamoBargConstruction.lean`)**: Proves the exact equivalence $\gcd(t, m) \mid r + 1$ in `isPartiallyScatteredZero_X_pow_iff`, together with the sufficient condition $t \mid r + 1$ (`isPartiallyScatteredZero_X_pow_of_dvd`) and the equivalence $t \mid r + 1$ when $t \mid m$ (`isPartiallyScatteredZero_X_pow_iff_of_dvd`), while `good_desarguesian_iff` classifies all good $q$-polynomials of $q$-degree $r + 1$ under $2(r + 1) \le m$ (`paper.tex:1584-1597`).

## Source & Attribution

- **Title**: *New perspectives for code locality in the rank metric*
- **Author(s)**: Camille Garnier, Julien Lavauzelle, Jade Nardi, Ilaria Zappatore
- **Copyright**: Copyright © 2026 Camille Garnier, Julien Lavauzelle, Jade Nardi, Ilaria Zappatore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24295 (`arXiv:2607.24295v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly on `LinearMap.BilinForm`, `LinearMap.BilinForm.IsPerfPair`, `LinearMap.BilinForm.IsSymm`, `LinearMap.BilinForm.orthogonal`, `Module.Basis.orthonormalBilinForm`, `Matrix.rank`, `LinearMap.toMatrix`, `LinearMap.trace`, `TauCeti.LinearCode`, `Submodule.euclideanDual`, `Set.hammingMinDist`, `TauCeti.HasLocality`, `Projectivization.IsSpread`, `FiniteField.frobeniusAlgHom`, `TauCeti.OreExtension`, `Polynomial.qLinearizedMap`, and `Submodule.subspacePolynomial`.
- **Statement refinements**: All sections, definitions, constructions, intermediate lemmas, theorems, corollaries, examples, and remarks of `arXiv:2607.24295v1` (`paper.tex:1-1627`) are formalized. Six minor statement discrepancies identified during formalization (1: the full-space MRD boundary `C ≠ ⊤` in the two MRD locality corollaries, 2: block matrix multiplication in Example 4.16, 3: helper-space disjointness `u ∉ W ⊔ S'` in Lemma 5.1, 4–5: asymmetric helper overlaps in the general Singleton-like LRC bounds for homomorphism and `r ≥ 2` vector codes, and 6: the `gcd(t, m) ∣ r + 1` monomial condition in Example 6.10) are proved in sharp amended form and witnessed by explicit finite-field counterexamples in `Errata.lean` and `## Formalization Notes`. Theorem 6.7 (`thm_TB`) and the Desarguesian Tamo–Barg code construction (`ex_desarguesian_tamoBarg`) hold and are proved unconditionally under the paper's hypotheses.

## Module Map

- `Papers/arxiv-2607.24295.lean`: Root export module importing all submodules below.
- `Papers/arxiv-2607.24295/Defs.lean`: Core definitions for bilinear adjoints (`homAdjoint`, `orthCompl`), rank-metric codes in homomorphism, matrix, and vector forms (`RankMetricCode`, `dualRankCode`, `vecCodeToMatrixCode`), supports (`colSupp`, `rowSupp`), and rank puncturing and shortening (`rankPuncture`, `subspacePuncture`, `rankShorten`, `subspaceShorten`).
- `Papers/arxiv-2607.24295/LocalityDefs.lean`: Helper spaces, coordinate-free and matrix rank locality (`IsHelperSpace`, `HasRankLocality`, `IsRankLRC`, `HasMatrixRankLocality`, `IsMatrixRankLRC`), Kadhe column locality (`IsKadheColumnLRC`), code combinations, vector rank locality (`IsVecRankLRC`), information spaces (`IsInformationSpace`), MRD predicates (`IsMRDCode`, `IsVecMRDCode`), and Singleton-like LRC bounds (`rankSingletonLRCBound`).
- `Papers/arxiv-2607.24295/Preliminaries.lean`: Section 2 — properties of adjoints (`ker_homAdjoint`, `range_homAdjoint`, `rankWeight_homAdjoint`, `toMatrix_homAdjoint`), rank isometries, trace duality (`homBilinForm_eq_trace_mul_transpose`, `map_toMatrix_dualRankCode`), Ravagnani trace duality for vector codes (`prop_vec_to_mat`, `vecCodeToMatrixCode_euclideanDual`), and support bounds (`colSupp_comp_le`, `rowSupp_comp_le`).
- `Papers/arxiv-2607.24295/PuncturingAndShortening.lean`: Section 3 — equivalences of coordinate-free puncturings and shortenings (`areLeftRightEquivalent_rankPuncture_subspacePuncture`), dimension and dual properties (`lem_prop_punct` (i)–(v), `prop_equiv_neri`, `prop_dual_short_punt`), and vector-to-matrix puncturing/shortening (`vecCodeToMatrixCode_vecMatrixPuncture`, `vecCodeToMatrixCode_vecMatrixShorten`).
- `Papers/arxiv-2607.24295/RankLocality.lean`: Subsections 4.1–4.2 — injective puncturing characterization (`hasRankLocality_iff_exists_injective_puncture`), `d_R ≥ 2` locality (`isRankLRC_of_minRankDist_ge_two`), matrix rank locality equivalence (`hasRankLocality_iff_hasMatrixRankLocality`), dual characterization via rank-one operators (`isHelperSpace_iff_exists_dual`, `hasMatrixRankLocality_iff_exists_matrixDualCode`), closure under subcodes and intersections, and Cartesian products / code pairings (`isRankLRC_codeDirectSum`, `isRankLRC_codeCopairing`).
- `Papers/arxiv-2607.24295/LocalityComparisonsAndHamming.lean`: Subsections 4.3–4.4 — left/right equivalence invariance of rank locality (`AreLeftRightEquivalent.isRankLRC_iff`), repaired block-matrix family `matrixCodeCA` (Example 4.16), separation examples comparing coordinate-free rank locality and Kadhe column locality (`kadheExCodeC`, `kadheExCodeC'`, `kadheExCodeD`), and diagonal lift of Hamming-metric LRCs (`hasLocality_iff_isKadheColumnLRC_diagRankCode`).
- `Papers/arxiv-2607.24295/InformationSpacesAndMRD.lean`: Subsections 4.5–4.6 — information spaces and the coordinate-free Singleton bound (`thm_morphisme_Singleton`, `prop_infospace_dist`), MRD locality corollaries and lower bounds (`cor_mrd_locality`, `prop_mrd_not_isRankLRC_lt`), extension-field vector duality (`prop_equiv_mot_dual`), and vector Singleton/MRD locality results (`thm_vec_singleton_bound`, `cor_vec_info_space_mrd`, `cor_vec_localite_mrd`).
- `Papers/arxiv-2607.24295/SingletonBound.lean`: Section 5 — shortened code locality (`lemme_pour_singleton`), Singleton-like LRC bounds (`thm_singleton_lrc`, `thm_singleton_lrc_of_independent_blocks`), optimal family `homCodeCA` (`example_optimal_matrix_code_CA`), unconditional `r = 1` vector bound (`cor_singleton_lrc_fqm_one`), and MRD characterization at `r = dim C` (`isVecMRDCode_iff_optimal_of_locality_eq`).
- `Papers/arxiv-2607.24295/OreAndGabidulin.lean`: Subsection 6.1 — Ore polynomials (`OrePoly`, `qDeg`, `oreEvalEnd`), kernel dimension bound (`prop_kernel`), evaluation isomorphism (`oreSubmoduleLtEquivEnd`), `q`-polynomial codes (`lem_parameters_evaluation_q_pol`), and Gabidulin MRD codes (`gabidulinCode`, `isMRDCode_gabidulinCode`).
- `Papers/arxiv-2607.24295/GoodOrePolynomials.lean`: Subsection 6.1–6.2 — Gabidulin locality (`isRankLRC_gabidulinCode`), spread-partition disjointness, kernel and submodule structure of good Ore polynomials (`goodOrePolySubmodule`, `oreQuotByX`, `eval_oreQuotByX_eq_of_good`), vanishing of intermediate coefficients (`coeff_eq_zero_of_good_orePoly`), and local Gabidulin puncturing of Tamo–Barg codes (`tamoBargCode`, `rankPuncture_inclusion_tamoBargCode_eq_gabidulinCode`, `isRankLRC_tamoBargCode`).
- `Papers/arxiv-2607.24295/TamoBargConstruction.lean`: Subsection 6.2 — optimality of Tamo–Barg rank LRCs (`thm_TB`, `thm_TB_ker_and_distinct_eigenvalues`), Desarguesian spreads (`desarguesianSubspace`, `isSpread_desarguesian`), partially scattered polynomials (`isPartiallyScatteredZero_of_good_desarguesian`, `isPartiallyScatteredZero_X_pow_iff`), full classification of good Desarguesian `q`-polynomials (`good_desarguesian_iff`), concrete non-vacuity (`nonvacuity_thm_TB`), and direct-sum comparison (`rankPuncture_and_locality_of_base_eigenvalue`, `remark_directSum_not_isRankLRC`).
- `Papers/arxiv-2607.24295/Errata.lean`: Formal finite-field counterexamples under all standing assumptions for the six statement refinements.
- `## Formalization Notes`: Detailed mathematical record of the six source statement refinements and formal counterexamples.
