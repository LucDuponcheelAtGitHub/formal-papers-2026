# The Sharp Asymptotic Density of Zero-Sum-Free Spherical Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.05099v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture
hypotheses.

## Source & Attribution

- **Title**: *The sharp asymptotic density of zero-sum-free spherical sets*
- **Author(s)**: Hong-Jun Ge, Zixiang Xu
- **Copyright**: Copyright © 2026 Hong-Jun Ge, Zixiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05099 (`arXiv:2607.05099v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, claim, lemma, theorem, and Appendix A finite coordinate verification in the
compiled source `v2v2.tex` (`arXiv:2607.05099v2`) is proved in full
under standard Lean axioms inside `namespace Papers.arxiv_2607_05099`:

1. **Zero-sum-free spherical sets, extremal density $m_d$, and hemisphere lower bound (Section 1)**:
   - Zero-sum-free subsets `IsZeroSumFreeSphere` of the unit sphere
     `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, centered regular triangle characterization
     `x + y + z = 0 ↔ ⟪x, y⟫ = -1/2 ∧ ⟪y, z⟫ = -1/2 ∧ ⟪z, x⟫ = -1/2`
     (`add_eq_zero_iff_inner_eq_neg_one_half`), extremal density `maxZeroSumFreeSphereDensity d`
     ($m_d$) with respect to normalized surface measure `TauCeti.Probability.uniformSphereMeasure`,
     and the open-hemisphere lower bound $m_d \ge 1 / 2$ for $d \ge 2$
     (`one_half_le_maxZeroSumFreeSphereDensity`).
2. **Asymptotic upper bound and $1/2 + O(1/d)$ convergence (Sections 1–2)**:
   - Brown–Harary directed Mantel theorem $e(D) \le \lfloor n^2 / 2 \rfloor$
     (`Digraph.IsLoopless.arcCount_le_floor_sq_div_two_of_isDirectedTriangleFree` in
     `PaperLib/Combinatorics/Digraph/DirectedMantel.lean` and `Fin n` specializations in
     `AsymptoticBound.lean`).
   - Normalized $A_{q-1}$ root configuration $\mathcal{V}_q$ (`rootConfigA`, `sphereRootConfigA`) on
     the zero-sum hyperplane $H_q$ (`zeroSumHyperplane`), algebraic balance correspondence between
     zero-sum triples and directed triangles (`exists_zeroSum_rootVecA_iff_exists_isCyclicTriangle`,
     `exists_zeroSum_sphereRootVecA_iff_exists_isCyclicTriangle`), rotation digraph $D_R$
     (`rotationArcDigraph`), Haar rotation averaging over $\mathrm{SO}(d)$
     (`PaperLib/Geometry/Sphere/RotationAveraging.lean`), Theorem 1.1
     $\sigma_{d-1}(A) \le \lfloor (d+1)^2 / 2 \rfloor / (d(d+1))$
     (`uniformSphereMeasure_real_le_floor_of_isZeroSumFreeSphere`,
     `maxZeroSumFreeSphereDensity_le`), quantitative rate $m_d - 1/2 = O(1/d)$
     (`isBigO_maxZeroSumFreeSphereDensity_sub_one_half`), and $\lim_{d \to \infty} m_d = 1/2$
     (`tendsto_maxZeroSumFreeSphereDensity`).
3. **Finite averaging, dimensional monotonicity, and $H_4$ stability for $d \in \{4, 5\}$
   (Section 3 & Appendix A)**:
   - Katona finite-configuration averaging $\sigma_{d-1}(A) \le M / |F|$ (`\label{lem:finite-averaging}`,
     `uniformSphereMeasure_real_le_of_finite_zeroSumFree`) and Grassmannian/slice monotonicity
     $m_d \le m_r$ for $1 \le r \le d$ (`\label{lem:monotonicity}`,
     `maxZeroSumFreeSphereDensity_anti`, `maxZeroSumFreeSphereDensity_le_of_le`).
   - Explicit $120$-point normalized $H_4$ root system $\Phi = \Phi_1 \cup \Phi_2 \cup \Phi_3
     \subseteq \mathbb{S}^3$ (`h4Roots`, `ncard_h4Roots`), $60$ antipodal lines $\mathcal{L}$
     (`h4Lines`, `ncard_h4Lines`), exact $\mathbb{Z}[\varphi]$ arithmetic (`ZPhi`), $60$-vertex
     line graph $\Gamma$ (`h4Graph`, `h4LineGraph`), orthogonal $W(H_4)/W(H_3)$ symmetries
     (`H4Symm`), line valencies `(1, 20, 15, 12, 12)` and $20$-regularity
     (`stratumCount_eq`, `h4Graph_isRegularOfDegree`, `h4LineGraph_isRegularOfDegree`), unique
     $A_2$-completion and $10$-pair neighborhood partition (`existsUnique_a2Completion`,
     `existsUnique_a2LineCompletion`, `a2NeighborPairs_card`), $5 \times 5$ transition matrix $P$
     (`transitionCount_eq`), walk powers $A_\Gamma^2, A_\Gamma^3, A_\Gamma^4$, and quartic
     polynomial $A_\Gamma(A_\Gamma - 5I)(A_\Gamma + 4I)(A_\Gamma - 20I) = 0$
     (`h4Graph_adjMatrix_minpoly`, `h4LineGraph_adjMatrix_minpoly`).
   - Full classification of all $60$ $A_4$-subsystems $\mathcal{C}$ (`a4SubsystemsFinset_card`,
     `ncard_a4Subsystems`, `ncard_a4LineSubsystems`), induced triangular graph $T(5)$
     (`isA4Subsystem_induce_iso_johnsonGraph`), complement Petersen graph and strong regularity
     `(10, 6, 3, 4)` (`isA4Subsystem_induce_compl_iso_petersen`,
     `isA4Subsystem_induce_isSRGWith`), degree $10$ (`card_a4Subsystems_mem_eq_ten`,
     `ncard_a4LineSubsystems_mem_eq_ten`), pair table `(10, 3, 2, 0, 0)`
     (`card_a4Subsystems_pair_eq`), and incidence matrix identity
     $B B^\top = (-A_\Gamma^3 + 25 A_\Gamma^2 + 80 A_\Gamma) / 36$
     (`a4IncidenceMatrix_mul_transpose`, `a4LineIncidenceMatrix_mul_transpose`).
   - Spectral elimination over the orthonormal eigenbasis of $A_\Gamma$ combined with
     $A_2$-completion edge-counting (`ncard_le_71_of_subset_h4Roots_of_isZeroSumFreeSphere`,
     $|S| \le 71$), yielding Theorem 1.2: $\sigma_{d-1}(A) \le 71 / 120$ for every measurable
     zero-sum-free $A \subseteq \mathbb{S}^{d-1}$ in dimensions $d \in \{4, 5\}$
     (`uniformSphereMeasure_real_le_71_div_120`, `maxZeroSumFreeSphereDensity_four_le_71_div_120`,
     `maxZeroSumFreeSphereDensity_five_le_71_div_120`).

## File Layout

- `Papers/arxiv_2607_05099.lean` — Root export module for the paper formalization.
- `Papers/arxiv_2607_05099/Defs.lean` — Zero-sum-free sets, $m_d$, and open-hemisphere lower bound.
- `Papers/arxiv_2607_05099/RootConfigA.lean` — $H_q$, $\mathcal{V}_q$, and directed-triangle encoding.
- `Papers/arxiv_2607_05099/AsymptoticBound.lean` — Rotation digraph $D_R$, Theorem 1.1, and $\lim_{d\to\infty} m_d = 1/2$.
- `Papers/arxiv_2607_05099/Monotonicity.lean` — Finite configuration averaging and dimensional monotonicity.
- `Papers/arxiv_2607_05099/H4Config.lean` — $\mathbb{Z}[\varphi]$, $\Phi = \Phi_1 \cup \Phi_2 \cup \Phi_3$, and $\mathcal{L}$.
- `Papers/arxiv_2607_05099/H4Symmetry.lean` — Strata, line graph $\Gamma$, and $W(H_4)/W(H_3)$ transitivity.
- `Papers/arxiv_2607_05099/H4Counts.lean` — Line valencies, $A_2$-completion, transition matrix $P$, and walk polynomials.
- `Papers/arxiv_2607_05099/H4Subsystems.lean` — $A_4$-subsystems, $T(5)$/Petersen/SRG structure, pair counts, and $B B^\top$.
- `Papers/arxiv_2607_05099/H4Stability.lean` — Stability bound $|S| \le 71$ and Theorem 1.2 ($d \in \{4, 5\}$).
- `## Formalization Notes` — Formalization notes (`None.`).
