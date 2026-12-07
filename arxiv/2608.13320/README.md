# A Note on Compactness and Clique Size (`arXiv:2608.13320`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Note on Compactness and Clique Size* by David V. Feldman and Alexander
Wilce (`arXiv:2608.13320`), verified under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms. Open questions posed in the
source note (Question 1, the two non-$T_1$ subsidiary questions of Remark 2, and Section 5 Question
2) are formalized as named universe-polymorphic `Prop` definitions and left unresolved, matching the
source paper; Question 3 of Section 5 asks to determine or estimate a numerical value rather than a
truth value, while all concrete chromatic bounds proved around it in Section 5 are formalized in
full, including the exact unrestricted chromatic number $\chi(S^2, \perp) = 4$.

## Source & Attribution

- **Title**: *A Note on Compactness and Clique Size*
- **Author(s)**: David V. Feldman, Alexander Wilce
- **Copyright**: Copyright © 2026 David V. Feldman, Alexander Wilce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13320 (`arXiv:2608.13320v1`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2608_13320` and are exported
by `Papers/arxiv_2608_13320.lean`:

1. **`Papers/arxiv_2608_13320/Defs.lean`** (Section 1 & Section 5 invariants):
   - Orthogonality relations (`IsOrthogonalityRel`), symmetrization $R \cup R^t$ (`symmetrizeRel`),
     closed orthogonalities (`IsClosedOrthogonality`, bundled `ClosedOrthogonality`), bundled open
     covers (`OpenCover`), cliques (`IsRelClique`), finite/bounded clique predicates
     (`HasFiniteCliques`, `HasBoundedCliques`), and `cliqueSupremum`.
   - $R$-free open covers $\mathrm{Cov}(R)$ (`orthogonalityCov`), unrestricted and open chromatic
     numbers $\chi(R)$ (`chromaticNumber`) and $\chi_{\mathrm{op}}(R)$ (`openChromaticNumber`), and
     the space classes `FiniteCliqueSpace`, `BoundedCliqueSpace`, and `FiniteOpenChromaticSpace`.
   - Separation-free Lemma 1 (`hasBoundedCliques_of_compactSpace_of_isClosed_of_irrefl`,
     `openChromaticNumber_lt_top_of_compactSpace`), Lemma 2 (`FiniteCliqueSpace.limitPointCompactSpace`,
     `finiteCliqueSpace_of_omegaLimitPointCompactSpace`, `finiteCliqueSpace_tfae`), and Corollary 1
     (`compactSpace_of_metrizableSpace_finiteCliqueSpace`).

2. **`Papers/arxiv_2608_13320/UniformAndQuestions.lean`** (Section 1 Footnote 2, Remarks 1–3 & Open Questions):
   - Compact metric minimum-distance $\varepsilon/2$-ball packing bound
     (`exists_pos_le_dist_of_isClosedOrthogonality_nonempty`) and Footnote 2 uniform-space entourage
     discreteness bound (`IsEntourageDiscrete`, `exists_encard_le_of_totallyBounded_entourage`,
     `isClosedOrthogonality_iff_isOpen_compl_symm_mem_uniformity`).
   - Remark 1(ii) contrast with graphs closed only in $X^2 \setminus \Delta_X$
     (`offDiag_unitInterval_closed_in_offDiag_not_hasFiniteCliques`) and Remark 2 non-$T_1$
     limit-point compact witness $\mathbb{N} \times \{0, 1\}_{\mathrm{ind}}$
     (`not_finiteCliqueSpace_nat_prod_indiscreteBool`).
   - Universe-polymorphic open question `Prop` definitions:
     `CountablyCompactUnboundedCliquesQuestion`, `HausdorffCountablyCompactUnboundedCliquesQuestion`,
     `FiniteCliqueImpliesOmegaLimitPointQuestion`, `OmegaLimitPointUnboundedCliquesQuestion`, and
     `FiniteOpenChromaticStrictQuestion`.
   - Remark 3 productivity dichotomy (`countablyCompactUnboundedCliquesQuestion_or_forall_boundedCliqueSpace_iff`,
     `not_finiteCliqueSpace_prod_of_not_countablyCompactSpace`, and the unconditional ZFC
     Novák--Terasaka dichotomy `exists_t35Space_not_boundedCliqueSpace_or_exists_not_finiteCliqueSpace_prod`).

3. **`Papers/arxiv_2608_13320/GaloisCovers.lean`** (Section 2):
   - Cover orthogonality $\perp_{\mathcal{U}}$ (`coverPerp`), antitone Galois connection
     $(\perp, \mathrm{Cov})$ (`subset_coverPerp_iff_subset_orthogonalityCov`,
     `galoisConnection_toOpenCover_toClosedOrthogonality`,
     `galoisConnection_toClosedOrthogonality_toOpenCover`), and characterizations of Galois-closed
     orthogonalities and covers.
   - Reduction of clique suprema and `FiniteCliqueSpace`/`BoundedCliqueSpace` to open covers
     (`iSup_cliqueSupremum_closedOrthogonality_eq_openCover`,
     `finiteCliqueSpace_iff_forall_isCoverSeparated_finite`,
     `boundedCliqueSpace_iff_forall_isCoverSeparated_encard_le`).
   - Strong star-compactness of spaces with finite cliques (`FiniteCliqueSpace.stronglyStarCompactSpace`)
     and failure of the converse on $\mathbb{R}$ with the cocountable topology
     (`not_finiteCliqueSpace_cocountable_real`,
     `exists_t1Space_stronglyStarCompactSpace_not_finiteCliqueSpace`).

4. **`Papers/arxiv_2608_13320/PowersAndOrdinals.lean`** (Section 3 & $\omega_1$ results of Sections 1, 3, 5):
   - Theorem 1 (`boundedCliqueSpace_of_countablyCompactSpace_nat_fun`): countable compactness of
     $X^\omega$ (`ℕ → X`) implies `BoundedCliqueSpace X` without separation axioms.
   - Corollary 4 sufficient conditions from `SeqCompactSpace`, `OmegaBoundedSpace`, and Bernstein's
     `UltrafilterCompactSpace` along free ultrafilters on $\mathbb{N}$, plus Remark 4 Ginsburg--Saks
     power separation (`boundedCliqueSpace_and_forall_not_ultrafilterCompactSpace_of_not_countablyCompactSpace_power`).
   - Remark 5 and Section 5 on `TopologicalSpace.FirstUncountableOrdinal` ($\omega_1$): order-tail
     disjointness (`exists_disjoint_Ioi_prod_of_isClosed_of_irrefl_firstUncountableOrdinal`),
     clopen compact initial segments $[0, \alpha]$, `finiteOpenChromaticSpace_firstUncountableOrdinal`,
     non-compact Hausdorff strictness witnesses, and the cofinal closed orthogonality relation with
     clique supremum and open chromatic number equal to $2$.

5. **`Papers/arxiv_2608_13320/PreservationAndWitness.lean`** (Section 4, first half):
   - Proposition 2 closed-hereditary and continuous-surjection permanence
     (`boundedCliqueSpace_of_isClosedEmbedding`, `boundedCliqueSpace_subtype_of_isClosed`,
     `BoundedCliqueSpace.of_surjective`).
   - Proposition 3 separable reflection (`exists_closed_separable_subspace_unbounded_cliques`,
     `countablyCompactUnboundedCliquesQuestion_iff_separable`).
   - Corollary 5 metacompact, paracompact, and metrizable $T_1$ compactness equivalences
     (`metacompactSpace_t1_clique_tfae`, `paracompactSpace_t1_clique_tfae`,
     `metrizableSpace_clique_tfae`) and the complete witness profile
     (`witness_profile_of_countablyCompact_not_boundedCliqueSpace`,
     `exists_separable_witness_with_profile_iff`).

6. **`Papers/arxiv_2608_13320/BetaNatCells.lean` & `Papers/arxiv_2608_13320/BetaNatWitness.lean`** (Section 4, $\beta\mathbb{N}$ construction):
   - Triangular cell partition $A_n = [n(n+1)/2, (n+1)(n+2)/2)$ of $\mathbb{N}$ (`natTriangularCell`),
     common-cell orthogonality $R_0$ (`natCellRel`, `betaNatCellRel`), partial sections
     (`IsNatPartialSection`), diagonal characterization of $\overline{R_0}$ in $(\beta\mathbb{N})^2$
     (`mem_closure_betaNatCellRel_diag_iff`), and bounded transversal decomposition.
   - Topological structure of the good remainder $G \subseteq \omega^*$ (`betaNatGoodRemainder`:
     open, dense, with nonempty closed nowhere-dense complement and clopen-skeleton density
     criterion) and conditional positive resolution of Question 1 via $X_Y = \mathbb{N} \cup Y$
     (`hausdorffCountablyCompactUnboundedCliquesQuestion_of_exists_dense_goodRemainder`,
     `countablyCompactUnboundedCliquesQuestion_of_exists_skeleton_goodRemainder`).

7. **`Papers/arxiv_2608_13320/SphereChromatic.lean`** (Section 5, unit spheres):
   - Literal orthogonality (`sphereOrthogonalityRel n`) on the canonical Euclidean unit sphere
     `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, orthonormal-system clique equivalence, and
     exact clique number `cliqueSupremum (sphereOrthogonalityRel n) = n`.
   - Exact unrestricted chromatic number $\chi(S^2, \perp) = 4$ (via a 13-direction
     Kochen--Specker-type non-$3$-colorable configuration and an explicit ternary sign-pattern
     $4$-coloring), open orthants, orthogonal-group invariance via
     `LinearIsometryEquiv.unitSphereIsometryEquiv`, and three explicit rational $SO(3)$ frames
     establishing $4 = \chi(S^2, \perp) \le \chi_{\mathrm{op}}(S^2, \perp) \le 24$.

### Shared `PaperLib/` Foundations Added

- `PaperLib/Topology/Compactness/StarCompact.lean`: cover stars `TopologicalSpace.coverStar`,
  cover-separated sets `TopologicalSpace.IsCoverSeparated`, `TopologicalSpace.StronglyStarCompactSpace`,
  Zorn maximal separated sets, and cocountable strictness witnesses.
- `PaperLib/Topology/Compactness/UltrafilterCompact.lean`: $\omega$-limit points
  `TopologicalSpace.IsOmegaLimitPt`, `TopologicalSpace.OmegaLimitPointCompactSpace`, product
  permanence of `OmegaBoundedSpace`, Bernstein's `TopologicalSpace.UltrafilterCompactSpace`, and the
  Ginsburg--Saks power theorem.
