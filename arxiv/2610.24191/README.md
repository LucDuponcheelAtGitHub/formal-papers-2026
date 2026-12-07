# Certifiably Correct Fréchet Means in Orbit Spaces

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dustin G. Mixon, Tom Needham, and Nathan Willey,
*"Certifiably Correct Fréchet Means in Orbit Spaces"*, `arXiv:2610.24191v2`
(`main.tex`).

## Source & Attribution

- **Title**: *Certifiably Correct Fréchet Means in Orbit Spaces*
- **Author(s)**: Dustin G. Mixon, Tom Needham, Nathan Willey
- **Copyright**: Copyright © 2026 Dustin G. Mixon, Tom Needham, Nathan Willey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24191 (`arXiv:2610.24191v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Reusable `PaperLib` Contributions

- `PaperLib/Computability/Complexity/MaxCut.lean`: canonical $\mathrm{MaxCut}$ decision
  language over finite simple graphs (`SimpleGraph.FinGraph`), three-edge-path and $K_5$ gadgets,
  membership in $\mathrm{NP}$, and polynomial-time many-one reduction from $3\text{-}\mathrm{SAT}$
  proving `maxCutLanguage_isNPComplete`.

## Module & Theorem Map

- All declarations in `Papers/arxiv_2610_24191/` reside in `namespace Papers.arxiv_2610_24191`.
- Section 6 (`Numerics.tex`) consists of empirical numerical experiments, runtime benchmarks, and
  dataset figures (`MNIST`, North Carolina districting plans, Cylinder-Bell-Funnel, ECG); Section
  6.5's $k$-Fréchet clustering alternating-minimization procedure (`kFrechetClusteringCost` and
  `kFrechetClusteringCost_alternating_descent`) is formalized in
  `Papers/arxiv_2610_24191/SignRelaxations.lean`.

- **`Papers/arxiv_2610_24191/Basic.lean`** (§1 `Introduction.tex`):
  Fréchet functional (`frechetFunctionalMetric`), Fréchet and Karcher means (`IsFrechetMeanMetric`,
  `IsKarcherMeanMetric`), orbit space `OrbitSpace G V` with quotient metric (`orbitDist`),
  existence of Fréchet means (`exists_isFrechetMeanMetric`), sign-invariance group (`signGroup`),
  and orthogonal matrix subgroup actions (`orthMatSubgroup`).
- **`Papers/arxiv_2610_24191/StateOfPlay.lean`** (§§2.1–2.2 `CurrentState.tex`):
  Theorem 2.1 (Karcher means as Euclidean means of optimal orbit representatives,
  `exists_euclideanMean_of_isKarcherMeanMetric`), Lemma 2.2 (local-minimization lemma,
  `isMinOn_univ_of_isLocalMin_iInf`), Theorem 2.3 (generic uniqueness of Fréchet means,
  `ae_existsUnique_isFrechetMeanMetric`, `exists_isSemialgebraic_finMul_existsUnique_isFrechetMeanMetric`),
  orthogonal two-point non-uniqueness example, and Lemma 2.4 (equal-norm lemma,
  `norm_eq_of_isFrechetMeanMetric`).
- **`Papers/arxiv_2610_24191/RiemannLocalMin.lean`** (§2.4 `CurrentState.tex`):
  Regular/irregular points (`IsRegularPoint`, `IsIrregularPoint`), Riemannian injectivity-radius
  bound (`riemannianRadius`), Proposition 2.6 (neighborhood characterization,
  `isKarcherMeanMetric_in_ball_iff_eq_euclideanMean`, `existsUnique_isKarcherMeanMetric_in_ball`),
  and unconditional non-degenerate witness (`existsUnique_isKarcherMeanMetric_in_ball_nonvacuous`).
- **`Papers/arxiv_2610_24191/IncidenceMaxCut.lean`** (§2.3 `CurrentState.tex`):
  Oriented incidence matrix equivalence between $\mathrm{MaxCut}$ and the sign-invariant Fréchet
  objective (`maxCutSize_eq_frechet_recovery`).
- **`Papers/arxiv_2610_24191/Complexity.lean`** (§2.3 `CurrentState.tex`):
  Proposition 2.5 (`signFrechetMeanLanguage_isNPComplete`) via polynomial-time reduction
  from `PaperLib`'s `maxCutLanguage`.
- **`Papers/arxiv_2610_24191/Alignment.lean`** (§3.1 `Alignment.tex`):
  Sign orbit cone equivalence (`signOrbitSpaceEquivConeRP`), aligned and
  maximally aligned sets (`IsAligned`, `IsAlignedFamily`, `IsMaximallyAligned`), coordinate
  permutation alignment, reflection Weyl chambers
  (`isMaximallyAligned_closure_weylChamber`, `isMaximallyAligned_closure_weylChamber_of_reflectionGroup`),
  $SO(2)$ rotation sectors, nonnegative octant and ice-cream cone in $\mathbb{R}^3$
  (inequivalent under linear isometries), and Proposition 3.2 (closed convex cone theorem for
  maximally aligned sets, `IsMaximallyAligned.toProperCone`).
- **`Papers/arxiv_2610_24191/Alignability.lean`** (§§3.1–3.2 `Alignment.tex`):
  Alignable sets (`IsAlignable`, `IsAlignableFamily`), three-point alignable vs. non-alignable
  witnesses, cyclic shift alignment via DFT
  (`isAligned_pair_cyclicShiftGroup_iff_idftVec_re_le`), Theorem 3.4
  (`isFrechetMeanMetric_euclideanMean_of_isAlignedFamily`), and the centroid-alignment
  counterexample (`not_isFrechetMeanMetric_euclideanMean_centroidCounterexamplePts`).
- **`Papers/arxiv_2610_24191/ConjugationAlignment.lean`** (§3.1 `Alignment.tex`):
  Conjugation alignment under $S_n$ on $\mathbb{R}^{n \times n}$ is
  $\mathsf{NP}$-complete (`permConjAlignLanguage_isNPComplete`), with reductions from both
  Hamiltonian cycle and independent set.
- **`Papers/arxiv_2610_24191/Synchronization.lean`** (§4 `Relaxations.tex`):
  Theorem 4.1 (block-synchronization rewriting, `isFrechetMeanMetric_orthMatSubgroup_iff`,
  `isFrechetMeanMetric_orthMatLeftSubgroup_iff`).
- **`Papers/arxiv_2610_24191/SDPRelaxation.lean`** (§4.2 `Relaxations.tex`):
  Full Fréchet SDP (`IsFrechetSDPFeasible`), Lemma 4.2 (Lagrangian dual,
  `frechetSDPDualObj`), and weak duality (`frechetSDP_weak_duality`).
- **`Papers/arxiv_2610_24191/SDPDuality.lean`** (Appendix A `Appendix.tex`):
  Slater strong duality (`frechetSDP_strong_duality`) and primal attainment
  (`exists_frechetSDP_primal_optimal`).
- **`Papers/arxiv_2610_24191/SDPCertificates.lean`** (§4.2 `Relaxations.tex`):
  Theorem 4.3 (`isFrechetMeanMetric_of_sdp_certificate`), Corollary 4.4
  (`isFrechetMeanMetric_of_posSemidef_alignmentLaplacian`), and Proposition 4.5
  (`isSignSDPOptimal_allOnesMatrix_iff_isSDPAligned`, `IsSDPAligned.isFrechetMeanMetric`).
- **`Papers/arxiv_2610_24191/Relaxations.lean`** (§4.1 `Relaxations.tex`):
  General spectral relaxation, orthogonal projection rank relaxation, Algorithm 1
  (spectral relax-and-round method), and orthogonal Procrustes / SVD rounding.
- **`Papers/arxiv_2610_24191/SignRelaxations.lean`** (§4.3 & §6.5 `Relaxations.tex`, `Numerics.tex`):
  Sign-invariant spectral relaxation and rounding (`signSyncObjective_le_card_mul_topEigenvalue`),
  rank-1 sign SDP equivalence (`isSignSDPFeasible_and_rank_eq_one_iff`,
  `sSup_frechetSDP_orthSignSubgroup_eq_sSup_signSDP`), and $k$-Fréchet clustering alternating descent
  (`kFrechetClusteringCost_alternating_descent`).
- **`Papers/arxiv_2610_24191/CyclicRelaxations.lean`** (§4.4 `Relaxations.tex`):
  Cyclic-action spectral method and cyclic Hermitian SDP equivalence with the full Fréchet SDP
  (`sSup_frechetSDP_eq_sSup_cyclicSDP`, `cyclicSDP_nonvacuity_witness`).
- **`Papers/arxiv_2610_24191/CaseStudy.lean`** (§5 `CaseStudy.tex`):
  Gaussian sample measure (`gaussianSignSampleMeasure`), Paley–Zygmund inequality, and Claim I
  (`claimI_aligned_prob_gt`).
- **`Papers/arxiv_2610_24191/CaseStudyClaimII.lean`** (§5 `CaseStudy.tex`):
  Claim II (`claimII_not_aligned_prob_gt`): curse of dimensionality for pairwise alignment.
- **`Papers/arxiv_2610_24191/CaseStudyClaimIII.lean`** (§5 `CaseStudy.tex`):
  Claim III (`claimIII_sdpAligned_prob_gt`): high-noise SDP alignment via Householder independence
  and spectral-norm concentration.
- **`Papers/arxiv_2610_24191/CaseStudyTightness.lean`** (§5 `CaseStudy.tex`):
  Proposition 5.1 (`prop_bounds_in_figure_of_merit`), Fréchet mean optimality corollary
  (`isFrechetMeanMetric_euclideanMean_prob_gt_of_gaussian`), strict separation regime
  (`exists_gaussian_sdpAligned_not_aligned_separation`), and explicit non-vacuity witness
  (`prop_bounds_in_figure_of_merit_nonvacuous`).
