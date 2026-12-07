module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Pavjeet Singh, Saurabh Kumar
   Katiyar, Tanmoy Som, "Generalized multivariate Fractal Interpolation Function and
   $\alpha$-Fractal Function", arXiv:2608.17991v1, https://arxiv.org/abs/2608.17991. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2608_17991.AlphaFractal
public import Papers.arxiv_2608_17991.Contractions
public import Papers.arxiv_2608_17991.FractalInterpolation
public import Papers.arxiv_2608_17991.Grid
public import Papers.arxiv_2608_17991.InvariantMeasure

/-!
# Generalized Multivariate Fractal Interpolation Function and $\alpha$-Fractal Function

Formalization under standard Lean axioms of Megha Pandey, Pavjeet Singh, Saurabh Kumar Katiyar,
and Tanmoy Som, *"Generalized multivariate Fractal Interpolation Function and $\alpha$-Fractal
Function"*, `arXiv:2608.17991v1` (`math.FA`, 2026; https://arxiv.org/abs/2608.17991).

All definitions, lemmas, theorems, counterexamples, and non-vacuity witnesses are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2608_17991`.

## Mathematical Scope & Module Overview

- `Papers.arxiv_2608_17991.Contractions` (Section 2): set-theoretic and `NonemptyCompacts`
  function graphs (`graphSet`, `graphCompacts`), $\varphi$-contractions, Matkowski and Rakotch
  contractions (`IsGeneralPhiContraction`, `IsMatkowskiContraction`, `IsRakotchControl`,
  `IsRakotchContractionWith`, `IsRakotchContraction`), the Jachymski–Jóźwik concave-envelope
  characterization (`isRakotchContraction_iff_exists_strictMonoOn_concaveOn`,
  `exists_common_concave_rakotchControl`) and Rakotch-to-Matkowski inclusion
  (`IsRakotchContraction.isMatkowskiContraction`), rational and ultrametric separation witnesses
  (`invAddOneMap`, `sqDivAddOnePhi`, `MaxUltrametricNat`, `predUltrametricMap`), integral Jensen
  inequalities (`jensen_integral_le_of_convexOn`, `integral_le_jensen_of_concaveOn`,
  `integral_comp_le_of_concave_rakotch`), and Strobin's Matkowski IFS attractor theorem
  (`existsUnique_attractor_of_isMatkowskiContraction`, `matkowskiAttractor`,
  `tendsto_iterate_matkowskiHutchinsonOp`).
- `Papers.arxiv_2608_17991.Grid` (Sections 2.1 & 3): the compact unit hypercube `UnitCube q`
  ($I^q = [0, 1]^q$), uniform metric $d_{\mathcal{C}}$ on $C(\mathrm{UnitCube}\,q, \mathbb{R})$,
  strict rectangular grids (`IsGridPartition`, `gridPoint`, `cornerPoint`, `gridNet`,
  `cellEndpointNode`, `etaInt`), contractive subinterval homeomorphisms (`IsSubintervalSystem`,
  `cellMap`, `cellInvMap`, `isSubintervalSystem_affine`), the Euclidean and $\theta$-weighted graph
  metric spaces (`EuclidGraphSpace`, `WeightedGraphSpace`, `weightedEuclidHomeomorph`,
  `weightedEuclidCompactsHomeomorph`), and the closed interpolation subspaces
  `cornerInterpSet` ($\mathcal{C}^*(I^q)$) and `gridInterpSet` ($\mathcal{C}^{**}(I^q)$).
- `Papers.arxiv_2608_17991.FractalInterpolation` (Section 3): corner join-up and adjacent-subcell
  gluing (`SatisfiesCornerJoinUp`, `SatisfiesSubcellGluing`, `satisfiesSubcellGluing_of_dim_one`),
  the multivariate Read–Bajraktarević operator `fifRBOperator`, grid-interpolation invariance
  (`fifRBOperator_mem_gridInterpSet`, `fifRBSelfGrid`), Matkowski multivariate fractal
  interpolation functions (`existsUnique_matkowskiFIF`, `matkowskiFIF`,
  `graphSet_matkowskiFIF_eq_iUnion`), Rakotch weighted-metric attractors and Hausdorff iterate
  convergence under both $\mathcal{H}_{\mathcal{D}_\theta}$ and $\mathcal{H}_{\mathcal{D}_0}$
  (`rakotchFIF_weightedAttractor_and_graph`, `rakotchFIF_dim_one`), and a bivariate non-Banach
  witness (`exists_bivariate_nonBanach_rakotchFIF`).
- `Papers.arxiv_2608_17991.AlphaFractalGlobal` & `Papers.arxiv_2608_17991.AlphaFractal`
  (Section 4): generalized multivariate $\alpha$-fractal operators (`AgreesOnCorners`,
  `AgreesOnCubeBoundary`, `alphaVerticalMap`, `alphaVerticalMapOnIcc`, `alphaIFSMap`,
  `alphaIFSMapOnIcc`, `alphaRBOperator`), Matkowski and Rakotch $\alpha$-fractal theorems both on
  the compact strip $I^q \times K$ (`existsUnique_alphaMatkowskiFractal_onIcc`,
  `existsUnique_alphaMatkowskiFractal_dim_one_onIcc`, `alphaRakotch_attractor_eq_graph_onIcc`,
  `alphaRakotch_attractor_dim_one_onIcc`) and globally on $I^q \times \mathbb{R}$
  (`existsUnique_alphaMatkowskiFractal`, `existsUnique_alphaMatkowskiFractal_dim_one`,
  `alphaRakotch_attractor_eq_graph`, `alphaRakotch_attractor_dim_one`), constant, variable-scaling,
  and rational perturbation families (`constScalePerturb`, `varScalePerturb`, `ratIdPerturb`,
  `ratInvPerturb`, `ratIdPerturbOnIcc`, `ratInvPerturbOnIcc`), and joint bivariate nonlinear
  witnesses (`exists_bivariate_nonlinear_alphaRakotch_witness`,
  `exists_bivariate_nonlinear_alphaRakotch_onIcc_witness`).
- `Papers.arxiv_2608_17991.InvariantMeasure` (Section 5): the Monge–Kantorovich dual functional
  and Kantorovich–Rubinstein / optimal-coupling identifications (`mongeKantorovichDist_eq_dist`,
  `exists_isCoupling_dist_eq_integral`), the IFS Markov operator (`ifsMarkovMeasure`,
  `ifsMarkovWassersteinOp`, `ifsMarkovCompactSupportOp`) and its Rakotch contractivity
  (`isRakotchContraction_ifsMarkovWassersteinOp`), existence, uniqueness, and graph-support
  equality for Rakotch invariant Borel probability measures
  (`existsUnique_invariantMeasure_compactSupport`, `support_rakotchInvariantMeasure_eq_attractor`,
  `existsUnique_invariantMeasure_weightedGraphSpace`,
  `support_invariantMeasure_eq_graph_of_attractor_eq`), and below-exported end-to-end corollaries
  connecting Rakotch FIFs and $\alpha$-fractal functions directly to their graph-supported
  invariant probability measures (`existsUnique_invariantMeasure_rakotchFIF_graph`,
  `exists_bivariate_nonBanach_rakotchFIF_invariantMeasure`).

## Source correspondence

- Section 2 (`Preliminaries and Notations`):
  `Papers.arxiv_2608_17991.Contractions`, `Papers.arxiv_2608_17991.Grid`.
- Section 3 (`Fractal Interpolation Functions`): `Papers.arxiv_2608_17991.Grid`,
  `Papers.arxiv_2608_17991.FractalInterpolation`.
- Section 4 (`Generalized Multivariate \alpha-Fractal Functions`): `AlphaFractalGlobal`,
  `AlphaFractal`.
- Section 5 (`Invariant Measures for Rakotch Contractions`): `InvariantMeasure` and end-to-end
  FIF graph
  corollaries below.

## Formalization Notes

Six statement discrepancies in `arXiv:2608.17991v1` were identified during formalization, each
documented in `README.md#formalization-notes` with a compiling counterexample satisfying the
standing assumptions of the paper alongside the sharp repaired theorem:
1. Section 2.2: omitted $\varphi(t) < t$ ($t > 0$) in the concave
   characterization of Rakotch contractions (`not_isRakotchContraction_doubleDivMap`).
2. Section 2.2 (Example 2): $x \mapsto x^2 / (1 + x)$ on $[0, \infty)$ is not a $\varphi$- or
   Matkowski contraction (`not_isMatkowskiContraction_sqDivAddOneMap`); repaired via
   `predUltrametricMap` on `MaxUltrametricNat`.
3. Section 3: in dimensions
   $q \ge 2$, corner join-up alone does not guarantee continuity across $(q - 1)$-dimensional
   interior faces (`exists_bivariate_discontinuous_fifRawOp`); automatic for $q = 1$
   (`satisfiesSubcellGluing_of_dim_one`) and repaired for $q \ge 2$ via `SatisfiesSubcellGluing`.
4. Section 4: in dimensions $q \ge 2$,
   corner-only agreement of $b$ and $f$ does not ensure continuity across interior subcell faces
   (`exists_bivariate_discontinuous_alphaRawOp_of_corners_only`); automatic for $q = 1$
   (`agreesOnCubeBoundary_dim_one_iff`) and repaired for $q \ge 2$ via `AgreesOnCubeBoundary`.
5. Section 4.2: weighted-metric Rakotch contractivity of $W_{\mathrm{idx}}$
   uses horizontal Lipschitz bounds omitted from the theorem statement
   (`exists_nonLipschitz_not_isRakotchContraction_alphaWeightedIFSMap`).
6. Section 5: $\mathrm{supp}(\mu^*) = \mathcal{G}$ requires strictly
   positive weights $P_{\mathrm{idx}} > 0$ (`support_invariantMeasure_ne_attractor_dyadicBoundary`),
   and completeness of the Monge–Kantorovich metric on $X = I^q \times \mathbb{R}$ holds on
   $\mathcal{P}_1(X)$ rather than $\mathcal{P}_c(X)$
   (`not_completeSpace_compactSupportProbabilityMeasure_weightedGraphSpace`).
-/

public section

namespace Papers.arxiv_2608_17991

open MeasureTheory Set TopologicalSpace

/-- **End-to-End Rakotch FIF Invariant Graph Measure Theorem**: for any multivariate Rakotch
fractal interpolation system on $I^q = [0, 1]^q$ and any strictly positive probability vector
`IsPosProbVec P`, there exists a unique compactly supported Borel probability measure $\mu^*$ on
`WeightedGraphSpace q θ` ($\theta = \mathrm{rakotchSkewWeight}\,\mu\,M \in (0, 1)$) invariant under
the FIF Markov operator, and the topological support of $\mu^*$ equals the graph of the unique
continuous fractal interpolation function $f^* = \mathrm{matkowskiFIF}$. -/
theorem existsUnique_invariantMeasure_rakotchFIF_graph {q : ℕ} {N : Fin q → ℕ}
    {xNode : ∀ k : Fin q, Fin (N k + 1) → unitInterval}
    {u uInv : ∀ k : Fin q, Fin (N k) → unitInterval → unitInterval}
    {μ : ∀ k : Fin q, Fin (N k) → ℝ} {zData : NodeIndex N → ℝ}
    {M : Fin q → ℝ} {φ : ℝ → ℝ} {F : CellIndex N → UnitCube q → ℝ → ℝ}
    {P : CellIndex N → ℝ}
    (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
    (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
    (hR : IsHorizontalLipschitzVerticalRakotch M φ F) (hP : IsPosProbVec P) :
    let θ := rakotchSkewWeight μ M
    let _ : Fact (0 < θ) := ⟨(rakotchSkewWeight_bounds hG hS M).1⟩
    let fStar := matkowskiFIF hG hS hF hGlue hR.isVerticalPhiContraction
    let hΩ : ∀ idx : CellIndex N, IsRakotchContraction (fifWeightedIFSMap θ u F idx) :=
      (rakotchFIF_weightedAttractor_and_graph hG hS hF hGlue hR).2.1
    ∃! μStar : CompactSupportProbabilityMeasure (WeightedGraphSpace q θ),
      ifsMarkovCompactSupportOp hP.isSimplexProbVec (fun idx ↦ (hΩ idx).continuous) μStar =
        μStar ∧
      μStar.toMeasure.support = WeightedGraphSpace.ofProd '' graphSet fStar := by
  dsimp only
  let θ := rakotchSkewWeight μ M
  let _ : Fact (0 < θ) := ⟨(rakotchSkewWeight_bounds hG hS M).1⟩
  let _ : Nonempty (CellIndex N) := hG.nonempty_cellIndex
  let fStar := matkowskiFIF hG hS hF hGlue hR.isVerticalPhiContraction
  have hmain := rakotchFIF_weightedAttractor_and_graph hG hS hF hGlue hR
  have hΩ : ∀ idx : CellIndex N, IsRakotchContraction (fifWeightedIFSMap θ u F idx) := hmain.2.1
  have hmat : ∀ idx : CellIndex N, IsMatkowskiContraction (fifWeightedIFSMap θ u F idx) :=
    fun idx ↦ (hΩ idx).isMatkowskiContraction
  have hattr_eq :
      (matkowskiAttractor hmat : Set (WeightedGraphSpace q θ)) =
        WeightedGraphSpace.ofProd '' graphSet fStar := by
    rw [congrArg SetLike.coe (eq_matkowskiAttractor_of_eq_iUnion hmat hmain.2.2.2.1).symm,
      coe_weightedGraphCompacts]
  obtain ⟨μ₀, ⟨hfp, hsupp⟩, huniq⟩ := existsUnique_invariantMeasure_weightedGraphSpace hG hP hΩ
  exact ⟨μ₀, ⟨hfp, hsupp.trans hattr_eq⟩, fun ν hν ↦
    (existsUnique_invariantMeasure_compactSupport hP.isSimplexProbVec hΩ).unique hν.1 hfp⟩

/-- **Joint Intended-Domain Non-Vacuity Theorem Across Sections 3 and 5**: on the $2 \times 2$
dyadic grid of $I^2 = [0, 1]^2$, the nonlinear non-Banach Rakotch system
`bivariateNonlinearRakotchVerticalMap` with uniform positive weights simultaneously admits a
unique nonzero continuous fractal interpolation function $f^*$ ($f^*(1/4, 1/4) \ge 1/16$) and a
unique invariant Borel probability measure supported strictly on the graph of $f^*$. -/
theorem exists_bivariate_nonBanach_rakotchFIF_invariantMeasure :
    let N := dyadicBivariateCount
    let xNode := dyadicBivariateNode
    let u := affineSubMap xNode
    let uInv := affineSubInvMap xNode
    let μ := affineSubScale xNode
    let zData : NodeIndex N → ℝ := 0
    let F := bivariateNonlinearRakotchVerticalMap
    let M : Fin 2 → ℝ := fun _ ↦ 5
    ∃ (hG : IsGridPartition N xNode) (hS : IsSubintervalSystem xNode u uInv μ)
      (hF : SatisfiesCornerJoinUp zData F) (hGlue : SatisfiesSubcellGluing xNode uInv zData F)
      (hR : IsHorizontalLipschitzVerticalRakotch M ratComparison F),
      let θ := rakotchSkewWeight μ M
      let _ : Fact (0 < θ) := ⟨(rakotchSkewWeight_bounds hG hS M).1⟩
      let fStar := matkowskiFIF hG hS hF hGlue hR.isVerticalPhiContraction
      let _ : Nonempty (CellIndex N) := hG.nonempty_cellIndex
      let hΩ : ∀ idx : CellIndex N, IsRakotchContraction (fifWeightedIFSMap θ u F idx) :=
        (rakotchFIF_weightedAttractor_and_graph hG hS hF hGlue hR).2.1
      (1 / 16 : ℝ) ≤ fStar ![⟨1 / 4, by norm_num⟩, ⟨1 / 4, by norm_num⟩] ∧
      (¬ ∃ c < (1 : ℝ), ∀ (idx : CellIndex N) (x : UnitCube 2) (z₁ z₂ : ℝ),
        |F idx x z₁ - F idx x z₂| ≤ c * |z₁ - z₂|) ∧
      ∃! μStar : CompactSupportProbabilityMeasure (WeightedGraphSpace 2 θ),
        ifsMarkovCompactSupportOp (isPosProbVec_uniformProbVec (CellIndex N)).isSimplexProbVec
          (fun idx ↦ (hΩ idx).continuous) μStar = μStar ∧
        μStar.toMeasure.support = WeightedGraphSpace.ofProd '' graphSet fStar := by
  obtain ⟨hG, hS, hF, hGlue, hR, hpos, hnonBanach⟩ := exists_bivariate_nonBanach_rakotchFIF
  let _ : Nonempty (CellIndex dyadicBivariateCount) := hG.nonempty_cellIndex
  exact ⟨hG, hS, hF, hGlue, hR, hpos, hnonBanach,
    existsUnique_invariantMeasure_rakotchFIF_graph hG hS hF hGlue hR
      (isPosProbVec_uniformProbVec (CellIndex dyadicBivariateCount))⟩

end Papers.arxiv_2608_17991
