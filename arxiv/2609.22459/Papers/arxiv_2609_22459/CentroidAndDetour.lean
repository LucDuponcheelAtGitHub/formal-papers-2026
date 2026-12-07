module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Leventidis, Evangelos Melas, "A
   Differential-Geometric Framework for Risk-Optimal Asset Reallocation", arXiv:2609.22459v1,
   https://arxiv.org/abs/2609.22459v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22459.CurvatureAndSign
public import Papers.arxiv_2609_22459.HerfindahlAndCrowding

/-!
# Three-Asset Centroid Curvature Hierarchy and Endogenous Crowding Detours

This module formalizes the three-asset Gaussian curvature formulas at the uniform simplex centroid,
the warpage hierarchy $0 = |K_{\mathrm{market}}| < |K_{\mathrm{Fisher}}| < |K_{\mathrm{endo}}|$,
and an explicit smooth three-asset endogenous crowding detour that strictly improves upon direct
straight-line rebalancing, from Sections 4.3 and 6.2 (Figure 2) of
`paper.tex` (`arXiv:2609.22459`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.22459».simplexCentroidChartPt`,
  `Papers.«arxiv-2609.22459».simplexCentroidWithMetric`,
  `Papers.«arxiv-2609.22459».crowdedPair01`,
  `Papers.«arxiv-2609.22459».posDef_smul_one`: canonical 3-asset centroid chart point and isotropic
  benchmark setup.
* `Papers.«arxiv-2609.22459».gaussianCurvature_simplexMarketOnly_dim3`,
  `Papers.«arxiv-2609.22459».gaussianCurvature_simplexMarketFisher_centroid_dim3`,
  `Papers.«arxiv-2609.22459».gaussianCurvature_simplexMarketFisher_smul_one_centroid_dim3`,
  `Papers.«arxiv-2609.22459».gaussianCurvature_simplexEndo_smul_one_centroid_dim3`,
  `Papers.«arxiv-2609.22459».gaussianCurvature_simplexMarketFisher_lt_simplexEndo_centroid`,
  `Papers.«arxiv-2609.22459».centroid_warpage_hierarchy_benchmark_dim3`: closed-form centroid
  curvatures, negative Eq. (12) signs, and strict warpage hierarchy.
* `Papers.«arxiv-2609.22459».liftSimplexCurve`,
  `Papers.«arxiv-2609.22459».crowdedStartA`, `Papers.«arxiv-2609.22459».crowdedTargetB`,
  `Papers.«arxiv-2609.22459».safeAssetPortfolio`, `Papers.«arxiv-2609.22459».detourWeights`,
  `Papers.«arxiv-2609.22459».transitionRisk_detourLift_lt_directLift`,
  `Papers.«arxiv-2609.22459».dist_lt_transitionRisk_directLift`: explicit $C^\infty$ detour through
  an uncorrelated third asset certifying $\mathrm{dist}(A, B) < \mathcal{R}[p_0]$.

## Source correspondence

* `paper.tex`, §4.3 (lines 417–436) and §6.2
  (Figure 2, lines 488–526).
-/

public section
noncomputable section

namespace Papers.arxiv_2609_22459

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TopologicalSpace
open scoped ContDiff ENNReal Manifold Matrix Topology

/-! ### 1. Three-Asset Centroid Curvature and Warpage Hierarchy (§6.2) -/

section CentroidCurvatureAndHierarchy

/-- The global chart point `simplexProject n (centroid n)` of the uniform portfolio centroid. -/
def simplexCentroidChartPt (n : ℕ) [NeZero n] : simplexChartOpens n :=
  ⟨simplexProject n (centroid n), centroid_mem_simplexChartOpens n⟩

/-- Definitional unfolding of `simplexCentroidChartPt`. -/
theorem simplexCentroidChartPt_def (n : ℕ) [NeZero n] :
    simplexCentroidChartPt n =
      ⟨simplexProject n (centroid n), centroid_mem_simplexChartOpens n⟩ := by
  rfl

/-- The uniform portfolio centroid inside `TauCeti.WithMetric gM` on `simplexChartOpens n`. -/
def simplexCentroidWithMetric {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x)) :
    TauCeti.WithMetric gM :=
  TauCeti.WithMetric.toWithMetric gM (simplexCentroidChartPt n)

/-- Definitional unfolding of `simplexCentroidWithMetric`. -/
theorem simplexCentroidWithMetric_def {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x)) :
    simplexCentroidWithMetric gM =
      TauCeti.WithMetric.toWithMetric gM (simplexCentroidChartPt n) := by
  rfl

/-- The crowded asset pair `{(0, 1)}` in the three-asset simplex (§6.2). -/
def crowdedPair01 : Finset (Fin 3 × Fin 3) := {(0, 1)}

/-- Definitional unfolding of `crowdedPair01`. -/
theorem crowdedPair01_def : crowdedPair01 = ({(0, 1)} : Finset (Fin 3 × Fin 3)) := by
  rfl

/-- Positive definiteness of a positive scalar multiple `s • 1` of the `n × n` identity matrix. -/
theorem posDef_smul_one (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [h1]; exact (Matrix.PosDef.diagonal fun _ ↦ zero_lt_one).smul hs

/-- **Flatness of the 3-asset market-only metric (Proposition 1 & §6.2):** for every positive
definite covariance `Sigma`, the intrinsic Gaussian curvature vanishes identically. -/
theorem gaussianCurvature_simplexMarketOnly_dim3 {Sigma : Matrix (Fin 3) (Fin 3) ℝ}
    (hSigma : Sigma.PosDef) (y : TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) :
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexMarketOnlyMetric hSigma)) y = 0 := by
  let g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    inducedChartMatrix (fun _ ↦ Sigma)
  let y' : TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3) g
        (contDiffOn_inducedChartMatrix_marketOnly Sigma)
        (fun _ _ ↦ posDef_inducedChartMatrix hSigma)) := y
  change TauCeti.Manifold.gaussianCurvature (𝓡 2) _ y' = 0
  set u : EuclideanSpace ℝ (Fin 2) := y'.ofWithMetric.1
  rw [gaussianCurvature_withMetric_open_dim2 y']
  change coordRiemannLowered g 0 1 1 0 u / (g u).det = 0
  have hconst : g = fun _ ↦ (simplexJacobian 3)ᵀ * Sigma * simplexJacobian 3 :=
    funext (inducedChartMatrix_const Sigma)
  rw [hconst, coordRiemannLowered_const, zero_div]

/-- `paperCurvatureFormula` vanishes identically for the 3-asset market-only metric. -/
theorem paperCurvatureFormula_simplexMarketOnly_dim3 (Sigma : Matrix (Fin 3) (Fin 3) ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    paperCurvatureFormula (inducedChartMatrix (fun _ ↦ Sigma)) u = 0 := by
  have hconst : (inducedChartMatrix (fun _ : EuclideanSpace ℝ (Fin 3) ↦ Sigma) :
      EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) =
      fun _ ↦ (simplexJacobian 3)ᵀ * Sigma * simplexJacobian 3 :=
    funext (inducedChartMatrix_const Sigma)
  rw [hconst, paperCurvatureFormula_const]

private lemma centroid3_coords :
    (simplexCentroidChartPt 3).1 0 = 1 / 3 ∧ (simplexCentroidChartPt 3).1 1 = 1 / 3 := by
  rw [simplexCentroidChartPt_def]
  simp only [simplexProject_apply, centroid_apply, Nat.cast_ofNat]
  norm_num

private lemma marketFisher_dim3_jets (Sigma : Matrix (Fin 3) (Fin 3) ℝ) (kappa : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    let gMF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      inducedChartMatrix (marketFisherMatrix Sigma kappa)
    let gPF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w)
    matrixMetricFirstJet gMF u = matrixMetricFirstJet gPF u ∧
      matrixMetricSecondJet gMF u = matrixMetricSecondJet gPF u := by
  intro gMF gPF
  have hfun (i j : Fin 2) :
      (fun z ↦ gMF z i j) =
        fun z ↦ ((simplexJacobian 3)ᵀ * Sigma * simplexJacobian 3) i j + gPF z i j := by
    ext z; dsimp only [gMF, gPF]; have hm := funext (marketFisherMatrix_def Sigma kappa)
    rw [hm, inducedChartMatrix_add, inducedChartMatrix_const, Matrix.add_apply]
  refine ⟨by ext k i j; rw [matrixMetricFirstJet_def, matrixMetricFirstJet_def, hfun i j,
    fderiv_const_add], ?_⟩
  ext m k i j; rw [matrixMetricSecondJet_def, matrixMetricSecondJet_def]
  simp_rw [hfun i j, fderiv_const_add]

/-- **Exact 3-asset centroid Gaussian curvature of the Market + Fisher metric** for an arbitrary
positive-definite covariance `Sigma` and `0 ≤ kappa`:
$K = \frac{81\,\kappa^2\,(g_{00} + g_{11} - g_{01})}{4\,(\det g)^2}$ at $u = (1/3, 1/3)$. -/
theorem gaussianCurvature_simplexMarketFisher_centroid_dim3 {Sigma : Matrix (Fin 3) (Fin 3) ℝ}
    (hSigma : Sigma.PosDef) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    let g : Matrix (Fin 2) (Fin 2) ℝ :=
      inducedChartMatrix (marketFisherMatrix Sigma kappa) (simplexCentroidChartPt 3).1
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa))
      (simplexCentroidWithMetric (simplexMarketFisherMetric hSigma hkappa)) =
    81 * kappa ^ 2 * (g 0 0 + g 1 1 - g 0 1) / (4 * g.det ^ 2) := by
  intro g
  let gMF : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    inducedChartMatrix (marketFisherMatrix Sigma kappa)
  let u₀ : EuclideanSpace ℝ (Fin 2) := (simplexCentroidChartPt 3).1
  have hu₀ : u₀ ∈ simplexChartOpens 3 := (simplexCentroidChartPt 3).2
  obtain ⟨hu0, hu1⟩ := centroid3_coords
  have hpos_all : ∀ x ∈ simplexChartOpens 3, (gMF x).PosDef :=
    fun _ hx ↦ posDef_inducedChartMatrix (marketFisherMatrix_posDef hSigma hkappa
      (mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1)
  let y' : TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3) gMF
        (contDiffOn_inducedChartMatrix_marketFisher Sigma kappa) hpos_all) :=
    simplexCentroidWithMetric (simplexMarketFisherMetric hSigma hkappa)
  change TauCeti.Manifold.gaussianCurvature (𝓡 2) _ y' = _
  have hy' : y'.ofWithMetric.1 = u₀ := rfl
  have hg_pos : g.PosDef := hpos_all u₀ hu₀
  have hsymm : g 1 0 = g 0 1 := by simpa using hg_pos.isHermitian.apply 0 1
  obtain ⟨hi00, hi11, hi01, hi10⟩ := inv_fin2_entries hsymm hg_pos.det_pos.ne'
  obtain ⟨hj1, hj2⟩ := marketFisher_dim3_jets Sigma kappa u₀
  obtain ⟨hd000, hd100, hd001, hd010, hd101, hd110, hd011, hd111, hdd0101, hdd0011, hdd1100⟩ :=
    pureFisherChartMatrix_dim3_jets kappa hu₀
  rw [gaussianCurvature_withMetric_open_dim2 y', hy',
    coordRiemannLowered_0110_eq_of_jet (contDiffOn_inducedChartMatrix_marketFisher Sigma kappa)
      hpos_all hu₀]
  dsimp only
  change ((matrixMetricSecondJet gMF u₀ 0 1 0 1 -
      2⁻¹ * matrixMetricSecondJet gMF u₀ 0 0 1 1 -
      2⁻¹ * matrixMetricSecondJet gMF u₀ 1 1 0 0) +
      ∑ p : Fin 2, ∑ q : Fin 2, g⁻¹ p q *
        ((2⁻¹ * (matrixMetricFirstJet gMF u₀ 0 1 p + matrixMetricFirstJet gMF u₀ 1 0 p -
          matrixMetricFirstJet gMF u₀ p 0 1)) *
         (2⁻¹ * (matrixMetricFirstJet gMF u₀ 0 1 q + matrixMetricFirstJet gMF u₀ 1 0 q -
          matrixMetricFirstJet gMF u₀ q 0 1)) -
         (2⁻¹ * (matrixMetricFirstJet gMF u₀ 0 0 p + matrixMetricFirstJet gMF u₀ 0 0 p -
          matrixMetricFirstJet gMF u₀ p 0 0)) *
         (2⁻¹ * (matrixMetricFirstJet gMF u₀ 1 1 q + matrixMetricFirstJet gMF u₀ 1 1 q -
          matrixMetricFirstJet gMF u₀ q 1 1)))) / g.det = _
  rw [hj1, hj2, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    hi00, hi11, hi01, hi10, hd000, hd100, hd001, hd010, hd101, hd110, hd011, hd111,
    hdd0101, hdd0011, hdd1100, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]
  have hdet_ne : g.det ≠ 0 := hg_pos.det_pos.ne'
  field_simp; ring

/-- For **every** positive-definite `Sigma` and `kappa > 0`, the 3-asset Market + Fisher manifold
has strictly positive intrinsic Gaussian curvature at the uniform centroid. -/
theorem gaussianCurvature_simplexMarketFisher_centroid_dim3_pos {Sigma : Matrix (Fin 3) (Fin 3) ℝ}
    (hSigma : Sigma.PosDef) {kappa : ℝ} (hkappa : 0 < kappa) :
    0 < TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexMarketFisherMetric hSigma hkappa.le))
      (simplexCentroidWithMetric (simplexMarketFisherMetric hSigma hkappa.le)) := by
  rw [gaussianCurvature_simplexMarketFisher_centroid_dim3 hSigma hkappa.le]
  let g : Matrix (Fin 2) (Fin 2) ℝ :=
    inducedChartMatrix (marketFisherMatrix Sigma kappa) (simplexCentroidChartPt 3).1
  have hg : g.PosDef := posDef_inducedChartMatrix (marketFisherMatrix_posDef hSigma hkappa.le
    (mem_openSimplexWeights_iff.mp
      (simplexEmbed_mem_openSimplexWeights_iff.mpr (simplexCentroidChartPt 3).2)).1)
  have hsymm : g 1 0 = g 0 1 := by simpa using hg.isHermitian.apply 0 1
  have hpos := ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos g).mp hg).2
  let v : EuclideanSpace ℝ (Fin 2) := euclideanBasis 2 0 - (2⁻¹ : ℝ) • euclideanBasis 2 1
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [v, euclideanBasis_apply] at h0
  have he1_ne : euclideanBasis 2 1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp [euclideanBasis_apply] at h1
  have hv_pos := hpos v hv_ne
  have he1_pos := hpos (euclideanBasis 2 1) he1_ne
  have hv_eval : inner ℝ v (Matrix.toEuclideanLin g v) = g 0 0 - g 0 1 + 4⁻¹ * g 1 1 := by
    rw [← TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
      TauCeti.Manifold.matrixBilinearForm_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, hsymm]
    simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclideanBasis_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero]; ring
  have he1_eval : inner ℝ (euclideanBasis 2 1) (Matrix.toEuclideanLin g (euclideanBasis 2 1)) =
      g 1 1 := by
    rw [← TauCeti.Manifold.matrixBilinearForm_eq_inner_toEuclideanLin,
      TauCeti.Manifold.matrixBilinearForm_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [euclideanBasis_apply]
  have htr : 0 < g 0 0 + g 1 1 - g 0 1 := by linarith
  have hdet_pos : 0 < g.det := hg.det_pos
  exact div_pos (mul_pos (by positivity) htr) (by positivity)

/-- For every positive-definite `Sigma` and `kappa > 0`, the Eq. (12) quotient at the 3-asset
centroid is strictly negative, explaining the negative sign reported in §6.2. -/
theorem paperCurvatureFormula_simplexMarketFisher_centroid_dim3_neg
    {Sigma : Matrix (Fin 3) (Fin 3) ℝ} (hSigma : Sigma.PosDef) {kappa : ℝ} (hkappa : 0 < kappa) :
    paperCurvatureFormula (inducedChartMatrix (marketFisherMatrix Sigma kappa))
      (simplexCentroidChartPt 3).1 < 0 := by
  let y' : TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3)
        (inducedChartMatrix (marketFisherMatrix Sigma kappa))
        (contDiffOn_inducedChartMatrix_marketFisher Sigma kappa)
        (fun _ hx ↦ posDef_inducedChartMatrix (marketFisherMatrix_posDef hSigma hkappa.le
          (mem_openSimplexWeights_iff.mp
            (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1))) :=
    simplexCentroidWithMetric (simplexMarketFisherMetric hSigma hkappa.le)
  have hneg := paperCurvatureFormula_eq_neg_gaussianCurvature y'
  change paperCurvatureFormula _ (simplexCentroidChartPt 3).1 = _ at hneg
  rw [hneg]
  exact neg_lt_zero.mpr (gaussianCurvature_simplexMarketFisher_centroid_dim3_pos hSigma hkappa)

private lemma marketFisher_smul_one_dim3_entries (s kappa : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      inducedChartMatrix (marketFisherMatrix (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) kappa)
    H z 0 0 = 2 * s + kappa * ((z 0)⁻¹ + (1 - z 0 - z 1)⁻¹) ∧
      H z 0 1 = s + kappa * (1 - z 0 - z 1)⁻¹ ∧
      H z 1 0 = s + kappa * (1 - z 0 - z 1)⁻¹ ∧
      H z 1 1 = 2 * s + kappa * ((z 1)⁻¹ + (1 - z 0 - z 1)⁻¹) := by
  intro H
  have hm := funext (marketFisherMatrix_def (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) kappa)
  obtain ⟨hp00, hp01, hp10, hp11⟩ := pureFisherChartMatrix_dim3_entries kappa z
  have hJ00 : simplexJacobian 3 0 0 = 1 := by rw [simplexJacobian_def]; simp
  have hJ01 : simplexJacobian 3 0 1 = 0 := by rw [simplexJacobian_def]; simp
  have hJ10 : simplexJacobian 3 1 0 = 0 := by rw [simplexJacobian_def]; simp
  have hJ11 : simplexJacobian 3 1 1 = 1 := by rw [simplexJacobian_def]; simp
  have hJ20 : simplexJacobian 3 2 0 = -1 := by rw [simplexJacobian_def]; simp
  have hJ21 : simplexJacobian 3 2 1 = -1 := by rw [simplexJacobian_def]; simp
  have hrow (a : Fin 3) (r t : Fin 2) :
      (∑ b : Fin 3, simplexJacobian 3 a r *
          (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) a b * simplexJacobian 3 b t) =
        s * simplexJacobian 3 a r * simplexJacobian 3 a t := by
    rw [Fin.sum_univ_three]
    fin_cases a <;>
      (dsimp; simp only [Matrix.one_apply, ↓reduceIte, Fin.reduceEq]; ring)
  have hs_mat (i j : Fin 2) :
      (inducedChartMatrix
        (fun _ : EuclideanSpace ℝ (Fin 3) ↦ s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
        EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) z i j =
        s * simplexJacobian 3 0 i * simplexJacobian 3 0 j +
        s * simplexJacobian 3 1 i * simplexJacobian 3 1 j +
        s * simplexJacobian 3 2 i * simplexJacobian 3 2 j := by
    rw [inducedChartMatrix_apply, Fin.sum_univ_three, hrow 0, hrow 1, hrow 2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [H]
    rw [hm, inducedChartMatrix_add, Matrix.add_apply, hs_mat 0 0, hp00, hJ00, hJ10, hJ20]
    ring
  · dsimp only [H]
    rw [hm, inducedChartMatrix_add, Matrix.add_apply, hs_mat 0 1, hp01,
      hJ00, hJ01, hJ10, hJ11, hJ20, hJ21]
    ring
  · dsimp only [H]
    rw [hm, inducedChartMatrix_add, Matrix.add_apply, hs_mat 1 0, hp10,
      hJ00, hJ01, hJ10, hJ11, hJ20, hJ21]
    ring
  · dsimp only [H]
    rw [hm, inducedChartMatrix_add, Matrix.add_apply, hs_mat 1 1, hp11, hJ01, hJ11, hJ21]
    ring

/-- Closed-form centroid Gaussian curvature for isotropic covariance `Sigma = s • 1` (`0 < s`):
$K_{\mathrm{MF}} = \frac{27\,\kappa^2}{4\,(s + 3\kappa)^3}$. -/
theorem gaussianCurvature_simplexMarketFisher_smul_one_centroid_dim3 {s kappa : ℝ}
    (hs : 0 < s) (hkappa : 0 ≤ kappa) :
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexMarketFisherMetric (posDef_smul_one 3 hs) hkappa))
      (simplexCentroidWithMetric (simplexMarketFisherMetric (posDef_smul_one 3 hs) hkappa)) =
    27 * kappa ^ 2 / (4 * (s + 3 * kappa) ^ 3) := by
  rw [gaussianCurvature_simplexMarketFisher_centroid_dim3 (posDef_smul_one 3 hs) hkappa]
  set u₀ : EuclideanSpace ℝ (Fin 2) := (simplexCentroidChartPt 3).1
  obtain ⟨hu0, hu1⟩ := centroid3_coords
  obtain ⟨h00, h01, h10, h11⟩ := marketFisher_smul_one_dim3_entries s kappa u₀
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    inducedChartMatrix (marketFisherMatrix (s • (1 : Matrix (Fin 3) (Fin 3) ℝ)) kappa) u₀
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M
  have hm00 : M 0 0 = 2 * s + kappa * ((u₀ 0)⁻¹ + (1 - u₀ 0 - u₀ 1)⁻¹) := h00
  have hm01 : M 0 1 = s + kappa * (1 - u₀ 0 - u₀ 1)⁻¹ := h01
  have hm10 : M 1 0 = s + kappa * (1 - u₀ 0 - u₀ 1)⁻¹ := h10
  have hm11 : M 1 1 = 2 * s + kappa * ((u₀ 1)⁻¹ + (1 - u₀ 0 - u₀ 1)⁻¹) := h11
  have hdet_val : M.det = 3 * (s + 3 * kappa) ^ 2 := by
    rw [hdet, hm00, hm01, hm10, hm11, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]
    ring
  have htr : M 0 0 + M 1 1 - M 0 1 = 3 * (s + 3 * kappa) := by
    rw [hm00, hm01, hm11, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  change 81 * kappa ^ 2 * (M 0 0 + M 1 1 - M 0 1) / (4 * M.det ^ 2) = _
  rw [htr, hdet_val]
  have hq : s + 3 * kappa ≠ 0 := by linarith
  field_simp; ring

private lemma instabilityPhi_crowdedPair01_jets (eta : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ instabilityPhi crowdedPair01 eta (simplexEmbed 3 z)
    φ u = 1 + eta * (u 0 * u 1) ∧
      (∀ k : Fin 2, fderiv ℝ φ u (euclideanBasis 2 k) =
        if k = 0 then eta * u 1 else eta * u 0) ∧
      (∀ m k : Fin 2,
        fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 k)) u (euclideanBasis 2 m) =
          if m = k then 0 else eta) := by
  intro φ
  have hφ_eq : φ = fun z ↦ 1 + eta * (z 0 * z 1) := by
    ext z; obtain ⟨h0, h1, _⟩ := simplexEmbed_dim3_coords z
    simp [φ, instabilityPhi_def, coholdingSum_def, crowdedPair01_def, h0, h1]
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hdf (z : EuclideanSpace ℝ (Fin 2)) : HasFDerivAt φ (eta • (z 0 • L1 + z 1 • L0)) z := by
    rw [hφ_eq]
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 * y 1)
        (z 0 • L1 + z 1 • L0) z := by
      have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) L0 z := L0.hasFDerivAt
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) L1 z := L1.hasFDerivAt
      convert h0.mul h1 using 1
    convert (hmul.const_mul eta).const_add (1 : ℝ) using 1
  have hd_eval (z : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
      fderiv ℝ φ z (euclideanBasis 2 k) = if k = 0 then eta * z 1 else eta * z 0 := by
    rw [(hdf z).fderiv]; fin_cases k <;> simp [L0, L1, euclideanBasis_apply]
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ eta * z 0) (eta • L0) u :=
    (L0.hasFDerivAt (x := u)).const_mul eta
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ eta * z 1) (eta • L1) u :=
    (L1.hasFDerivAt (x := u)).const_mul eta
  have hfn0 : (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 0)) = fun z ↦ eta * z 1 :=
    funext fun z ↦ by simpa using hd_eval z 0
  have hfn1 : (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 1)) = fun z ↦ eta * z 0 :=
    funext fun z ↦ by simpa using hd_eval z 1
  refine ⟨by rw [hφ_eq], fun k ↦ hd_eval u k, fun m k ↦ ?_⟩
  fin_cases k
  · change fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 0)) u (euclideanBasis 2 m) = _
    rw [hfn0, hd1.fderiv]; fin_cases m <;> simp [L1, euclideanBasis_apply]
  · change fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 1)) u (euclideanBasis 2 m) = _
    rw [hfn1, hd0.fderiv]; fin_cases m <;> simp [L0, euclideanBasis_apply]

private lemma smul_fun_jets_on_open
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hφ : ContDiff ℝ ∞ φ)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ H z i j) (simplexChartOpens 3))
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ simplexChartOpens 3) :
    (∀ k i j : Fin 2,
      matrixMetricFirstJet (fun z ↦ φ z • H z) u k i j =
        fderiv ℝ φ u (euclideanBasis 2 k) * H u i j + φ u * matrixMetricFirstJet H u k i j) ∧
    (∀ m k i j : Fin 2,
      matrixMetricSecondJet (fun z ↦ φ z • H z) u m k i j =
        fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 k)) u (euclideanBasis 2 m) * H u i j +
          fderiv ℝ φ u (euclideanBasis 2 k) * matrixMetricFirstJet H u m i j +
          fderiv ℝ φ u (euclideanBasis 2 m) * matrixMetricFirstJet H u k i j +
          φ u * matrixMetricSecondJet H u m k i j) := by
  have hle2 : ((1 + 1 : ℕ∞ω)) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hle1 : ((1 : ℕ∞ω)) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  have hφ_diff (z : EuclideanSpace ℝ (Fin 2)) : DifferentiableAt ℝ φ z :=
    ((hφ.of_le hle1).differentiable one_ne_zero) z
  have hH_at : ∀ {z : EuclideanSpace ℝ (Fin 2)}, z ∈ simplexChartOpens 3 →
      ∀ i j, ContDiffAt ℝ ∞ (fun w ↦ H w i j) z :=
    fun hz i j ↦ (hH i j).contDiffAt ((simplexChartOpens 3).isOpen.mem_nhds hz)
  have h1_all : ∀ {z : EuclideanSpace ℝ (Fin 2)}, z ∈ simplexChartOpens 3 → ∀ k i j : Fin 2,
      fderiv ℝ (fun w ↦ (φ w • H w) i j) z (euclideanBasis 2 k) =
        fderiv ℝ φ z (euclideanBasis 2 k) * H z i j +
          φ z * fderiv ℝ (fun w ↦ H w i j) z (euclideanBasis 2 k) := by
    intro z hz k i j
    have hH_diff := ((hH_at hz i j).of_le hle1).differentiableAt one_ne_zero
    have hmul : HasFDerivAt (fun w ↦ (φ w • H w) i j)
        (φ z • fderiv ℝ (fun w ↦ H w i j) z + H z i j • fderiv ℝ φ z) z := by
      convert (hφ_diff z).hasFDerivAt.mul hH_diff.hasFDerivAt using 1
    rw [hmul.fderiv]; simp [mul_comm (φ z)]; ring
  refine ⟨fun k i j ↦ by rw [matrixMetricFirstJet_def, h1_all hu k i j, matrixMetricFirstJet_def],
    fun m k i j ↦ ?_⟩
  have hev : (fun z ↦ fderiv ℝ (fun w ↦ (φ w • H w) i j) z (euclideanBasis 2 k)) =ᶠ[𝓝 u]
      fun z ↦ fderiv ℝ φ z (euclideanBasis 2 k) * H z i j +
        φ z * fderiv ℝ (fun w ↦ H w i j) z (euclideanBasis 2 k) :=
    Filter.eventually_of_mem ((simplexChartOpens 3).isOpen.mem_nhds hu) fun z hz ↦ h1_all hz k i j
  have hdφ_diff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 k)) u :=
    (((ContinuousLinearMap.apply ℝ ℝ (euclideanBasis 2 k)).contDiff.comp
      (hφ.fderiv_right (m := (1 : ℕ∞ω)) hle2)).differentiable one_ne_zero) u
  have hdH_diff :
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ H w i j) z (euclideanBasis 2 k)) u :=
    (((ContinuousLinearMap.apply ℝ ℝ (euclideanBasis 2 k)).contDiff.contDiffAt.comp u
      ((hH_at hu i j).fderiv_right (m := (1 : ℕ∞ω)) hle2)).differentiableAt one_ne_zero)
  have hH_diff := ((hH_at hu i j).of_le hle1).differentiableAt one_ne_zero
  have hsum : HasFDerivAt
      (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 k) * H z i j +
        φ z * fderiv ℝ (fun w ↦ H w i j) z (euclideanBasis 2 k))
      ((fderiv ℝ φ u (euclideanBasis 2 k) • fderiv ℝ (fun w ↦ H w i j) u +
        H u i j • fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 k)) u) +
        (φ u • fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ H w i j) z (euclideanBasis 2 k)) u +
          fderiv ℝ (fun w ↦ H w i j) u (euclideanBasis 2 k) • fderiv ℝ φ u)) u := by
    convert (hdφ_diff.hasFDerivAt.mul hH_diff.hasFDerivAt).add
      ((hφ_diff u).hasFDerivAt.mul hdH_diff.hasFDerivAt) using 1
  rw [matrixMetricSecondJet_def, hev.fderiv_eq, hsum.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, add_apply,
    matrixMetricFirstJet_def, matrixMetricSecondJet_def]; ring

private lemma endo_smul_one_centroid_jets (s kappa eta : ℝ) :
    let Sigma := s • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let gE : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      inducedChartMatrix (endoRiskMatrix Sigma kappa eta crowdedPair01)
    let u₀ : EuclideanSpace ℝ (Fin 2) := (simplexCentroidChartPt 3).1
    let a := 1 + eta / 9
    let q := s + 3 * kappa
    let dg := matrixMetricFirstJet gE u₀
    let ddg := matrixMetricSecondJet gE u₀
    gE u₀ 0 0 = 2 * a * q ∧ gE u₀ 0 1 = a * q ∧ gE u₀ 1 0 = a * q ∧ gE u₀ 1 1 = 2 * a * q ∧
      dg 0 0 0 = 2 * (eta / 3) * q ∧ dg 1 0 0 = 2 * (eta / 3) * q + 9 * kappa * a ∧
      dg 0 0 1 = (eta / 3) * q + 9 * kappa * a ∧ dg 0 1 0 = (eta / 3) * q + 9 * kappa * a ∧
      dg 1 0 1 = (eta / 3) * q + 9 * kappa * a ∧ dg 1 1 0 = (eta / 3) * q + 9 * kappa * a ∧
      dg 0 1 1 = 2 * (eta / 3) * q + 9 * kappa * a ∧ dg 1 1 1 = 2 * (eta / 3) * q ∧
      ddg 0 1 0 1 = eta * q + 6 * eta * kappa + 54 * kappa * a ∧
      ddg 0 0 1 1 = 6 * eta * kappa + 54 * kappa * a ∧
      ddg 1 1 0 0 = 6 * eta * kappa + 54 * kappa * a := by
  intro Sigma gE u₀ a q dg ddg
  have hu₀ : u₀ ∈ simplexChartOpens 3 := (simplexCentroidChartPt 3).2
  obtain ⟨hu0, hu1⟩ := centroid3_coords
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ instabilityPhi crowdedPair01 eta (simplexEmbed 3 z)
  let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    inducedChartMatrix (marketFisherMatrix Sigma kappa)
  have hgE_eq : gE = fun z ↦ φ z • H z := by
    ext z i j
    have he := funext (endoRiskMatrix_def Sigma kappa eta crowdedPair01)
    change inducedChartMatrix (endoRiskMatrix Sigma kappa eta crowdedPair01) z i j = _
    rw [he, inducedChartMatrix_smul_fun]
  obtain ⟨hφ0, hdφ, hddφ⟩ := instabilityPhi_crowdedPair01_jets eta u₀
  obtain ⟨hsmul1, hsmul2⟩ := smul_fun_jets_on_open
    (contDiff_instabilityPhi_embed crowdedPair01 eta)
    (contDiffOn_inducedChartMatrix_marketFisher Sigma kappa) hu₀
  obtain ⟨hjH1, hjH2⟩ := marketFisher_dim3_jets Sigma kappa u₀
  obtain ⟨hH00, hH01, hH10, hH11⟩ := marketFisher_smul_one_dim3_entries s kappa u₀
  obtain ⟨hd000, hd100, hd001, hd010, hd101, hd110, hd011, hd111, hdd0101, hdd0011, hdd1100⟩ :=
    pureFisherChartMatrix_dim3_jets kappa hu₀
  have ha_eq : φ u₀ = a := by
    change instabilityPhi crowdedPair01 eta (simplexEmbed 3 u₀) = 1 + eta * (u₀ 0 * u₀ 1) at hφ0
    dsimp only [φ, a]; rw [hφ0, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hdφ0 : fderiv ℝ φ u₀ (euclideanBasis 2 0) = eta / 3 := by
    dsimp only [φ]; rw [hdφ 0]; simp only [↓reduceIte, show u₀ 1 = 1 / 3 from hu1]; ring
  have hdφ1 : fderiv ℝ φ u₀ (euclideanBasis 2 1) = eta / 3 := by
    dsimp only [φ]; rw [hdφ 1]
    simp only [one_ne_zero, ↓reduceIte, show u₀ 0 = 1 / 3 from hu0]; ring
  have hddφ01 : fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 1)) u₀ (euclideanBasis 2 0) =
      eta := by simpa using hddφ 0 1
  have hddφ00 : fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 0)) u₀ (euclideanBasis 2 0) =
      0 := by simpa using hddφ 0 0
  have hddφ11 : fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 1)) u₀ (euclideanBasis 2 1) =
      0 := by simpa using hddφ 1 1
  have hH00' : H u₀ 0 0 = 2 * q := by
    dsimp only [H, Sigma]; rw [hH00, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]
    dsimp only [q]; ring
  have hH01' : H u₀ 0 1 = q := by
    dsimp only [H, Sigma]; rw [hH01, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]
    dsimp only [q]; ring
  have hH10' : H u₀ 1 0 = q := by
    dsimp only [H, Sigma]; rw [hH10, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]
    dsimp only [q]; ring
  have hH11' : H u₀ 1 1 = 2 * q := by
    dsimp only [H, Sigma]; rw [hH11, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]
    dsimp only [q]; ring
  have hdj (k i j : Fin 2) :
      matrixMetricFirstJet gE u₀ k i j =
        fderiv ℝ φ u₀ (euclideanBasis 2 k) * H u₀ i j + φ u₀ * matrixMetricFirstJet H u₀ k i j := by
    rw [hgE_eq, hsmul1]
  have hddj (m k i j : Fin 2) :
      matrixMetricSecondJet gE u₀ m k i j =
        fderiv ℝ (fun z ↦ fderiv ℝ φ z (euclideanBasis 2 k)) u₀ (euclideanBasis 2 m) * H u₀ i j +
          fderiv ℝ φ u₀ (euclideanBasis 2 k) * matrixMetricFirstJet H u₀ m i j +
          fderiv ℝ φ u₀ (euclideanBasis 2 m) * matrixMetricFirstJet H u₀ k i j +
          φ u₀ * matrixMetricSecondJet H u₀ m k i j := by
    rw [hgE_eq, hsmul2]
  have hj1_val (k i j : Fin 2) :
      matrixMetricFirstJet H u₀ k i j =
        matrixMetricFirstJet
          (inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w))
          u₀ k i j := by
    dsimp only [H]; rw [hjH1]
  have hj2_val (m k i j : Fin 2) :
      matrixMetricSecondJet H u₀ m k i j =
        matrixMetricSecondJet
          (inducedChartMatrix (fun w : EuclideanSpace ℝ (Fin 3) ↦ kappa • fisherDiagMatrix w))
          u₀ m k i j := by
    dsimp only [H]; rw [hjH2]
  have hd000' : matrixMetricFirstJet H u₀ 0 0 0 = 0 := by
    rw [hj1_val, hd000, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hd111' : matrixMetricFirstJet H u₀ 1 1 1 = 0 := by
    rw [hj1_val, hd111, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hd100' : matrixMetricFirstJet H u₀ 1 0 0 = 9 * kappa := by
    rw [hj1_val, hd100, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hd001' : matrixMetricFirstJet H u₀ 0 0 1 = 9 * kappa := by
    rw [hj1_val, hd001, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hd010' : matrixMetricFirstJet H u₀ 0 1 0 = 9 * kappa := by
    rw [hj1_val, hd010, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hd101' : matrixMetricFirstJet H u₀ 1 0 1 = 9 * kappa := by
    rw [hj1_val, hd101, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hd110' : matrixMetricFirstJet H u₀ 1 1 0 = 9 * kappa := by
    rw [hj1_val, hd110, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hd011' : matrixMetricFirstJet H u₀ 0 1 1 = 9 * kappa := by
    rw [hj1_val, hd011, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hdd0101' : matrixMetricSecondJet H u₀ 0 1 0 1 = 54 * kappa := by
    rw [hj2_val, hdd0101, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hdd0011' : matrixMetricSecondJet H u₀ 0 0 1 1 = 54 * kappa := by
    rw [hj2_val, hdd0011, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  have hdd1100' : matrixMetricSecondJet H u₀ 1 1 0 0 = 54 * kappa := by
    rw [hj2_val, hdd1100, show u₀ 0 = 1 / 3 from hu0, show u₀ 1 = 1 / 3 from hu1]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgE_eq]; dsimp only; rw [Matrix.smul_apply, smul_eq_mul, ha_eq, hH00']; ring
  · rw [hgE_eq]; dsimp only; rw [Matrix.smul_apply, smul_eq_mul, ha_eq, hH01']
  · rw [hgE_eq]; dsimp only; rw [Matrix.smul_apply, smul_eq_mul, ha_eq, hH10']
  · rw [hgE_eq]; dsimp only; rw [Matrix.smul_apply, smul_eq_mul, ha_eq, hH11']; ring
  · dsimp only [dg]; rw [hdj, hdφ0, hH00', ha_eq, hd000']; ring
  · dsimp only [dg]; rw [hdj, hdφ1, hH00', ha_eq, hd100']; ring
  · dsimp only [dg]; rw [hdj, hdφ0, hH01', ha_eq, hd001']; ring
  · dsimp only [dg]; rw [hdj, hdφ0, hH10', ha_eq, hd010']; ring
  · dsimp only [dg]; rw [hdj, hdφ1, hH01', ha_eq, hd101']; ring
  · dsimp only [dg]; rw [hdj, hdφ1, hH10', ha_eq, hd110']; ring
  · dsimp only [dg]; rw [hdj, hdφ0, hH11', ha_eq, hd011']; ring
  · dsimp only [dg]; rw [hdj, hdφ1, hH11', ha_eq, hd111']; ring
  · dsimp only [ddg]; rw [hddj, hddφ01, hH01', hdφ0, hdφ1, hd001', hd101', ha_eq, hdd0101']; ring
  · dsimp only [ddg]; rw [hddj, hddφ00, hH11', hdφ0, hd011', ha_eq, hdd0011']; ring
  · dsimp only [ddg]; rw [hddj, hddφ11, hH00', hdφ1, hd100', ha_eq, hdd1100']; ring

/-- **Exact closed-form 3-asset centroid Gaussian curvature of the Endogenous Risk Metric** for
isotropic covariance `Sigma = s • 1` (`0 < s`), `0 ≤ kappa`, `0 ≤ eta`, and `C = {(0, 1)}`:
$K_{\mathrm{endo}} = \frac{243\,\kappa^2}{4\,(9 + \eta)\,(s + 3\kappa)^3}
+ \frac{27\,\eta\,(9 + 2\eta)}{(9 + \eta)^3\,(s + 3\kappa)}$. -/
theorem gaussianCurvature_simplexEndo_smul_one_centroid_dim3 {s kappa eta : ℝ}
    (hs : 0 < s) (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta) :
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexEndoMetric (posDef_smul_one 3 hs) hkappa heta crowdedPair01))
      (simplexCentroidWithMetric
        (simplexEndoMetric (posDef_smul_one 3 hs) hkappa heta crowdedPair01)) =
    243 * kappa ^ 2 / (4 * (9 + eta) * (s + 3 * kappa) ^ 3) +
      27 * eta * (9 + 2 * eta) / ((9 + eta) ^ 3 * (s + 3 * kappa)) := by
  let Sigma := s • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hSigma : Sigma.PosDef := posDef_smul_one 3 hs
  let u₀ : EuclideanSpace ℝ (Fin 2) := (simplexCentroidChartPt 3).1
  have hu₀ : u₀ ∈ simplexChartOpens 3 := (simplexCentroidChartPt 3).2
  let gE : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    inducedChartMatrix (endoRiskMatrix Sigma kappa eta crowdedPair01)
  have hpos_all : ∀ x ∈ simplexChartOpens 3, (gE x).PosDef :=
    fun _ hx ↦ posDef_inducedChartMatrix (endoRiskMatrix_posDef hSigma hkappa heta crowdedPair01
      (mem_openSimplexWeights_iff.mp (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1)
  let y' : TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3) gE
        (contDiffOn_inducedChartMatrix_endoRisk Sigma kappa eta crowdedPair01) hpos_all) :=
    simplexCentroidWithMetric (simplexEndoMetric hSigma hkappa heta crowdedPair01)
  change TauCeti.Manifold.gaussianCurvature (𝓡 2) _ y' = _
  have hy' : y'.ofWithMetric.1 = u₀ := rfl
  have hgE_pos : (gE u₀).PosDef := hpos_all u₀ hu₀
  have hsymm : gE u₀ 1 0 = gE u₀ 0 1 := by simpa using hgE_pos.isHermitian.apply 0 1
  obtain ⟨hi00, hi11, hi01, hi10⟩ := inv_fin2_entries hsymm hgE_pos.det_pos.ne'
  obtain ⟨he00, he01, he10, he11, hd000, hd100, hd001, hd010, hd101, hd110, hd011, hd111,
    hdd0101, hdd0011, hdd1100⟩ := endo_smul_one_centroid_jets s kappa eta
  have he00' : gE u₀ 0 0 = 2 * (1 + eta / 9) * (s + 3 * kappa) := he00
  have he01' : gE u₀ 0 1 = (1 + eta / 9) * (s + 3 * kappa) := he01
  have he10' : gE u₀ 1 0 = (1 + eta / 9) * (s + 3 * kappa) := he10
  have he11' : gE u₀ 1 1 = 2 * (1 + eta / 9) * (s + 3 * kappa) := he11
  have hd000' : matrixMetricFirstJet gE u₀ 0 0 0 = 2 * (eta / 3) * (s + 3 * kappa) := hd000
  have hd100' : matrixMetricFirstJet gE u₀ 1 0 0 =
      2 * (eta / 3) * (s + 3 * kappa) + 9 * kappa * (1 + eta / 9) := hd100
  have hd001' : matrixMetricFirstJet gE u₀ 0 0 1 =
      (eta / 3) * (s + 3 * kappa) + 9 * kappa * (1 + eta / 9) := hd001
  have hd010' : matrixMetricFirstJet gE u₀ 0 1 0 =
      (eta / 3) * (s + 3 * kappa) + 9 * kappa * (1 + eta / 9) := hd010
  have hd101' : matrixMetricFirstJet gE u₀ 1 0 1 =
      (eta / 3) * (s + 3 * kappa) + 9 * kappa * (1 + eta / 9) := hd101
  have hd110' : matrixMetricFirstJet gE u₀ 1 1 0 =
      (eta / 3) * (s + 3 * kappa) + 9 * kappa * (1 + eta / 9) := hd110
  have hd011' : matrixMetricFirstJet gE u₀ 0 1 1 =
      2 * (eta / 3) * (s + 3 * kappa) + 9 * kappa * (1 + eta / 9) := hd011
  have hd111' : matrixMetricFirstJet gE u₀ 1 1 1 = 2 * (eta / 3) * (s + 3 * kappa) := hd111
  have hdd0101' : matrixMetricSecondJet gE u₀ 0 1 0 1 =
      eta * (s + 3 * kappa) + 6 * eta * kappa + 54 * kappa * (1 + eta / 9) := hdd0101
  have hdd0011' : matrixMetricSecondJet gE u₀ 0 0 1 1 =
      6 * eta * kappa + 54 * kappa * (1 + eta / 9) := hdd0011
  have hdd1100' : matrixMetricSecondJet gE u₀ 1 1 0 0 =
      6 * eta * kappa + 54 * kappa * (1 + eta / 9) := hdd1100
  have hdet_eval : (gE u₀).det = 3 * (1 + eta / 9) ^ 2 * (s + 3 * kappa) ^ 2 := by
    rw [Matrix.det_fin_two, he00', he01', he10', he11']; ring
  rw [gaussianCurvature_withMetric_open_dim2 y', hy',
    coordRiemannLowered_0110_eq_of_jet
      (contDiffOn_inducedChartMatrix_endoRisk Sigma kappa eta crowdedPair01) hpos_all hu₀]
  dsimp only
  change ((matrixMetricSecondJet gE u₀ 0 1 0 1 - 2⁻¹ * matrixMetricSecondJet gE u₀ 0 0 1 1 -
      2⁻¹ * matrixMetricSecondJet gE u₀ 1 1 0 0) + ∑ p : Fin 2, ∑ q : Fin 2,
      (gE u₀)⁻¹ p q * ((2⁻¹ * (matrixMetricFirstJet gE u₀ 0 1 p + matrixMetricFirstJet gE u₀ 1 0 p -
        matrixMetricFirstJet gE u₀ p 0 1)) * (2⁻¹ * (matrixMetricFirstJet gE u₀ 0 1 q +
          matrixMetricFirstJet gE u₀ 1 0 q - matrixMetricFirstJet gE u₀ q 0 1)) -
        (2⁻¹ * (matrixMetricFirstJet gE u₀ 0 0 p + matrixMetricFirstJet gE u₀ 0 0 p -
          matrixMetricFirstJet gE u₀ p 0 0)) * (2⁻¹ * (matrixMetricFirstJet gE u₀ 1 1 q +
            matrixMetricFirstJet gE u₀ 1 1 q - matrixMetricFirstJet gE u₀ q 1 1)))) /
      (gE u₀).det = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hi00, hi11, hi01, hi10,
    he00', he01', he11', hdet_eval, hd000', hd100', hd001', hd010', hd101', hd110', hd011',
    hd111', hdd0101', hdd0011', hdd1100']
  have h9e : 9 + eta ≠ 0 := by linarith
  have hq : s + 3 * kappa ≠ 0 := by linarith
  have ha_ne : 1 + eta / 9 ≠ 0 := by linarith
  field_simp; ring

/-- **Strict centroid warpage amplification from endogenous crowding (§6.2):** for `0 < s`,
`0 ≤ kappa`, and `0 < eta ≤ 54` (including the benchmark `eta = 25`), `K_MF < K_endo` at the
3-asset centroid. -/
theorem gaussianCurvature_simplexMarketFisher_lt_simplexEndo_centroid {s kappa eta : ℝ}
    (hs : 0 < s) (hkappa : 0 ≤ kappa) (heta : 0 < eta) (heta_ub : eta ≤ 54) :
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexMarketFisherMetric (posDef_smul_one 3 hs) hkappa))
      (simplexCentroidWithMetric (simplexMarketFisherMetric (posDef_smul_one 3 hs) hkappa)) <
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric
        (simplexEndoMetric (posDef_smul_one 3 hs) hkappa heta.le crowdedPair01))
      (simplexCentroidWithMetric
        (simplexEndoMetric (posDef_smul_one 3 hs) hkappa heta.le crowdedPair01)) := by
  rw [gaussianCurvature_simplexMarketFisher_smul_one_centroid_dim3 hs hkappa,
    gaussianCurvature_simplexEndo_smul_one_centroid_dim3 hs hkappa heta.le]
  let q := s + 3 * kappa
  have hq : 0 < q := by dsimp [q]; linarith
  have h9e : 0 < 9 + eta := by linarith
  suffices hpos : 0 < 243 * kappa ^ 2 / (4 * (9 + eta) * q ^ 3) +
      27 * eta * (9 + 2 * eta) / ((9 + eta) ^ 3 * q) - 27 * kappa ^ 2 / (4 * q ^ 3) by
    dsimp [q] at hpos; linarith
  have hcombine : 243 * kappa ^ 2 / (4 * (9 + eta) * q ^ 3) +
      27 * eta * (9 + 2 * eta) / ((9 + eta) ^ 3 * q) - 27 * kappa ^ 2 / (4 * q ^ 3) =
      eta * (108 * (9 + 2 * eta) * q ^ 2 - 27 * kappa ^ 2 * (9 + eta) ^ 2) /
        (4 * (9 + eta) ^ 3 * q ^ 3) := by
    have h9ne := h9e.ne'; have hqne := hq.ne'; field_simp; ring
  rw [hcombine]
  have h3k_lt : 3 * kappa < q := by dsimp [q]; linarith
  have hsq : 9 * kappa ^ 2 ≤ q ^ 2 := by nlinarith
  have hpoly : 3 * (9 + eta) ^ 2 < 108 * (9 + 2 * eta) := by
    have : 108 * (9 + 2 * eta) - 3 * (9 + eta) ^ 2 = 3 * (54 - eta) * eta + 729 := by ring
    nlinarith
  exact div_pos (mul_pos heta (by nlinarith)) (by positivity)

/-- **Concrete 3-asset centroid warpage hierarchy at the paper's benchmark `eta = 25`**
(`Sigma = 1`, `kappa = 1`, `eta = 25`, `C = {(0, 1)}`), certifying both
$0 = K_{\mathrm{market}} < K_{\mathrm{MF}} = 27/256 < K_{\mathrm{endo}} = 707427 / 2515456$ and
$K^{\mathrm{Eq.(12)}}_{\mathrm{endo}} < K^{\mathrm{Eq.(12)}}_{\mathrm{MF}} <
K^{\mathrm{Eq.(12)}}_{\mathrm{market}} = 0$ (§6.2). -/
theorem centroid_warpage_hierarchy_benchmark_dim3 :
    let Sigma := (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let hI : Sigma.PosDef := posDef_smul_one 3 one_pos
    let u₀ := (simplexCentroidChartPt 3).1
    TauCeti.Manifold.gaussianCurvature (𝓡 2)
        (TauCeti.WithMetric (simplexMarketOnlyMetric hI))
        (simplexCentroidWithMetric (simplexMarketOnlyMetric hI)) = 0 ∧
      TauCeti.Manifold.gaussianCurvature (𝓡 2)
        (TauCeti.WithMetric (simplexMarketFisherMetric hI zero_le_one))
        (simplexCentroidWithMetric (simplexMarketFisherMetric hI zero_le_one)) = 27 / 256 ∧
      TauCeti.Manifold.gaussianCurvature (𝓡 2)
        (TauCeti.WithMetric
          (simplexEndoMetric hI zero_le_one (by norm_num : (0 : ℝ) ≤ 25) crowdedPair01))
        (simplexCentroidWithMetric
          (simplexEndoMetric hI zero_le_one (by norm_num : (0 : ℝ) ≤ 25) crowdedPair01)) =
        707427 / 2515456 ∧
      paperCurvatureFormula
        (inducedChartMatrix (endoRiskMatrix Sigma 1 25 crowdedPair01)) u₀ <
        paperCurvatureFormula (inducedChartMatrix (marketFisherMatrix Sigma 1)) u₀ ∧
      paperCurvatureFormula (inducedChartMatrix (marketFisherMatrix Sigma 1)) u₀ <
        paperCurvatureFormula (inducedChartMatrix (fun _ ↦ Sigma)) u₀ := by
  intro Sigma hI u₀
  have hMF_val : TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric (simplexMarketFisherMetric hI zero_le_one))
      (simplexCentroidWithMetric (simplexMarketFisherMetric hI zero_le_one)) = 27 / 256 := by
    rw [gaussianCurvature_simplexMarketFisher_smul_one_centroid_dim3 one_pos zero_le_one]; norm_num
  have hEndo_val : TauCeti.Manifold.gaussianCurvature (𝓡 2)
      (TauCeti.WithMetric
        (simplexEndoMetric hI zero_le_one (by norm_num : (0 : ℝ) ≤ 25) crowdedPair01))
      (simplexCentroidWithMetric
        (simplexEndoMetric hI zero_le_one (by norm_num : (0 : ℝ) ≤ 25) crowdedPair01)) =
      707427 / 2515456 := by
    rw [gaussianCurvature_simplexEndo_smul_one_centroid_dim3 one_pos zero_le_one (by norm_num)]
    norm_num
  let yMF : TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3)
        (inducedChartMatrix (marketFisherMatrix Sigma 1))
        (contDiffOn_inducedChartMatrix_marketFisher Sigma 1)
        (fun _ hx ↦ posDef_inducedChartMatrix (marketFisherMatrix_posDef hI zero_le_one
          (mem_openSimplexWeights_iff.mp
            (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1))) :=
    simplexCentroidWithMetric (simplexMarketFisherMetric hI zero_le_one)
  let yEndo : TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3)
        (inducedChartMatrix (endoRiskMatrix Sigma 1 25 crowdedPair01))
        (contDiffOn_inducedChartMatrix_endoRisk Sigma 1 25 crowdedPair01)
        (fun _ hx ↦ posDef_inducedChartMatrix (endoRiskMatrix_posDef hI zero_le_one
          (by norm_num) crowdedPair01 (mem_openSimplexWeights_iff.mp
            (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1))) :=
    simplexCentroidWithMetric
      (simplexEndoMetric hI zero_le_one (by norm_num : (0 : ℝ) ≤ 25) crowdedPair01)
  have hpMF : paperCurvatureFormula (inducedChartMatrix (marketFisherMatrix Sigma 1)) u₀ =
      -(27 / 256 : ℝ) :=
    (paperCurvatureFormula_eq_neg_gaussianCurvature yMF).trans (congrArg Neg.neg hMF_val)
  have hpEndo :
      paperCurvatureFormula (inducedChartMatrix (endoRiskMatrix Sigma 1 25 crowdedPair01)) u₀ =
        -(707427 / 2515456 : ℝ) :=
    (paperCurvatureFormula_eq_neg_gaussianCurvature yEndo).trans (congrArg Neg.neg hEndo_val)
  refine ⟨gaussianCurvature_simplexMarketOnly_dim3 hI _, hMF_val, hEndo_val, ?_, ?_⟩
  · rw [hpEndo, hpMF]; norm_num
  · rw [hpMF, paperCurvatureFormula_simplexMarketOnly_dim3]; norm_num

end CentroidCurvatureAndHierarchy

/-! ### 2. Three-Asset Endogenous Crowding Detour Strictly Beats Direct Rebalancing (§4.3 & §6.2) -/

section ThreeAssetCrowdingDetour

/-- Lifts an ambient portfolio trajectory `c : ℝ → EuclideanSpace ℝ (Fin n)` into
`TauCeti.WithMetric gM` whenever `c t ∈ openSimplexWeights n` (defaulting to
`simplexCentroidWithMetric gM` outside `openSimplexWeights n`). -/
def liftSimplexCurve {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : TauCeti.WithMetric gM :=
  @dite _ (c t ∈ openSimplexWeights n) (Classical.propDecidable _)
    (fun hw ↦ TauCeti.WithMetric.toWithMetric gM
      ⟨simplexProject n (c t), simplexEmbed_mem_openSimplexWeights_iff.mp
        ((simplexEmbed_simplexProject_of_sum_eq_one hw.2).symm ▸ hw)⟩)
    (fun _ ↦ simplexCentroidWithMetric gM)

/-- Definitional unfolding of `liftSimplexCurve`. -/
theorem liftSimplexCurve_def {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    (c : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    liftSimplexCurve gM c t =
      @dite _ (c t ∈ openSimplexWeights n) (Classical.propDecidable _)
        (fun hw ↦ TauCeti.WithMetric.toWithMetric gM
          ⟨simplexProject n (c t), simplexEmbed_mem_openSimplexWeights_iff.mp
            ((simplexEmbed_simplexProject_of_sum_eq_one hw.2).symm ▸ hw)⟩)
        (fun _ ↦ simplexCentroidWithMetric gM) := by
  rfl

private lemma liftSimplexCurve_eq_of_eq {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (h : c₁ t = c₂ t) :
    liftSimplexCurve gM c₁ t = liftSimplexCurve gM c₂ t := by
  rw [liftSimplexCurve_def, liftSimplexCurve_def, h]

private lemma ofWithMetric_liftSimplexCurve {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hc : c t ∈ openSimplexWeights n) :
    (liftSimplexCurve gM c t).ofWithMetric.1 = simplexProject n (c t) := by
  simp [liftSimplexCurve_def, hc]

private lemma simplexEmbed_liftSimplexCurve {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hc : c t ∈ openSimplexWeights n) :
    simplexEmbed n (liftSimplexCurve gM c t).ofWithMetric.1 = c t := by
  rw [ofWithMetric_liftSimplexCurve gM hc, simplexEmbed_simplexProject_of_sum_eq_one hc.2]

private lemma contDiffOn_one_liftSimplexCurve {n : ℕ} [NeZero n] {m : ℕ∞ω}
    (gM : Bundle.ContMDiffRiemannianMetric (𝓡 (n - 1)) m (EuclideanSpace ℝ (Fin (n - 1)))
      (fun x : simplexChartOpens n ↦ TangentSpace (𝓡 (n - 1)) x))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc_smooth : ContDiff ℝ ∞ c)
    {s : Set ℝ} (hc_mem : ∀ t ∈ s, c t ∈ openSimplexWeights n) :
    ContDiffOn ℝ 1 (Subtype.val ∘ TauCeti.WithMetric.ofWithMetric ∘ liftSimplexCurve gM c) s :=
  (((simplexProject n).contDiff.comp hc_smooth).contDiffOn.of_le
    (WithTop.coe_le_coe.mpr le_top)).congr fun _ ht ↦ ofWithMetric_liftSimplexCurve gM (hc_mem _ ht)

private lemma transitionRisk_liftSimplexCurve_endo_eq_integral {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    {kappa eta : ℝ} (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta) (C : Finset (Fin n × Fin n))
    {c : ℝ → EuclideanSpace ℝ (Fin n)} (hc_smooth : ContDiff ℝ ∞ c)
    {a b : ℝ} (hab : a < b) (hc_mem : ∀ t ∈ Set.Icc a b, c t ∈ openSimplexWeights n) :
    transitionRisk (simplexEndoMetric hSigma hkappa heta C)
      (liftSimplexCurve (simplexEndoMetric hSigma hkappa heta C) c) a b =
      ∫ t in a..b, √(inner ℝ (deriv c t)
        (Matrix.toEuclideanLin (endoRiskMatrix Sigma kappa eta C (c t)) (deriv c t))) := by
  let gM := simplexEndoMetric hSigma hkappa heta C
  rw [transitionRisk_simplexEndo_eq_integral hSigma hkappa heta C _ hab.le
    (contDiffOn_one_liftSimplexCurve gM hc_smooth hc_mem)]
  have hEq : Set.EqOn (fun τ ↦ simplexEmbed n (liftSimplexCurve gM c τ).ofWithMetric.1) c
      (Set.Icc a b) := fun _ hτ ↦ simplexEmbed_liftSimplexCurve gM (hc_mem _ hτ)
  have hc_diff : Differentiable ℝ c :=
    (hc_smooth.of_le (m := (1 : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero
  refine intervalIntegral.integral_congr fun t ht_u ↦ ?_
  have ht : t ∈ Set.Icc a b := Set.uIcc_of_le hab.le ▸ ht_u
  have hd : derivWithin (fun τ ↦ simplexEmbed n (liftSimplexCurve gM c τ).ofWithMetric.1)
      (Set.Icc a b) t = deriv c t :=
    (derivWithin_congr hEq (hEq ht)).trans
      ((hc_diff t).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht))
  rw [hd, simplexEmbed_liftSimplexCurve gM (hc_mem t ht)]

/-- Concentrated starting portfolio $A = (0.998, 0.001, 0.001)$ near crowded asset `0`. -/
def crowdedStartA : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 998 / 1000 else 1 / 1000)

/-- Definitional unfolding of `crowdedStartA`. -/
theorem crowdedStartA_def :
    crowdedStartA = WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 998 / 1000 else 1 / 1000) := by
  rfl

/-- Coordinate evaluation of `crowdedStartA`. -/
@[simp, grind =]
theorem crowdedStartA_apply (i : Fin 3) :
    crowdedStartA i = if i = 0 then 998 / 1000 else 1 / 1000 := by
  rfl

/-- Concentrated target portfolio $B = (0.001, 0.998, 0.001)$ near crowded asset `1`. -/
def crowdedTargetB : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 1 then 998 / 1000 else 1 / 1000)

/-- Definitional unfolding of `crowdedTargetB`. -/
theorem crowdedTargetB_def :
    crowdedTargetB = WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 1 then 998 / 1000 else 1 / 1000) := by
  rfl

/-- Coordinate evaluation of `crowdedTargetB`. -/
@[simp, grind =]
theorem crowdedTargetB_apply (i : Fin 3) :
    crowdedTargetB i = if i = 1 then 998 / 1000 else 1 / 1000 := by
  rfl

/-- Uncorrelated safe-haven portfolio $P_2 = (0.001, 0.001, 0.998)$ concentrated in asset `2`. -/
def safeAssetPortfolio : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then 998 / 1000 else 1 / 1000)

/-- Definitional unfolding of `safeAssetPortfolio`. -/
theorem safeAssetPortfolio_def :
    safeAssetPortfolio =
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then 998 / 1000 else 1 / 1000) := by
  rfl

/-- Coordinate evaluation of `safeAssetPortfolio`. -/
@[simp, grind =]
theorem safeAssetPortfolio_apply (i : Fin 3) :
    safeAssetPortfolio i = if i = 2 then 998 / 1000 else 1 / 1000 := by
  rfl

/-- Smooth polynomial detour trajectory
$p_{\mathrm{detour}}(t) = (1 - t)^4 A + (1 - (1 - t)^4 - t^4) P_2 + t^4 B$ bowing into asset `2`. -/
def detourWeights (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - t) ^ 4 • crowdedStartA + (1 - (1 - t) ^ 4 - t ^ 4) • safeAssetPortfolio +
    t ^ 4 • crowdedTargetB

/-- Definitional unfolding of `detourWeights`. -/
theorem detourWeights_def (t : ℝ) :
    detourWeights t = (1 - t) ^ 4 • crowdedStartA +
      (1 - (1 - t) ^ 4 - t ^ 4) • safeAssetPortfolio + t ^ 4 • crowdedTargetB := by
  rfl

/-- `detourWeights` starts at `crowdedStartA` at `t = 0`. -/
@[simp, grind =]
theorem detourWeights_zero : detourWeights 0 = crowdedStartA := by ext i; simp [detourWeights_def]

/-- `detourWeights` reaches `crowdedTargetB` at `t = 1`. -/
@[simp, grind =]
theorem detourWeights_one : detourWeights 1 = crowdedTargetB := by ext i; simp [detourWeights_def]

/-- `detourWeights` is `C^∞` on `ℝ`. -/
theorem contDiff_detourWeights : ContDiff ℝ ∞ detourWeights := by
  have hp : ContDiff ℝ ∞ (fun t : ℝ ↦ (1 - t) ^ 4) := (contDiff_const.sub contDiff_id).pow 4
  have hq : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 4) := contDiff_id.pow 4
  exact ((hp.smul contDiff_const).add (((contDiff_const.sub hp).sub hq).smul contDiff_const)).add
    (hq.smul contDiff_const)

/-- At `t = 1 / 2`, `detourWeights` routes strictly more weight into uncorrelated asset `2` than
`directPath` (`1 / 1000 < 7007 / 8000`). -/
theorem detourWeights_midpoint_gt_directPath :
    directPath crowdedStartA crowdedTargetB (1 / 2) 2 < detourWeights (1 / 2) 2 := by
  simp only [directPath_def, detourWeights_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    crowdedStartA_apply, crowdedTargetB_apply, safeAssetPortfolio_apply]
  norm_num

/-- Every point of `detourWeights` on `[0, 1]` lies in `openSimplexWeights 3` with all coordinates
at least `1 / 1000`. -/
theorem detourWeights_mem_openSimplexWeights {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    detourWeights t ∈ openSimplexWeights 3 ∧ ∀ i : Fin 3, (1 / 1000 : ℝ) ≤ detourWeights t i := by
  have hp0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hp1 : 1 - t ≤ 1 := by linarith [ht.1]
  have hp4_nn : 0 ≤ (1 - t) ^ 4 := pow_nonneg hp0 4
  have hq4_nn : 0 ≤ t ^ 4 := pow_nonneg ht.1 4
  have hp4_le : (1 - t) ^ 4 ≤ 1 - t := pow_le_of_le_one hp0 hp1 (by decide)
  have hq4_le : t ^ 4 ≤ t := pow_le_of_le_one ht.1 ht.2 (by decide)
  have hmid_nn : 0 ≤ 1 - (1 - t) ^ 4 - t ^ 4 := by linarith
  have hlb (i : Fin 3) : (1 / 1000 : ℝ) ≤ detourWeights t i := by
    fin_cases i <;> simp [detourWeights_def] <;> linarith
  refine ⟨mem_openSimplexWeights_iff.mpr ⟨fun i ↦ by linarith [hlb i], ?_⟩, hlb⟩
  rw [Fin.sum_univ_three]; simp [detourWeights_def]; ring

private lemma directPath_crowded_mem_openSimplexWeights {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    directPath crowdedStartA crowdedTargetB t ∈ openSimplexWeights 3 := by
  have hp0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine mem_openSimplexWeights_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [directPath_def] <;> nlinarith [ht.1]
  · rw [Fin.sum_univ_three]; simp [directPath_def]; ring

private lemma inner_endoRiskMatrix_smul_one_eq (kappa eta : ℝ) (w v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (Matrix.toEuclideanLin
      (endoRiskMatrix ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) kappa eta crowdedPair01 w) v) =
      (1 + eta * (w 0 * w 1)) * ∑ i : Fin 3, (1 + kappa * (w i)⁻¹) * v i ^ 2 := by
  rw [endoRiskMatrix_def, marketFisherMatrix_def, instabilityPhi_def, coholdingSum_def,
    crowdedPair01_def, Finset.sum_singleton, PiLp.inner_apply, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]; ring

private lemma intervalIntegrable_endoSpeed {kappa eta : ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc_smooth : ContDiff ℝ ∞ c) {a b : ℝ} (hab : a ≤ b)
    (hc_mem : ∀ t ∈ Set.Icc a b, c t ∈ openSimplexWeights 3) :
    IntervalIntegrable (fun t ↦ √(inner ℝ (deriv c t) (Matrix.toEuclideanLin
      (endoRiskMatrix ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) kappa eta crowdedPair01 (c t))
        (deriv c t)))) volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  simp_rw [inner_endoRiskMatrix_smul_one_eq, Fin.sum_univ_three]
  have hc_cont : Continuous c := hc_smooth.continuous
  have hdc_cont : Continuous (deriv c) :=
    (hc_smooth.of_le (m := (1 : ℕ∞ω)) (WithTop.coe_le_coe.mpr le_top)).continuous_deriv le_rfl
  have hcc (i : Fin 3) : ContinuousOn (fun t ↦ c t i) (Set.Icc a b) :=
    ((EuclideanSpace.proj i).continuous.comp hc_cont).continuousOn
  have hterm (i : Fin 3) : ContinuousOn
      (fun t ↦ (1 + kappa * (c t i)⁻¹) * deriv c t i ^ 2) (Set.Icc a b) :=
    (continuousOn_const.add (continuousOn_const.mul
      ((hcc i).inv₀ fun t ht ↦ ((hc_mem t ht).1 i).ne'))).mul
      (((EuclideanSpace.proj i).continuous.comp hdc_cont).continuousOn.pow 2)
  exact Real.continuous_sqrt.comp_continuousOn
    ((continuousOn_const.add (continuousOn_const.mul ((hcc 0).mul (hcc 1)))).mul
      (((hterm 0).add (hterm 1)).add (hterm 2)))

private lemma deriv_detourWeights_coords (t : ℝ) :
    deriv detourWeights t 0 = -(4 * (997 / 1000)) * (1 - t) ^ 3 ∧
      deriv detourWeights t 1 = 4 * (997 / 1000) * t ^ 3 ∧
      deriv detourWeights t 2 = 4 * (997 / 1000) * ((1 - t) ^ 3 - t ^ 3) := by
  have hp : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 4) (4 * (1 - t) ^ 3 * -1) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    simpa using (hsub.fun_pow 4)
  have hq : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by
    simpa using (hasDerivAt_id t).fun_pow 4
  have hmid : HasDerivAt (fun s : ℝ ↦ 1 - (1 - s) ^ 4 - s ^ 4)
      (0 - 4 * (1 - t) ^ 3 * -1 - 4 * t ^ 3) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub hp).fun_sub hq
  have hd : HasDerivAt detourWeights
      ((4 * (1 - t) ^ 3 * -1) • crowdedStartA +
        (0 - 4 * (1 - t) ^ 3 * -1 - 4 * t ^ 3) • safeAssetPortfolio +
        (4 * t ^ 3) • crowdedTargetB) t :=
    ((hp.smul_const crowdedStartA).add (hmid.smul_const safeAssetPortfolio)).add
      (hq.smul_const crowdedTargetB)
  rw [hd.deriv]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- Upper bound `≤ 87` on the cumulative endogenous transition risk of `detourWeights` under
`Sigma = 1`, `kappa = 1 / 100000`, `eta = 100000`, and `C = {(0, 1)}`. -/
theorem transitionRisk_detourLift_le :
    let hI : ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := posDef_smul_one 3 one_pos
    let gM := simplexEndoMetric hI (by norm_num : (0 : ℝ) ≤ 1 / 100000)
      (by norm_num : (0 : ℝ) ≤ 100000) crowdedPair01
    transitionRisk gM (liftSimplexCurve gM detourWeights) 0 1 ≤ 87 := by
  intro hI gM
  rw [transitionRisk_liftSimplexCurve_endo_eq_integral (kappa := 1 / 100000) (eta := 100000) hI
    (by norm_num) (by norm_num) crowdedPair01 contDiff_detourWeights zero_lt_one
    (fun t ht ↦ (detourWeights_mem_openSimplexWeights ht).1)]
  have hint := intervalIntegrable_endoSpeed (kappa := 1 / 100000) (eta := 100000)
    contDiff_detourWeights zero_le_one (fun t ht ↦ (detourWeights_mem_openSimplexWeights ht).1)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      √(inner ℝ (deriv detourWeights t) (Matrix.toEuclideanLin
        (endoRiskMatrix ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (1 / 100000) 100000
          crowdedPair01 (detourWeights t)) (deriv detourWeights t))) ≤ 87 := by
    intro t ht
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [inner_endoRiskMatrix_smul_one_eq]
    obtain ⟨_, hlb⟩ := detourWeights_mem_openSimplexWeights ht
    obtain ⟨hd0, hd1, hd2⟩ := deriv_detourWeights_coords t
    have hk_ub (i : Fin 3) : 1 + (1 / 100000 : ℝ) * (detourWeights t i)⁻¹ ≤ 101 / 100 := by
      have hinv : (detourWeights t i)⁻¹ ≤ 1000 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 1000) (hlb i)
      linarith
    set p := 1 - t; set q := t; set u := p * q; set S := p ^ 6 + q ^ 6
    have hp0 : 0 ≤ p := sub_nonneg.mpr ht.2; have hq0 : 0 ≤ q := ht.1
    have hp1 : p ≤ 1 := by dsimp [p]; linarith
    have hq1 : q ≤ 1 := ht.2
    have hu0 : 0 ≤ u := mul_nonneg hp0 hq0
    have hu_ub : u ≤ 1 / 4 := by dsimp [u, p, q]; nlinarith [sq_nonneg (t - 1 / 2)]
    have hS0 : 0 ≤ S := by positivity
    have hS1 : S ≤ 1 := by
      have hp6 := pow_le_of_le_one hp0 hp1 (by decide : 6 ≠ 0)
      have hq6 := pow_le_of_le_one hq0 hq1 (by decide : 6 ≠ 0)
      dsimp [S, p, q] at hp6 hq6 ⊢; linarith
    have hv_sum : (∑ i : Fin 3, (1 + (1 / 100000 : ℝ) * (detourWeights t i)⁻¹) *
        deriv detourWeights t i ^ 2) ≤ (101 / 100) * (32 * S) := by
      rw [Fin.sum_univ_three]
      have h0 := mul_le_mul_of_nonneg_right (hk_ub 0) (sq_nonneg (deriv detourWeights t 0))
      have h1 := mul_le_mul_of_nonneg_right (hk_ub 1) (sq_nonneg (deriv detourWeights t 1))
      have h2 := mul_le_mul_of_nonneg_right (hk_ub 2) (sq_nonneg (deriv detourWeights t 2))
      have hsum_sq : deriv detourWeights t 0 ^ 2 + deriv detourWeights t 1 ^ 2 +
          deriv detourWeights t 2 ^ 2 ≤ 32 * S := by
        rw [hd0, hd1, hd2]; dsimp [S, p, q]
        nlinarith [mul_nonneg (pow_nonneg hp0 3) (pow_nonneg hq0 3)]
      linarith
    have hS_le_sq : S ≤ (1 - 3 * u) ^ 2 := by
      have hS_id : S = (1 - 3 * u) ^ 2 - 2 * u ^ 3 := by dsimp [S, u, p, q]; ring
      rw [hS_id]; linarith [pow_nonneg hu0 3]
    have hu2_ub : u ^ 2 * (1 - 3 * u) ≤ 4 / 243 := by
      have hid : 4 / 243 - u ^ 2 * (1 - 3 * u) = (9 * u - 2) ^ 2 * (9 * u + 1) / 243 := by ring
      linarith [show 0 ≤ (9 * u - 2) ^ 2 * (9 * u + 1) / 243 by positivity]
    have hu2_nn : 0 ≤ u ^ 2 * (1 - 3 * u) := mul_nonneg (sq_nonneg u) (by linarith)
    have hu4S : u ^ 4 * S ≤ 3 / 10000 :=
      (mul_le_mul_of_nonneg_left hS_le_sq (pow_nonneg hu0 4)).trans (by nlinarith)
    have hw0_ub : detourWeights t 0 ≤ 1 / 1000 + p ^ 4 := by
      simp [detourWeights_def]; dsimp [p]; linarith [pow_nonneg hp0 4]
    have hw1_ub : detourWeights t 1 ≤ 1 / 1000 + q ^ 4 := by
      simp [detourWeights_def]; dsimp [q]; linarith [pow_nonneg hq0 4]
    have hw01_ub : detourWeights t 0 * detourWeights t 1 ≤ 2001 / 1000000 + u ^ 4 := by
      have hmul := mul_le_mul hw0_ub hw1_ub (by linarith [hlb 1]) (by positivity)
      have hp4_1 := pow_le_one₀ hp0 hp1 (n := 4); have hq4_1 := pow_le_one₀ hq0 hq1 (n := 4)
      have hexp : (1 / 1000 + p ^ 4) * (1 / 1000 + q ^ 4) =
          1 / 1000000 + (p ^ 4 + q ^ 4) / 1000 + u ^ 4 := by dsimp [u]; ring
      linarith
    have hphi_nn : 0 ≤ 1 + (100000 : ℝ) * (detourWeights t 0 * detourWeights t 1) := by
      have hw0_pos := hlb 0; have hw1_pos := hlb 1; positivity
    have hprodS : detourWeights t 0 * detourWeights t 1 * S ≤ 2301 / 1000000 := by
      have h1 := mul_le_mul_of_nonneg_right hw01_ub hS0; linarith
    have hphiS : (1 + (100000 : ℝ) * (detourWeights t 0 * detourWeights t 1)) * S ≤ 2311 / 10 := by
      linarith
    have hstep := mul_le_mul_of_nonneg_left hv_sum hphi_nn
    linarith
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith

/-- Lower bound `96 ≤` on the cumulative endogenous transition risk of straight-line rebalancing
`directPath crowdedStartA crowdedTargetB` under `Sigma = 1`, `kappa = 1 / 100000`, `eta = 100000`,
and `C = {(0, 1)}`. -/
theorem transitionRisk_directLift_ge :
    let hI : ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := posDef_smul_one 3 one_pos
    let gM := simplexEndoMetric hI (by norm_num : (0 : ℝ) ≤ 1 / 100000)
      (by norm_num : (0 : ℝ) ≤ 100000) crowdedPair01
    96 ≤ transitionRisk gM (liftSimplexCurve gM (directPath crowdedStartA crowdedTargetB)) 0 1 := by
  intro hI gM
  let c := directPath crowdedStartA crowdedTargetB
  let γ := liftSimplexCurve gM c
  let γ' : ℝ → TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3)
        (inducedChartMatrix
          (endoRiskMatrix ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (1 / 100000) 100000
            crowdedPair01))
        (contDiffOn_inducedChartMatrix_endoRisk _ (1 / 100000) 100000 crowdedPair01)
        (fun _ hx ↦ posDef_inducedChartMatrix (endoRiskMatrix_posDef hI (by norm_num)
          (by norm_num) crowdedPair01 (mem_openSimplexWeights_iff.mp
            (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1))) := γ
  have hγ1 := contDiffOn_one_liftSimplexCurve gM (contDiff_directPath _ _)
    (fun _ ht ↦ directPath_crowded_mem_openSimplexWeights ht)
  have hne_top : Manifold.pathELength (𝓡 2) γ' 0 1 ≠ ⊤ := by
    rw [pathELength_withMetric_open_eq_ofReal_integral γ' zero_le_one hγ1]
    exact ENNReal.ofReal_ne_top
  have hsub_le : transitionRisk gM γ (1 / 4) (3 / 4) ≤ transitionRisk gM γ 0 1 := by
    rw [transitionRisk_def, transitionRisk_def]
    exact ENNReal.toReal_mono hne_top
      (Manifold.pathELength_mono (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have hsub_mem : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), c t ∈ openSimplexWeights 3 := fun _ ht ↦
    directPath_crowded_mem_openSimplexWeights ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub_eq := transitionRisk_liftSimplexCurve_endo_eq_integral (kappa := 1 / 100000)
    (eta := 100000) hI (by norm_num) (by norm_num) crowdedPair01 (contDiff_directPath _ _)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) hsub_mem
  have hint := intervalIntegrable_endoSpeed (kappa := 1 / 100000) (eta := 100000)
    (contDiff_directPath _ _) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) hsub_mem
  have hpt : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      (192 : ℝ) ≤ √(inner ℝ (deriv c t) (Matrix.toEuclideanLin
        (endoRiskMatrix ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (1 / 100000) 100000
          crowdedPair01 (c t)) (deriv c t))) := by
    intro t ht
    refine Real.le_sqrt_of_sq_le ?_
    rw [inner_endoRiskMatrix_smul_one_eq,
      (hasDerivAt_directPath crowdedStartA crowdedTargetB t).deriv]
    have ht_quad : 3 / 16 ≤ t * (1 - t) := by
      have : t * (1 - t) - 3 / 16 = (t - 1 / 4) * (3 / 4 - t) := by ring
      nlinarith [ht.1, ht.2]
    have hc0 : 997 / 1000 * (1 - t) ≤ c t 0 := by simp [c, directPath_def]; linarith
    have hc1 : 997 / 1000 * t ≤ c t 1 := by simp [c, directPath_def]; linarith
    have hw01 : 186 / 1000 ≤ c t 0 * c t 1 := by
      have hmul := mul_le_mul hc0 hc1 (by linarith [ht.1]) (by linarith [ht.2])
      nlinarith
    have hphi : (18601 : ℝ) ≤ 1 + 100000 * (c t 0 * c t 1) := by linarith
    have hv_lb : (1988018 / 1000000 : ℝ) ≤
        ∑ i : Fin 3, (1 + (1 / 100000 : ℝ) * (c t i)⁻¹) *
          (crowdedTargetB - crowdedStartA) i ^ 2 := by
      have hterm_ge (i : Fin 3) : (crowdedTargetB - crowdedStartA) i ^ 2 ≤
          (1 + (1 / 100000 : ℝ) * (c t i)⁻¹) * (crowdedTargetB - crowdedStartA) i ^ 2 := by
        have hpos : 0 ≤ (1 / 100000 : ℝ) * (c t i)⁻¹ :=
          mul_nonneg (by norm_num) (inv_nonneg.mpr ((hsub_mem t ht).1 i).le)
        nlinarith [sq_nonneg ((crowdedTargetB - crowdedStartA) i)]
      have hsum_norm : (∑ i : Fin 3, (crowdedTargetB - crowdedStartA) i ^ 2) =
          1988018 / 1000000 := by
        rw [Fin.sum_univ_three]; simp; norm_num
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_ge i]
    nlinarith
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    intervalIntegrable_const hint hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, ← hsub_eq] at hmono; linarith

/-- **Three-asset endogenous detour theorem (§4.3 & §6.2, Figure 2):** routing portfolio transition
from `crowdedStartA` to `crowdedTargetB` through the uncorrelated third asset along `detourWeights`
achieves strictly smaller cumulative transition risk than direct straight-line rebalancing. -/
theorem transitionRisk_detourLift_lt_directLift :
    let hI : ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := posDef_smul_one 3 one_pos
    let gM := simplexEndoMetric hI (by norm_num : (0 : ℝ) ≤ 1 / 100000)
      (by norm_num : (0 : ℝ) ≤ 100000) crowdedPair01
    transitionRisk gM (liftSimplexCurve gM detourWeights) 0 1 <
      transitionRisk gM (liftSimplexCurve gM (directPath crowdedStartA crowdedTargetB)) 0 1 := by
  intro hI gM; linarith [transitionRisk_detourLift_le, transitionRisk_directLift_ge]

/-- **Strict geodesic transition-risk saving over linear rebalancing (§4.3 & §6.2):** the induced
Riemannian distance `dist A B` in the 3-asset endogenous manifold is strictly smaller than the
transition risk of the straight-line rebalancing path `directPath crowdedStartA crowdedTargetB`. -/
theorem dist_lt_transitionRisk_directLift :
    let hI : ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := posDef_smul_one 3 one_pos
    let gM := simplexEndoMetric hI (by norm_num : (0 : ℝ) ≤ 1 / 100000)
      (by norm_num : (0 : ℝ) ≤ 100000) crowdedPair01
    let directLift := liftSimplexCurve gM (directPath crowdedStartA crowdedTargetB)
    dist (directLift 0) (directLift 1) < transitionRisk gM directLift 0 1 := by
  intro hI gM directLift
  let detourLift := liftSimplexCurve gM detourWeights
  let γ' : ℝ → TauCeti.WithMetric
      (openMatrixRiemannianMetric (simplexChartOpens 3)
        (inducedChartMatrix
          (endoRiskMatrix ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (1 / 100000) 100000
            crowdedPair01))
        (contDiffOn_inducedChartMatrix_endoRisk _ (1 / 100000) 100000 crowdedPair01)
        (fun _ hx ↦ posDef_inducedChartMatrix (endoRiskMatrix_posDef hI (by norm_num)
          (by norm_num) crowdedPair01 (mem_openSimplexWeights_iff.mp
            (simplexEmbed_mem_openSimplexWeights_iff.mpr hx)).1))) := detourLift
  have hγ1 := contDiffOn_one_liftSimplexCurve gM contDiff_detourWeights
    (fun _ ht ↦ (detourWeights_mem_openSimplexWeights ht).1)
  have hγM : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) 1 γ' (Set.Icc 0 1) :=
    (contMDiffOn_withMetric_open_iff γ' (Set.Icc 0 1)).mpr hγ1
  have hne_top : Manifold.pathELength (𝓡 2) γ' 0 1 ≠ ⊤ := by
    rw [pathELength_withMetric_open_eq_ofReal_integral γ' zero_le_one hγ1]
    exact ENNReal.ofReal_ne_top
  have h0 : detourLift 0 = directLift 0 :=
    liftSimplexCurve_eq_of_eq gM (by rw [detourWeights_zero, directPath_zero])
  have h1 : detourLift 1 = directLift 1 :=
    liftSimplexCurve_eq_of_eq gM (by rw [detourWeights_one, directPath_one])
  have hdist : dist (detourLift 0) (detourLift 1) ≤ transitionRisk gM detourLift 0 1 := by
    rw [transitionRisk_def]
    exact TauCeti.IsRiemannianManifold.dist_le_toReal_pathELength (𝓡 2) hγM rfl rfl zero_le_one
      hne_top
  rw [← h0, ← h1]
  exact lt_of_le_of_lt hdist transitionRisk_detourLift_lt_directLift

end ThreeAssetCrowdingDetour

end Papers.arxiv_2609_22459

end
end
