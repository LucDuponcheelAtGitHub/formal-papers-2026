module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keith Rush,
   "Global Convergence of Multiplicative Updates for the Matrix Mechanism:
   A Collaborative Proof with Gemini 3", arXiv:2603.19465 (v2),
   https://arxiv.org/abs/2603.19465. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import Papers.arxiv_2603_19465.MaximizerAndStationarity
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.PosDefMap

import PaperLib.Analysis.Matrix.SpectralFunction
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.GeometricMean
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Bures–Wasserstein Geometry, Log-Euclidean Half-Step, Jacobian Relation, and Counterexample

Optimal-transport, quantum-fidelity, Log-Euclidean, and Jacobian connections from Section 2.4
together with the Appendix B operator-concavity counterexample for
Keith Rush, *"Global Convergence of Multiplicative Updates for the Matrix Mechanism: A
Collaborative Proof with Gemini 3"* (`arXiv:2603.19465v2`):

- **Bures–Wasserstein distance, quantum fidelity & Gaussian 2-Wasserstein identity**:
  `gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ`,
  `potentialJ_le_trace_of_posSemidef`, `potentialJ_eq_two_mul_rootFidelity_sub_sum`,
  `gaussianWassersteinSq_diagonal_eq_trace_add_trace_sub_two_mul_rootFidelity`,
  `wassersteinEDist_two_diagonal_multivariateGaussian_rpow_two`,
  `wassersteinEDist_two_diagonal_multivariateGaussian`,
  `isMinOn_gaussianWassersteinSq_iff_isMaxOn_potentialJ`,
  `isMinOn_gaussianWassersteinSq_uniqueMaximizer`,
  `isMinOn_posOrthant_gaussianWassersteinSq_uniqueMaximizer`.
- **Brenier/Bures optimal transport map & WGD congruence step**:
  `buresTransportMap`, `buresTransportMap_def`,
  `diagBuresTransportMap`, `diagBuresTransportMap_def`,
  `buresTransportMap_eq_inv_sqrt_mul_mul_inv_sqrt`, `buresTransportMap_mul_diag_mul`,
  `buresTransportMap_toEuclideanLin_eq_affineGeometricMean`,
  `map_buresTransportMap_multivariateGaussian`,
  `isKantorovichOptimalTransportMap_buresTransportMap`,
  `diagBuresTransportMap_eq_inv_sqrt_mul_phi_mul_inv_sqrt`,
  `diagBuresTransportMap_eq_diagonal_div`,
  `diagBuresTransportMap_mul_diag_mul_eq_inv_sqrt_mul_phi_sq_mul_inv_sqrt`,
  `wgd_congruence_step`.
- **Geometric mean, Log-Euclidean half-step & fixed-point Jacobian relation (`J_ψ = 2 J_φ - I`)**:
  `phiMap_eq_sqrt_mul_psiMap`, `log_psiMap_exp_eq`, `log_phiMap_exp_eq`,
  `exists_hasFDerivAt_phiMap`, `differentiableAt_phiMap`,
  `hasFDerivAt_psiMap_of_hasFDerivAt_phiMap`, `fderiv_psiMap_eq_two_mul_fderiv_phiMap_sub_id`,
  `fderiv_psiMap_apply_of_eigenvec`.
- **Appendix B counterexample**: `not_concaveOn_outerSqrt_fin_two`.

## Source correspondence

- `main.tex`:
  - Section 2.4: Bures–Wasserstein distance and quantum root
    fidelity (`gaussianWassersteinSq_diagonal_*`, `potentialJ_le_trace_of_posSemidef`,
    `potentialJ_eq_two_mul_rootFidelity_sub_sum`, `wassersteinEDist_two_diagonal_*`,
    `isMinOn_*`), Brenier/Bures optimal transport map and WGD congruence (`buresTransportMap*`,
    `diagBuresTransportMap*`, `map_buresTransportMap_multivariateGaussian`,
    `isKantorovichOptimalTransportMap_buresTransportMap`, `wgd_congruence_step`),
    Log-Euclidean half-step (`phiMap_eq_sqrt_mul_psiMap`, `log_psiMap_exp_eq`,
    `log_phiMap_exp_eq`), and fixed-point Jacobian relation (`exists_hasFDerivAt_phiMap`,
    `differentiableAt_phiMap`, `hasFDerivAt_psiMap_of_hasFDerivAt_phiMap`,
    `fderiv_psiMap_eq_two_mul_fderiv_phiMap_sub_id`, `fderiv_psiMap_apply_of_eigenvec`).
  - Section 4 / Appendix B: `not_concaveOn_outerSqrt_fin_two`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Ring Topology
open scoped ENNReal MatrixOrder ComplexOrder RightActions

namespace Papers.arxiv_2603_19465

section BuresWasserstein

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bures–Wasserstein identity**: for `v ≥ 0`,
`d_{BW}^2(D_v, M) = Tr(M) - J(v)`. -/
theorem gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i)
    (M : Matrix ι ι ℝ) :
    TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal v) M = M.trace - potentialJ M v := by
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    Matrix.trace_diagonal, cfc_sqrt_diagonal hv, potentialJ_def]
  ring

/-- Upper bound `J(v) ≤ Tr(M)` for `M ≽ 0` and `v ∈ ℝ_{++}^ι` from nonnegativity of the
Bures–Wasserstein distance. -/
theorem potentialJ_le_trace_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    potentialJ M v ≤ M.trace := by
  have hnn := TauCeti.gaussianWassersteinSq_nonneg (Matrix.PosDef.diagonal hv) hM 0 0
  rw [gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ (fun i ↦ (hv i).le) M] at hnn
  linarith

/-- **Quantum root-fidelity representation of `potentialJ`**: for `M ≽ 0` and `v ≥ 0`,
`J(v) = 2 * √F(M, D_v) - ∑ i, v_i`. -/
theorem potentialJ_eq_two_mul_rootFidelity_sub_sum {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    potentialJ M v = 2 * Matrix.rootFidelity M (Matrix.diagonal v) - ∑ i, v i := by
  have hD : (Matrix.diagonal v).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hv
  rw [hD.rootFidelity_eq_re_trace_sqrt, RCLike.re_to_real,
    ← trace_sqrt_diag_mul_diag_eq_trace_sqrt_mul_diag_mul hM hv, potentialJ_def]

/-- **Bures–Wasserstein squared distance via quantum root fidelity**: for `M ≽ 0` and `v ≥ 0`,
`d_{BW}^2(D_v, M) = Tr(D_v) + Tr(M) - 2 * √F(M, D_v)`. -/
theorem gaussianWassersteinSq_diagonal_eq_trace_add_trace_sub_two_mul_rootFidelity
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal v) M =
      (Matrix.diagonal v).trace + M.trace - 2 * Matrix.rootFidelity M (Matrix.diagonal v) := by
  rw [gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ hv M,
    potentialJ_eq_two_mul_rootFidelity_sub_sum hM hv, Matrix.trace_diagonal]
  ring

/-- **Squared 2-Wasserstein distance between centered Gaussians**: for `M ≽ 0` and `v ∈ ℝ_{++}^ι`,
`W_2(N(0, D_v), N(0, M)) ^ 2 = ENNReal.ofReal (Tr(M) - J(v))`. -/
theorem wassersteinEDist_two_diagonal_multivariateGaussian_rpow_two {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian 0 (Matrix.diagonal v))
        (multivariateGaussian 0 M) ^ (2 : ℝ) =
      ENNReal.ofReal (M.trace - potentialJ M v) := by
  rw [TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two (Matrix.PosDef.diagonal hv) hM,
    gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ (fun i ↦ (hv i).le) M]

/-- **2-Wasserstein distance between centered Gaussians**: for `M ≽ 0` and `v ∈ ℝ_{++}^ι`,
`W_2(N(0, D_v), N(0, M)) = ENNReal.ofReal (√(Tr(M) - J(v)))`. -/
theorem wassersteinEDist_two_diagonal_multivariateGaussian {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian 0 (Matrix.diagonal v))
        (multivariateGaussian 0 M) =
      ENNReal.ofReal (Real.sqrt (M.trace - potentialJ M v)) := by
  rw [TauCeti.wassersteinEDist_two_multivariateGaussian (Matrix.PosDef.diagonal hv) hM,
    gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ (fun i ↦ (hv i).le) M]

/-- **Variational equivalence on any subset of `ℝ_+^ι`**: for `S ⊆ ℝ_+^ι` and `v ∈ S`, `v`
minimizes `w ↦ d_{BW}^2(D_w, M)` over `S` if and only if `v` maximizes `potentialJ M` over `S`. -/
theorem isMinOn_gaussianWassersteinSq_iff_isMaxOn_potentialJ (M : Matrix ι ι ℝ)
    {S : Set (ι → ℝ)} (hS : S ⊆ {w : ι → ℝ | ∀ i, 0 ≤ w i}) {v : ι → ℝ} (hv : v ∈ S) :
    IsMinOn (fun w : ι → ℝ ↦ TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal w) M) S v ↔
      IsMaxOn (potentialJ M) S v := by
  refine ⟨fun hmin w hw ↦ ?_, fun hmax w hw ↦ ?_⟩
  · have hle := hmin hw
    change TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal v) M ≤
      TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal w) M at hle
    rw [gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ (hS hv) M,
      gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ (hS hw) M] at hle
    exact (sub_le_sub_iff_left M.trace).mp hle
  · change TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal v) M ≤
      TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal w) M
    rw [gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ (hS hv) M,
      gaussianWassersteinSq_diagonal_eq_trace_sub_potentialJ (hS hw) M]
    exact sub_le_sub_left (hmax hw) M.trace

/-- **Equivalence with Bures–Wasserstein projection onto diagonal matrices**: for `M ≻ 0`,
`uniqueMaximizer M` minimizes `v ↦ d_{BW}^2(D_v, M)` over `ℝ_+^ι`. -/
theorem isMinOn_gaussianWassersteinSq_uniqueMaximizer {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    IsMinOn (fun v : ι → ℝ ↦ TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal v) M)
      {v : ι → ℝ | ∀ i, 0 ≤ v i} (uniqueMaximizer M) :=
  (isMinOn_gaussianWassersteinSq_iff_isMaxOn_potentialJ M Set.Subset.rfl
    (fun i ↦ (uniqueMaximizer_pos hM i).le)).mpr (uniqueMaximizer_isMaxOn hM)

/-- **Bures–Wasserstein projection on the positive orthant**: for `M ≻ 0`, `uniqueMaximizer M`
minimizes `v ↦ d_{BW}^2(D_v, M)` over `ℝ_{++}^ι`. -/
theorem isMinOn_posOrthant_gaussianWassersteinSq_uniqueMaximizer {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    IsMinOn (fun v : ι → ℝ ↦ TauCeti.gaussianWassersteinSq 0 0 (Matrix.diagonal v) M)
      {v : ι → ℝ | ∀ i, 0 < v i} (uniqueMaximizer M) :=
  (isMinOn_gaussianWassersteinSq_iff_isMaxOn_potentialJ M (fun _ hw i ↦ (hw i).le)
    (uniqueMaximizer_pos hM)).mpr (uniqueMaximizer_isMaxOn_posOrthant hM)

/-- The Brenier / Bures–Wasserstein optimal transport map
`T = D_v^{-1/2} (D_v^{1/2} M D_v^{1/2})^{1/2} D_v^{-1/2}` pushing `N(0, D_v)` forward to
`N(0, M)`. -/
def buresTransportMap (M : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  TauCeti.geometricMean (Matrix.diagonal v)⁻¹ʳ M

/-- Definitional expansion of `buresTransportMap`. -/
theorem buresTransportMap_def (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    buresTransportMap M v = TauCeti.geometricMean (Matrix.diagonal v)⁻¹ʳ M := by rfl

/-- The diagonal projection `T_diag = diag(T)` of `buresTransportMap M v`. -/
def diagBuresTransportMap (M : Matrix ι ι ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ buresTransportMap M v i i)

/-- Definitional expansion of `diagBuresTransportMap`. -/
theorem diagBuresTransportMap_def (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    diagBuresTransportMap M v = Matrix.diagonal (fun i ↦ buresTransportMap M v i i) := by rfl

private lemma inv_diagonal_of_ne_zero {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i
  exact mul_inv_cancel₀ (hd i)

/-- **Explicit sandwich formula for the Bures transport map**: for `v ∈ ℝ_{++}^ι`,
`buresTransportMap M v = D_v^{-1/2} (D_v^{1/2} M D_v^{1/2})^{1/2} D_v^{-1/2}`. -/
theorem buresTransportMap_eq_inv_sqrt_mul_mul_inv_sqrt {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (M : Matrix ι ι ℝ) :
    buresTransportMap M v =
      Matrix.diagonal (fun i ↦ (Real.sqrt (v i))⁻¹) *
        CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
          Matrix.diagonal (fun i ↦ Real.sqrt (v i))) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (v i))⁻¹) := by
  rw [buresTransportMap_def,
    (Matrix.PosDef.diagonal hv).geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt,
    cfc_sqrt_diagonal (fun i ↦ (hv i).le),
    inv_diagonal_of_ne_zero fun i ↦ (Real.sqrt_pos.mpr (hv i)).ne']

/-- **Covariance pushforward property**: for `M ≽ 0` and `v ∈ ℝ_{++}^ι`,
`T * D_v * T = M`. -/
theorem buresTransportMap_mul_diag_mul {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    buresTransportMap M v * Matrix.diagonal v * buresTransportMap M v = M := by
  have h := (Matrix.PosDef.diagonal hv).mul_mul_conjTranspose_geometricMean hM
  simpa only [buresTransportMap_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isHermitian_geometricMean.eq] using h

/-- Identification of `(buresTransportMap M v).toEuclideanLin` with the centered
`TauCeti.Probability.affineGeometricMean` map. -/
theorem buresTransportMap_toEuclideanLin_eq_affineGeometricMean (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    (buresTransportMap M v).toEuclideanLin =
      TauCeti.Probability.affineGeometricMean (Matrix.diagonal v) M 0 0 := by
  ext x
  rw [TauCeti.Probability.affineGeometricMean_sub, sub_zero, add_zero, buresTransportMap_def]

/-- **Gaussian pushforward property**: for `M ≽ 0` and `v ∈ ℝ_{++}^ι`, the linear map induced by
`buresTransportMap M v` pushes `N(0, D_v)` forward to `N(0, M)`. -/
theorem map_buresTransportMap_multivariateGaussian {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (multivariateGaussian 0 (Matrix.diagonal v)).map (buresTransportMap M v).toEuclideanLin =
      multivariateGaussian 0 M := by
  rw [buresTransportMap_def]
  exact TauCeti.Probability.map_geometricMean_multivariateGaussian (Matrix.PosDef.diagonal hv) hM

/-- **Kantorovich optimality of the Bures transport map**: for `M ≽ 0` and `v ∈ ℝ_{++}^ι`,
`(buresTransportMap M v).toEuclideanLin` is a Kantorovich optimal transport map from
`N(0, D_v)` to `N(0, M)` for the squared Euclidean cost. -/
theorem isKantorovichOptimalTransportMap_buresTransportMap {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    TauCeti.IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2))
      (multivariateGaussian 0 (Matrix.diagonal v)) (multivariateGaussian 0 M)
      (buresTransportMap M v).toEuclideanLin := by
  let cHalf : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  have hc : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) =
      fun z ↦ (2 : ℝ≥0∞) * cHalf z := by
    ext z
    dsimp only [cHalf]
    conv_lhs =>
      rw [show (‖z.1 - z.2‖ ^ 2 : ℝ) = 2 * (‖z.1 - z.2‖ ^ 2 / 2) by ring,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hopt := TauCeti.Probability.isKantorovichOptimalTransportMap_affineGeometricMean
    (Matrix.PosDef.diagonal hv) hM 0 0
  have hlin : (buresTransportMap M v).toEuclideanLin =ᵐ[multivariateGaussian 0 (Matrix.diagonal v)]
      TauCeti.Probability.affineGeometricMean (Matrix.diagonal v) M 0 0 :=
    .of_forall fun x ↦ congrFun (buresTransportMap_toEuclideanLin_eq_affineGeometricMean M v) x
  refine ⟨hopt.toHasLaw.congr hlin, ?_⟩
  rw [TauCeti.transportMapCost_congr hlin, hc, TauCeti.transportMapCost_def,
    lintegral_const_mul' 2 (fun x ↦ cHalf (x, _)) ENNReal.ofNat_ne_top,
    ← TauCeti.transportMapCost_def, hopt.transportMapCost_eq,
    ← TauCeti.transportCost_const_mul (by norm_num) ENNReal.ofNat_ne_top]

/-- **Diagonal projection formula**: for `v ∈ ℝ_{++}^ι`,
`T_diag = D_v^{-1/2} D_{φ(v)} D_v^{-1/2}`. -/
theorem diagBuresTransportMap_eq_inv_sqrt_mul_phi_mul_inv_sqrt {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (M : Matrix ι ι ℝ) :
    diagBuresTransportMap M v =
      Matrix.diagonal (fun i ↦ (Real.sqrt (v i))⁻¹) * Matrix.diagonal (phiMap M v) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (v i))⁻¹) := by
  rw [diagBuresTransportMap_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [buresTransportMap_eq_inv_sqrt_mul_mul_inv_sqrt hv M, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.mul_diagonal, phiMap_apply, ← mul_assoc]

/-- Entrywise diagonal form
`diagBuresTransportMap M v = Matrix.diagonal (fun i ↦ phiMap M v i / v i)`. -/
theorem diagBuresTransportMap_eq_diagonal_div {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (M : Matrix ι ι ℝ) :
    diagBuresTransportMap M v = Matrix.diagonal (fun i ↦ phiMap M v i / v i) := by
  rw [diagBuresTransportMap_eq_inv_sqrt_mul_phi_mul_inv_sqrt hv M, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  have hsq : Real.sqrt (v i) * Real.sqrt (v i) = v i := Real.mul_self_sqrt (hv i).le
  calc (Real.sqrt (v i))⁻¹ * phiMap M v i * (Real.sqrt (v i))⁻¹
      = phiMap M v i * ((Real.sqrt (v i))⁻¹ * (Real.sqrt (v i))⁻¹) := by ring
    _ = phiMap M v i * (Real.sqrt (v i) * Real.sqrt (v i))⁻¹ := by rw [mul_inv]
    _ = phiMap M v i / v i := by rw [hsq, div_eq_mul_inv]

/-- **WGD congruence in sandwich form**: for `v ∈ ℝ_{++}^ι`,
`T_diag D_v T_diag = D_v^{-1/2} D_{φ(v)}^2 D_v^{-1/2}`. -/
theorem diagBuresTransportMap_mul_diag_mul_eq_inv_sqrt_mul_phi_sq_mul_inv_sqrt {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (M : Matrix ι ι ℝ) :
    diagBuresTransportMap M v * Matrix.diagonal v * diagBuresTransportMap M v =
      Matrix.diagonal (fun i ↦ (Real.sqrt (v i))⁻¹) * Matrix.diagonal (phiMap M v) ^ 2 *
        Matrix.diagonal (fun i ↦ (Real.sqrt (v i))⁻¹) := by
  rw [diagBuresTransportMap_eq_diagonal_div hv M, sq, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  have hsq : Real.sqrt (v i) * Real.sqrt (v i) = v i := Real.mul_self_sqrt (hv i).le
  have hvi : v i ≠ 0 := (hv i).ne'
  calc (phiMap M v i / v i) * v i * (phiMap M v i / v i)
      = (phiMap M v i * phiMap M v i) * (v i)⁻¹ := by field_simp [hvi]
    _ = (phiMap M v i * phiMap M v i) * ((Real.sqrt (v i))⁻¹ * (Real.sqrt (v i))⁻¹) := by
        rw [← mul_inv, hsq]
    _ = (Real.sqrt (v i))⁻¹ * (phiMap M v i * phiMap M v i) * (Real.sqrt (v i))⁻¹ := by ring

/-- **Wasserstein Gradient Descent (WGD) congruence step**:
applying `T_diag` to `D_v` via congruence yields `T_diag * D_v * T_diag = D_{ψ(v)}`. -/
theorem wgd_congruence_step {v : ι → ℝ} (hv : ∀ i, 0 < v i) (M : Matrix ι ι ℝ) :
    diagBuresTransportMap M v * Matrix.diagonal v * diagBuresTransportMap M v =
      Matrix.diagonal (psiMap M v) := by
  rw [diagBuresTransportMap_eq_diagonal_div hv M, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [psiMap_apply]
  have hvi : v i ≠ 0 := (hv i).ne'
  field_simp [hvi]

end BuresWasserstein

section LogEuclideanAndJacobian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma cfc_sqrt_eq_cfc_real_ot {A : Matrix ι ι ℝ} (hA : 0 ≤ A) :
    CFC.sqrt A = cfc Real.sqrt A := by
  have hspec : spectrum ℝ A ⊆ {x : ℝ | 0 ≤ x} :=
    (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hA.posSemidef).2
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
  refine cfc_congr fun x hx ↦ ?_
  simp [Real.toNNReal_of_nonneg (hspec hx)]

/-- **Geometric-mean relation**: for `M ≽ 0` and `v ∈ ℝ_{++}^ι`,
`φ(v)_i = √(v_i * ψ(v)_i)`. -/
theorem phiMap_eq_sqrt_mul_psiMap {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (i : ι) :
    phiMap M v i = Real.sqrt (v i * psiMap M v i) := by
  have hDt : (Matrix.diagonal (fun j ↦ Real.sqrt (v j)))ᴴ =
      Matrix.diagonal (fun j ↦ Real.sqrt (v j)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hsand : (Matrix.diagonal (fun j ↦ Real.sqrt (v j)) * M *
      Matrix.diagonal (fun j ↦ Real.sqrt (v j))).PosSemidef := by
    simpa only [hDt] using hM.mul_mul_conjTranspose_same (Matrix.diagonal (fun j ↦ Real.sqrt (v j)))
  have hphi_nn : 0 ≤ phiMap M v i := by
    rw [phiMap_apply, cfc_sqrt_eq_cfc_real_ot hsand.nonneg]
    exact (Matrix.nonneg_iff_posSemidef.mp (cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x)).diag_nonneg
  rw [psiMap_apply, mul_div_cancel₀ _ (hv i).ne', Real.sqrt_sq hphi_nn]

/-- **Log-Euclidean WGD full step ($\eta = 1$)**: for `M ≻ 0` and `y : ι → ℝ`,
`log ψ(e^y)_i = y_i + 2 * (log φ(e^y)_i - y_i)`. -/
theorem log_psiMap_exp_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) (y : ι → ℝ) (i : ι) :
    Real.log (psiMap M (fun j ↦ Real.exp (y j)) i) =
      y i + 2 * (Real.log (phiMap M (fun j ↦ Real.exp (y j)) i) - y i) := by
  have hv : ∀ j, 0 < Real.exp (y j) := fun j ↦ Real.exp_pos (y j)
  have hphi : 0 < phiMap M (fun j ↦ Real.exp (y j)) i := phiMap_pos hM hv i
  rw [psiMap_apply, Real.log_div (pow_ne_zero 2 hphi.ne') (hv i).ne', Real.log_pow, Real.log_exp]
  push_cast
  ring

/-- **Log-Euclidean under-relaxed half-step ($\eta = 1/2$)**: for `M ≻ 0` and `y : ι → ℝ`,
`log φ(e^y)_i = y_i + (1 / 2) * (log ψ(e^y)_i - y_i)`. -/
theorem log_phiMap_exp_eq {M : Matrix ι ι ℝ} (hM : M.PosDef) (y : ι → ℝ) (i : ι) :
    Real.log (phiMap M (fun j ↦ Real.exp (y j)) i) =
      y i + (1 / 2 : ℝ) * (Real.log (psiMap M (fun j ↦ Real.exp (y j)) i) - y i) := by
  linarith [log_psiMap_exp_eq hM y i]

/-- **Fréchet differentiability of `φ`**: for `M ≻ 0` and `v ∈ ℝ_{++}^ι`, `phiMap M` is Fréchet
differentiable at `v`. -/
theorem exists_hasFDerivAt_phiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    ∃ Jφ : (ι → ℝ) →L[ℝ] (ι → ℝ), HasFDerivAt (phiMap M) Jφ v := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let diagCLM : (ι → ℝ) →L[ℝ] Matrix ι ι ℝ := LinearMap.mkContinuous
    { toFun := Matrix.diagonal, map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm,
      map_smul' := fun r d ↦ by simp [Matrix.diagonal_smul] }
    1 fun d ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Matrix.l2_opNorm_diagonal]
      exact le_rfl
  let sqrtDerivVec : (ι → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i ↦
    (1 / (2 * Real.sqrt (v i))) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hsqrt_vec : HasFDerivAt (fun w : ι → ℝ ↦ fun i ↦ Real.sqrt (w i)) sqrtDerivVec v :=
    hasFDerivAt_pi.mpr fun i ↦ (Real.hasDerivAt_sqrt (hv i).ne').comp_hasFDerivAt v
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
  have hD : HasFDerivAt (fun w : ι → ℝ ↦ Matrix.diagonal (fun i ↦ Real.sqrt (w i)))
      (diagCLM.comp sqrtDerivVec) v := diagCLM.hasFDerivAt.comp v hsqrt_vec
  have hDMD := (hD.mul' (hasFDerivAt_const M v)).mul' hD
  have hSt : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]
  let g : (ι → ℝ) → selfAdjoint (Matrix ι ι ℝ) := fun w ↦
    ⟨Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * M * Matrix.diagonal (fun i ↦ Real.sqrt (w i)),
      isHermitian_iff_isSelfAdjoint.mp <| by
        simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.transpose_mul, Matrix.diagonal_transpose, hSt, Matrix.mul_assoc]⟩
  set G_mat' :=
    (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M) • (diagCLM.comp sqrtDerivVec) +
      (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) • (0 : (ι → ℝ) →L[ℝ] Matrix ι ι ℝ) +
        (diagCLM.comp sqrtDerivVec) <• M) <• Matrix.diagonal (fun i ↦ Real.sqrt (v i))
  have hG_apply : ∀ h : ι → ℝ, G_mat' h =
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M * Matrix.diagonal (sqrtDerivVec h) +
      Matrix.diagonal (sqrtDerivVec h) * M * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) := by
    intro h; dsimp only [G_mat', diagCLM]
    simp only [add_apply, FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.smul_apply,
      smul_zero, zero_add, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  have hG_sa_mem : ∀ h : ι → ℝ, G_mat' h ∈ selfAdjoint (Matrix ι ι ℝ) := fun h ↦
    isHermitian_iff_isSelfAdjoint.mp <| by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hG_apply,
        Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
        Matrix.diagonal_transpose, hSt, add_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  let G_sa : (ι → ℝ) →L[ℝ] selfAdjoint (Matrix ι ι ℝ) :=
    { toFun := fun h ↦ ⟨G_mat' h, hG_sa_mem h⟩
      map_add' := fun h₁ h₂ ↦ Subtype.ext (map_add G_mat' h₁ h₂)
      map_smul' := fun r h ↦ Subtype.ext (map_smul G_mat' r h)
      cont := continuous_induced_rng.mpr G_mat'.continuous }
  have hg_sa : HasFDerivAt g G_sa v := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hDMD ⊢
    intro c hc; filter_upwards [hDMD hc] with h hh; exact hh
  have hgv_pd : (g v : Matrix ι ι ℝ).PosDef := posDef_diagSqrt_mul_mul_diagSqrt hM hv
  have hspec : spectrum ℝ (g v : Matrix ι ι ℝ) ⊆ Set.Ioi 0 :=
    fun x hx ↦ hgv_pd.isStrictlyPositive.spectrum_pos hx
  have hsqrt_c1 : ContDiffOn ℝ 1 Real.sqrt (Set.Ioi 0) :=
    fun x hx ↦ (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  have hspec_deriv := (Matrix.hasFDerivAt_spectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
    hsqrt_c1 hspec).comp v hg_sa
  let diagExtractCLM : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    { toFun := fun A i ↦ A i i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := continuous_pi fun i ↦ (continuous_apply i).comp (continuous_apply i) }
  have hcongr :
      (fun w ↦ diagExtractCLM (Matrix.spectralFun Real.sqrt (g w))) =ᶠ[𝓝 v] phiMap M := by
    filter_upwards with w
    have hDt : (Matrix.diagonal (fun i ↦ Real.sqrt (w i)))ᴴ =
        Matrix.diagonal (fun i ↦ Real.sqrt (w i)) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
    have hgw_psd : (g w : Matrix ι ι ℝ).PosSemidef := by
      simpa only [g, hDt] using
        hM.posSemidef.mul_mul_conjTranspose_same (Matrix.diagonal (fun i ↦ Real.sqrt (w i)))
    ext i
    rw [Matrix.spectralFun_def, ← cfc_sqrt_eq_cfc_real_ot hgw_psd.nonneg, phiMap_apply]
    rfl
  exact ⟨diagExtractCLM.comp ((Matrix.daleckiiKreinCLM Real.sqrt (g v)).comp G_sa),
    (diagExtractCLM.hasFDerivAt.comp v hspec_deriv).congr_of_eventuallyEq hcongr.symm⟩

/-- Differentiability of `phiMap M` at every point of `ℝ_{++}^ι` for `M ≻ 0`. -/
theorem differentiableAt_phiMap {M : Matrix ι ι ℝ} (hM : M.PosDef) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) :
    DifferentiableAt ℝ (phiMap M) v :=
  let ⟨_, hJφ⟩ := exists_hasFDerivAt_phiMap hM hv
  hJφ.differentiableAt

/-- **Fixed-point Jacobian relation (`J_ψ = 2 J_φ - I`, `HasFDerivAt` form)**: at any positive
fixed point `v` of `phiMap M`, if `phiMap M` has Fréchet derivative `Jφ` at `v`, then `psiMap M`
has Fréchet derivative `2 • Jφ - ContinuousLinearMap.id ℝ (ι → ℝ)` at `v`. -/
theorem hasFDerivAt_psiMap_of_hasFDerivAt_phiMap {M : Matrix ι ι ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hfix : phiMap M v = v)
    {Jφ : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hJφ : HasFDerivAt (phiMap M) Jφ v) :
    HasFDerivAt (psiMap M) (2 • Jφ - ContinuousLinearMap.id ℝ (ι → ℝ)) v := by
  have hfun : psiMap M = fun w : ι → ℝ ↦ fun i : ι ↦ (phiMap M w i) ^ 2 * (w i)⁻¹ := by
    ext w i
    rw [psiMap_apply, div_eq_mul_inv]
  rw [hfun]
  let proj_i : ι → (ι → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hcomp_i : ∀ i : ι, HasFDerivAt (fun w : ι → ℝ ↦ (phiMap M w i) ^ 2 * (w i)⁻¹)
      ((phiMap M v i ^ 2) • (-(v i ^ 2)⁻¹ • proj_i i) +
        (v i)⁻¹ • ((2 * phiMap M v i) • ((proj_i i).comp Jφ))) v := by
    intro i
    have hφ_i : HasFDerivAt (fun w : ι → ℝ ↦ phiMap M w i) ((proj_i i).comp Jφ) v :=
      (proj_i i).hasFDerivAt.comp v hJφ
    have hsq_i : HasFDerivAt (fun w : ι → ℝ ↦ (phiMap M w i) ^ 2)
        ((2 * phiMap M v i) • ((proj_i i).comp Jφ)) v := by
      refine ((hφ_i.mul hφ_i).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ sq (phiMap M w i))).congr_fderiv ?_
      ext h
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact hsq_i.mul ((hasDerivAt_inv (hv i).ne').comp_hasFDerivAt v (proj_i i).hasFDerivAt)
  refine (hasFDerivAt_pi.mpr hcomp_i).congr_fderiv ?_
  ext h i
  simp only [ContinuousLinearMap.pi_apply, FunLike.coe_add, FunLike.coe_sub,
    FunLike.coe_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.id_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, congrFun hfix i, proj_i]
  have hvi : v i ≠ 0 := (hv i).ne'
  field_simp [hvi]
  ring

/-- **Fixed-point Jacobian identity (`J_ψ = 2 J_φ - I`, `fderiv` form)**: for `M ≻ 0` and any
positive fixed point `v` of `phiMap M` (in particular `v = uniqueMaximizer M`),
`fderiv ℝ (psiMap M) v = 2 • fderiv ℝ (phiMap M) v - ContinuousLinearMap.id ℝ (ι → ℝ)`. -/
theorem fderiv_psiMap_eq_two_mul_fderiv_phiMap_sub_id {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hfix : phiMap M v = v) :
    fderiv ℝ (psiMap M) v = 2 • fderiv ℝ (phiMap M) v - ContinuousLinearMap.id ℝ (ι → ℝ) := by
  obtain ⟨Jφ, hJφ⟩ := exists_hasFDerivAt_phiMap hM hv
  rw [hJφ.fderiv, (hasFDerivAt_psiMap_of_hasFDerivAt_phiMap hv hfix hJφ).fderiv]

/-- **Eigenmode contraction factor doubling**: at a positive fixed point `v` of `phiMap M`, if
`w` is an eigenvector of `fderiv ℝ (phiMap M) v` with eigenvalue `1 - c`, then `w` is an
eigenvector of `fderiv ℝ (psiMap M) v` with eigenvalue `1 - 2 * c`. -/
theorem fderiv_psiMap_apply_of_eigenvec {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hfix : phiMap M v = v)
    {w : ι → ℝ} {c : ℝ} (heig : fderiv ℝ (phiMap M) v w = (1 - c) • w) :
    fderiv ℝ (psiMap M) v w = (1 - 2 * c) • w := by
  rw [fderiv_psiMap_eq_two_mul_fderiv_phiMap_sub_id hM hv hfix, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, heig]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end LogEuclideanAndJacobian

section AppendixBCounterexample

/-- **Appendix B counterexample**: the rank-one outer product map `v ↦ √v (√v)ᵀ` is NOT operator
concave on `ℝ_{++}^2`, demonstrated at `v = (1, 4)` and `w = (4, 1)` with midpoint weights
`(1/2, 1/2)` and test vector `(1, -1)`. -/
theorem not_concaveOn_outerSqrt_fin_two :
    let outerSqrt : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun u ↦ Matrix.vecMulVec (fun i ↦ Real.sqrt (u i)) (fun i ↦ Real.sqrt (u i))
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 4
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1
    (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      ¬ ((1 / 2 : ℝ) • outerSqrt v + (1 / 2 : ℝ) • outerSqrt w ≤
        outerSqrt ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w)) := by
  dsimp only
  let outerSqrt : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ Matrix.vecMulVec (fun i ↦ Real.sqrt (u i)) (fun i ↦ Real.sqrt (u i))
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 4
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 1
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp, fun hle ↦ ?_⟩
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hquad := (Matrix.le_iff.mp hle).re_dotProduct_nonneg x
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval : star x ⬝ᵥ ((outerSqrt ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) -
      ((1 / 2 : ℝ) • outerSqrt v + (1 / 2 : ℝ) • outerSqrt w)) *ᵥ x) = -1 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, outerSqrt, Matrix.vecMulVec_apply, Pi.add_apply,
      Pi.smul_apply, x, v, w, star_trivial, Fin.isValue, ↓reduceIte, one_ne_zero, Real.sqrt_one,
      hsqrt4]
    norm_num
  simp only [RCLike.re_to_real] at hquad
  linarith

end AppendixBCounterexample

end Papers.arxiv_2603_19465

end
