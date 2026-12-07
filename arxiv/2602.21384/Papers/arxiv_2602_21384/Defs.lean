module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick E. Farrell, Josef Málek, Ondřej
   Souček, Umberto Zerbinati, "A kinetic interpretation of thermomechanical restrictions of
   continua", arXiv:2602.21384 (v1), https://arxiv.org/abs/2602.21384. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision

/-!
# Kinetic and Continuum Definitions

Core differential operators, kinetic velocity distributions, Bhatnagar–Gross–Krook (BGK)
collision operators, and macroscopic hydrodynamic and thermodynamic velocity moments for
`arXiv:2602.21384v2` (Sections 2 and 3, and Appendix A streaming operators).

## Main declarations

- `Papers.arxiv_2602_21384.vecOuter`, `Papers.arxiv_2602_21384.spatialGradScalar`,
  `Papers.arxiv_2602_21384.tensorDivergence`, `Papers.arxiv_2602_21384.materialDerivScalar`,
  `Papers.arxiv_2602_21384.materialDerivVec`, `Papers.arxiv_2602_21384.kineticDerivScalar`,
  `Papers.arxiv_2602_21384.kineticDerivVec`.
- `Papers.arxiv_2602_21384.specificGasConstant`, `Papers.arxiv_2602_21384.localMaxwellian`,
  `Papers.arxiv_2602_21384.boltzmannCollisionOp_localMaxwellian`,
  `Papers.arxiv_2602_21384.bgkCollisionOp`,
  `Papers.arxiv_2602_21384.bgkCollisionOp_eq_zero_iff`.
- `Papers.arxiv_2602_21384.massDensity`, `Papers.arxiv_2602_21384.momentumDensity`,
  `Papers.arxiv_2602_21384.bulkVelocity`, `Papers.arxiv_2602_21384.peculiarVelocity`,
  `Papers.arxiv_2602_21384.internalEnergyDensity`,
  `Papers.arxiv_2602_21384.specificInternalEnergy`, `Papers.arxiv_2602_21384.entropyDensity`,
  `Papers.arxiv_2602_21384.specificEntropy`, `Papers.arxiv_2602_21384.cauchyStress`,
  `Papers.arxiv_2602_21384.totalEnergyDensity`, `Papers.arxiv_2602_21384.totalEnergyFlux`,
  `Papers.arxiv_2602_21384.heatFlux`, `Papers.arxiv_2602_21384.entropyFlux`,
  `Papers.arxiv_2602_21384.bgkEntropyProduction`,
  `Papers.arxiv_2602_21384.integrable_euclidean3_iff`,
  `Papers.arxiv_2602_21384.integral_euclidean3_apply`.
- `Papers.arxiv_2602_21384.HasZeroHydroMoments`, `Papers.arxiv_2602_21384.cePartialSum`,
  `Papers.arxiv_2602_21384.IsExpansionIndependent`,
  `Papers.arxiv_2602_21384.caloricInternalEnergy`, `Papers.arxiv_2602_21384.idealGasPressure`,
  `Papers.arxiv_2602_21384.mechanicalPressure`,
  `Papers.arxiv_2602_21384.firstOrderCorrection`, `Papers.arxiv_2602_21384.bgkViscosity`,
  `Papers.arxiv_2602_21384.bgkConductivity`.

## Source correspondence

- `paper.tex` (`arXiv:2602.21384v2`), Section 2, Section 3, Section 4, Section 5, Section 6, and
  Appendix A (`paper.tex:1241`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_21384

open MeasureTheory Matrix Real
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Vector and Tensor Differential Operators in Three Dimensions -/

/-- Tensor (dyadic) outer product $a \otimes b \in \mathbb{R}^{3 \times 3}$ of two vectors
$a, b \in \mathbb{R}^3$. -/
def vecOuter (a b : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ a i * b j

theorem vecOuter_def (a b : EuclideanSpace ℝ (Fin 3)) :
    vecOuter a b = Matrix.of fun i j ↦ a i * b j := by rfl

@[simp, grind =]
theorem vecOuter_apply (a b : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    vecOuter a b i j = a i * b j := by rfl

/-- The self dyadic product $w \otimes w$ is symmetric. -/
theorem isSymm_vecOuter_self (w : EuclideanSpace ℝ (Fin 3)) : (vecOuter w w).IsSymm := by
  ext i j; simp [vecOuter_apply, mul_comm]

/-- The trace of $a \otimes b$ equals the Euclidean inner product $\langle a, b \rangle$. -/
@[simp]
theorem trace_vecOuter (a b : EuclideanSpace ℝ (Fin 3)) :
    (vecOuter a b).trace = ⟪a, b⟫_ℝ := by
  simp [Matrix.trace, vecOuter_apply, PiLp.inner_apply, mul_comm]

/-- The trace of $w \otimes w$ equals $\lVert w \rVert^2$. -/
theorem trace_vecOuter_self (w : EuclideanSpace ℝ (Fin 3)) :
    (vecOuter w w).trace = ‖w‖ ^ 2 := by
  rw [trace_vecOuter, real_inner_self_eq_norm_sq]

/-- Frobenius double contraction $(a \otimes b) : M = \langle a, M b \rangle$. -/
theorem frobenius_inner_vecOuter (a b : EuclideanSpace ℝ (Fin 3)) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ⟪vecOuter a b, M⟫_ℝ = ⟪a, M.toEuclideanLin b⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∑ j, vecOuter a b i j * M i j = (M *ᵥ b.ofLp) i * a.ofLp i
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [vecOuter_apply]; ring

/-- Euclidean spatial gradient $\nabla_{\vec{x}} \varphi(x) \in \mathbb{R}^3$ of a scalar field
$\varphi : \mathbb{R}^3 \to \mathbb{R}$. -/
noncomputable def spatialGradScalar (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)

theorem spatialGradScalar_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    spatialGradScalar φ x = WithLp.toLp 2 fun i ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  rfl

@[simp, grind =]
theorem spatialGradScalar_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    spatialGradScalar φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by rfl

/-- Row-wise spatial divergence $(\nabla_{\vec{x}} \cdot \mathbb{T})_i = \sum_j \partial_{x_j}
\mathbb{T}_{ij}$ of a second-order tensor field $\mathbb{T} : \mathbb{R}^3 \to
\mathbb{R}^{3 \times 3}$. -/
noncomputable def tensorDivergence
    (T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ fderivDivergence (fun y ↦ WithLp.toLp 2 fun j ↦ T y i j) x

theorem tensorDivergence_def
    (T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tensorDivergence T x =
      WithLp.toLp 2 fun i ↦ fderivDivergence (fun y ↦ WithLp.toLp 2 fun j ↦ T y i j) x := by rfl

@[simp, grind =]
theorem tensorDivergence_apply
    (T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    tensorDivergence T x i =
      fderivDivergence (fun y ↦ WithLp.toLp 2 fun j ↦ T y i j) x := by rfl

/-- Scalar material time derivative $\frac{d\varphi}{dt} = \partial_t \varphi +
\vec{u} \cdot \nabla_{\vec{x}} \varphi$ along a velocity field $\vec{u}$. -/
noncomputable def materialDerivScalar
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  deriv (φ x) t + ⟪u x t, spatialGradScalar (fun y ↦ φ y t) x⟫_ℝ

theorem materialDerivScalar_def
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    materialDerivScalar u φ x t =
      deriv (φ x) t + ⟪u x t, spatialGradScalar (fun y ↦ φ y t) x⟫_ℝ := by rfl

@[simp, grind =]
theorem materialDerivScalar_apply
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    materialDerivScalar u φ x t =
      deriv (φ x) t + ⟪u x t, spatialGradScalar (fun y ↦ φ y t) x⟫_ℝ := by rfl

/-- Vector material time derivative $\frac{d\vec{F}}{dt} = \partial_t \vec{F} +
(\nabla_{\vec{x}} \vec{F}) \vec{u}$ along a velocity field $\vec{u}$. -/
noncomputable def materialDerivVec
    (u F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.toLp 2 fun i ↦ deriv (fun s ↦ F x s i) t) +
    (Matrix.deformationMatrix (fun y ↦ F y t) x).toEuclideanLin (u x t)

theorem materialDerivVec_def
    (u F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    materialDerivVec u F x t =
      (WithLp.toLp 2 fun i ↦ deriv (fun s ↦ F x s i) t) +
        (Matrix.deformationMatrix (fun y ↦ F y t) x).toEuclideanLin (u x t) := by rfl

/-- Scalar kinetic streaming operator $D_{\vec{v}} \varphi = \partial_t \varphi +
\vec{v} \cdot \nabla_{\vec{x}} \varphi$ at fixed microscopic velocity $\vec{v} \in \mathbb{R}^3$. -/
noncomputable def kineticDerivScalar (v : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  deriv (φ x) t + ⟪v, spatialGradScalar (fun y ↦ φ y t) x⟫_ℝ

@[simp, grind =]
theorem kineticDerivScalar_apply (v : EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    kineticDerivScalar v φ x t =
      deriv (φ x) t + ⟪v, spatialGradScalar (fun y ↦ φ y t) x⟫_ℝ := by rfl

/-- Vector kinetic streaming operator $D_{\vec{v}} \vec{F} = \partial_t \vec{F} +
(\nabla_{\vec{x}} \vec{F}) \vec{v}$ at fixed microscopic velocity $\vec{v} \in \mathbb{R}^3$. -/
noncomputable def kineticDerivVec (v : EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.toLp 2 fun i ↦ deriv (fun s ↦ F x s i) t) +
    (Matrix.deformationMatrix (fun y ↦ F y t) x).toEuclideanLin v

@[simp, grind =]
theorem kineticDerivVec_apply (v : EuclideanSpace ℝ (Fin 3))
    (F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    kineticDerivVec v F x t =
      (WithLp.toLp 2 fun i ↦ deriv (fun s ↦ F x s i) t) +
        (Matrix.deformationMatrix (fun y ↦ F y t) x).toEuclideanLin v := by rfl

/-! ### Local Maxwellian, BGK Operator, and Macroscopic Velocity Moments -/

/-- Specific gas constant $R_s = k_B / m$ for identical particles of mass $m$ and Boltzmann
constant $k_B$. -/
noncomputable def specificGasConstant (kB m : ℝ) : ℝ := kB / m

theorem specificGasConstant_def (kB m : ℝ) : specificGasConstant kB m = kB / m := by rfl

@[simp, grind =]
theorem specificGasConstant_apply (kB m : ℝ) : specificGasConstant kB m = kB / m := by rfl

/-- Three-dimensional local Maxwellian velocity distribution
$f^{(0)}(v) = \frac{\rho}{m} \left(\frac{4}{3}\pi e\right)^{-3/2}
\exp\!\left(-\frac{\lVert v - u \rVert^2}{\frac{4}{3} e}\right)$ with particle mass $m$, mass
density $\rho$, mean velocity $u \in \mathbb{R}^3$, and specific internal energy $e$. -/
noncomputable def localMaxwellian (m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (e : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) *
    Real.exp (-‖v - u‖ ^ 2 / ((4 / 3 : ℝ) * e))

theorem localMaxwellian_def (m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (e : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    localMaxwellian m ρ u e v =
      (ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-‖v - u‖ ^ 2 / ((4 / 3 : ℝ) * e)) := by rfl

@[simp, grind =]
theorem localMaxwellian_apply (m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (e : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    localMaxwellian m ρ u e v =
      (ρ / m) * ((4 / 3 : ℝ) * Real.pi * e) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-‖v - u‖ ^ 2 / ((4 / 3 : ℝ) * e)) := by rfl

/-- Identification of `localMaxwellian` with $m^{-1}$ times `MeasureTheory.globalMaxwellian` at
temperature $T = \frac{2}{3} e$. -/
theorem localMaxwellian_eq_inv_mul_globalMaxwellian (m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (e : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    localMaxwellian m ρ u e v = m⁻¹ * globalMaxwellian ρ u ((2 / 3 : ℝ) * e) v := by
  simp only [localMaxwellian_apply, globalMaxwellian_apply, Nat.cast_ofNat]
  have h1 : (-(3 : ℝ) / 2) = -(3 / 2 : ℝ) := by norm_num
  rw [h1, show (2 : ℝ) * Real.pi * (2 / 3 * e) = 4 / 3 * Real.pi * e by ring,
    show (2 : ℝ) * (2 / 3 * e) = 4 / 3 * e by ring]
  ring

/-- Strict positivity of `localMaxwellian` for $m > 0$, $\rho > 0$, and $e > 0$. -/
theorem localMaxwellian_pos {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (u v : EuclideanSpace ℝ (Fin 3)) : 0 < localMaxwellian m ρ u e v := by
  rw [localMaxwellian_eq_inv_mul_globalMaxwellian]
  exact mul_pos (inv_pos.mpr hm) (globalMaxwellian_pos hρ (by positivity) u v)

/-- Logarithm of `localMaxwellian` (`\label{TTT}`, `paper.tex:451`):
$\log f^{(0)}(v) = \log(\rho / m) - \frac{3}{2} \log\!\left(\frac{4}{3} \pi e\right) -
\frac{3}{4 e} \lVert v - u \rVert^2$. -/
theorem log_localMaxwellian {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    Real.log (localMaxwellian m ρ u e v) =
      Real.log (ρ / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e) -
        ‖v - u‖ ^ 2 / ((4 / 3 : ℝ) * e) := by
  have h1 : 0 < ρ / m := div_pos hρ hm
  have h2 : 0 < (4 / 3 : ℝ) * Real.pi * e := by positivity
  rw [localMaxwellian_apply, Real.log_mul (mul_pos h1 (Real.rpow_pos_of_pos h2 _)).ne'
    (Real.exp_pos _).ne', Real.log_mul h1.ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h2, Real.log_exp]
  ring

/-- Every `localMaxwellian` is a stationary equilibrium of the full Boltzmann collision operator
`MeasureTheory.boltzmannCollisionOp`: $Q(f^{(0)}, f^{(0)}) = 0$. -/
theorem boltzmannCollisionOp_localMaxwellian
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (e : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    boltzmannCollisionOp B (localMaxwellian m ρ u e) v = 0 := by
  have hfun : localMaxwellian m ρ u e = fun w ↦ m⁻¹ * globalMaxwellian ρ u (2 / 3 * e) w := by
    ext w; exact localMaxwellian_eq_inv_mul_globalMaxwellian m ρ u e w
  have hzero := boltzmannCollisionOp_globalMaxwellian B ρ u (2 / 3 * e) v
  rw [boltzmannCollisionOp_apply, boltzmannGainOp_apply, boltzmannLossOp_apply] at hzero ⊢
  rw [hfun]
  have hgain : (∫ vStar, ∫ ω, B (v - vStar) ω *
        (m⁻¹ * globalMaxwellian ρ u (2 / 3 * e) (elasticPostVel v vStar ω)) *
        (m⁻¹ * globalMaxwellian ρ u (2 / 3 * e) (elasticPostVelStar v vStar ω))
        ∂sphereSurfaceMeasure 3) =
      (m⁻¹) ^ 2 * ∫ vStar, ∫ ω, B (v - vStar) ω *
        globalMaxwellian ρ u (2 / 3 * e) (elasticPostVel v vStar ω) *
        globalMaxwellian ρ u (2 / 3 * e) (elasticPostVelStar v vStar ω)
        ∂sphereSurfaceMeasure 3 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
  have hloss : (m⁻¹ * globalMaxwellian ρ u (2 / 3 * e) v) *
        (∫ vStar, boltzmannAngularIntegral B (v - vStar) *
          (m⁻¹ * globalMaxwellian ρ u (2 / 3 * e) vStar)) =
      (m⁻¹) ^ 2 * (globalMaxwellian ρ u (2 / 3 * e) v *
        ∫ vStar, boltzmannAngularIntegral B (v - vStar) *
          globalMaxwellian ρ u (2 / 3 * e) vStar) := by
    have h1 : (∫ vStar, boltzmannAngularIntegral B (v - vStar) *
          (m⁻¹ * globalMaxwellian ρ u (2 / 3 * e) vStar)) =
        m⁻¹ * ∫ vStar, boltzmannAngularIntegral B (v - vStar) *
          globalMaxwellian ρ u (2 / 3 * e) vStar := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun vStar ↦ by ring)
    rw [h1]; ring
  rw [hgain, hloss]
  linear_combination (m⁻¹) ^ 2 * hzero

/-- Bhatnagar–Gross–Krook (BGK) relaxation collision operator
$Q_{\mathrm{BGK}}(f, f^{(0)})(v) = -\frac{1}{\tau}(f(v) - f^{(0)}(v))$. -/
noncomputable def bgkCollisionOp (τ : ℝ) (f f0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(1 / τ) * (f v - f0 v)

theorem bgkCollisionOp_def (τ : ℝ) (f f0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    bgkCollisionOp τ f f0 v = -(1 / τ) * (f v - f0 v) := by rfl

@[simp, grind =]
theorem bgkCollisionOp_apply (τ : ℝ) (f f0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    bgkCollisionOp τ f f0 v = -(1 / τ) * (f v - f0 v) := by rfl

theorem bgkCollisionOp_self (τ : ℝ) (f0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    bgkCollisionOp τ f0 f0 v = 0 := by simp

/-- For $\tau \neq 0$, $Q_{\mathrm{BGK}}(f, f^{(0)})(v) = 0$ holds iff $f(v) = f^{(0)}(v)$. -/
theorem bgkCollisionOp_eq_zero_iff {τ : ℝ} (hτ : τ ≠ 0) (f f0 : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    bgkCollisionOp τ f f0 v = 0 ↔ f v = f0 v := by
  simp [bgkCollisionOp_apply, hτ, sub_eq_zero]

/-- Macroscopic mass density $\rho = \int_{\mathbb{R}^3} m f(v)\,dv$. -/
noncomputable def massDensity (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, m * f v

@[simp, grind =]
theorem massDensity_apply (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    massDensity m f = ∫ v, m * f v := by rfl

/-- Macroscopic momentum density $\rho \vec{u} = \int_{\mathbb{R}^3} m \vec{v} f(v)\,dv$. -/
noncomputable def momentumDensity (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∫ v, (m * f v) • v

@[simp, grind =]
theorem momentumDensity_apply (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    momentumDensity m f = ∫ v, (m * f v) • v := by rfl

/-- Macroscopic mean (bulk) velocity $\vec{u} = \rho^{-1} \int_{\mathbb{R}^3} m \vec{v} f(v)\,dv$.
-/
noncomputable def bulkVelocity (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (massDensity m f)⁻¹ • momentumDensity m f

@[simp, grind =]
theorem bulkVelocity_apply (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    bulkVelocity m f = (massDensity m f)⁻¹ • momentumDensity m f := by rfl

/-- Peculiar (fluctuation) velocity $\vec{w} = \vec{v} - \vec{u}$. -/
def peculiarVelocity (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := v - u

@[simp, grind =]
theorem peculiarVelocity_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    peculiarVelocity u v = v - u := by rfl

/-- Internal energy density $\rho e = \int_{\mathbb{R}^3} \frac{m}{2} \lVert v - u \rVert^2
f(v)\,dv$ relative to mean velocity $u$. -/
noncomputable def internalEnergyDensity (m : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, (m / 2) * ‖v - u‖ ^ 2 * f v

@[simp, grind =]
theorem internalEnergyDensity_apply (m : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    internalEnergyDensity m u f = ∫ v, (m / 2) * ‖v - u‖ ^ 2 * f v := by rfl

/-- Specific internal energy $e = \rho^{-1} \int_{\mathbb{R}^3} \frac{m}{2}
\lVert v - \vec{u}[f] \rVert^2 f(v)\,dv$. -/
noncomputable def specificInternalEnergy (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (massDensity m f)⁻¹ * internalEnergyDensity m (bulkVelocity m f) f

@[simp, grind =]
theorem specificInternalEnergy_apply (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    specificInternalEnergy m f =
      (massDensity m f)⁻¹ * internalEnergyDensity m (bulkVelocity m f) f := by rfl

/-- Kinetic Boltzmann entropy density $\rho \eta = -\int_{\mathbb{R}^3} k_B \log(f(v))
f(v)\,dv$. -/
noncomputable def entropyDensity (kB : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  -∫ v, kB * Real.log (f v) * f v

@[simp, grind =]
theorem entropyDensity_apply (kB : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    entropyDensity kB f = -∫ v, kB * Real.log (f v) * f v := by rfl

/-- Specific entropy per unit mass $\eta = \rho^{-1} (-\int_{\mathbb{R}^3} k_B \log(f(v))
f(v)\,dv)$. -/
noncomputable def specificEntropy (m kB : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (massDensity m f)⁻¹ * entropyDensity kB f

@[simp, grind =]
theorem specificEntropy_apply (m kB : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    specificEntropy m kB f = (massDensity m f)⁻¹ * entropyDensity kB f := by rfl

/-- Kinetic Cauchy stress tensor $\mathbb{T}_{ij} = -\int_{\mathbb{R}^3} m (v_i - u_i)(v_j - u_j)
f(v)\,dv$. -/
noncomputable def cauchyStress (m : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ -∫ v, m * (v i - u i) * (v j - u j) * f v

@[simp, grind =]
theorem cauchyStress_apply (m : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) :
    cauchyStress m u f i j = -∫ v, m * (v i - u i) * (v j - u j) * f v := by rfl

/-- Symmetry $\mathbb{T}^T = \mathbb{T}$ of the kinetic Cauchy stress tensor. -/
theorem isSymm_cauchyStress (m : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : (cauchyStress m u f).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cauchyStress_apply, neg_inj]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by ring)

/-- Total kinetic + internal energy density $\mathcal{E} = \int_{\mathbb{R}^3} \frac{1}{2} m
\lVert v \rVert^2 f(v)\,dv$. -/
noncomputable def totalEnergyDensity (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v

@[simp, grind =]
theorem totalEnergyDensity_apply (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalEnergyDensity m f = ∫ v, (1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v := by rfl

/-- Total energy flux $\mathcal{F} = \int_{\mathbb{R}^3} \frac{1}{2} m \lVert v \rVert^2 v
f(v)\,dv$. -/
noncomputable def totalEnergyFlux (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∫ v, ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) • v

@[simp, grind =]
theorem totalEnergyFlux_apply (m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    totalEnergyFlux m f = ∫ v, ((1 / 2 : ℝ) * m * ‖v‖ ^ 2 * f v) • v := by rfl

/-- Heat flux vector $\vec{Q} = \int_{\mathbb{R}^3} \frac{1}{2} m \lVert v - u \rVert^2 (v - u)
f(v)\,dv$. -/
noncomputable def heatFlux (m : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ v, ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * f v) • (v - u)

@[simp, grind =]
theorem heatFlux_apply (m : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    heatFlux m u f = ∫ v, ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * f v) • (v - u) := by rfl

/-- Kinetic entropy flux vector $\vec{\Phi} = \int_{\mathbb{R}^3} -k_B (v - u) f(v) \log(f(v))\,dv$.
-/
noncomputable def entropyFlux (kB : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ v, (-kB * f v * Real.log (f v)) • (v - u)

@[simp, grind =]
theorem entropyFlux_apply (kB : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    entropyFlux kB u f = ∫ v, (-kB * f v * Real.log (f v)) • (v - u) := by rfl

/-- Local BGK entropy production rate
$\xi = \int_{\mathbb{R}^3} -k_B Q_{\mathrm{BGK}}(f, f^{(0)})(v) \log(f(v))\,dv$. -/
noncomputable def bgkEntropyProduction (kB τ : ℝ)
    (f f0 : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, -kB * bgkCollisionOp τ f f0 v * Real.log (f v)

@[simp, grind =]
theorem bgkEntropyProduction_apply (kB τ : ℝ) (f f0 : EuclideanSpace ℝ (Fin 3) → ℝ) :
    bgkEntropyProduction kB τ f f0 = ∫ v, -kB * bgkCollisionOp τ f f0 v * Real.log (f v) := by rfl

/-- Explicit algebraic form $\xi = \frac{1}{\tau} \int_{\mathbb{R}^3} k_B (f - f^{(0)}) \log f\,dv$
of `bgkEntropyProduction`. -/
theorem bgkEntropyProduction_eq_inv_tau_integral (kB τ : ℝ)
    (f f0 : EuclideanSpace ℝ (Fin 3) → ℝ) :
    bgkEntropyProduction kB τ f f0 =
      (1 / τ) * ∫ v, kB * (f v - f0 v) * Real.log (f v) := by
  rw [bgkEntropyProduction_apply, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp [bgkCollisionOp_apply]; ring)

/-- Componentwise integrability of a `EuclideanSpace ℝ (Fin 3)`-valued map. -/
theorem integrable_euclidean3_iff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → EuclideanSpace ℝ (Fin 3)} :
    Integrable F μ ↔ ∀ i : Fin 3, Integrable (fun x ↦ F x i) μ := by
  constructor
  · intro hF i
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hF
  · intro hF
    have hsum : F = fun x ↦
        (F x 0) • EuclideanSpace.single 0 1 +
          (F x 1) • EuclideanSpace.single 1 1 +
          (F x 2) • EuclideanSpace.single 2 1 := by
      ext x j
      fin_cases j <;> simp [EuclideanSpace.single]
    rw [hsum]
    exact (((hF 0).smul_const _).add ((hF 1).smul_const _)).add ((hF 2).smul_const _)

/-- Coordinate evaluation `(∫ x, F x ∂μ) i = ∫ x, F x i ∂μ` for an integrable
`EuclideanSpace ℝ (Fin 3)`-valued map. -/
theorem integral_euclidean3_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → EuclideanSpace ℝ (Fin 3)} (hF : Integrable F μ) (i : Fin 3) :
    (∫ x, F x ∂μ) i = ∫ x, F x i ∂μ := by
  simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hF).symm

/-! ### Chapman–Enskog Truncation, Equations of State, and Transport Coefficients -/

/-- Chapman–Enskog solvability condition (`\label{eq:solvability}`, `paper.tex:536`): vanishing
zeroth, first, and second velocity moments $\int_{\mathbb{R}^3} g(v)\,dv = 0$,
$\int_{\mathbb{R}^3} v g(v)\,dv = 0$, and $\int_{\mathbb{R}^3} \lVert v \rVert^2 g(v)\,dv = 0$. -/
def HasZeroHydroMoments (g : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  (∫ v, g v) = 0 ∧ (∫ v, g v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * g v) = 0

@[simp, grind =]
theorem hasZeroHydroMoments_iff {g : EuclideanSpace ℝ (Fin 3) → ℝ} :
    HasZeroHydroMoments g ↔
      (∫ v, g v) = 0 ∧ (∫ v, g v • v) = 0 ∧ (∫ v, ‖v‖ ^ 2 * g v) = 0 := by rfl

/-- Order-$k$ Chapman–Enskog partial sum $\sum_{i=0}^k \mathrm{Kn}^i f^{(i)}(v)$ (`paper.tex:564`).
-/
noncomputable def cePartialSum (Kn : ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), Kn ^ i * fSeq i v

@[simp, grind =]
theorem cePartialSum_apply (Kn : ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ) (k : ℕ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    cePartialSum Kn fSeq k v = ∑ i ∈ Finset.range (k + 1), Kn ^ i * fSeq i v := by rfl

/-- Expansion independence of a macroscopic observable $\varphi$ (`Definition 1`,
`paper.tex:556–562`): $\varphi[f] = \varphi\left[\sum_{i=0}^k \mathrm{Kn}^i f^{(i)}\right]$ for
every truncation order $k \in \mathbb{N}$. -/
def IsExpansionIndependent {α : Type*} (φ : (EuclideanSpace ℝ (Fin 3) → ℝ) → α) (Kn : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (fSeq : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ k : ℕ, φ f = φ (cePartialSum Kn fSeq k)

@[simp, grind =]
theorem isExpansionIndependent_iff {α : Type*} {φ : (EuclideanSpace ℝ (Fin 3) → ℝ) → α}
    {Kn : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {fSeq : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsExpansionIndependent φ Kn f fSeq ↔ ∀ k : ℕ, φ f = φ (cePartialSum Kn fSeq k) := by rfl

/-- Caloric equation of state $e(\rho, \eta) = \frac{3}{2} \rho^{2/3}
\exp\!\left(\frac{2}{3 R_s}(\eta - C)\right)$ (`\label{eq:eos0}`, `paper.tex:662`). -/
noncomputable def caloricInternalEnergy (Rs C ρ η : ℝ) : ℝ :=
  (3 / 2 : ℝ) * ρ ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C))

@[simp, grind =]
theorem caloricInternalEnergy_apply (Rs C ρ η : ℝ) :
    caloricInternalEnergy Rs C ρ η =
      (3 / 2 : ℝ) * ρ ^ (2 / 3 : ℝ) * Real.exp ((2 / (3 * Rs)) * (η - C)) := by rfl

/-- Monatomic ideal-gas thermal equation of state $p = R_s \theta \rho$ (`\label{eq:idealgas}`,
`paper.tex:690`). -/
noncomputable def idealGasPressure (Rs θ ρ : ℝ) : ℝ := Rs * θ * ρ

@[simp, grind =]
theorem idealGasPressure_apply (Rs θ ρ : ℝ) : idealGasPressure Rs θ ρ = Rs * θ * ρ := by rfl

/-- Mechanical pressure $\hat{p} = \frac{1}{3} \mathrm{tr}(\mathbb{T})$, the spherical component of
the Cauchy stress tensor (`paper.tex:705`). -/
noncomputable def mechanicalPressure (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 3 : ℝ) * T.trace

@[simp, grind =]
theorem mechanicalPressure_apply (T : Matrix (Fin 3) (Fin 3) ℝ) :
    mechanicalPressure T = (1 / 3 : ℝ) * T.trace := by rfl

/-- First-order BGK Chapman–Enskog velocity perturbation (`\label{eq:first_order_correction}`,
`paper.tex:862`, `paper.tex:1279`):
$f^{(1)}(v) = -\tilde{\tau} f^{(0)}(v) \left[\frac{3}{2} \frac{(w \otimes w)^d : \mathbb{D}^d}{e}
+ \left(\frac{3}{4} \frac{\lVert w \rVert^2}{e} - \frac{5}{2}\right) w \cdot
\frac{\nabla_{\vec{x}} e}{e}\right]$. -/
noncomputable def firstOrderCorrection (τTilde m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (e : ℝ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) (gradE : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -τTilde * localMaxwellian m ρ u e v *
    ((3 / 2 : ℝ) *
        (⟪Elasticity.deviatoric (vecOuter (v - u) (v - u)), Elasticity.deviatoric D⟫_ℝ / e) +
      ((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) * ⟪v - u, e⁻¹ • gradE⟫_ℝ)

@[simp, grind =]
theorem firstOrderCorrection_apply (τTilde m ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (e : ℝ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) (gradE : EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    firstOrderCorrection τTilde m ρ u e D gradE v =
      -τTilde * localMaxwellian m ρ u e v *
        ((3 / 2 : ℝ) *
            (⟪Elasticity.deviatoric (vecOuter (v - u) (v - u)), Elasticity.deviatoric D⟫_ℝ / e) +
          ((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) * ⟪v - u, e⁻¹ • gradE⟫_ℝ) := by rfl

/-- First-order BGK dynamic shear viscosity $\nu = \tau p$ (`paper.tex:885`). -/
noncomputable def bgkViscosity (τ p : ℝ) : ℝ := τ * p

@[simp, grind =]
theorem bgkViscosity_apply (τ p : ℝ) : bgkViscosity τ p = τ * p := by rfl

/-- First-order BGK Fourier thermal conductivity $\kappa = \frac{5}{2} R_s \tau p$
(`paper.tex:885`). -/
noncomputable def bgkConductivity (Rs τ p : ℝ) : ℝ := (5 / 2 : ℝ) * Rs * τ * p

@[simp, grind =]
theorem bgkConductivity_apply (Rs τ p : ℝ) :
    bgkConductivity Rs τ p = (5 / 2 : ℝ) * Rs * τ * p := by rfl

end Papers.arxiv_2602_21384
