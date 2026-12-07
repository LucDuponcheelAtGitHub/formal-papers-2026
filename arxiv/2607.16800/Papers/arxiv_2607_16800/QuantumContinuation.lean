module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2607_16800.LocalContinuation
public import Papers.arxiv_2607_16800.SpectralGapFidelity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Quantum SE Homotopy Continuation, Commutator Velocity, and Unreduced Gauge Nullspace

Section 4.2 & App. B.3 (`IP-PDT_new.tex`, `arXiv:2607.16800v2`): commutator force
$i[\mathbf{G},\mathbf{H}]$, Clairaut–Schwarz exchange, Thm 4.7 + 2-qubit witness, and unreduced
$\mathbb{R}^{3nD}$ gauge-nullspace obstruction.

## Main declarations
* `hasDerivAt_flatHomotopyEnergy_zero`, `deriv_partialGradTheta_seSliceHomotopyEnergy`,
  `norm_deriv_partialGradTheta_seSliceHomotopyEnergy_le`, `seSliceHomotopyEnergy_one`,
  `deriv_partialGradTheta_twoLayerGenerator_zero`, `se_local_continuation`, `tiltedZHamiltonian`,
  `deriv_partialGradTheta_twoLayerGenerator_of_commute`, `wireZeroYSlice`,
  `seSliceEnergy_tiltedZHamiltonian_wireZeroYSlice`, `exists_se_local_continuation_witness`,
  `exists_hessian_null_vector_flatSEEnergy`, `not_isNondegenerateLocalMin_flatSEEnergy`,
  `not_strongConvexOn_nhds_flatSEEnergy`, `twoQubit_unreduced_gauge_counterexample`.

## Source correspondence (`IP-PDT_new.tex`, `arXiv:2607.16800v2`)
Sec. 4.2 Thm 4.7, App. B.3 Step 2, and unreduced $\mathbb{R}^{3nD}$ nullspace obstruction.

## Formalization Notes: See `README.md#formalization-notes`. -/

@[expose] public section
open Filter Set
open Real (cos sin sqrt)
open scoped BigOperators ComplexOrder Gradient InnerProductSpace Matrix Matrix.Norms.L2Operator
open scoped Topology
namespace Papers.arxiv_2607_16800

local notation "toECLM" => Matrix.toEuclideanCLM (𝕜 := ℂ)
local notation "toELin" => Matrix.toEuclideanLin
local notation "esingle" => EuclideanSpace.single
local notation "idRR" => (ContinuousLinearMap.id ℝ ℝ)
local notation "fSE" => flatSEEnergy
local notation "sSE" => seSliceEnergy
local notation "sSH" => seSliceHomotopyEnergy
local notation "tLG" => twoLayerGenerator
local notation "eSQ" => embedSingleQubit
local notation "pGrad" => partialGradTheta
local notation "pHess" => partialHessTheta
local notation "fGrad" => flatSEGrad
local notation "fHess" => flatSEHess
local notation "NQMat" => NQuBitMatrix
local notation "FSEP" => FlatSEParams
local notation "UGrp" n:max => Matrix.unitaryGroup (Fin n → Fin 2) ℂ
local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Iℂ" => Complex.I
local notation "NACG" => NormedAddCommGroup
local notation "IPSℝ" => InnerProductSpace ℝ

private lemma hd_ray {E : Type*} [NACG E] [NormedSpace ℝ E] (x v : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ x + u • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x
private lemma fin2_bits_cases (x : Fin 2 → Fin 2) :
    x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
  have hx : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  revert hx; generalize x 0 = a; generalize x 1 = b; fin_cases a <;> fin_cases b <;> intro hx <;>
    simp [hx]

/-! ### 1. Commutator Driving Force and Clairaut–Schwarz Mixed Derivative -/
/-- Agreement of the Riesz `gradient` of `flatSEEnergy` with `flatSEGrad`. -/
@[simp] theorem gradient_flatSEEnergy_eq_flatSEGrad {n : ℕ} (M U_ent : NQMat n) (D : ℕ)
    (θ : FSEP n D) : gradient (fSE M U_ent D) θ = fGrad M U_ent D θ :=
  ext_inner_right ℝ fun _ ↦ by rw [inner_gradient_left, inner_flatSEGrad]
/-- Initial homotopy $\lambda$-derivative on `FlatSEParams n D` for Hermitian $\mathbf{G}$. -/
theorem hasDerivAt_flatHomotopyEnergy_zero {n : ℕ} {G : NQMat n} (hG : G.IsHermitian)
    (H U_ent : NQMat n) (D : ℕ) (θ : FSEP n D) : HasDerivAt (fun lam : ℝ ↦ flatHomotopyEnergy H
      U_ent G D (θ, lam)) (fSE (Iℂ • (G * H - H * G)) U_ent D θ) 0 :=
  ((hasDerivAt_vqeStateEnergy_exp hG H (flatSEState U_ent D θ)).congr_of_eventuallyEq (.of_forall
    fun _ ↦ by rw [flatHomotopyEnergy_def, homotopyEnergy_def, homotopyUnitary_def, vqeEnergy_def,
      applyMat_mul, ← flatSEState_eq_applyMat])).congr_deriv rfl
/-- Initial homotopy $\lambda$-derivative along a continuous linear parameter slice `ι`. -/
theorem hasDerivAt_seSliceHomotopyEnergy_zero {n : ℕ} {E : Type*} [NACG E] [IPSℝ E] {G : NQMat n}
    (hG : G.IsHermitian) (H U_ent : NQMat n) (D : ℕ) (ι : E →L[ℝ] FSEP n D) (x : E) : HasDerivAt
    (fun lam : ℝ ↦ sSH H U_ent G D ι (x, lam)) (sSE (Iℂ • (G * H - H * G)) U_ent D ι x) 0 :=
  hasDerivAt_flatHomotopyEnergy_zero hG H U_ent D (ι x)
/-- Chain-rule inner-product representation of `gradient (seSliceEnergy M U_ent D ι)`. -/
theorem inner_gradient_seSliceEnergy {n : ℕ} {E : Type*} [NACG E] [IPSℝ E] [CompleteSpace E]
    (M U_ent : NQMat n) (D : ℕ) (ι : E →L[ℝ] FSEP n D) (x u : E) :
    ⟪gradient (sSE M U_ent D ι) x, u⟫_ℝ = ⟪fGrad M U_ent D (ι x), ι u⟫_ℝ := by
  rw [inner_gradient_left, show sSE M U_ent D ι = fSE M U_ent D ∘ ⇑ι from rfl, fderiv_comp x
    ((contDiff_flatSEEnergy M U_ent D 1).differentiable one_ne_zero (ι x)) ι.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, inner_flatSEGrad]
/-- Operator-norm bound `‖gradient (seSliceEnergy M U_ent D ι) x‖ ≤ ‖ι‖ * ‖flatSEGrad ...‖`. -/
theorem norm_gradient_seSliceEnergy_le {n : ℕ} {E : Type*} [NACG E] [IPSℝ E] [CompleteSpace E]
    (M U_ent : NQMat n) (D : ℕ) (ι : E →L[ℝ] FSEP n D) (x : E) :
    ‖gradient (sSE M U_ent D ι) x‖ ≤ ‖ι‖ * ‖fGrad M U_ent D (ι x)‖ := by
  set g := gradient (sSE M U_ent D ι) x; rcases eq_or_lt_of_le (norm_nonneg g) with h0 | hp
  · rw [← h0]; positivity
  · have hsq : ‖g‖ ^ 2 ≤ (‖ι‖ * ‖fGrad M U_ent D (ι x)‖) * ‖g‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_gradient_seSliceEnergy]; exact ((real_inner_le_norm
        _ _).trans (mul_le_mul_of_nonneg_left (ι.le_opNorm g) (norm_nonneg _))).trans_eq (by ring)
    nlinarith
/-- Clairaut–Schwarz exchange of $\partial_\lambda$ and $\nabla_{\mathbf{x}}$ on slices. -/
theorem deriv_partialGradTheta_seSliceHomotopyEnergy {n : ℕ} {E : Type*} [NACG E] [IPSℝ E]
    [CompleteSpace E] {G : NQMat n} (hG : G.IsHermitian) (H U_ent : NQMat n) (D : ℕ)
    (ι : E →L[ℝ] FSEP n D) (x : E) : deriv (fun lam ↦ pGrad (sSH H U_ent G D ι) (x, lam)) 0 =
      gradient (sSE (Iℂ • (G * H - H * G)) U_ent D ι) x := by
  set F := sSH H U_ent G D ι; have hF2 := contDiff_seSliceHomotopyEnergy H U_ent G D ι 2
  have hF1 := hF2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2); refine ext_inner_right ℝ fun u ↦ ?_
  have hinr (y : E) : HasDerivAt (fun l : ℝ ↦ (y, l)) ((0 : E), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_id 0)
  have hw : HasDerivAt (fun l ↦ pGrad F (x, l)) (deriv (fun l ↦ pGrad F (x, l)) 0) 0 :=
    ((((contDiffOn_partialGradTheta_and_continuousOn_partialHessTheta isOpen_univ fun _ _ ↦
      hF2.contDiffAt).1.contDiffAt univ_mem).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt 0 (hinr x)).differentiableAt.hasDerivAt
  have hdF := (hF2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have hin (l : ℝ) : ⟪pGrad F (x, l), u⟫_ℝ = fderiv ℝ F (x, l) (u, 0) := by
    rw [inner_partialGradTheta, show (fun y : E ↦ F (y, l)) = F ∘ fun y ↦ (y, l) from rfl,
      ((hF1.differentiable one_ne_zero (x, l)).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk
        (hasFDerivAt_const l x))).fderiv]; rfl
  have hrp : HasDerivAt (fun t : ℝ ↦ (x + t • u, (0 : ℝ))) (u, (0 : ℝ)) 0 :=
    (hd_ray x u 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hL := ((hw.inner ℝ (hasDerivAt_const 0 u)).congr_deriv (by rw [inner_zero_right, zero_add]))
    |>.unique (((((ContinuousLinearMap.apply ℝ ℝ (u, (0 : ℝ))).hasFDerivAt.comp (x, 0) (hdF
      (x, 0)).hasFDerivAt).comp_hasDerivAt 0 (hinr x)).congr_of_eventuallyEq (.of_forall hin)))
  have hR := ((((contDiff_seSliceEnergy (Iℂ • (G * H - H * G)) U_ent D ι 1).differentiable
      one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd_ray x u 0) (by simp)).congr_deriv
      inner_gradient_left.symm).unique ((((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ)))
      |>.hasFDerivAt.comp (x, 0) (hdF (x, 0)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hrp
      (by simp)).congr_of_eventuallyEq (.of_forall fun t ↦ (hasDerivAt_seSliceHomotopyEnergy_zero
      hG H U_ent D ι (x + t • u)).unique ((hF1.differentiable one_ne_zero (x + t • u, 0))
      |>.hasFDerivAt.comp_hasDerivAt 0 (hinr _))))
  rw [hL, hR]; simpa [ContinuousLinearMap.comp_apply] using ((hF2.contDiffAt (x := (x, 0)))
    |>.isSymmSndFDerivAt (by norm_num)).eq (0, 1) (u, 0)
/-- Clairaut–Schwarz mixed derivative identity on `FlatSEParams n D`. -/
theorem deriv_partialGradTheta_flatHomotopyEnergy {n : ℕ} {G : NQMat n} (hG : G.IsHermitian)
    (H U_ent : NQMat n) (D : ℕ) (θ : FSEP n D) : deriv (fun lam ↦ pGrad (flatHomotopyEnergy H
      U_ent G D) (θ, lam)) 0 = fGrad (Iℂ • (G * H - H * G)) U_ent D θ := by
  have h := deriv_partialGradTheta_seSliceHomotopyEnergy hG H U_ent D (.id ℝ (FSEP n D)) θ
  rwa [show sSE (Iℂ • (G * H - H * G)) U_ent D (.id ℝ (FSEP n D)) = fSE (Iℂ • (G * H - H * G))
    U_ent D from rfl, show sSH H U_ent G D (.id ℝ (FSEP n D)) = flatHomotopyEnergy H U_ent G D
    from rfl, gradient_flatSEEnergy_eq_flatSEGrad] at h
/-- Norm bounds on the homotopy mixed derivative at $\lambda = 0$. -/
theorem norm_deriv_partialGradTheta_seSliceHomotopyEnergy_le {n : ℕ} {E : Type*} [NACG E] [IPSℝ E]
    [CompleteSpace E] {G H U_ent : NQMat n} (hG : G.IsHermitian) (hH : H.IsHermitian)
    (hU : U_ent ∈ UGrp n) (D : ℕ) (ι : E →L[ℝ] FSEP n D) (x : E) : ‖deriv (fun lam ↦ pGrad (sSH H
      U_ent G D ι) (x, lam)) 0‖ ≤ ‖ι‖ * sqrt (3 * n * D : ℝ) * ‖G * H - H * G‖ ∧ ‖deriv (fun lam ↦
      pGrad (sSH H U_ent G D ι) (x, lam)) 0‖ ≤ 2 * ‖ι‖ * sqrt (3 * n * D : ℝ) * ‖G‖ * ‖H‖ := by
  rw [deriv_partialGradTheta_seSliceHomotopyEnergy hG H U_ent D ι x]
  have h1 : ‖gradient (sSE (Iℂ • (G * H - H * G)) U_ent D ι) x‖ ≤ ‖ι‖ * sqrt (3 * n * D : ℝ) *
      ‖G * H - H * G‖ := (norm_gradient_seSliceEnergy_le _ U_ent D ι x).trans <|
    (mul_le_mul_of_nonneg_left (norm_flatSEGrad_le (isHermitian_I_smul_commutator hG hH) hU _)
      (norm_nonneg ι)).trans_eq (by rw [norm_smul, Complex.norm_I, one_mul]; ring)
  exact ⟨h1, h1.trans ((mul_le_mul_of_nonneg_left (show ‖G * H - H * G‖ ≤ 2 * ‖G‖ * ‖H‖ by
    linarith [norm_sub_le (G * H) (H * G), norm_mul_le G H, norm_mul_le H G])
    (mul_nonneg (norm_nonneg ι) (Real.sqrt_nonneg _))).trans_eq (by ring))⟩
/-- At $\boldsymbol{\phi} = \mathbf{0}$, `seSliceHomotopyEnergy` reduces to `seSliceEnergy`. -/
theorem seSliceHomotopyEnergy_twoLayerGenerator_zero {n : ℕ} {E : Type*} [NACG E] [IPSℝ E]
    (H U_ent : NQMat n) (D : ℕ) (θ_ref : LayerParams n) (ι : E →L[ℝ] FSEP n D) (x : E)
    (lam : ℝ) : sSH H U_ent (tLG D θ_ref 0) D ι (x, lam) = sSE H U_ent D ι x := by
  rw [twoLayerGenerator_zero, seSliceHomotopyEnergy_def, flatHomotopyEnergy_def,
    homotopyEnergy_def, homotopyUnitary_def, smul_zero, NormedSpace.exp_zero, one_mul]; rfl
/-- At zero perturbation ($\boldsymbol{\phi} = \mathbf{0}$), the mixed derivative vanishes. -/
theorem deriv_partialGradTheta_twoLayerGenerator_zero {n : ℕ} {E : Type*} [NACG E] [IPSℝ E]
    [CompleteSpace E] (H U_ent : NQMat n) (D : ℕ) (θ_ref : LayerParams n) (ι : E →L[ℝ] FSEP n D)
    (x : E) : deriv (fun lam ↦ pGrad (sSH H U_ent (tLG D θ_ref 0) D ι) (x, lam)) 0 = 0 := by
  simp_rw [partialGradTheta_mk, seSliceHomotopyEnergy_twoLayerGenerator_zero]; exact deriv_const 0 _
/-- When Hermitian $\mathbf{G}$ commutes with $\mathbf{H}$, the mixed derivative vanishes. -/
theorem deriv_partialGradTheta_seSliceHomotopyEnergy_of_commute {n : ℕ} {E : Type*} [NACG E]
    [IPSℝ E] [CompleteSpace E] {G H : NQMat n} (hG : G.IsHermitian) (hcomm : Commute G H)
    (U_ent : NQMat n) (D : ℕ) (ι : E →L[ℝ] FSEP n D) (x : E) :
    deriv (fun lam ↦ pGrad (sSH H U_ent G D ι) (x, lam)) 0 = 0 := by
  rw [deriv_partialGradTheta_seSliceHomotopyEnergy hG H U_ent D ι x, sub_eq_zero.mpr hcomm.eq,
    smul_zero, show sSE (0 : NQMat n) U_ent D ι = fun _ ↦ 0 from funext fun _ ↦ by
      simp [seSliceEnergy_def, flatSEEnergy_eq_re_inner], gradient, fderiv_const_apply, map_zero]
/-- When `twoLayerGenerator D θ_ref φ_star` commutes with $\mathbf{H}$, mixed deriv vanishes. -/
theorem deriv_partialGradTheta_twoLayerGenerator_of_commute {n : ℕ} {E : Type*} [NACG E] [IPSℝ E]
    [CompleteSpace E] {H : NQMat n} (U_ent : NQMat n) (D : ℕ) (θ_ref : LayerParams n)
    {φ_star : TwoLayerFlatParams n} (hcomm : Commute (tLG D θ_ref φ_star) H) (ι : E →L[ℝ] FSEP n D)
    (x : E) : deriv (fun lam ↦ pGrad (sSH H U_ent (tLG D θ_ref φ_star) D ι) (x, lam)) 0 = 0 :=
  deriv_partialGradTheta_seSliceHomotopyEnergy_of_commute
    (isHermitian_twoLayerGenerator D θ_ref φ_star) hcomm U_ent D ι x

/-! ### 2. Quantum Single-Entangler Local Continuation -/
/-- Endpoint identity at $\lambda = 1$ for `seSliceHomotopyEnergy`. -/
theorem seSliceHomotopyEnergy_one {n : ℕ} {E : Type*} [NACG E] [IPSℝ E] (H U_ent : NQMat n)
    {D : ℕ} (hD : 1 ≤ D) (θ_ref : LayerParams n) {φ_star : TwoLayerFlatParams n}
    (hφ_lt : ∀ q : Fin n, qubitPerturbL1 φ_star q < Real.pi) (ι : E →L[ℝ] FSEP n D) (x : E) :
    sSH H U_ent (tLG D θ_ref φ_star) D ι (x, 1) = seEnergy H U_ent (D + 2) (jitterExpand θ_ref
      (unflattenTwoLayer φ_star).1 (unflattenTwoLayer φ_star).2 (unflattenSEParams (ι x))) :=
  homotopyEnergy_seCircuit_one H U_ent hD θ_ref hφ_lt (unflattenSEParams (ι x))
/-- Quantum single-entangler local continuation along `ι : E →L[ℝ] FlatSEParams n D`. -/
theorem se_local_continuation {n D : ℕ} {E : Type*} [NACG E] [IPSℝ E] [FiniteDimensional ℝ E]
    {H U_ent : NQMat n} (hH : H.IsHermitian) (hU : U_ent ∈ UGrp n) (hD : 1 ≤ D)
    {ι : E →L[ℝ] FSEP n D} {H₀ : E →L[ℝ] E} {x_star : E} {μ : ℝ} (hmin : IsNondegenerateLocalMin
      (sSE H U_ent D ι) H₀ x_star μ) (θ_ref : LayerParams n) {φ_star : TwoLayerFlatParams n}
    (hφ_lt : ∀ q : Fin n, qubitPerturbL1 φ_star q < Real.pi) (hcoup : gradient (sSE (Iℂ •
      (tLG D θ_ref φ_star * H - H * tLG D θ_ref φ_star)) U_ent D ι) x_star ≠ 0) :
    let G := tLG D θ_ref φ_star; let F := sSH H U_ent G D ι; φ_star ≠ 0 ∧ ((∀ x : E, F (x, 0) =
      sSE H U_ent D ι x) ∧ ∀ x : E, F (x, 1) = seEnergy H U_ent (D + 2) (jitterExpand θ_ref
      (unflattenTwoLayer φ_star).1 (unflattenTwoLayer φ_star).2 (unflattenSEParams (ι x)))) ∧
    ∃ (lam_max : ℝ) (x_curve : ℝ → E), lam_max ∈ Set.Ioc (0 : ℝ) 1 ∧ (ContDiffOn ℝ 1 x_curve
      (Set.Icc 0 lam_max) ∧ DifferentiableAt ℝ x_curve 0) ∧ (x_curve 0 = x_star ∧ ∀ lam ∈ Set.Icc
      0 lam_max, pGrad F (x_curve lam, lam) = 0) ∧ (∀ γ : ℝ → E, ContinuousOn γ (Set.Icc 0 lam_max)
      → γ 0 = x_star → (∀ lam ∈ Set.Icc 0 lam_max, pGrad F (γ lam, lam) = 0) → ∀ lam ∈ Set.Icc 0
      lam_max, γ lam = x_curve lam) ∧ (deriv x_curve 0 = -((coerciveEquiv hmin.mu_pos
      hmin.coercive).symm (gradient (sSE (Iℂ • (G * H - H * G)) U_ent D ι) x_star)) ∧ deriv
      x_curve 0 ≠ 0 ∧ ‖deriv x_curve 0‖ ≤ 2 * ‖ι‖ * sqrt (3 * n * D : ℝ) * ‖H‖ * ‖G‖ / μ) ∧
      (∀ lam ∈ Set.Icc 0 lam_max, ‖pHess F (x_curve lam, lam) - H₀‖ ≤ μ / 2 ∧ (∀ u : E, (μ / 2) *
        ‖u‖ ^ 2 ≤ ⟪pHess F (x_curve lam, lam) u, u⟫_ℝ) ∧ (∀ᶠ x in 𝓝 (x_curve lam), x ≠ x_curve lam
        → F (x_curve lam, lam) < F (x, lam)) ∧ IsLocalMin (fun x ↦ F (x, lam)) (x_curve lam)) := by
  intro G F; have hG := isHermitian_twoLayerGenerator D θ_ref φ_star
  have hd := deriv_partialGradTheta_seSliceHomotopyEnergy hG H U_ent D ι x_star
  obtain ⟨lm, xc, hI, hR, hZ, hU', ⟨hv, hvn, hvl⟩, hP⟩ := local_continuation_ift hmin
    (contDiff_seSliceHomotopyEnergy H U_ent G D ι 2).contDiffAt (seSliceHomotopyEnergy_zero H
    U_ent G D ι) (by rwa [hd]); rw [hd] at hv
  exact ⟨fun h0 ↦ hcoup <| by rw [← hd]; simpa [F, G, h0] using
    deriv_partialGradTheta_twoLayerGenerator_zero H U_ent D θ_ref ι x_star,
    ⟨seSliceHomotopyEnergy_zero H U_ent G D ι, seSliceHomotopyEnergy_one H U_ent hD θ_ref hφ_lt ι⟩,
    lm, xc, hI, hR, hZ, hU', ⟨hv, hvn, hvl.trans ((div_le_div_of_nonneg_right
      (norm_deriv_partialGradTheta_seSliceHomotopyEnergy_le hG hH hU D ι x_star).2
      hmin.mu_pos.le).trans_eq (by ring))⟩, hP⟩

/-! ### 3. Concrete Two-Qubit Entangled Witness for Local Continuation -/
/-- Two-qubit tilted longitudinal Pauli-$Z$ Hamiltonian $\mathbf{Z}_0 + 2\mathbf{Z}_1$. -/
noncomputable def tiltedZHamiltonian : NQMat 2 := eSQ 0 pauliZ + (2 : ℂ) • eSQ 1 pauliZ
lemma tiltedZHamiltonian_def : tiltedZHamiltonian = eSQ 0 pauliZ + (2 : ℂ) • eSQ 1 pauliZ := rfl
/-- The two-qubit tilted longitudinal Hamiltonian `tiltedZHamiltonian` is Hermitian. -/
theorem tiltedZHamiltonian_isHermitian : tiltedZHamiltonian.IsHermitian := by
  change tiltedZHamiltonian.conjTranspose = tiltedZHamiltonian
  rw [tiltedZHamiltonian_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    (embedSingleQubit_isHermitian 0 pauliZ_isHermitian).eq, (embedSingleQubit_isHermitian 1
      pauliZ_isHermitian).eq, Complex.star_def, map_ofNat]
/-- Unit-norm 1D slice $\alpha \mapsto \alpha \mathbf{e}_{0,0,0} \in \mathrm{FlatSEParams}(2,1)$. -/
noncomputable def wireZeroYSlice : ℝ →L[ℝ] FSEP 2 1 :=
  ContinuousLinearMap.smulRight idRR (esingle ((0 : Fin 1), (0 : Fin 2), (0 : Fin 3)) 1)
lemma wireZeroYSlice_def : wireZeroYSlice = ContinuousLinearMap.smulRight idRR
    (esingle ((0 : Fin 1), (0 : Fin 2), (0 : Fin 3)) 1) := rfl
local notation "tZH" => tiltedZHamiltonian
local notation "w0Y" => wireZeroYSlice
local notation "tQPZ" => twoQubitPauliZSum
local notation "cnot2" => cnotRing 2

private lemma expect_tensorProdMat_two (A0 A1 : Mat2) (u0 u1 : EuclideanSpace ℂ (Fin 2)) :
    ⟪tensorProdState ![u0, u1], toECLM (tensorProdMat ![A0, A1]) (tensorProdState ![u0, u1])⟫_ℂ =
      ⟪u0, toELin A0 u0⟫_ℂ * ⟪u1, toELin A1 u1⟫_ℂ := by
  rw [← applyMat_eq_toEuclideanCLM, applyMat_tensorProdMat_tensorProdState, show (fun q ↦ toELin
    (![A0, A1] q) (![u0, u1] q)) = ![toELin A0 u0, toELin A1 u1] from funext fun q ↦ by fin_cases
    q <;> rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Pi.star_apply, tensorProdState_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, show (∑ x : Fin 2 → Fin 2, (toELin A0 u0).ofLp (x 0) * (toELin A1 u1).ofLp
    (x 1) * star (u0.ofLp (x 0) * u1.ofLp (x 1))) = ∑ p : Fin 2 × Fin 2, (toELin A0 u0).ofLp p.1 *
    (toELin A1 u1).ofLp p.2 * star (u0.ofLp p.1 * u1.ofLp p.2) from Fintype.sum_equiv ⟨fun x ↦
    (x 0, x 1), fun p ↦ ![p.1, p.2], fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦
    rfl⟩ _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
private lemma embedSingleQubit_two_eq (q : Fin 2) (A : Mat2) :
    eSQ q A = tensorProdMat (if q = 0 then ![A, 1] else ![1, A]) := by
  rw [embedSingleQubit_def]; congr 1; funext i; fin_cases q <;> fin_cases i <;> rfl
private lemma rotY_ketZero_inner (A : Mat2) (α : ℝ) : let v := toELin (rotY α) (esingle 0 1)
    ⟪v, toELin A v⟫_ℂ = (cos (α / 2) : ℂ) ^ 2 * A 0 0 + (cos (α / 2) * sin (α / 2) : ℂ) *
      (A 0 1 + A 1 0) + (sin (α / 2) : ℂ) ^ 2 * A 1 1 := by
  intro v; simp [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Matrix.toLpLin_apply, Matrix.mulVec, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
private lemma flatSEState_cnotRing2_singleY (q : Fin 2) (α : ℝ) : flatSEState cnot2 1 (α • esingle
    ((0 : Fin 1), q, (0 : Fin 3)) 1) = let v := toELin (rotY α) (esingle 0 1); if q = 0 then
    tensorProdState ![esingle 0 1, v] else WithLp.toLp 2 (fun x : Fin 2 → Fin 2 ↦ if x 0 = x 1
    then v.ofLp (x 0) else 0) := by
  have hst : flatSEState cnot2 1 (α • esingle ((0 : Fin 1), q, (0 : Fin 3)) 1) = applyMat cnot2
      (tensorProdState (if q = 0 then ![toELin (rotY α) (esingle 0 1), esingle 0 1] else
        ![esingle 0 1, toELin (rotY α) (esingle 0 1)])) := by
    rw [flatSEState_def, seState_def, seCircuit_one, applyMat_mul, ketZero_eq_tensorProdState,
      rotFwdLayer_def, applyMat_tensorProdMat_tensorProdState]; congr 2; funext r
    rw [show unflattenSEParams (α • esingle ((0 : Fin 1), q, (0 : Fin 3)) 1) 0 r = if r = q then
      ![α, 0, 0] else 0 from funext fun i ↦ by by_cases hr : r = q <;> [subst hr; skip] <;>
      [fin_cases i <;> simp; simp [hr]]]; fin_cases q <;> fin_cases r <;> simp [rotFwd_def]
  rw [hst, cnotRing_two, applyMat_mul]; ext x; change (applyMat (permMatrix (cnotPerm 1 0
    (by decide))) (applyMat (permMatrix (cnotPerm 0 1 (by decide))) _)).ofLp x = _
  rw [applyMat_permMatrix_apply, applyMat_permMatrix_apply, cnotPerm_inv, cnotPerm_inv]
  have hp : ∀ a b : Fin 2, cnotPerm 0 1 (by decide) (cnotPerm 1 0 (by decide) ![a, b]) = if a = 0
      then (if b = 0 then ![0, 0] else ![1, 0]) else (if b = 0 then ![1, 1] else ![0, 1]) := by
    decide
  rcases fin2_bits_cases x with rfl | rfl | rfl | rfl <;> fin_cases q <;>
    simp [hp, Matrix.toLpLin_apply, tensorProdState_apply, Fin.prod_univ_two]
private lemma wireZeroY_expect (q : Fin 2) (A : Mat2) (α : ℝ) : fSE (eSQ q A) cnot2 1 (w0Y α) =
    if q = 0 then (A 0 0).re else ((cos (α / 2) : ℂ) ^ 2 * A 0 0 + (cos (α / 2) * sin (α / 2) : ℂ)
      * (A 0 1 + A 1 0) + (sin (α / 2) : ℂ) ^ 2 * A 1 1).re := by
  rw [flatSEEnergy_eq_re_inner, show w0Y α = α • esingle ((0 : Fin 1), (0 : Fin 2), (0 : Fin 3)) 1
    by simp [wireZeroYSlice_def], flatSEState_cnotRing2_singleY 0 α, embedSingleQubit_two_eq q A]
  fin_cases q
  · simp only [Fin.zero_eta, ↓reduceIte]; rw [expect_tensorProdMat_two, rotY_ketZero_inner]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.toLpLin_apply]
  · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]; rw [expect_tensorProdMat_two, show ⟪esingle
      (0 : Fin 2) (1 : ℂ), toELin (1 : Mat2) (esingle 0 1)⟫_ℂ = 1 by simp, one_mul,
      rotY_ketZero_inner]
/-- Depth-$1$ SE energy along `wireZeroYSlice`: $E_1^{\iota}(\alpha) = 1 + 2\cos\alpha$. -/
theorem seSliceEnergy_tiltedZHamiltonian_wireZeroYSlice (α : ℝ) :
    sSE tZH cnot2 1 w0Y α = 1 + 2 * cos α := by
  have h1 : fSE ((2 : ℂ) • eSQ 1 pauliZ) cnot2 1 (w0Y α) = 2 * cos α := by
    rw [flatSEEnergy_eq_re_inner, map_smul, smul_apply, inner_smul_right, show (2 : ℂ) =
      ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, ← flatSEEnergy_eq_re_inner,
      wireZeroY_expect]
    simp only [Fin.reduceEq, ↓reduceIte, pauliZ_apply_zero_zero, pauliZ_apply_zero_one,
      pauliZ_apply_one_zero, pauliZ_apply_one_one]
    rw [show (cos (α / 2) : ℂ) ^ 2 * 1 + (cos (α / 2) * sin (α / 2) : ℂ) * (0 + 0) +
      (sin (α / 2) : ℂ) ^ 2 * (-1) = ((cos (α / 2) ^ 2 - sin (α / 2) ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re, ← Real.cos_two_mul', show 2 * (α / 2) = α by ring]
  rw [seSliceEnergy_def, tiltedZHamiltonian_def, flatSEEnergy_add_ham, wireZeroY_expect,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, pauliZ_apply_zero_zero, Complex.one_re, h1]
/-- Concrete 2-qubit (`n = 2`, `D = 1`, `cnotRing 2`) witness for `se_local_continuation`. -/
theorem exists_se_local_continuation_witness :
    ∃ (H₀ : ℝ →L[ℝ] ℝ) (x_star μ : ℝ) (θ_ref : LayerParams 2) (φ_star : TwoLayerFlatParams 2),
      let H := tZH; let U_ent := cnot2; let ι := w0Y; let G := tLG 1 θ_ref φ_star
      let F := sSH H U_ent G 1 ι; H.IsHermitian ∧ U_ent ∈ UGrp 2 ∧ IsNondegenerateLocalMin
      (sSE H U_ent 1 ι) H₀ x_star μ ∧ (∀ q : Fin 2, qubitPerturbL1 φ_star q < Real.pi) ∧
      gradient (sSE (Iℂ • (G * H - H * G)) U_ent 1 ι) x_star = -1 ∧ φ_star ≠ 0 ∧ ∃ (lam_max : ℝ)
      (x_curve : ℝ → ℝ), lam_max ∈ Set.Ioc (0 : ℝ) 1 ∧ ContDiffOn ℝ 1 x_curve (Set.Icc 0 lam_max)
      ∧ x_curve 0 = x_star ∧ deriv x_curve 0 ≠ 0 ∧ (∀ lam ∈ Set.Icc 0 lam_max, pGrad F
      (x_curve lam, lam) = 0 ∧ IsLocalMin (fun x ↦ F (x, lam)) (x_curve lam)) := by
  let H₀ : ℝ →L[ℝ] ℝ := (2 : ℝ) • idRR
  let φ_star : TwoLayerFlatParams 2 :=
    (1 / 2 : ℝ) • esingle ((0 : Fin 2), (1 : Fin 2), (0 : Fin 3)) 1
  have hE : sSE tZH cnot2 1 w0Y = fun α : ℝ ↦ 1 + 2 * cos α :=
    funext seSliceEnergy_tiltedZHamiltonian_wireZeroYSlice
  have hf2 : fderiv ℝ (fderiv ℝ (fun y : ℝ ↦ 1 + 2 * cos y)) Real.pi =
      ContinuousLinearMap.smulRight idRR H₀ := by
    have hd1 (α : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 + 2 * cos y) (-2 * sin α) α := by
      simpa [mul_neg] using ((Real.hasDerivAt_cos α).const_mul 2).const_add 1
    rw [show fderiv ℝ (fun y : ℝ ↦ 1 + 2 * cos y) = fun α ↦ (-2 * sin α) • idRR from funext
      fun α ↦ by ext; rw [(hd1 α).hasFDerivAt.fderiv]; simp [mul_comm]]; ext
    rw [((by simpa [Real.cos_pi] using (Real.hasDerivAt_sin Real.pi).const_mul (-2) : HasDerivAt
      (fun α ↦ -2 * sin α) 2 Real.pi).smul_const idRR).hasFDerivAt.fderiv]; simp [H₀, mul_comm]
  have hmin : IsNondegenerateLocalMin (sSE tZH cnot2 1 w0Y) H₀ Real.pi 2 := by
    refine ⟨?_, by positivity, fun u v ↦ by rw [hE, hf2]; simp [H₀]; ring, fun u v ↦ by
      simp [H₀]; ring, fun u ↦ by simp [H₀]; nlinarith [sq_nonneg u]⟩
    rw [hE]; exact .of_forall fun α ↦ by dsimp; rw [Real.cos_pi]; linarith [Real.neg_one_le_cos α]
  have hφ_lt : ∀ q : Fin 2, qubitPerturbL1 φ_star q < Real.pi := qubitPerturbL1_lt_pi_of_norm_le_one
    (by dsimp [φ_star]; rw [norm_smul, Real.norm_eq_abs, show ‖esingle ((0 : Fin 2), (1 : Fin 2),
      (0 : Fin 3)) (1 : ℝ)‖ = 1 by simp]; norm_num)
  have hG : tLG 1 0 φ_star = -(1 / 4 : ℝ) • eSQ 1 pauliY := by
    have hq : (unflattenTwoLayer φ_star).1 0 = 0 ∧ (unflattenTwoLayer φ_star).2 0 = 0 ∧
        (unflattenTwoLayer φ_star).2 1 = 0 ∧ (unflattenTwoLayer φ_star).1 1 = ![1 / 2, 0, 0] := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [φ_star]
    have hs : 0 < sin (1 / 4) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [Real.pi_gt_three])
    rw [twoLayerGenerator_def, Fin.sum_univ_two, hq.1, hq.2.1, Pi.zero_apply, twoLayerWire_zero,
      su2Generator_one, embedSingleQubit_zero, zero_add, show twoLayerWire 1 ((0 : LayerParams 2) 1)
        ((unflattenTwoLayer φ_star).1 1) ((unflattenTwoLayer φ_star).2 1) = rotY (-1 / 2) by
        rw [twoLayerWire_def, Pi.zero_apply, zero_add, zero_add, hq.2.2.1, hq.2.2.2]; simp
        [rotInv_def]; ring_nf, su2Generator_def, su2SkewPart_eq_pauli_sum
        (rotY_mem_specialUnitaryGroup _), rotY_apply_zero_zero, rotY_apply_one_zero, show
        (-1 / 2 : ℝ) / 2 = -(1 / 4 : ℝ) by ring, Real.cos_neg, Real.sin_neg, Complex.ofReal_re,
      su2LogScale_def, ← Real.sin_sq (1 / 4), Real.sqrt_sq hs.le, ite_eq_right hs.ne',
      Real.arccos_cos (by positivity) (by linarith [Real.pi_gt_three])]
    simp only [Complex.ofReal_neg, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.ofReal_zero,
      zero_smul, neg_smul, zero_add, Complex.neg_re, Complex.ofReal_re, add_zero]
    rw [smul_neg, smul_smul, ← Complex.ofReal_mul, show ((1 / 4 : ℝ) / sin (1 / 4)) * sin (1 / 4) =
      (1 / 4 : ℝ) by field_simp [hs.ne'], ← neg_smul, ← Complex.coe_smul, embedSingleQubit_smul,
      ← neg_smul]
  have hc : Iℂ • (tLG 1 0 φ_star * tZH - tZH * tLG 1 0 φ_star) = eSQ 1 pauliX := by
    rw [hG, tiltedZHamiltonian_def, ← Complex.coe_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_add, Matrix.add_mul, (commute_embedSingleQubit_of_ne (by decide : (1 : Fin 2) ≠ 0)
        pauliY pauliZ).eq, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, add_sub_add_left_eq_sub,
      ← smul_sub, show eSQ (1 : Fin 2) pauliY * eSQ 1 pauliZ - eSQ 1 pauliZ * eSQ 1 pauliY =
        (2 * Iℂ) • eSQ 1 pauliX by rw [← embedSingleQubit_mul, ← embedSingleQubit_mul,
          ← embedSingleQubit_sub, pauliY_mul_pauliZ, pauliZ_mul_pauliY, sub_neg_eq_add,
          ← two_smul ℂ, smul_smul, embedSingleQubit_smul], smul_smul, smul_smul, smul_smul]
    convert one_smul ℂ (eSQ (1 : Fin 2) pauliX); push_cast; linear_combination -Complex.I_sq
  have hg : gradient (sSE (Iℂ • (tLG 1 0 φ_star * tZH - tZH * tLG 1 0 φ_star)) cnot2 1 w0Y)
      Real.pi = -1 := by
    rw [hc, show sSE (eSQ 1 pauliX) cnot2 1 w0Y = sin from funext fun α ↦ by
      rw [seSliceEnergy_def, wireZeroY_expect]; simp only [Fin.reduceEq, ↓reduceIte,
        pauliX_apply_zero_zero, pauliX_apply_zero_one, pauliX_apply_one_zero, pauliX_apply_one_one]
      rw [show (cos (α / 2) : ℂ) ^ 2 * 0 + (cos (α / 2) * sin (α / 2) : ℂ) * (1 + 1) +
        (sin (α / 2) : ℂ) ^ 2 * 0 = ((2 * sin (α / 2) * cos (α / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re, ← Real.sin_two_mul, show 2 * (α / 2) = α by ring]]
    exact ext_inner_right ℝ fun _ ↦ by
      rw [inner_gradient_left, (Real.hasDerivAt_sin Real.pi).hasFDerivAt.fderiv]; simp [Real.cos_pi]
  obtain ⟨hφ, _, lm, xc, hI, ⟨hC, _⟩, ⟨hx0, hr⟩, _, ⟨_, hvn, _⟩, hP⟩ := se_local_continuation
    tiltedZHamiltonian_isHermitian (cnotRing_mem_unitaryGroup 2) le_rfl hmin 0 hφ_lt
    (by rw [hg]; norm_num)
  exact ⟨H₀, Real.pi, 2, 0, φ_star, tiltedZHamiltonian_isHermitian, cnotRing_mem_unitaryGroup 2,
    hmin, hφ_lt, hg, hφ, lm, xc, hI, hC, hx0, hvn, fun l hl ↦ ⟨hr l hl, (hP l hl).2.2.2⟩⟩

/-! ### 4. Unreduced Parameter-Space Gauge Nullspace and Counterexample -/
private lemma exists_seCircuit_layerZero_decomp {n D : ℕ} (hD : 1 ≤ D) (U_ent : NQMat n)
    (θ₀ : Fin D → LayerParams n) : ∃ M_upper : NQMat n, ∀ layer₀ : LayerParams n,
    seCircuit U_ent D (Function.update θ₀ ⟨0, hD⟩ layer₀) = M_upper * rotFwdLayer layer₀ := by
  induction D with
  | zero => omega
  | succ m ih => cases m with
    | zero => exact ⟨U_ent, fun l ↦ by rw [seCircuit_one]; exact congrArg (U_ent * ·) (by
        change rotFwdLayer (Function.update θ₀ ⟨0, _⟩ l ⟨0, _⟩) = _; rw [Function.update_self])⟩
    | succ k =>
      obtain ⟨M', hM'⟩ := ih (Nat.succ_pos k) (θ₀ ∘ Fin.castSucc)
      refine ⟨seLayer (k + 1) (θ₀ (Fin.last (k + 1))) * M', fun l ↦ ?_⟩
      have hc : Function.update θ₀ ⟨0, Nat.succ_pos (k + 1)⟩ l ∘ Fin.castSucc =
          Function.update (θ₀ ∘ Fin.castSucc) ⟨0, Nat.succ_pos k⟩ l := funext fun j ↦ by
        by_cases hj : j = ⟨0, Nat.succ_pos k⟩
        · subst hj; simp
        · rw [Function.comp_apply, Function.update_of_ne fun h ↦ hj (Fin.ext (by
            simpa using congr_arg Fin.val h)), Function.update_of_ne hj]; rfl
      change seLayer (k + 1) (Function.update θ₀ ⟨0, _⟩ l (Fin.last (k + 1))) * seCircuit U_ent
        (k + 1) (Function.update θ₀ ⟨0, _⟩ l ∘ Fin.castSucc) = _
      rw [Function.update_of_ne (fun h ↦ by simpa using congr_arg Fin.val h), hc, hM' l, mul_assoc]
private noncomputable def blochVec (x : EulerAngles) : Fin 3 → ℝ
  | 0 => sin (x 0) * cos (x 2) + cos (x 0) * sin (x 1) * sin (x 2)
  | 1 => -cos (x 1) * sin (x 2)
  | 2 => cos (x 0) * cos (x 2) - sin (x 0) * sin (x 1) * sin (x 2)
private lemma rotFwd_col_zero_bloch (x : EulerAngles) : let α := rotFwd x 0 0; let β := rotFwd x 1 0
    2 * (star α * β).re = blochVec x 0 ∧ 2 * (star α * β).im = blochVec x 1 ∧
      ‖α‖ ^ 2 - ‖β‖ ^ 2 = blochVec x 2 ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
  intro α β; let c0 := cos (x 0 / 2); let s0 := sin (x 0 / 2); let c1 := cos (x 1 / 2)
  let s1 := sin (x 1 / 2); let c2 := cos (x 2 / 2); let s2 := sin (x 2 / 2)
  have hd (t : ℝ) : sin t = 2 * sin (t / 2) * cos (t / 2) ∧ cos t = cos (t / 2) ^ 2 - sin (t / 2)
      ^ 2 ∧ sin (t / 2) ^ 2 + cos (t / 2) ^ 2 = 1 := ⟨by rw [← Real.sin_two_mul (t / 2), show 2 *
      (t / 2) = t by ring], by rw [← Real.cos_two_mul', show 2 * (t / 2) = t by ring],
    Real.sin_sq_add_cos_sq _⟩
  obtain ⟨hs0, hc0, hp0⟩ := hd (x 0); obtain ⟨hs1, hc1, hp1⟩ := hd (x 1)
  obtain ⟨hs2, hc2, hp2⟩ := hd (x 2)
  have hxy : α.re = c0 * c1 * c2 - s0 * s1 * s2 ∧ α.im = -c0 * s1 * c2 + s0 * c1 * s2 ∧
      β.re = s0 * c1 * c2 + c0 * s1 * s2 ∧ β.im = -s0 * s1 * c2 - c0 * c1 * s2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [α, β, rotFwd_def, Matrix.mul_apply, Fin.sum_univ_two, c0,
      s0, c1, s1, c2, s2, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have hnsq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 2 * (star α * β).re = 2 * (α.re * β.re + α.im * β.im) by simp [Complex.mul_re],
      hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2]; dsimp [blochVec]; rw [hs0, hc0, hs1, hc2, hs2]
    linear_combination (2 * s0 * c0 * (c2 ^ 2 - s2 ^ 2)) * hp1
  · rw [show 2 * (star α * β).im = 2 * (α.re * β.im - α.im * β.re) by simp [Complex.mul_im]; ring,
      hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2]; dsimp [blochVec]; rw [hc1, hs2]
    linear_combination (-2 * (c1 ^ 2 - s1 ^ 2) * s2 * c2) * hp0
  · rw [hnsq, hnsq, hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2]; dsimp [blochVec]
    rw [hc0, hs0, hs1, hc2, hs2]; linear_combination ((c0 ^ 2 - s0 ^ 2) * (c2 ^ 2 - s2 ^ 2)) * hp1
  · rw [hnsq, hnsq, hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2]; linear_combination (c1 ^ 2 * c2 ^ 2 +
      s1 ^ 2 * c2 ^ 2 + c1 ^ 2 * s2 ^ 2 + s1 ^ 2 * s2 ^ 2) * hp0 + (c2 ^ 2 + s2 ^ 2) * hp1 + hp2
private lemma exists_layerZero_bloch_energy {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) {H : NQMat n}
    (hH : H.IsHermitian) (U_ent : NQMat n) (θ_star : FSEP n D) : let d₀ : Fin D := ⟨0, hD⟩
    let q₀ : Fin n := ⟨0, hn⟩; let e : Fin 3 → FSEP n D := fun i ↦ esingle (d₀, q₀, i) 1
    let x₀ : EulerAngles := fun i ↦ θ_star.ofLp (d₀, q₀, i); ∃ (c₀ : ℝ) (c : Fin 3 → ℝ), ∀ x :
      EulerAngles, fSE H U_ent D (θ_star + ∑ i : Fin 3, (x i - x₀ i) • e i) = c₀ + ∑ k : Fin 3,
      c k * blochVec x k := by
  intro d₀ q₀ e x₀; obtain ⟨M, hM⟩ := exists_seCircuit_layerZero_decomp hD U_ent
    (unflattenSEParams θ_star); let ls := unflattenSEParams θ_star d₀
  let vs : Fin n → EuclideanSpace ℂ (Fin 2) := fun q ↦ toELin (rotFwd (ls q)) (esingle 0 1)
  let ψ₀ := applyMat M (tensorProdState (Function.update vs q₀ (esingle 0 1)))
  let ψ₁ := applyMat M (tensorProdState (Function.update vs q₀ (esingle 1 1)))
  let h₀₀ := (⟪ψ₀, toECLM H ψ₀⟫_ℂ).re; let h₁₁ := (⟪ψ₁, toECLM H ψ₁⟫_ℂ).re
  let z₀₁ := ⟪ψ₀, toECLM H ψ₁⟫_ℂ; refine ⟨(h₀₀ + h₁₁) / 2, ![z₀₁.re, -z₀₁.im, (h₀₀ - h₁₁) / 2],
    fun x ↦ ?_⟩; let θ_x : FSEP n D := θ_star + ∑ i : Fin 3, (x i - x₀ i) • e i
  have hunf : unflattenSEParams θ_x =
      Function.update (unflattenSEParams θ_star) d₀ (Function.update ls q₀ x) := by
    ext d q i; simp only [θ_x, unflattenSEParams_apply, PiLp.add_apply, e, Fin.sum_univ_three,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    by_cases hd : d = d₀ <;> [subst hd; simp [hd]]
    by_cases hq : q = q₀ <;> [subst hq; simp [hq, ls]]; fin_cases i <;> simp [x₀, ls]
  have hst : flatSEState U_ent D θ_x = (rotFwd x 0 0) • ψ₀ + (rotFwd x 1 0) • ψ₁ := by
    rw [flatSEState_def, seState_def, hunf, hM, applyMat_mul, ketZero_eq_tensorProdState,
      rotFwdLayer_def, applyMat_tensorProdMat_tensorProdState]
    have hv : (fun q ↦ toELin (rotFwd (Function.update ls q₀ x q)) (esingle 0 1)) = Function.update
        vs q₀ ((rotFwd x 0 0) • esingle 0 1 + (rotFwd x 1 0) • esingle 1 1) := by
      funext q; by_cases hq : q = q₀ <;> [subst hq; simp [Function.update_of_ne hq, vs]]
      simp only [Function.update_self]; ext b; fin_cases b <;> simp [Matrix.toLpLin_apply]
    have hr (u : EuclideanSpace ℂ (Fin 2)) (z : Fin n → Fin 2) : (∏ q ∈ Finset.univ.erase q₀,
        (Function.update vs q₀ u q).ofLp (z q)) = ∏ q ∈ Finset.univ.erase q₀, (vs q).ofLp (z q) :=
      Finset.prod_congr rfl fun q hq ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    have htp : tensorProdState (Function.update vs q₀ ((rotFwd x 0 0) • esingle 0 1 + (rotFwd x 1 0)
        • esingle 1 1)) = (rotFwd x 0 0) • tensorProdState (Function.update vs q₀ (esingle 0 1)) +
        (rotFwd x 1 0) • tensorProdState (Function.update vs q₀ (esingle 1 1)) := by
      ext z; simp only [tensorProdState_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ q₀), Function.update_self, hr]; simp [add_mul]
    rw [hv, htp, applyMat_eq_toEuclideanCLM, map_add, map_smul, map_smul,
      ← applyMat_eq_toEuclideanCLM, ← applyMat_eq_toEuclideanCLM]
  set α := rotFwd x 0 0; set β := rotFwd x 1 0
  obtain ⟨hb0, hb1, hb2, hnorm1⟩ := rotFwd_col_zero_bloch x
  have h10 : ⟪ψ₁, toECLM H ψ₀⟫_ℂ = star z₀₁ := by simp only [z₀₁, Matrix.toEuclideanCLM_apply]; rw
    [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH) ψ₁ ψ₀, ← inner_conj_symm]; rfl
  have hre_aa (z w : ℂ) : (starRingEnd ℂ z * (z * w)).re = ‖z‖ ^ 2 * w.re := by
    rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [flatSEEnergy_eq_re_inner, hst]; change (⟪α • ψ₀ + β • ψ₁, toECLM H (α • ψ₀ + β • ψ₁)⟫_ℂ).re
    = _; rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_smul_right, h10]
  simp only [Complex.add_re]; rw [← add_assoc, add_assoc ((starRingEnd ℂ α * (α * ⟪ψ₀, toECLM H
    ψ₀⟫_ℂ)).re), ← Complex.add_re, show (starRingEnd ℂ α * (β * z₀₁) + starRingEnd ℂ β * (α *
    star z₀₁)).re = 2 * (star α * β).re * z₀₁.re - 2 * (star α * β).im * z₀₁.im by
    rw [show starRingEnd ℂ β * (α * star z₀₁) = star (star α * β * z₀₁) by simp [mul_assoc,
      mul_comm, mul_left_comm], ← Complex.star_def, ← mul_assoc (star α) β z₀₁]; simp only
      [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.mul_re]; ring, hre_aa, hre_aa,
    Fin.sum_univ_three]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]; change _ = (h₀₀ + h₁₁) / 2 + (z₀₁.re * blochVec x 0 + -z₀₁.im *
    blochVec x 1 + (h₀₀ - h₁₁) / 2 * blochVec x 2); linear_combination (h₀₀ / 2) * hnorm1 +
    (h₁₁ / 2) * hnorm1 + ((h₀₀ - h₁₁) / 2) * hb2 + z₀₁.re * hb0 - z₀₁.im * hb1
private noncomputable def blochDeriv (x v : EulerAngles) : Fin 3 → ℝ
  | 0 => v 0 * (cos (x 0) * cos (x 2) - sin (x 0) * sin (x 1) * sin (x 2)) + v 1 * (cos (x 0) *
      cos (x 1) * sin (x 2)) + v 2 * (-sin (x 0) * sin (x 2) + cos (x 0) * sin (x 1) * cos (x 2))
  | 1 => v 1 * (sin (x 1) * sin (x 2)) + v 2 * (-cos (x 1) * cos (x 2))
  | 2 => v 0 * (-sin (x 0) * cos (x 2) - cos (x 0) * sin (x 1) * sin (x 2)) + v 1 * (-sin (x 0) *
      cos (x 1) * sin (x 2)) + v 2 * (-cos (x 0) * sin (x 2) - sin (x 0) * sin (x 1) * cos (x 2))
private lemma blochVec_ray_reg (x v : EulerAngles) (k : Fin 3) : ContDiff ℝ 2 (fun t : ℝ ↦
    blochVec (x + t • v) k) ∧ HasDerivAt (fun t : ℝ ↦ blochVec (x + t • v) k) (blochDeriv x v k)
      0 := by
  have hs (i : Fin 3) : ContDiff ℝ 2 (fun t : ℝ ↦ sin (x i + t * v i)) ∧ HasDerivAt (fun t : ℝ ↦
      sin (x i + t * v i)) (cos (x i) * v i) 0 := ⟨Real.contDiff_sin.comp (contDiff_const.add
    (contDiff_id.mul contDiff_const)), by simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
      (v i)).const_add (x i)).sin⟩
  have hc (i : Fin 3) : ContDiff ℝ 2 (fun t : ℝ ↦ cos (x i + t * v i)) ∧ HasDerivAt (fun t : ℝ ↦
      cos (x i + t * v i)) (-sin (x i) * v i) 0 := ⟨Real.contDiff_cos.comp (contDiff_const.add
    (contDiff_id.mul contDiff_const)), by simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
      (v i)).const_add (x i)).cos⟩
  fin_cases k
  · exact ⟨((hs 0).1.mul (hc 2).1).add (((hc 0).1.mul (hs 1).1).mul (hs 2).1), (((hs 0).2.mul
      (hc 2).2).add (((hc 0).2.mul (hs 1).2).mul (hs 2).2)).congr_deriv
      (by simp [blochDeriv]; ring)⟩
  · exact ⟨(hc 1).1.neg.mul (hs 2).1, ((hc 1).2.neg.mul (hs 2).2).congr_deriv
      (by simp [blochDeriv]; ring)⟩
  · exact ⟨((hc 0).1.mul (hc 2).1).sub (((hs 0).1.mul (hs 1).1).mul (hs 2).1), (((hc 0).2.mul
      (hc 2).2).sub (((hs 0).2.mul (hs 1).2).mul (hs 2).2)).congr_deriv
      (by simp [blochDeriv]; ring)⟩
private lemma hasDerivAt_flatSEEnergy_ray_all {n D : ℕ} (H U_ent : NQMat n) (θ w : FSEP n D) :
    (∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ fSE H U_ent D (θ + u • w)) ⟪fGrad H U_ent D (θ + t • w),
      w⟫_ℝ t) ∧ HasDerivAt (fun t : ℝ ↦ ⟪fGrad H U_ent D (θ + t • w), w⟫_ℝ) ⟪fHess H U_ent D θ w,
      w⟫_ℝ 0 :=
  ⟨fun t ↦ (((contDiff_flatSEEnergy H U_ent D 1).differentiable one_ne_zero (θ + t • w)).hasFDerivAt
    |>.comp_hasDerivAt (f := fun u : ℝ ↦ θ + u • w) t (hd_ray θ w t)).congr_deriv
    (inner_flatSEGrad _ _ _ _ _).symm, (((((contDiff_flatSEGrad H U_ent D 1).differentiable
    one_ne_zero θ).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hd_ray θ w 0) (by simp))).inner ℝ
    (hasDerivAt_const 0 w)).congr_deriv (by rw [inner_zero_right, zero_add, ← flatSEHess_def])⟩

/-- Unreduced Bloch-sphere gauge nullspace at stationary points of `flatSEEnergy` ($n, D \ge 1$). -/
theorem exists_hessian_null_vector_flatSEEnergy {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    {H : NQMat n} (hH : H.IsHermitian) (U_ent : NQMat n) {θ_star : FSEP n D}
    (hcrit : gradient (fSE H U_ent D) θ_star = 0) : ∃ w : FSEP n D, w ≠ 0 ∧
      ⟪fHess H U_ent D θ_star w, w⟫_ℝ = 0 := by
  let d₀ : Fin D := ⟨0, hD⟩; let q₀ : Fin n := ⟨0, hn⟩
  let e : Fin 3 → FSEP n D := fun i ↦ esingle (d₀, q₀, i) 1
  let x₀ : EulerAngles := fun i ↦ θ_star.ofLp (d₀, q₀, i)
  obtain ⟨c₀, c, hbloch⟩ := exists_layerZero_bloch_energy hn hD hH U_ent θ_star
  have hgrad0 : fGrad H U_ent D θ_star = 0 := by rwa [← gradient_flatSEEnergy_eq_flatSEGrad]
  have hray (r : EulerAngles) (t : ℝ) : fSE H U_ent D (θ_star + t • ∑ i : Fin 3, r i • e i) =
      c₀ + ∑ k : Fin 3, c k * blochVec (x₀ + t • r) k := by
    rw [show θ_star + t • ∑ i : Fin 3, r i • e i = θ_star + ∑ i : Fin 3,
      ((x₀ + t • r) i - x₀ i) • e i by rw [Finset.smul_sum]; simp [smul_smul], hbloch]
  by_cases hs2 : sin (x₀ 2) = 0
  · refine ⟨e 1, fun h0 ↦ by simpa [e] using congr_arg (fun v ↦ v.ofLp (d₀, q₀, 1)) h0, ?_⟩
    have hc (t : ℝ) : fSE H U_ent D (θ_star + t • e 1) = fSE H U_ent D θ_star := by
      rw [show e 1 = ∑ i : Fin 3, (![0, 1, 0] : EulerAngles) i • e i by simp [Fin.sum_univ_three],
        hray ![0, 1, 0] t, show fSE H U_ent D θ_star = c₀ + ∑ k : Fin 3, c k * blochVec x₀ k by
        simpa using hray 0 0]
      exact congr_arg _ (Finset.sum_congr rfl fun k _ ↦ by fin_cases k <;> simp [blochVec, hs2])
    obtain ⟨hd1, hd2⟩ := hasDerivAt_flatSEEnergy_ray_all H U_ent θ_star (e 1)
    exact hd2.unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (.of_forall fun t ↦
      (hd1 t).unique ((hasDerivAt_const t _).congr_of_eventuallyEq (.of_forall hc))))
  · let r : EulerAngles := ![-sin (x₀ 2), cos (x₀ 1) * cos (x₀ 2), sin (x₀ 1) * sin (x₀ 2)]
    let w : FSEP n D := ∑ i : Fin 3, r i • e i
    have hw : w ≠ 0 := fun h0 ↦ hs2 (neg_eq_zero.mp <| by
      have hlp : w.ofLp (d₀, q₀, 0) = 0 := by rw [h0]; rfl
      rwa [show w.ofLp (d₀, q₀, 0) = r 0 by dsimp [w]; rw [Fin.sum_univ_three]; simp [e]] at hlp)
    have hco (v : EulerAngles) : ∑ k : Fin 3, c k * blochDeriv x₀ v k = 0 := by
      have hdr := (hasDerivAt_flatSEEnergy_ray_all H U_ent θ_star (∑ i : Fin 3, v i • e i)).1 0
      rw [zero_smul, add_zero, hgrad0, inner_zero_left] at hdr
      exact (((HasDerivAt.fun_sum fun k _ ↦ (blochVec_ray_reg x₀ v k).2.const_mul (c k)).const_add
        c₀).congr_deriv (by simp) |>.congr_of_eventuallyEq (.of_forall (hray v))).unique hdr
    let u1 : Fin 3 → ℝ := ![cos (x₀ 0) * cos (x₀ 1), sin (x₀ 1), -sin (x₀ 0) * cos (x₀ 1)]
    have hcu : ∑ k : Fin 3, c k * u1 k = 0 := (mul_eq_zero.mp <| by
      rw [← show ∑ k : Fin 3, c k * blochDeriv x₀ ![0, 1, 0] k = sin (x₀ 2) * ∑ k : Fin 3,
        c k * u1 k by rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp [blochDeriv, u1]; ring]
      exact hco ![0, 1, 0]).resolve_left hs2
    have hcc (k : Fin 3) : c k = (∑ j : Fin 3, c j * blochVec x₀ j) * blochVec x₀ k := by
      rw [show c k = (∑ j : Fin 3, c j * blochVec x₀ j) * blochVec x₀ k + (∑ j : Fin 3, c j *
          u1 j) * u1 k + (∑ j : Fin 3, c j * blochDeriv x₀ ![0, 0, 1] j) * blochDeriv x₀ ![0, 0,
          1] k by rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]; fin_cases k <;>
          (dsimp [blochVec, blochDeriv, u1]; ring_nf; simp only [Real.sin_sq]; ring), hcu,
        hco ![0, 0, 1]]; ring
    let β : Fin 3 → ℝ → ℝ := fun k t ↦ blochVec (x₀ + t • r) k
    have hbd1 (k : Fin 3) (t : ℝ) : HasDerivAt (β k) (deriv (β k) t) t := (((blochVec_ray_reg x₀ r
      k).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable one_ne_zero t).hasDerivAt
    have hbd2 (k : Fin 3) : HasDerivAt (deriv (β k)) (deriv (deriv (β k)) 0) 0 :=
      (((blochVec_ray_reg x₀ r k).1.deriv').differentiable one_ne_zero 0).hasDerivAt
    have hnd1 (t : ℝ) : ∑ k : Fin 3, 2 * β k t * deriv (β k) t = 0 := by
      have hs1 (u : ℝ) : ∑ k : Fin 3, β k u ^ 2 = 1 := by
        rw [Fin.sum_univ_three]; dsimp [β, blochVec]; ring_nf; simp only [Real.sin_sq]; ring
      exact (by simpa using HasDerivAt.fun_sum fun k _ ↦ ((hbd1 k t).pow 2).congr_deriv (by ring) :
        HasDerivAt (fun u : ℝ ↦ ∑ k : Fin 3, β k u ^ 2) _ t).unique ((hasDerivAt_const t (1 : ℝ))
        |>.congr_of_eventuallyEq (.of_forall hs1))
    have hnd2 : ∑ k : Fin 3, blochVec x₀ k * deriv (deriv (β k)) 0 = 0 := by
      have hz := (HasDerivAt.fun_sum fun k _ ↦ ((hbd1 k 0).const_mul 2).mul (hbd2 k)).unique
        ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (.of_forall hnd1))
      have hb0' (k : Fin 3) : deriv (β k) 0 = 0 := by
        rw [(blochVec_ray_reg x₀ r k).2.deriv]; have hp1 := Real.sin_sq_add_cos_sq (x₀ 1)
        fin_cases k <;> simp only [r] <;> dsimp [blochDeriv]
        · linear_combination (cos (x₀ 0) * sin (x₀ 2) * cos (x₀ 2)) * hp1
        · ring
        · linear_combination (-sin (x₀ 0) * sin (x₀ 2) * cos (x₀ 2)) * hp1
      simp only [hb0', mul_zero, zero_add] at hz; simp_rw [show ∀ k, β k 0 = blochVec x₀ k from
        fun _ ↦ by simp [β], mul_assoc, ← Finset.mul_sum] at hz; linarith
    obtain ⟨hw1, hw2⟩ := hasDerivAt_flatSEEnergy_ray_all H U_ent θ_star w; refine ⟨w, hw, ?_⟩
    have h1d (t : ℝ) : HasDerivAt (fun u : ℝ ↦ c₀ + ∑ k : Fin 3, c k * β k u)
        (∑ k : Fin 3, c k * deriv (β k) t) t := by
      simpa using (HasDerivAt.fun_sum fun k _ ↦ (hbd1 k t).const_mul (c k)).const_add c₀
    have hmul : ∑ k : Fin 3, c k * deriv (deriv (β k)) 0 = (∑ j : Fin 3, c j * blochVec x₀ j) *
        ∑ k : Fin 3, blochVec x₀ k * deriv (deriv (β k)) 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hcc k]; ring
    rw [hw2.unique ((HasDerivAt.fun_sum fun k _ ↦ (hbd2 k).const_mul (c k)).congr_of_eventuallyEq
      (.of_forall fun t ↦ (hw1 t).unique ((h1d t).congr_of_eventuallyEq (.of_forall (hray r))))),
      hmul, hnd2, mul_zero]
/-- No point in `FlatSEParams n D` ($n, D \ge 1$) satisfies `IsNondegenerateLocalMin` for `fSE`. -/
theorem not_isNondegenerateLocalMin_flatSEEnergy {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) {H : NQMat n}
    (hH : H.IsHermitian) (U_ent : NQMat n) (H₀ : FSEP n D →L[ℝ] FSEP n D) (θ_star : FSEP n D)
    (μ : ℝ) : ¬ IsNondegenerateLocalMin (fSE H U_ent D) H₀ θ_star μ := by
  intro hmin; obtain ⟨w, hw, hw0⟩ := exists_hessian_null_vector_flatSEEnergy hn hD hH U_ent
    (gradient_eq_zero_of_isLocalMin hmin.isLocalMin)
  have hH₀ : ⟪H₀ w, w⟫_ℝ = ⟪fHess H U_ent D θ_star w, w⟫_ℝ := by rw [← hmin.hessian_apply,
    ← inner_fderiv_gradient_apply (contDiff_flatSEEnergy H U_ent D 2).contDiffAt w w,
    flatSEHess_def, show gradient (fSE H U_ent D) = fGrad H U_ent D from funext
    (gradient_flatSEEnergy_eq_flatSEGrad H U_ent D)]
  linarith [hmin.coercive w, mul_pos hmin.mu_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)), hH₀, hw0]
/-- On any `N_D ∈ 𝓝 θ_star` around a local min ($n, D \ge 1$), `flatSEEnergy` is not $\mu_D$-sc. -/
theorem not_strongConvexOn_nhds_flatSEEnergy {n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) {H : NQMat n}
    (hH : H.IsHermitian) (U_ent : NQMat n) {θ_star : FSEP n D} {N_D : Set (FSEP n D)} {μ_D : ℝ}
    (hN : N_D ∈ 𝓝 θ_star) (hμ : 0 < μ_D) (hmin : IsLocalMin (fSE H U_ent D) θ_star) :
    ¬ StrongConvexOn N_D μ_D (fSE H U_ent D) := by
  intro hsc; set f := fSE H U_ent D; obtain ⟨w, hw, hw0⟩ := exists_hessian_null_vector_flatSEEnergy
    hn hD hH U_ent (gradient_eq_zero_of_isLocalMin hmin); have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  obtain ⟨hdp, hdp2⟩ := hasDerivAt_flatSEEnergy_ray_all H U_ent θ_star w
  obtain ⟨hdn, hdn2⟩ := hasDerivAt_flatSEEnergy_ray_all H U_ent θ_star (-w)
  let ψ : ℝ → ℝ := fun t ↦ f (θ_star + t • w) + f (θ_star + t • (-w)) - 2 * f θ_star
  let g : ℝ → ℝ := fun t ↦ ⟪fGrad H U_ent D (θ_star + t • w), w⟫_ℝ + ⟪fGrad H U_ent D
    (θ_star + t • (-w)), -w⟫_ℝ
  have hψd (t : ℝ) : HasDerivAt ψ (g t) t := ((hdp t).add (hdn t)).sub_const (2 * f θ_star)
  have hbd : ∀ᶠ x in 𝓝 (0 : ℝ), ‖g x‖ ≤ (μ_D / 2 * ‖w‖ ^ 2) * ‖x‖ := by
    have hg0 : HasDerivAt g 0 0 := (hdp2.add hdn2).congr_deriv <| by
      rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, hw0, add_zero]
    simpa [show g 0 = 0 by simp [g]] using hg0.isLittleO.bound (by positivity : 0 < μ_D / 2 *
      ‖w‖ ^ 2)
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhds_iff.mp hbd
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.mem_nhds_iff.mp hN
  let t : ℝ := min (δ₁ / 2) (δ₂ / (2 * ‖w‖)); have htp : 0 < t := by positivity
  have hm (v : FSEP n D) (hv : ‖v‖ = ‖w‖) : θ_star + t • v ∈ N_D := hb₂ <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs,
      abs_of_nonneg htp.le]; exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) hwp.le).trans_eq
      (by field_simp [hwp.ne'])).trans_lt (half_lt_self hδ₂)
  have hsc2 := hsc.2 (hm w rfl) (hm (-w) (norm_neg w)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (θ_star + t • w) + (1 / 2 : ℝ) • (θ_star + t • (-w)) = θ_star by module,
    show ‖(θ_star + t • w) - (θ_star + t • (-w))‖ = 2 * t * ‖w‖ by rw [show (θ_star + t • w) -
      (θ_star + t • (-w)) = (2 * t) • w by module, norm_smul, Real.norm_eq_abs, abs_of_nonneg
      (by positivity)]] at hsc2; simp only [smul_eq_mul] at hsc2
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.Icc 0 t)
    (fun s _ ↦ (hψd s).differentiableAt) (fun s hs ↦ by
      rw [(hψd s).deriv]; have hsb : ‖g s‖ ≤ μ_D / 2 * ‖w‖ ^ 2 * ‖s‖ := hb₁ <| by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
        exact hs.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁))
      simp only [Real.norm_eq_abs, abs_of_nonneg hs.1] at hsb
      exact hsb.trans (mul_le_mul_of_nonneg_left hs.2 (by positivity)))
    (convex_Icc 0 t) (Set.left_mem_Icc.mpr htp.le) (Set.right_mem_Icc.mpr htp.le)
  rw [show ψ 0 = 0 by dsimp [ψ]; simp; ring, sub_zero, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg htp.le] at hmvt
  linarith [(abs_le.mp hmvt).2, show (0 : ℝ) < (μ_D / 2) * ‖w‖ ^ 2 * t ^ 2 by positivity,
    show μ_D * ‖w‖ ^ 2 * t ^ 2 ≤ ψ t by dsimp [ψ]; linarith]
/-- Two-qubit global-minimum counterexample on unreduced `FlatSEParams 2 1` refuting
`IsNondegenerateLocalMin` and `StrongConvexOn` on every neighborhood of
$\boldsymbol{\theta}_\star$. -/
theorem twoQubit_unreduced_gauge_counterexample :
    ∃ θ_star : FSEP 2 1, twoQubitPauliZSum.IsHermitian ∧ cnot2 ∈ UGrp 2 ∧ fSE tQPZ cnot2 1 θ_star
      = -2 ∧ (∀ θ : FSEP 2 1, fSE tQPZ cnot2 1 θ_star ≤ fSE tQPZ cnot2 1 θ) ∧ IsLocalMin
      (fSE tQPZ cnot2 1) θ_star ∧ (∀ (H₀ : FSEP 2 1 →L[ℝ] FSEP 2 1) (μ : ℝ),
        ¬ IsNondegenerateLocalMin (fSE tQPZ cnot2 1) H₀ θ_star μ) ∧ (∀ (N_D : Set (FSEP 2 1))
      (μ_D : ℝ), N_D ∈ 𝓝 θ_star → 0 < μ_D → ¬ StrongConvexOn N_D μ_D (fSE tQPZ cnot2 1)) := by
  let θ_star : FSEP 2 1 := Real.pi • esingle ((0 : Fin 1), (1 : Fin 2), (0 : Fin 3)) 1
  have hE : fSE tQPZ cnot2 1 θ_star = -2 := by
    rw [flatSEEnergy_eq_re_inner, show flatSEState cnot2 1 θ_star = tensorProdState
        ![esingle 1 1, esingle 1 1] by
      rw [show θ_star = Real.pi • esingle ((0 : Fin 1), (1 : Fin 2), (0 : Fin 3)) 1 from rfl,
        flatSEState_cnotRing2_singleY 1 Real.pi]; simp only [Fin.reduceEq, ↓reduceIte]; ext x
      rcases fin2_bits_cases x with rfl | rfl | rfl | rfl <;> simp [Matrix.toLpLin_apply,
        tensorProdState_apply, Fin.prod_univ_two, Real.cos_pi_div_two, Real.sin_pi_div_two],
      twoQubitPauliZSum_def, map_add, add_apply, inner_add_right, Complex.add_re,
      expect_tensorProdMat_two, expect_tensorProdMat_two,
      show ⟪esingle (1 : Fin 2) (1 : ℂ), toELin (1 : Mat2) (esingle 1 1)⟫_ℂ = 1 by simp,
      show ⟪esingle (1 : Fin 2) (1 : ℂ), toELin pauliZ (esingle 1 1)⟫_ℂ = -1 by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
          Matrix.toLpLin_apply]]; norm_num
  have hgl (θ : FSEP 2 1) : fSE tQPZ cnot2 1 θ_star ≤ fSE tQPZ cnot2 1 θ := by
    rw [hE, flatSEEnergy_def, seEnergy_def, vqeEnergy_def]
    have hHn : ‖tQPZ‖ ≤ 2 := by
      rw [show tQPZ = eSQ 0 pauliZ + eSQ 1 pauliZ by
        rw [twoQubitPauliZSum_def, embedSingleQubit_two_eq 0, embedSingleQubit_two_eq 1]; simp]
      exact (norm_add_le _ _).trans_eq
        (by rw [norm_embedSingleQubit, norm_embedSingleQubit, norm_pauliZ]; norm_num)
    linarith [(abs_le.mp <| abs_vqeStateEnergy_le_norm tQPZ
      (isNormalizedState_applyMat_of_mem_unitaryGroup (seCircuit_mem_unitaryGroup
        (cnotRing_mem_unitaryGroup 2) 1 (unflattenSEParams θ))
        (isNormalizedState_ketZero 2))).1, hHn]
  exact ⟨θ_star, twoQubitPauliZSum_isHermitian, cnotRing_mem_unitaryGroup 2, hE, hgl,
    .of_forall hgl, fun H₀ μ ↦ not_isNondegenerateLocalMin_flatSEEnergy (by decide : 1 ≤ 2) le_rfl
      twoQubitPauliZSum_isHermitian cnot2 H₀ θ_star μ, fun N_D μ_D hN hμ ↦
      not_strongConvexOn_nhds_flatSEEnergy (by decide : 1 ≤ 2) le_rfl
        twoQubitPauliZSum_isHermitian cnot2 hN hμ (.of_forall hgl)⟩

end Papers.arxiv_2607_16800
