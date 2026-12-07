module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Koch, Akhilesh P. Nandan,
   "Generalized saddle-node ghosts and their composite structures in dynamical systems",
   arXiv:2604.05194 (v3), https://arxiv.org/abs/2604.05194v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.HyperbolicSpectrum
public import PaperLib.Dynamics.Flow.SaddleNodeGhost
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Coupled Theta Neurons and Higher-Dimensional Saddle-Node Ghosts
Formalization of Section 2.4.1 and Supplementary Section 1.6 (Theorem 1.2: type $(2, 0)$
saddle-node equilibrium, 2D attracting ghost, unconditional 2D eigenvalue crossing, and asymmetric
1D slowness bottlenecks) of D. Koch and A. P. Nandan, *Generalized saddle-node ghosts and their
composite structures in dynamical systems*, `arXiv:2604.05194v3`.
## Main declarations
* `thetaNeuronField`, `thetaNeuronFixedKappaField`, `contDiff_omega_thetaNeuronField`,
  `contDiff_omega_thetaNeuronFixedKappaField`, `fderiv_thetaNeuronField`,
  `fderiv_thetaNeuronFixedKappaField`, `fderiv_thetaNeuronField_zero`,
  `fderiv_param_thetaNeuronField_zero`, `iteratedFDeriv_two_thetaNeuronField_zero`.
* `thetaNeuron_type20_saddleNode`, `thetaNeuronFixedKappa_type20_saddleNode`,
  `thetaNeuronFixedKappa_equilibrium_nonpos`, `thetaNeuronFixedKappa_twoDim_attractingGhost`,
  `thetaNeuronFixedKappa_eigenvalueCrossing`, `thetaNeuronFixedKappa_nullcline_bottlenecks`,
  `thetaNeuronFixedKappa_asymmetric_slowness_minima`.
## Source correspondence & errata
D. Koch and A. P. Nandan, `arXiv:2604.05194v3` (2026), Section 2.4.1 (Eq. 6, Fig. 6) and
Supplementary Section 1.6 (`\label{theorem_jKSNinThetaNeurons}`, Theorem 1.2). Source
discrepancies: None.
-/

public section

namespace Papers.arxiv_2604_05194

open Filter Metric Set Topology
open scoped ContDiff

/-! ### Linear algebra, calculus, and trigonometric helpers -/
section Helpers
private noncomputable def coord2CLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap
@[simp] private lemma coord2CLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coord2CLM i x = x i := rfl

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 2)` represented in the standard basis
by the $2 \times 2$ matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
noncomputable def mat2CLM (a b c d : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional equality for `mat2CLM`. -/
lemma mat2CLM_def (a b c d : ℝ) : mat2CLM a b c d = LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring } := by rfl

/-- Coordinatewise evaluation of `mat2CLM`. -/
@[simp, grind =] lemma mat2CLM_apply (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    mat2CLM a b c d v = WithLp.toLp 2 ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by rfl
private lemma mat2CLM_zero : mat2CLM 0 0 0 0 = 0 := by ext v i; fin_cases i <;> simp
private lemma mat2CLM_decomp (a b c d : ℝ) : mat2CLM a b c d = a • mat2CLM 1 0 0 0 +
    b • mat2CLM 0 1 0 0 + c • mat2CLM 0 0 1 0 + d • mat2CLM 0 0 0 1 := by
  ext v i; fin_cases i <;> simp
private lemma roots_complexCharpoly_mat2CLM {a b c d : ℝ} (hbc : b * c = 0) :
    (Dynamics.complexCharpoly (mat2CLM a b c d).toLinearMap).roots = {(a : ℂ), (d : ℂ)} := by
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hmat : LinearMap.toMatrix e e (mat2CLM a b c d).toLinearMap = !![a, b; c, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, LinearMap.toMatrix_apply]
  have hcp : (mat2CLM a b c d).toLinearMap.charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C d) := by
    rw [← LinearMap.charpoly_toMatrix (mat2CLM a b c d).toLinearMap e, hmat,
      Matrix.charpoly, Matrix.det_fin_two]; simp [← Polynomial.C_mul, hbc]
  rw [Dynamics.complexCharpoly_def, hcp, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
private lemma complexifiedSpectrum_mat2CLM {a b c d : ℝ} (hbc : b * c = 0) :
    Dynamics.complexifiedSpectrum (mat2CLM a b c d).toLinearMap = {(a : ℂ), (d : ℂ)} := by
  ext z; rw [← Dynamics.mem_roots_complexCharpoly_iff, roots_complexCharpoly_mat2CLM hbc]; simp
private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x :=
  sub_nonneg.mpr (Real.cos_le_one x)
private lemma one_add_cos_nonneg (x : ℝ) : 0 ≤ 1 + Real.cos x :=
  by linarith [Real.neg_one_le_cos x]
private lemma one_sub_cos_pos_of_abs_le_pi {x : ℝ} (hx0 : x ≠ 0) (hxpi : |x| ≤ Real.pi) :
    0 < 1 - Real.cos x := by
  have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨abs_nonneg x, hxpi⟩ (abs_pos.mpr hx0)
  rw [Real.cos_abs, Real.cos_zero] at h; linarith
private lemma cos_eq_iff_of_abs_le_pi {x y : ℝ} (hx : |x| ≤ Real.pi) (hy : |y| ≤ Real.pi) :
    Real.cos x = Real.cos y ↔ x = y ∨ x = -y :=
  ⟨fun h ↦ abs_eq_abs.mp (Real.strictAntiOn_cos.injOn ⟨abs_nonneg x, hx⟩ ⟨abs_nonneg y, hy⟩
      (by simpa [Real.cos_abs] using h)),
    fun h ↦ h.elim (fun e ↦ e ▸ rfl) (fun e ↦ e ▸ Real.cos_neg y)⟩
end Helpers
/-! ### Coupled theta neuron vector field and derivatives -/
section CoupledThetaNeuronField
/-- Pulse-coupled two-theta-neuron vector field on `EuclideanSpace ℝ (Fin 2)` with parameters
$\rho = (\eta_1, \eta_2, \kappa) \in \mathbb{R}^3$. -/
noncomputable def thetaNeuronField (θ : EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - Real.cos (θ 0) + (1 + Real.cos (θ 0)) * (ρ 0 + ρ 2 * (1 - Real.cos (θ 1))),
    1 - Real.cos (θ 1) + (1 + Real.cos (θ 1)) * (ρ 1 + ρ 2 * (1 - Real.cos (θ 0)))]

/-- Definitional equality for `thetaNeuronField`. -/
lemma thetaNeuronField_def (θ : EuclideanSpace ℝ (Fin 2)) (ρ : EuclideanSpace ℝ (Fin 3)) :
    thetaNeuronField θ ρ = WithLp.toLp 2
      ![1 - Real.cos (θ 0) + (1 + Real.cos (θ 0)) * (ρ 0 + ρ 2 * (1 - Real.cos (θ 1))),
        1 - Real.cos (θ 1) + (1 + Real.cos (θ 1)) * (ρ 1 + ρ 2 * (1 - Real.cos (θ 0)))] := by rfl
/-- Coordinatewise evaluation of `thetaNeuronField`. -/
@[simp, grind =] lemma thetaNeuronField_apply (θ : EuclideanSpace ℝ (Fin 2))
    (ρ : EuclideanSpace ℝ (Fin 3)) : thetaNeuronField θ ρ = WithLp.toLp 2
      ![1 - Real.cos (θ 0) + (1 + Real.cos (θ 0)) * (ρ 0 + ρ 2 * (1 - Real.cos (θ 1))),
        1 - Real.cos (θ 1) + (1 + Real.cos (θ 1)) * (ρ 1 + ρ 2 * (1 - Real.cos (θ 0)))] := by rfl
/-- Pulse-coupled two-theta-neuron vector field with fixed coupling $\kappa \in \mathbb{R}$
and 2D excitability parameter vector $\eta = (\eta_1, \eta_2) \in \mathbb{R}^2$. -/
noncomputable def thetaNeuronFixedKappaField (κ : ℝ) (θ : EuclideanSpace ℝ (Fin 2))
    (η : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  thetaNeuronField θ (WithLp.toLp 2 ![η 0, η 1, κ])
/-- Definitional equality for `thetaNeuronFixedKappaField`. -/
lemma thetaNeuronFixedKappaField_def (κ : ℝ) (θ η : EuclideanSpace ℝ (Fin 2)) :
    thetaNeuronFixedKappaField κ θ η =
      thetaNeuronField θ (WithLp.toLp 2 ![η 0, η 1, κ]) := by rfl
/-- Coordinatewise evaluation of `thetaNeuronFixedKappaField`. -/
@[simp, grind =] lemma thetaNeuronFixedKappaField_apply (κ : ℝ)
    (θ η : EuclideanSpace ℝ (Fin 2)) : thetaNeuronFixedKappaField κ θ η = WithLp.toLp 2
      ![1 - Real.cos (θ 0) + (1 + Real.cos (θ 0)) * (η 0 + κ * (1 - Real.cos (θ 1))),
        1 - Real.cos (θ 1) + (1 + Real.cos (θ 1)) * (η 1 + κ * (1 - Real.cos (θ 0)))] := by rfl
private lemma thetaNeuronFixedKappaField_even (κ : ℝ) (θ η : EuclideanSpace ℝ (Fin 2)) :
    thetaNeuronFixedKappaField κ (-θ) η = thetaNeuronFixedKappaField κ θ η := by
  ext i; fin_cases i <;> simp [Real.cos_neg]
/-- Real-analyticity ($C^\omega$) of `Function.uncurry thetaNeuronField`. -/
theorem contDiff_omega_thetaNeuronField : ContDiff ℝ ω (Function.uncurry thetaNeuronField) := by
  let P := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))
  have hc : ∀ i : Fin 2, ContDiff ℝ ω (fun p : P ↦ Real.cos (p.1 i)) :=
    fun i ↦ Real.contDiff_cos.comp ((coord2CLM i).comp fst).contDiff
  have hρ : ∀ i : Fin 3, ContDiff ℝ ω (fun p : P ↦ p.2 i) := fun i ↦
    (((ContinuousLinearMap.proj i).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap).comp snd).contDiff
  have hf : ∀ i j : Fin 2, ContDiff ℝ ω (fun p : P ↦ 1 - Real.cos (p.1 i) +
      (1 + Real.cos (p.1 i)) * (p.2 i.castSucc + p.2 2 * (1 - Real.cos (p.1 j)))) := fun i j ↦
    (contDiff_const.sub (hc i)).add ((contDiff_const.add (hc i)).mul
      ((hρ i.castSucc).add ((hρ 2).mul (contDiff_const.sub (hc j)))))
  rw [show Function.uncurry thetaNeuronField = fun p : P ↦
      (1 - Real.cos (p.1 0) + (1 + Real.cos (p.1 0)) * (p.2 0 + p.2 2 * (1 - Real.cos (p.1 1)))) •
        (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
      (1 - Real.cos (p.1 1) + (1 + Real.cos (p.1 1)) * (p.2 1 + p.2 2 * (1 - Real.cos (p.1 0)))) •
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) from
    funext fun p ↦ by ext i; fin_cases i <;> simp [Function.uncurry]]
  exact ((hf 0 1).smul contDiff_const).add ((hf 1 0).smul contDiff_const)
/-- Real-analyticity ($C^\omega$) of `Function.uncurry (thetaNeuronFixedKappaField κ)`. -/
theorem contDiff_omega_thetaNeuronFixedKappaField (κ : ℝ) :
    ContDiff ℝ ω (Function.uncurry (thetaNeuronFixedKappaField κ)) := by
  let P2 := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  let fst := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  let snd := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
  have hρ : ∀ p : P2, p.2 0 • (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      p.2 1 • WithLp.toLp 2 ![0, 1, 0] + κ • WithLp.toLp 2 ![0, 0, 1] =
      WithLp.toLp 2 ![p.2 0, p.2 1, κ] := fun p ↦ by ext r; fin_cases r <;> simp
  rw [show Function.uncurry (thetaNeuronFixedKappaField κ) = (Function.uncurry thetaNeuronField) ∘
      fun p : P2 ↦ (p.1, p.2 0 • (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        p.2 1 • WithLp.toLp 2 ![0, 1, 0] + κ • WithLp.toLp 2 ![0, 0, 1]) from
    funext fun p ↦ by simp [Function.comp_apply, Function.uncurry, hρ]]
  exact contDiff_omega_thetaNeuronField.comp (fst.contDiff.prodMk
    (((((coord2CLM 0).comp snd).contDiff.smul contDiff_const).add
      (((coord2CLM 1).comp snd).contDiff.smul contDiff_const)).add contDiff_const))
/-- Exact spatial Fréchet derivative of `thetaNeuronField` at $(\theta, \rho)$. -/
theorem fderiv_thetaNeuronField (θ : EuclideanSpace ℝ (Fin 2)) (ρ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y ↦ thetaNeuronField y ρ) θ = mat2CLM
      (Real.sin (θ 0) * (1 - ρ 0 - ρ 2 * (1 - Real.cos (θ 1))))
      (ρ 2 * Real.sin (θ 1) * (1 + Real.cos (θ 0))) (ρ 2 * Real.sin (θ 0) * (1 + Real.cos (θ 1)))
      (Real.sin (θ 1) * (1 - ρ 1 - ρ 2 * (1 - Real.cos (θ 0)))) := by
  have h1mc : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - Real.cos (y i))
      (Real.sin (θ i) • coord2CLM i) θ := fun i ↦
    ((hasFDerivAt_const (1 : ℝ) θ).sub (coord2CLM i).hasFDerivAt.cos).congr_fderiv
      (by ext v; simp)
  have h1pc : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + Real.cos (y i))
      ((-Real.sin (θ i)) • coord2CLM i) θ := fun i ↦
    ((hasFDerivAt_const (1 : ℝ) θ).add (coord2CLM i).hasFDerivAt.cos).congr_fderiv
      (by ext v; simp)
  have hf : ∀ i j : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      1 - Real.cos (y i) + (1 + Real.cos (y i)) * (ρ i.castSucc + ρ 2 * (1 - Real.cos (y j))))
      ((Real.sin (θ i) * (1 - ρ i.castSucc - ρ 2 * (1 - Real.cos (θ j)))) • coord2CLM i +
        (ρ 2 * Real.sin (θ j) * (1 + Real.cos (θ i))) • coord2CLM j) θ := fun i j ↦ by
    convert (h1mc i).add ((h1pc i).mul ((hasFDerivAt_const (ρ i.castSucc) θ).add
      ((hasFDerivAt_const (ρ 2) θ).mul (h1mc j)))) using 1; ext v; simp; ring
  refine HasFDerivAt.fderiv ?_
  convert ((hf 0 1).smul_const (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add
      ((hf 1 0).smul_const (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))) using 1
  · funext y; ext i; fin_cases i <;> simp
  · ext v i; fin_cases i <;> simp; ring
/-- Exact spatial Fréchet derivative of `thetaNeuronFixedKappaField κ` at $(\theta, \eta)$. -/
theorem fderiv_thetaNeuronFixedKappaField (κ : ℝ) (θ η : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ thetaNeuronFixedKappaField κ y η) θ = mat2CLM
      (Real.sin (θ 0) * (1 - η 0 - κ * (1 - Real.cos (θ 1))))
      (κ * Real.sin (θ 1) * (1 + Real.cos (θ 0))) (κ * Real.sin (θ 0) * (1 + Real.cos (θ 1)))
      (Real.sin (θ 1) * (1 - η 1 - κ * (1 - Real.cos (θ 0)))) :=
  fderiv_thetaNeuronField θ (WithLp.toLp 2 ![η 0, η 1, κ])
/-- At $\theta = (0, 0)$, the spatial Fréchet derivative of `thetaNeuronField` vanishes. -/
theorem fderiv_thetaNeuronField_zero (ρ : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun θ ↦ thetaNeuronField θ ρ) 0 = 0 := by
  rw [fderiv_thetaNeuronField]; simp [mat2CLM_zero]
/-- At $\theta = (0, 0)$, the spatial Fréchet derivative of
`thetaNeuronFixedKappaField κ` vanishes. -/
theorem fderiv_thetaNeuronFixedKappaField_zero (κ : ℝ) (η : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun θ ↦ thetaNeuronFixedKappaField κ θ η) 0 = 0 := fderiv_thetaNeuronField_zero _
private noncomputable def doubleProjCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ![2 * u 0, 2 * u 1]
      map_add' := fun u w ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp <;> ring }
@[simp] private lemma doubleProjCLM_apply (m : ℕ) (u : EuclideanSpace ℝ (Fin (m + 2))) :
    doubleProjCLM m u = WithLp.toLp 2 ![2 * u 0, 2 * u 1] := rfl

/-- Exact parameter Fréchet derivative of `thetaNeuronField` at $(0, \rho)$ applied to $v$. -/
theorem fderiv_param_thetaNeuronField_zero (ρ v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun ρ' ↦ thetaNeuronField 0 ρ') ρ v = WithLp.toLp 2 ![2 * v 0, 2 * v 1] := by
  rw [show (fun ρ' ↦ thetaNeuronField 0 ρ') = doubleProjCLM 1 from funext fun ρ' ↦ by
    ext i; rw [doubleProjCLM_apply]
    simp only [thetaNeuronField_apply, PiLp.zero_apply, Real.cos_zero]
    fin_cases i <;> (dsimp; ring), (doubleProjCLM 1).fderiv]; rfl
/-- Exact parameter Fréchet derivative of `thetaNeuronFixedKappaField κ` at $(0, \eta)$ on $v$. -/
theorem fderiv_param_thetaNeuronFixedKappaField_zero (κ : ℝ) (η v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun η' ↦ thetaNeuronFixedKappaField κ 0 η') η v =
      WithLp.toLp 2 ![2 * v 0, 2 * v 1] := by
  rw [show (fun η' ↦ thetaNeuronFixedKappaField κ 0 η') = doubleProjCLM 0 from funext fun η' ↦ by
    ext i; rw [doubleProjCLM_apply]
    simp only [thetaNeuronFixedKappaField_apply, PiLp.zero_apply, Real.cos_zero]
    fin_cases i <;> (dsimp; ring), (doubleProjCLM 0).fderiv]; rfl
private lemma iteratedFDeriv_two_thetaNeuronField_zero_apply
    (ρ : EuclideanSpace ℝ (Fin 3)) (m : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun θ ↦ thetaNeuronField θ ρ) 0 m = WithLp.toLp 2
      ![(1 - ρ 0) * m 0 0 * m 1 0 + 2 * ρ 2 * m 0 1 * m 1 1,
        2 * ρ 2 * m 0 0 * m 1 0 + (1 - ρ 1) * m 0 1 * m 1 1] := by
  have hs : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y i))
      (coord2CLM i) 0 := fun i ↦ by simpa using ((coord2CLM i).hasFDerivAt (x := 0)).sin
  have hc : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (y i)) 0 0 :=
    fun i ↦ by simpa using ((coord2CLM i).hasFDerivAt (x := 0)).cos
  have hdiag : ∀ i j : Fin 2, ∀ r : ℝ, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (y i) * (r - ρ 2 * (1 - Real.cos (y j)))) (r • coord2CLM i) 0 := fun i j r ↦ by
    convert (hs i).mul ((hasFDerivAt_const r 0).sub ((hasFDerivAt_const (ρ 2) 0).mul
      ((hasFDerivAt_const (1 : ℝ) 0).sub (hc j)))) using 1; ext1 v; simp
  have hoff : ∀ i j : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ρ 2 * Real.sin (y i) * (1 + Real.cos (y j))) ((2 * ρ 2) • coord2CLM i) 0 := fun i j ↦ by
    convert ((hasFDerivAt_const (ρ 2) 0).mul (hs i)).mul
      ((hasFDerivAt_const (1 : ℝ) 0).add (hc j)) using 1; ext1 v; simp; ring
  let E00 := mat2CLM 1 0 0 0; let E01 := mat2CLM 0 1 0 0
  let E10 := mat2CLM 0 0 1 0; let E11 := mat2CLM 0 0 0 1
  have hdf : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ thetaNeuronField z ρ) y)
      (((1 - ρ 0) • coord2CLM 0).smulRight E00 + ((2 * ρ 2) • coord2CLM 1).smulRight E01 +
        ((2 * ρ 2) • coord2CLM 0).smulRight E10 + ((1 - ρ 1) • coord2CLM 1).smulRight E11) 0 := by
    rw [show (fun y ↦ fderiv ℝ (fun z ↦ thetaNeuronField z ρ) y) = fun y ↦
        (Real.sin (y 0) * (1 - ρ 0 - ρ 2 * (1 - Real.cos (y 1)))) • E00 +
          (ρ 2 * Real.sin (y 1) * (1 + Real.cos (y 0))) • E01 +
          (ρ 2 * Real.sin (y 0) * (1 + Real.cos (y 1))) • E10 +
          (Real.sin (y 1) * (1 - ρ 1 - ρ 2 * (1 - Real.cos (y 0)))) • E11 from
      funext fun y ↦ by rw [fderiv_thetaNeuronField, mat2CLM_decomp]]
    exact ((((hdiag 0 1 (1 - ρ 0)).smul_const E00).add ((hoff 1 0).smul_const E01)).add
      ((hoff 0 1).smul_const E10)).add ((hdiag 1 0 (1 - ρ 1)).smul_const E11)
  rw [iteratedFDeriv_two_apply, hdf.fderiv]; ext i; fin_cases i <;> simp [E00, E01, E10, E11]
/-- Exact second spatial Fréchet derivative of `thetaNeuronField` at $(0, (0, 0, \kappa))$ on
$(u, u)$. -/
theorem iteratedFDeriv_two_thetaNeuronField_zero (κ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun θ ↦ thetaNeuronField θ (WithLp.toLp 2 ![0, 0, κ])) 0 ![u, u] =
      WithLp.toLp 2 ![u 0 ^ 2 + 2 * κ * u 1 ^ 2, 2 * κ * u 0 ^ 2 + u 1 ^ 2] := by
  rw [iteratedFDeriv_two_thetaNeuronField_zero_apply]; ext i; fin_cases i <;> simp <;> ring
/-- Exact second spatial Fréchet derivative of `thetaNeuronFixedKappaField κ` at $(0, 0)$
on $(u, u)$. -/
theorem iteratedFDeriv_two_thetaNeuronFixedKappaField_zero (κ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (fun θ ↦ thetaNeuronFixedKappaField κ θ 0) 0 ![u, u] =
      WithLp.toLp 2 ![u 0 ^ 2 + 2 * κ * u 1 ^ 2, 2 * κ * u 0 ^ 2 + u 1 ^ 2] :=
  iteratedFDeriv_two_thetaNeuronField_zero κ u
end CoupledThetaNeuronField
/-! ### Type (2, 0) saddle-node equilibrium at the origin -/
section Type20SaddleNode
private lemma isSaddleNodeEquilibrium_two_zero_of_vanishing_fderiv {m : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 2)}
    {ρCrit : EuclideanSpace ℝ (Fin m)} (hcd : ContDiff ℝ ω (Function.uncurry f))
    (hf0 : f 0 ρCrit = 0) (hDf : ∀ ρ, fderiv ℝ (fun x ↦ f x ρ) 0 = 0)
    (hparam : ∀ i : Fin 2, ∃ l : Fin m,
      (fderiv ℝ (fun ρ ↦ f 0 ρ) ρCrit (EuclideanSpace.single l 1)) i ≠ 0)
    (hquad : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      ∃ i : Fin 2, (iteratedFDeriv ℝ 2 (fun x ↦ f x ρCrit) 0 ![u, u]) i ≠ 0) :
    Dynamics.IsSaddleNodeEquilibrium f 2 0 0 ρCrit := by
  rw [Dynamics.isSaddleNodeEquilibrium_iff]
  have hker : fderiv ℝ (fun x ↦ f x ρCrit) 0 = 0 := hDf ρCrit
  have hroots : (Dynamics.complexCharpoly (fderiv ℝ (fun x ↦ f x ρCrit) 0).toLinearMap).roots =
      {(0 : ℂ), (0 : ℂ)} := by
    rw [hker, ← mat2CLM_zero]
    exact roots_complexCharpoly_mat2CLM (a := 0) (b := 0) (c := 0) (d := 0) (mul_zero 0)
  have hsing : ({(0 : ℂ)} : Multiset ℂ) = (0 : ℂ) ::ₘ 0 := rfl
  refine ⟨⟨by omega, by omega⟩, hcd, hf0,
    ⟨by rw [hroots, Multiset.insert_eq_cons, Multiset.count_cons_self, hsing,
        Multiset.count_cons_self, Multiset.count_zero],
      by rw [LinearMap.ker_eq_top.mpr (by dsimp only; rw [hker]; rfl), finrank_top,
        finrank_euclideanSpace_fin]⟩,
    ⟨Set.univ, fun i _ ↦ EuclideanSpace.single i (1 : ℝ), fun i _ ↦ coord2CLM i,
      fun _ _ ↦ 0, isOpen_univ, mem_univ _, fun _ ↦ continuousOn_const,
      fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const, fun _ ↦ rfl, ?_, ?_,
      fun ρ _ i ↦ by dsimp only; rw [hDf ρ]; simp,
      fun ρ _ i ↦ by dsimp only; rw [hDf ρ]; ext x; simp, hparam, fun u hu _ ↦ hquad u hu⟩, ?_⟩
  · intro ρ _; rw [Fintype.linearIndependent_iff]; intro c hc i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hc
    fin_cases i <;> simpa [Fin.sum_univ_two] using hi
  · intro ρ _; rw [Fintype.linearIndependent_iff]; intro c hc i
    have hi := DFunLike.congr_fun hc (EuclideanSpace.single i (1 : ℝ))
    fin_cases i <;> simpa [Fin.sum_univ_two] using hi
  · classical
    refine ⟨?_, ?_⟩
    · rw [Dynamics.posRealPartEigenCount_def, hroots, Multiset.insert_eq_cons,
        Multiset.countP_cons, hsing, Multiset.countP_cons, Multiset.countP_zero]; simp
    · rw [Dynamics.negRealPartEigenCount_def, hroots, Multiset.insert_eq_cons,
        Multiset.countP_cons, hsing, Multiset.countP_cons, Multiset.countP_zero]; simp
private lemma quad_nondeg_two_zero {κ : ℝ} (hκ : 0 < κ) (u : EuclideanSpace ℝ (Fin 2))
    (hu : u ≠ 0) : ∃ i : Fin 2, (WithLp.toLp 2 ![u 0 ^ 2 + 2 * κ * u 1 ^ 2,
      2 * κ * u 0 ^ 2 + u 1 ^ 2] : EuclideanSpace ℝ (Fin 2)) i ≠ 0 := by
  by_contra! hall; have h0 := hall 0; have h1 := hall 1; simp at h0 h1
  have hu0 : u 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  have hu1 : u 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  exact hu (by ext i; fin_cases i <;> [exact hu0; exact hu1])
/-- For every $\kappa > 0$, $(0, (0, 0, \kappa))$ is a generalized $(2, 0)$ saddle-node
equilibrium of `thetaNeuronField`. -/
theorem thetaNeuron_type20_saddleNode {κ : ℝ} (hκ : 0 < κ) :
    Dynamics.IsSaddleNodeEquilibrium thetaNeuronField 2 0 0 (WithLp.toLp 2 ![0, 0, κ]) :=
  isSaddleNodeEquilibrium_two_zero_of_vanishing_fderiv contDiff_omega_thetaNeuronField
    (by ext i; fin_cases i <;> simp) fderiv_thetaNeuronField_zero (fun i ↦ by fin_cases i <;>
      [exact ⟨0, by rw [fderiv_param_thetaNeuronField_zero]; norm_num⟩;
       exact ⟨1, by rw [fderiv_param_thetaNeuronField_zero]; norm_num⟩]) (fun u hu ↦ by
      rw [iteratedFDeriv_two_thetaNeuronField_zero]; exact quad_nondeg_two_zero hκ u hu)
/-- For every $\kappa > 0$, $(0, (0, 0))$ is a generalized $(2, 0)$ saddle-node equilibrium of
`thetaNeuronFixedKappaField κ`. -/
theorem thetaNeuronFixedKappa_type20_saddleNode {κ : ℝ} (hκ : 0 < κ) :
    Dynamics.IsSaddleNodeEquilibrium (thetaNeuronFixedKappaField κ) 2 0 0 0 :=
  isSaddleNodeEquilibrium_two_zero_of_vanishing_fderiv
    (contDiff_omega_thetaNeuronFixedKappaField κ) (by ext i; fin_cases i <;> simp)
    (fderiv_thetaNeuronFixedKappaField_zero κ) (fun i ↦ by fin_cases i <;>
      [exact ⟨0, by rw [fderiv_param_thetaNeuronFixedKappaField_zero]; norm_num⟩;
       exact ⟨1, by rw [fderiv_param_thetaNeuronFixedKappaField_zero]; norm_num⟩]) (fun u hu ↦ by
      rw [iteratedFDeriv_two_thetaNeuronFixedKappaField_zero]; exact quad_nondeg_two_zero hκ u hu)
end Type20SaddleNode
/-! ### 2D attracting ghosts and asymmetric 1D slowness bottlenecks -/
section ThetaNeuronGhostsAndBottlenecks
private lemma thetaNeuronFixedKappa_coord_identity (κ : ℝ) (θ η : EuclideanSpace ℝ (Fin 2)) :
    (thetaNeuronFixedKappaField κ θ η) 0 = 2 * η 0 + (1 - η 0) * (1 - Real.cos (θ 0)) +
        κ * (1 + Real.cos (θ 0)) * (1 - Real.cos (θ 1)) ∧
      (thetaNeuronFixedKappaField κ θ η) 1 = 2 * η 1 + (1 - η 1) * (1 - Real.cos (θ 1)) +
        κ * (1 + Real.cos (θ 1)) * (1 - Real.cos (θ 0)) := by refine ⟨?_, ?_⟩ <;> simp <;> ring
private lemma thetaSlowness_eq (κ : ℝ) (η θ : EuclideanSpace ℝ (Fin 2)) :
    Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θ = (1 / 2 : ℝ) *
      ((2 * η 0 + (1 - η 0) * (1 - Real.cos (θ 0)) +
          κ * (1 + Real.cos (θ 0)) * (1 - Real.cos (θ 1))) ^ 2 +
        (2 * η 1 + (1 - η 1) * (1 - Real.cos (θ 1)) +
          κ * (1 + Real.cos (θ 1)) * (1 - Real.cos (θ 0))) ^ 2) := by
  rw [Dynamics.kineticSlowness_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
    (thetaNeuronFixedKappa_coord_identity κ θ η).1,
    (thetaNeuronFixedKappa_coord_identity κ θ η).2]; simp only [Real.norm_eq_abs, sq_abs]
/-- For $\kappa \ge 0$, every equilibrium $(\theta, \eta)$ satisfies $\eta_1, \eta_2 \le 0$. -/
theorem thetaNeuronFixedKappa_equilibrium_nonpos {κ : ℝ} (hκ : 0 ≤ κ)
    {θ η : EuclideanSpace ℝ (Fin 2)} (h : thetaNeuronFixedKappaField κ θ η = 0) :
    η 0 ≤ 0 ∧ η 1 ≤ 0 := by
  have hpos_imp : ∀ η₀ c₀ c₁ : ℝ, -1 ≤ c₀ → c₀ ≤ 1 → c₁ ≤ 1 →
      2 * η₀ + (1 - η₀) * (1 - c₀) + κ * (1 + c₀) * (1 - c₁) = 0 → η₀ ≤ 0 := by
    intro η₀ c₀ c₁ hc0_ge hc0_le hc1_le heq; by_contra! hpos
    have h1 : 0 < 2 * η₀ + (1 - η₀) * (1 - c₀) := by
      rw [show 2 * η₀ + (1 - η₀) * (1 - c₀) = (1 - c₀) + (1 + c₀) * η₀ by ring]
      rcases eq_or_lt_of_le (by linarith : 0 ≤ 1 + c₀) with h0 | h0
      · rw [show 1 - c₀ = 2 by linarith, ← h0]; norm_num
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos h0 hpos)
    linarith [mul_nonneg (mul_nonneg hκ (by linarith : 0 ≤ 1 + c₀)) (by linarith : 0 ≤ 1 - c₁)]
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  rw [(thetaNeuronFixedKappa_coord_identity κ θ η).1, PiLp.zero_apply] at h0
  rw [(thetaNeuronFixedKappa_coord_identity κ θ η).2, PiLp.zero_apply] at h1
  exact ⟨hpos_imp _ _ _ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.cos_le_one _) h0,
    hpos_imp _ _ _ (Real.neg_one_le_cos _) (Real.cos_le_one _) (Real.cos_le_one _) h1⟩
private lemma thetaNeuronFixedKappa_coord_ge_of_nonneg {κ : ℝ} (hκ : 0 ≤ κ)
    {η : EuclideanSpace ℝ (Fin 2)} (hη0 : η 0 ≤ 1) (hη1 : η 1 ≤ 1)
    (θ : EuclideanSpace ℝ (Fin 2)) : 2 * η 0 ≤ (thetaNeuronFixedKappaField κ θ η) 0 ∧
      2 * η 1 ≤ (thetaNeuronFixedKappaField κ θ η) 1 := by
  rw [(thetaNeuronFixedKappa_coord_identity κ θ η).1,
    (thetaNeuronFixedKappa_coord_identity κ θ η).2]
  exact ⟨by linarith [mul_nonneg (by linarith : 0 ≤ 1 - η 0) (one_sub_cos_nonneg (θ 0)),
      mul_nonneg (mul_nonneg hκ (one_add_cos_nonneg (θ 0))) (one_sub_cos_nonneg (θ 1))],
    by linarith [mul_nonneg (by linarith : 0 ≤ 1 - η 1) (one_sub_cos_nonneg (θ 1)),
      mul_nonneg (mul_nonneg hκ (one_add_cos_nonneg (θ 1))) (one_sub_cos_nonneg (θ 0))]⟩
private lemma isGhostCandidateAt_thetaNeuronFixedKappa_zero {κ r : ℝ}
    (hκ : 0 ≤ κ) (hr0 : 0 < r) (hrpi : r ≤ Real.pi) {η : EuclideanSpace ℝ (Fin 2)}
    (hη0_pos : 0 < η 0) (hη0_lt : η 0 < 1) (hη1_pos : 0 < η 1) (hη1_lt : η 1 < 1) :
    Dynamics.IsGhostCandidateAt (thetaNeuronFixedKappaField κ) η (Metric.closedBall 0 r) 0 := by
  rw [Dynamics.isGhostCandidateAt_iff]; refine ⟨Metric.mem_closedBall_self hr0.le, ?_, ?_, ?_⟩
  · rw [Dynamics.kineticSlowness_pos_iff]; intro hzero
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero; simp at hc; linarith
  · intro θ hθ_mem hθ_ne
    have habs : ∀ i : Fin 2, |θ i| ≤ Real.pi := fun i ↦ by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le θ i).trans
        ((by simpa [Metric.mem_closedBall, dist_zero_right] using hθ_mem : ‖θ‖ ≤ r).trans hrpi)
    have hge := thetaNeuronFixedKappa_coord_ge_of_nonneg hκ hη0_lt.le hη1_lt.le θ
    rw [(thetaNeuronFixedKappa_coord_identity κ θ η).1,
      (thetaNeuronFixedKappa_coord_identity κ θ η).2] at hge
    rw [thetaSlowness_eq, thetaSlowness_eq, mul_lt_mul_iff_right₀ (by norm_num)]
    simp only [PiLp.zero_apply, Real.cos_zero, sub_self, mul_zero, add_zero]
    have hlt_sq : ∀ η₀ x₀ x₁ : ℝ, 0 < η₀ → η₀ < 1 → x₀ ≠ 0 → |x₀| ≤ Real.pi → (2 * η₀) ^ 2 <
        (2 * η₀ + (1 - η₀) * (1 - Real.cos x₀) +
          κ * (1 + Real.cos x₀) * (1 - Real.cos x₁)) ^ 2 := fun η₀ x₀ x₁ hp hl hn hpi ↦ by
      have ht1 : 0 < (1 - η₀) * (1 - Real.cos x₀) :=
        mul_pos (by linarith) (one_sub_cos_pos_of_abs_le_pi hn hpi)
      have ht2 : 0 ≤ κ * (1 + Real.cos x₀) * (1 - Real.cos x₁) :=
        mul_nonneg (mul_nonneg hκ (one_add_cos_nonneg x₀)) (one_sub_cos_nonneg x₁)
      nlinarith
    rcases (by by_contra! hb; exact hθ_ne (by ext i; fin_cases i <;> [exact hb.1; exact hb.2]) :
        θ 0 ≠ 0 ∨ θ 1 ≠ 0) with h0_ne | h1_ne
    · nlinarith [hge.2, hlt_sq (η 0) (θ 0) (θ 1) hη0_pos hη0_lt h0_ne (habs 0)]
    · nlinarith [hge.1, hlt_sq (η 1) (θ 1) (θ 0) hη1_pos hη1_lt h1_ne (habs 1)]
  · rintro ⟨γ, hγ, hball⟩; let g : ℝ → ℝ := fun t ↦ γ t 0
    have hg : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g
        ((thetaNeuronFixedKappaField κ (γ t) η) 0) (Set.Ici 0) t :=
      fun t ht ↦ (coord2CLM 0).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht)
    let T : ℝ := max 0 ((r - g 0 + 1) / (2 * η 0)); have hT0 : 0 ≤ T := le_max_left 0 _
    have hmvt := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
      (fun t ht ↦ (hg t ht).continuousWithinAt) (by rw [interior_Ici]; exact fun t (ht : 0 < t) ↦
        ((hg t ht.le).hasDerivAt (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt)
      (by rw [interior_Ici]; intro t (ht : 0 < t); rw [((hg t ht.le).hasDerivAt
          (Ici_mem_nhds ht)).deriv]
          exact (thetaNeuronFixedKappa_coord_ge_of_nonneg hκ hη0_lt.le hη1_lt.le (γ t)).1)
      0 (by simp) T hT0
    have habs : |g T| ≤ r := by simpa [g, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (γ T) 0).trans (by simpa [dist_zero_right] using hball T hT0)
    linarith [(by simpa only [sub_zero] using hmvt hT0 : 2 * η 0 * T ≤ g T - g 0),
      (div_le_iff₀' (by linarith)).mp (le_max_right 0 _ : _ ≤ T), (abs_le.mp habs).2]
/-- For $\kappa > 0$, $0 < r \le \pi$, and $\eta \in (0, 1)^2$, $\theta_g = 0$ is a 2D attracting
ghost of `thetaNeuronFixedKappaField κ` on `Metric.closedBall 0 r`. -/
theorem thetaNeuronFixedKappa_twoDim_attractingGhost {κ r : ℝ}
    (hκ : 0 < κ) (hr0 : 0 < r) (hrpi : r ≤ Real.pi) {η : EuclideanSpace ℝ (Fin 2)}
    (hη0_pos : 0 < η 0) (hη0_lt : η 0 < 1) (hη1_pos : 0 < η 1) (hη1_lt : η 1 < 1) :
    Dynamics.IsAttractingGhost (thetaNeuronFixedKappaField κ) 2 η (Metric.closedBall 0 r) 0 := by
  rw [Dynamics.isAttractingGhost_iff, Dynamics.isSaddleNodeGhost_iff]
  refine ⟨contDiff_omega_thetaNeuronFixedKappaField κ, Metric.isClosed_closedBall,
    Metric.isBounded_closedBall,
    isGhostCandidateAt_thetaNeuronFixedKappa_zero hκ.le hr0 hrpi hη0_pos hη0_lt hη1_pos hη1_lt,
    0, 0, thetaNeuronFixedKappa_type20_saddleNode hκ, ?_, ?_, ?_⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    let c : ℝ := min (1 / 2) (ε / 4); have hcpos : 0 < c := lt_min (by norm_num) (by positivity)
    have hclt : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨WithLp.toLp 2 ![c, c], (Dynamics.mem_ghostParamSet_iff).mpr ⟨0,
      isGhostCandidateAt_thetaNeuronFixedKappa_zero hκ.le hr0 hrpi hcpos hclt hcpos hclt⟩, ?_⟩
    rw [dist_zero_left]; refine (abs_lt_of_sq_lt_sq' ?_ hε.le).2
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; have hcle : c ≤ ε / 4 := min_le_right _ _
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; nlinarith [sq_nonneg c]
  · refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with η' hη'
    obtain ⟨θg, hθg⟩ := (Dynamics.mem_ghostParamSet_iff).mp hη'
    rcases Dynamics.isGhostCandidateAt_iff.mp hθg with ⟨hθg_mem, -, hθg_min, -⟩
    have hneg : -θg = θg := by
      by_contra hne; have hks : Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η' (-θg) =
          Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η' θg := by
        rw [Dynamics.kineticSlowness_apply, Dynamics.kineticSlowness_apply,
          thetaNeuronFixedKappaField_even]
      linarith [hθg_min (-θg) (by simpa [dist_zero_right] using hθg_mem) hne]
    have h0 : θg = 0 := (smul_eq_zero.mp (show (2 : ℝ) • θg = 0 by
      rw [two_smul ℝ θg]; nth_rw 1 [← hneg]; exact neg_add_cancel θg)).resolve_left (by norm_num)
    exact (Dynamics.ghostPoint_eq_of_isGhostCandidateAt (h0 ▸ hθg)).symm
  · intro jHat kHat xHatSn ρHatCrit hsn hne
    have hnonpos := thetaNeuronFixedKappa_equilibrium_nonpos hκ.le hsn.eq_zero
    refine (abs_lt_of_sq_lt_sq' ?_ (norm_nonneg _)).2
    rw [sub_zero, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rcases (by by_contra! hb; exact hne (by ext i; fin_cases i <;> [exact hb.1; exact hb.2]) :
        ρHatCrit 0 ≠ 0 ∨ ρHatCrit 1 ≠ 0) with h0 | h1
    · have hlt := lt_of_le_of_ne hnonpos.1 h0; nlinarith [hη0_pos, hη1_pos, hnonpos.2, hlt]
    · have hlt := lt_of_le_of_ne hnonpos.2 h1; nlinarith [hη0_pos, hη1_pos, hnonpos.1, hlt]

/-- Unconditional verification of the eigenvalue-crossing property of
`Dynamics.GhostEigenvalueCrossingConjecture` at $\theta_g = 0$ for `thetaNeuronFixedKappaField κ`
($r > 0$, $\eta_1, \eta_2 < 1$): along the two linearly independent coordinate axes $u_0 = e_1$ and
$u_1 = e_2$, the instantaneous real eigenvalue branches $\lambda_i(t) = (1 - \eta_i)\sin t$ cross
$0$ linearly with slope $c_i = 1 - \eta_i > 0$. -/
theorem thetaNeuronFixedKappa_eigenvalueCrossing (κ : ℝ) {r : ℝ} (hr0 : 0 < r)
    {η : EuclideanSpace ℝ (Fin 2)} (hη0_lt : η 0 < 1) (hη1_lt : η 1 < 1) :
    ∃ (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) (δ c : Fin 2 → ℝ) (ev : Fin 2 → ℝ → ℝ),
      LinearIndependent ℝ u ∧
      ∀ i : Fin 2, ‖u i‖ = 1 ∧ 0 < δ i ∧ 0 < c i ∧
        ContinuousOn (ev i) (Metric.ball (0 : ℝ) (δ i)) ∧ ev i 0 = 0 ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i),
          (0 : EuclideanSpace ℝ (Fin 2)) + t • u i ∈ Metric.closedBall 0 r) ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i),
          (ev i t : ℂ) ∈ Dynamics.complexifiedSpectrum
            (fderiv ℝ (fun x ↦ thetaNeuronFixedKappaField κ x η)
              ((0 : EuclideanSpace ℝ (Fin 2)) + t • u i)).toLinearMap) ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i), t < 0 → ev i t < 0) ∧
        (∀ t ∈ Metric.ball (0 : ℝ) (δ i), 0 < t → 0 < ev i t) ∧
        Filter.Tendsto (fun t ↦ (ev i t - c i * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  let δ : Fin 2 → ℝ := fun _ ↦ min r (Real.pi / 2)
  let c : Fin 2 → ℝ := fun i ↦ 1 - η i
  let ev : Fin 2 → ℝ → ℝ := fun i t ↦ (1 - η i) * Real.sin t
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]; intro w hw i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hw
    fin_cases i <;> simpa [u, Fin.sum_univ_two] using hi
  refine ⟨u, δ, c, ev, hlin, fun i ↦ ?_⟩
  have hc_pos : 0 < c i := by fin_cases i <;> [exact sub_pos.mpr hη0_lt; exact sub_pos.mpr hη1_lt]
  have hδ_pos : 0 < δ i := lt_min hr0 (half_pos Real.pi_pos)
  have hu_norm : ‖u i‖ = 1 := by simp [u]
  refine ⟨hu_norm, hδ_pos, hc_pos, (continuous_const.mul Real.continuous_sin).continuousOn,
    by simp [ev], fun t ht ↦ ?_, fun t _ ↦ ?_, fun t ht hneg ↦ ?_, fun t ht hpos ↦ ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, hu_norm,
      mul_one]; exact ht.le.trans (min_le_left _ _)
  · rw [zero_add, fderiv_thetaNeuronFixedKappaField]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [(by simp [u] : (t • u 0) 0 = t), (by simp [u] : (t • u 0) 1 = 0)]
      simp only [Real.sin_zero, Real.cos_zero, sub_self, mul_zero, zero_mul, sub_zero]
      rw [complexifiedSpectrum_mat2CLM (zero_mul _)]; simp [ev, mul_comm]
    · rw [(by simp [u] : (t • u 1) 0 = 0), (by simp [u] : (t • u 1) 1 = t)]
      simp only [Real.sin_zero, Real.cos_zero, sub_self, mul_zero, zero_mul, sub_zero]
      rw [complexifiedSpectrum_mat2CLM (mul_zero _)]; simp [ev, mul_comm]
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hneg] at ht
    have hsin : Real.sin t < 0 := by
      rw [← neg_pos, ← Real.sin_neg]
      exact Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg)
        (by linarith [min_le_right r (Real.pi / 2), Real.pi_pos])
    exact mul_neg_of_pos_of_neg hc_pos hsin
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hpos] at ht
    exact mul_pos hc_pos (Real.sin_pos_of_pos_of_lt_pi hpos
      (by linarith [min_le_right r (Real.pi / 2), Real.pi_pos]))
  · have hd : HasDerivAt (ev i) (c i) 0 := by
      simpa [ev, c] using (Real.hasDerivAt_sin 0).const_mul (1 - η i)
    have hsub : Filter.Tendsto (fun t ↦ t⁻¹ • (ev i (0 + t) - ev i 0) - c i)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using (hasDerivAt_iff_tendsto_slope_zero.mp hd).sub (tendsto_const_nhds (x := c i))
    refine hsub.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [ev, c, zero_add, Real.sin_zero, mul_zero, sub_zero, smul_eq_mul]; field_simp [ht]
private lemma thetaNeuronFixedKappa_line_theta2_zero {κ : ℝ} (θ₁ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) : (thetaNeuronFixedKappaField κ (WithLp.toLp 2 ![θ₁, 0]) η) 0 =
      2 * η 0 + (1 - η 0) * (1 - Real.cos θ₁) ∧
      (thetaNeuronFixedKappaField κ (WithLp.toLp 2 ![θ₁, 0]) η) 1 =
        2 * (η 1 + κ * (1 - Real.cos θ₁)) := by
  refine ⟨?_, ?_⟩ <;> simp only [thetaNeuronFixedKappaField_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.cos_zero] <;> ring
private lemma thetaNeuronFixedKappa_jacobian_on_axis {κ : ℝ} (θ₁ : ℝ)
    (η : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (fun y ↦ thetaNeuronFixedKappaField κ y η)
      (WithLp.toLp 2 ![θ₁, 0]) = mat2CLM (Real.sin θ₁ * (1 - η 0)) 0 (2 * κ * Real.sin θ₁) 0 := by
  rw [fderiv_thetaNeuronFixedKappaField]; simp [Real.sin_zero, Real.cos_zero]; ring_nf
private lemma thetaNeuronFixedKappa_axis_slowness {κ : ℝ} (hκ : 0 ≤ κ)
    {η : EuclideanSpace ℝ (Fin 2)} (hη1 : 0 < η 1) {θ₁ : ℝ} (hu : 0 ≤ 1 - Real.cos θ₁) :
    let θM : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-θ₁, 0]
    let θP : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁, 0]
    0 < (thetaNeuronFixedKappaField κ θP η) 1 ∧ (thetaNeuronFixedKappaField κ θM η) 1 =
      (thetaNeuronFixedKappaField κ θP η) 1 ∧ 0 < Dynamics.kineticSlowness
      (thetaNeuronFixedKappaField κ) η θM ∧ Dynamics.kineticSlowness
      (thetaNeuronFixedKappaField κ) η θM = Dynamics.kineticSlowness
      (thetaNeuronFixedKappaField κ) η θP := by
  dsimp only; have h1P := (thetaNeuronFixedKappa_line_theta2_zero (κ := κ) θ₁ η).2
  have h1M := (thetaNeuronFixedKappa_line_theta2_zero (κ := κ) (-θ₁) η).2
  rw [Real.cos_neg] at h1M
  have hev : thetaNeuronFixedKappaField κ (WithLp.toLp 2 ![-θ₁, 0]) η = thetaNeuronFixedKappaField
      κ (WithLp.toLp 2 ![θ₁, 0]) η := by
    rw [show (WithLp.toLp 2 ![-θ₁, 0] : EuclideanSpace ℝ (Fin 2)) =
      -(WithLp.toLp 2 ![θ₁, 0]) by ext i; fin_cases i <;> simp, thetaNeuronFixedKappaField_even]
  have heq : Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η (WithLp.toLp 2 ![-θ₁, 0]) =
      Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η (WithLp.toLp 2 ![θ₁, 0]) := by
    rw [Dynamics.kineticSlowness_apply, Dynamics.kineticSlowness_apply, hev]
  refine ⟨h1P ▸ mul_pos two_pos (add_pos_of_pos_of_nonneg hη1 (mul_nonneg hκ hu)),
    h1M.trans h1P.symm, ?_, heq⟩
  rw [heq, Dynamics.kineticSlowness_pos_iff]; intro hz
  have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hz; simp at hc
  linarith [mul_nonneg hκ hu]
/-- **Asymmetric 1D Nullcline Bottlenecks ($\eta_1 < 0 < \eta_2$)**: for any
$\kappa \ge 0$ and $\eta = (\eta_1, \eta_2)$ with $\eta_1 < 0 < \eta_2$, there exists a unique
$\theta_1^* \in (0, \pi)$ such that at $\theta_\pm = (\pm\theta_1^*, 0)$, $\dot{\theta}_1 = 0$,
$\dot{\theta}_2 > 0$, $\theta_2 = 0$ minimizes $Q_\eta(\theta_1^*, \theta_2)$ when
$\eta_2 + \kappa(1 - \cos\theta_1^*) < 1$, and $D_\theta f(\theta_\pm, \eta)$ has spectrum
$\{\pm\sin\theta_1^*(1 - \eta_1), 0\}$. -/
theorem thetaNeuronFixedKappa_nullcline_bottlenecks {κ : ℝ} (hκ : 0 ≤ κ)
    {η : EuclideanSpace ℝ (Fin 2)} (hη0 : η 0 < 0) (hη1 : 0 < η 1) :
    ∃! θ₁Star : ℝ, θ₁Star ∈ Set.Ioo 0 Real.pi ∧
      let θMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-θ₁Star, 0]
      let θPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁Star, 0]
      (thetaNeuronFixedKappaField κ θMinus η) 0 = 0 ∧
      (thetaNeuronFixedKappaField κ θPlus η) 0 = 0 ∧
      0 < (thetaNeuronFixedKappaField κ θMinus η) 1 ∧
      (thetaNeuronFixedKappaField κ θMinus η) 1 = (thetaNeuronFixedKappaField κ θPlus η) 1 ∧
      0 < Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θMinus ∧
      Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θMinus =
        Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θPlus ∧
      (η 1 + κ * (1 - Real.cos θ₁Star) < 1 → ∀ θ₂ ∈ Set.Icc (-Real.pi) Real.pi, θ₂ ≠ 0 →
        Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θPlus <
          Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η
            (WithLp.toLp 2 ![θ₁Star, θ₂])) ∧
      Dynamics.complexifiedSpectrum (fderiv ℝ
          (fun y ↦ thetaNeuronFixedKappaField κ y η) θMinus).toLinearMap =
        {((-Real.sin θ₁Star * (1 - η 0) : ℝ) : ℂ), (0 : ℂ)} ∧
      (-Real.sin θ₁Star * (1 - η 0) < 0) ∧ Dynamics.complexifiedSpectrum (fderiv ℝ
          (fun y ↦ thetaNeuronFixedKappaField κ y η) θPlus).toLinearMap =
        {((Real.sin θ₁Star * (1 - η 0) : ℝ) : ℂ), (0 : ℂ)} ∧
      (0 < Real.sin θ₁Star * (1 - η 0)) := by
  let q : ℝ := (1 + η 0) / (1 - η 0); have hden : 0 < 1 - η 0 := by linarith
  have hq_lt : q < 1 := (div_lt_one hden).mpr (by linarith)
  have hq_gt : -1 < q := (lt_div_iff₀ hden).mpr (by linarith)
  let θ₁Star : ℝ := Real.arccos q
  have hθ_mem : θ₁Star ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hq_lt, Real.arccos_lt_pi.mpr hq_gt⟩
  have hcos : Real.cos θ₁Star = q := Real.cos_arccos hq_gt.le hq_lt.le
  refine ⟨θ₁Star, ⟨hθ_mem, ?_⟩, fun y ⟨hy_mem, hy_dot⟩ ↦ ?_⟩
  · dsimp only; let θMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-θ₁Star, 0]
    let θPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁Star, 0]
    have hdot0 : ∀ s : ℝ, Real.cos s = q → (thetaNeuronFixedKappaField κ (WithLp.toLp 2 ![s, 0])
        η) 0 = 0 := fun s hs ↦ by
      rw [(thetaNeuronFixedKappa_line_theta2_zero (κ := κ) s η).1, hs]; dsimp [q]
      field_simp; ring
    have hdot0_plus := hdot0 θ₁Star hcos
    obtain ⟨hdot1P_pos, hdot1_eq, hks_pos, hks_eq⟩ := thetaNeuronFixedKappa_axis_slowness hκ hη1
      (by rw [hcos]; dsimp [q]; rw [one_sub_div hden.ne']; exact (div_pos (by linarith) hden).le)
    have hsin : 0 < Real.sin θ₁Star := Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 hθ_mem.2
    refine ⟨hdot0 (-θ₁Star) (by rw [Real.cos_neg, hcos]), hdot0_plus, hdot1_eq ▸ hdot1P_pos,
      hdot1_eq, hks_pos, hks_eq, ?_, by rw [thetaNeuronFixedKappa_jacobian_on_axis (-θ₁Star) η,
        Real.sin_neg, neg_mul, complexifiedSpectrum_mat2CLM (zero_mul _), Complex.ofReal_zero],
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hsin) hden,
      by rw [thetaNeuronFixedKappa_jacobian_on_axis θ₁Star η, complexifiedSpectrum_mat2CLM
        (zero_mul _), Complex.ofReal_zero], mul_pos hsin hden⟩
    intro hlt θ₂ hθ₂_mem hθ₂_ne
    have hu2 := one_sub_cos_pos_of_abs_le_pi hθ₂_ne (abs_le.mpr ⟨hθ₂_mem.1, hθ₂_mem.2⟩)
    have h0p := hdot0_plus; rw [(thetaNeuronFixedKappa_coord_identity κ θPlus η).1] at h0p
    have h1p := hdot1P_pos; rw [(thetaNeuronFixedKappa_coord_identity κ θPlus η).2] at h1p
    rw [show θPlus 0 = θ₁Star from rfl, show θPlus 1 = 0 from rfl] at h0p h1p
    rw [thetaSlowness_eq, thetaSlowness_eq, mul_lt_mul_iff_right₀ (by norm_num)]
    change (2 * η 0 + (1 - η 0) * (1 - Real.cos θ₁Star) + κ * (1 + Real.cos θ₁Star) *
        (1 - Real.cos 0)) ^ 2 + (2 * η 1 + (1 - η 1) * (1 - Real.cos 0) +
        κ * (1 + Real.cos 0) * (1 - Real.cos θ₁Star)) ^ 2 < _
    rw [Real.cos_zero] at h0p h1p ⊢; rw [h0p, zero_pow (by norm_num), zero_add]
    have h1_lt : 2 * η 1 + (1 - η 1) * (1 - 1) + κ * (1 + 1) * (1 - Real.cos θ₁Star) < 2 * η 1 +
        (1 - η 1) * (1 - Real.cos θ₂) + κ * (1 + Real.cos θ₂) * (1 - Real.cos θ₁Star) := by
      linarith [mul_pos (by linarith : 0 < 1 - (η 1 + κ * (1 - Real.cos θ₁Star))) hu2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith only [h1p, h1_lt, sq_nonneg (2 * η 0 + (1 - η 0) * (1 - Real.cos θ₁Star) +
      κ * (1 + Real.cos θ₁Star) * (1 - Real.cos θ₂))]
  · have hcos_y : Real.cos y = q := by
      have h0 := hy_dot.2.1; rw [(thetaNeuronFixedKappa_line_theta2_zero (κ := κ) y η).1] at h0
      dsimp [q]; rw [eq_div_iff hden.ne']; linarith
    rcases (cos_eq_iff_of_abs_le_pi (abs_le.mpr ⟨by linarith [hy_mem.1, Real.pi_pos],
        hy_mem.2.le⟩) (abs_le.mpr ⟨by linarith [hθ_mem.1, Real.pi_pos], hθ_mem.2.le⟩)).mp
        (hcos_y.trans hcos.symm) with rfl | rfl <;> [rfl; exact absurd hy_mem.1 (by linarith
          [hθ_mem.1])]
private lemma thetaNeuron_quad_min_ineq {κ η₀ η₁ u₁ u₂ : ℝ} (hκ : 0 ≤ κ) (hη0 : η₀ < 0)
    (hη1 : 0 < η₁) (hsum : η₁ + 2 * κ ≤ 1) (hcoup1 : 2 * κ * (-η₀) < η₁ * (1 - η₁ - 2 * κ))
    (hu1_0 : 0 ≤ u₁) (hu1_2 : u₁ ≤ 2) (hu2_0 : 0 ≤ u₂) :
    (2 * η₀ + (1 - η₀) * u₁) ^ 2 + (2 * (η₁ + κ * u₁)) ^ 2 ≤
      (u₁ + (2 - u₁) * (η₀ + κ * u₂)) ^ 2 + (u₂ + (2 - u₂) * (η₁ + κ * u₁)) ^ 2 ∧
    (((u₁ + (2 - u₁) * (η₀ + κ * u₂)) ^ 2 + (u₂ + (2 - u₂) * (η₁ + κ * u₁)) ^ 2 =
      (2 * η₀ + (1 - η₀) * u₁) ^ 2 + (2 * (η₁ + κ * u₁)) ^ 2) → u₂ = 0) := by
  have hstrict : ∀ {v : ℝ}, 0 < v → (2 * η₀ + (1 - η₀) * u₁) ^ 2 + (2 * (η₁ + κ * u₁)) ^ 2 <
      (u₁ + (2 - u₁) * (η₀ + κ * v)) ^ 2 + (v + (2 - v) * (η₁ + κ * u₁)) ^ 2 := by
    intro v hv; let a1 := 2 * η₀ + (1 - η₀) * u₁; let b1 := (2 - u₁) * κ
    let a2 := 2 * (η₁ + κ * u₁); let b2 := 1 - η₁ - κ * u₁
    have h2 : 0 ≤ 2 - u₁ := by linarith
    have ha1b1 : 4 * κ * η₀ ≤ a1 * b1 := by
      rw [← sub_nonneg, show a1 * b1 - 4 * κ * η₀ = κ * u₁ * ((2 - u₁) + (-η₀) * (4 - u₁)) by
        dsimp [a1, b1]; ring]
      have h1 : 0 ≤ -η₀ := by linarith
      have h3 : 0 ≤ 4 - u₁ := by linarith
      positivity
    have ha2b2 : 2 * η₁ * (1 - η₁ - 2 * κ) ≤ a2 * b2 := by
      rw [← sub_nonneg, show a2 * b2 - 2 * η₁ * (1 - η₁ - 2 * κ) = 2 * κ * (η₁ * (2 - u₁) +
        u₁ * ((1 - η₁ - 2 * κ) + κ * (2 - u₁))) by dsimp [a2, b2]; ring]
      have hrem : 0 ≤ 1 - η₁ - 2 * κ := by linarith
      positivity
    rw [show (u₁ + (2 - u₁) * (η₀ + κ * v)) ^ 2 + (v + (2 - v) * (η₁ + κ * u₁)) ^ 2 =
        (a1 ^ 2 + a2 ^ 2) + 2 * (a1 * b1 + a2 * b2) * v + (b1 ^ 2 + b2 ^ 2) * v ^ 2 by
      dsimp [a1, b1, a2, b2]; ring]
    linarith [mul_pos (mul_pos two_pos (by linarith : 0 < a1 * b1 + a2 * b2)) hv,
      show 0 ≤ (b1 ^ 2 + b2 ^ 2) * v ^ 2 by positivity]
  refine ⟨?_, fun heq ↦ by by_contra hne; linarith [hstrict (lt_of_le_of_ne hu2_0 (Ne.symm hne))]⟩
  rcases eq_or_lt_of_le hu2_0 with rfl | hu2_pos
  · linarith [show (u₁ + (2 - u₁) * (η₀ + κ * 0)) ^ 2 + (0 + (2 - 0) * (η₁ + κ * u₁)) ^ 2 =
      (2 * η₀ + (1 - η₀) * u₁) ^ 2 + (2 * (η₁ + κ * u₁)) ^ 2 by ring]
  · exact (hstrict hu2_pos).le
/-- **Exact 2D Global Slowness Minimizers ($\eta_1 < 0 < \eta_2$)**: for
$\kappa \ge 0$ and $\eta = (\eta_1, \eta_2)$ with $\eta_1 < 0 < \eta_2$, $\eta_2 + 2\kappa \le 1$,
$2\kappa(-\eta_1) < \eta_2(1 - \eta_2 - 2\kappa)$, and $2\kappa\eta_2 < (-\eta_1)(1 - \eta_1)$,
there exists a unique $\theta_1^{**} \in (0, \pi)$ such that on $[-\pi, \pi]^2$, the global
minimizers of `Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η` are precisely
$\theta_\pm = (\pm\theta_1^{**}, 0)$. -/
theorem thetaNeuronFixedKappa_asymmetric_slowness_minima {κ : ℝ} (hκ : 0 ≤ κ)
    {η : EuclideanSpace ℝ (Fin 2)} (hη0 : η 0 < 0) (hη1 : 0 < η 1) (hsum : η 1 + 2 * κ ≤ 1)
    (hcoup1 : 2 * κ * (-η 0) < η 1 * (1 - η 1 - 2 * κ))
    (hcoup2 : 2 * κ * η 1 < (-η 0) * (1 - η 0)) :
    ∃! θ₁Min : ℝ, θ₁Min ∈ Set.Ioo 0 Real.pi ∧
      let θMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-θ₁Min, 0]
      let θPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁Min, 0]
      let box : Set (EuclideanSpace ℝ (Fin 2)) := {θ | |θ 0| ≤ Real.pi ∧ |θ 1| ≤ Real.pi}
      0 < Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θMinus ∧
      Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θMinus =
        Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θPlus ∧
      0 < (thetaNeuronFixedKappaField κ θPlus η) 1 ∧
      (1 - η 0) * (thetaNeuronFixedKappaField κ θPlus η) 0 =
        -(2 * κ) * (thetaNeuronFixedKappaField κ θPlus η) 1 ∧
      (∀ θ ∈ box, Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θPlus ≤
        Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θ) ∧
      (∀ θ ∈ box, Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θ =
        Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θPlus ↔
          θ = θMinus ∨ θ = θPlus) := by
  let denom : ℝ := (1 - η 0) ^ 2 + 4 * κ ^ 2
  have hden_pos : 0 < denom :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity)
  let uStar : ℝ := (-2 * η 0 * (1 - η 0) - 4 * κ * η 1) / denom
  have hu_pos : 0 < uStar := div_pos (by nlinarith) hden_pos
  have hu_lt_two : uStar < 2 := by
    rw [div_lt_iff₀ hden_pos]; dsimp [denom]; nlinarith [sq_nonneg κ]
  let θ₁Min : ℝ := Real.arccos (1 - uStar)
  have hθ_mem : θ₁Min ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩
  have h1mc : 1 - Real.cos θ₁Min = uStar := by
    rw [Real.cos_arccos (by linarith) (by linarith)]; ring
  have hmul : denom * uStar = -2 * η 0 * (1 - η 0) - 4 * κ * η 1 := mul_div_cancel₀ _ hden_pos.ne'
  have hline_min : ∀ u : ℝ, ((2 * η 0 + (1 - η 0) * uStar) ^ 2 + (2 * (η 1 + κ * uStar)) ^ 2) +
      denom * (u - uStar) ^ 2 = (2 * η 0 + (1 - η 0) * u) ^ 2 + (2 * (η 1 + κ * u)) ^ 2 :=
    fun u ↦ by dsimp [denom] at hmul ⊢; linear_combination -2 * (u - uStar) * hmul
  let θMinus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-θ₁Min, 0]
  let θPlus : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁Min, 0]
  have hf0 := (thetaNeuronFixedKappa_line_theta2_zero (κ := κ) θ₁Min η).1; rw [h1mc] at hf0
  have hf1 := (thetaNeuronFixedKappa_line_theta2_zero (κ := κ) θ₁Min η).2; rw [h1mc] at hf1
  obtain ⟨hdot1_pos, -, hks_pos, hks_eq⟩ :=
    thetaNeuronFixedKappa_axis_slowness hκ hη1 (h1mc ▸ hu_pos.le)
  have hks_plus : Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θPlus = (1 / 2 : ℝ) *
      ((2 * η 0 + (1 - η 0) * uStar) ^ 2 + (2 * (η 1 + κ * uStar)) ^ 2) := by
    rw [Dynamics.kineticSlowness_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hf0, hf1]
    simp only [Real.norm_eq_abs, sq_abs]
  have hquad_θ : ∀ θ : EuclideanSpace ℝ (Fin 2), Dynamics.kineticSlowness
      (thetaNeuronFixedKappaField κ) η θPlus ≤ Dynamics.kineticSlowness
      (thetaNeuronFixedKappaField κ) η θ ∧ (Dynamics.kineticSlowness
      (thetaNeuronFixedKappaField κ) η θ = Dynamics.kineticSlowness
      (thetaNeuronFixedKappaField κ) η θPlus →
        1 - Real.cos (θ 1) = 0 ∧ 1 - Real.cos (θ 0) = uStar) := by
    intro θ; let u1 := 1 - Real.cos (θ 0); let u2 := 1 - Real.cos (θ 1)
    have hq := thetaNeuron_quad_min_ineq hκ hη0 hη1 hsum hcoup1 (one_sub_cos_nonneg (θ 0))
      (by linarith [Real.neg_one_le_cos (θ 0)] : u1 ≤ 2) (one_sub_cos_nonneg (θ 1))
    rw [hks_plus, thetaSlowness_eq, (show (2 * η 0 + (1 - η 0) * (1 - Real.cos (θ 0)) + κ * (1 +
        Real.cos (θ 0)) * (1 - Real.cos (θ 1))) ^ 2 + (2 * η 1 + (1 - η 1) * (1 - Real.cos (θ 1))
        + κ * (1 + Real.cos (θ 1)) * (1 - Real.cos (θ 0))) ^ 2 = (u1 + (2 - u1) *
        (η 0 + κ * u2)) ^ 2 + (u2 + (2 - u2) * (η 1 + κ * u1)) ^ 2 by dsimp [u1, u2]; ring)]
    have h1 : (2 * η 0 + (1 - η 0) * uStar) ^ 2 + (2 * (η 1 + κ * uStar)) ^ 2 ≤
        (2 * η 0 + (1 - η 0) * u1) ^ 2 + (2 * (η 1 + κ * u1)) ^ 2 := by
      rw [← hline_min u1]; linarith [mul_nonneg hden_pos.le (sq_nonneg (u1 - uStar))]
    refine ⟨mul_le_mul_of_nonneg_left (h1.trans hq.1) (by norm_num), fun heq ↦ ?_⟩
    have hu2 : u2 = 0 := hq.2 (by linarith [hq.1, (mul_right_inj' (by norm_num)).mp heq])
    have hsub : (u1 + (2 - u1) * (η 0 + κ * u2)) ^ 2 + (u2 + (2 - u2) * (η 1 + κ * u1)) ^ 2 =
        (2 * η 0 + (1 - η 0) * u1) ^ 2 + (2 * (η 1 + κ * u1)) ^ 2 := by rw [hu2]; ring
    have h2' : (2 * η 0 + (1 - η 0) * u1) ^ 2 + (2 * (η 1 + κ * u1)) ^ 2 =
        (2 * η 0 + (1 - η 0) * uStar) ^ 2 + (2 * (η 1 + κ * uStar)) ^ 2 := by
      linear_combination (mul_right_inj' (by norm_num)).mp heq - hsub
    rw [← hline_min u1] at h2'; exact ⟨hu2, sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith)).resolve_left hden_pos.ne'))⟩
  have huniq_box : ∀ θ ∈ ({θ : EuclideanSpace ℝ (Fin 2) | |θ 0| ≤ Real.pi ∧ |θ 1| ≤ Real.pi}),
      Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θ =
        Dynamics.kineticSlowness (thetaNeuronFixedKappaField κ) η θPlus ↔
        θ = θMinus ∨ θ = θPlus := by
    intro θ hθ_box
    refine ⟨fun hks_θ ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ hks_eq) (fun e ↦ e ▸ rfl)⟩
    obtain ⟨hu2_zero, hu1_eq⟩ := (hquad_θ θ).2 hks_θ
    have hθ1_zero : θ 1 = 0 := by
      by_contra h1; linarith [one_sub_cos_pos_of_abs_le_pi h1 hθ_box.2]
    rcases (cos_eq_iff_of_abs_le_pi hθ_box.1 (abs_le.mpr ⟨by linarith [hθ_mem.1, Real.pi_pos],
      hθ_mem.2.le⟩)).mp (by linarith : Real.cos (θ 0) = Real.cos θ₁Min) with h0_eq | h0_neg <;>
      [right; left] <;> (ext i; fin_cases i <;> [assumption; exact hθ1_zero])
  have hmem_box : ∀ z ∈ Set.Ioo 0 Real.pi, (WithLp.toLp 2 ![z, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      ({θ : EuclideanSpace ℝ (Fin 2) | |θ 0| ≤ Real.pi ∧ |θ 1| ≤ Real.pi}) := fun z hz ↦
    ⟨abs_le.mpr ⟨by change -Real.pi ≤ z; linarith [hz.1, Real.pi_pos], hz.2.le⟩,
      by simp [Real.pi_pos.le]⟩
  refine ⟨θ₁Min, ⟨hθ_mem, hks_pos, hks_eq, hdot1_pos, by rw [hf0, hf1]; linarith,
    fun θ _ ↦ (hquad_θ θ).1, huniq_box⟩, fun y ⟨hy_mem, hy_prop⟩ ↦ ?_⟩
  rcases (huniq_box _ (hmem_box y hy_mem)).mp (le_antisymm (hy_prop.2.2.2.2.1 θPlus
      (hmem_box θ₁Min hθ_mem)) (hquad_θ (WithLp.toLp 2 ![y, 0])).1) with heq | heq <;>
    [exfalso; exact congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq]
  have h0 : y = -θ₁Min := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  linarith [hy_mem.1, hθ_mem.1]
end ThetaNeuronGhostsAndBottlenecks

end Papers.arxiv_2604_05194
