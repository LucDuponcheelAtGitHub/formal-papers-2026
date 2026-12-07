module

/- Source paper attribution (adapted work):
   Adapted from Masashi Aiki, Mitsuo Higaki (https://arxiv.org/abs/2604.15655); copyright (c)
   2026 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Masashi Aiki and Mitsuo Higaki.
Title: "Lyapunov Unstable Motion Bifurcating from a Circular Vortex Filament",
arXiv:2604.15655 (v2), https://arxiv.org/abs/2604.15655.
Copyright © 2026 Masashi Aiki and Mitsuo Higaki, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Sobolev.AddCircle.Algebra
public import Papers.arxiv_2604_15655.AxialGeometry

/-!
# Periodic Filament Sobolev Spaces, Localized Induction Equation, and Screw Motions

This module constructs the periodic Hilbert Sobolev spaces $H^m(\mathbb{T})^3$ (`FilamentSobolev`)
on $\mathbb{T} = \mathbb{R} / (2\pi R\mathbb{Z})$, their spatial calculus, circle-translation and
axial-rotation isometries, Sobolev cross and dot products, the Localized Induction Equation
(`IsLIESolution`), the symmetry orbit manifold $\Sigma$ (`orbitManifold`) and orbital distance
(`distToOrbit`), axial screw motions (`screwMotion`, `IsAxialScrewMotion`), critical angular
velocities (`criticalAngVel`), and the Frenet–Serret perturbation operators (`arXiv:2604.15655v2`).

## Main declarations

- **Periodic filament Sobolev spaces**: `VortexFilament.filamentPeriod`,
  `VortexFilament.FilamentSobolev`, `VortexFilament.filamentCoordCLM`,
  `VortexFilament.ofFilamentCoords`, `VortexFilament.filamentEval`,
  `VortexFilament.filamentEval_injective`, `VortexFilament.hasDerivAt_filamentEval`.
- **Calculus, symmetries, and bilinear operations**: `VortexFilament.filamentInclusion`,
  `VortexFilament.filamentDeriv`, `VortexFilament.filamentDeriv2`, `VortexFilament.filamentConst`,
  `VortexFilament.filamentShift`, `VortexFilament.hasDerivAt_filamentShift_line`,
  `VortexFilament.filamentCrossConstLeft`, `VortexFilament.axialRotSobolev`,
  `VortexFilament.hasDerivAt_axialRotSobolev_line`, `VortexFilament.filamentCross`,
  `VortexFilament.filamentCrossL2`, `VortexFilament.filamentSMul`, `VortexFilament.filamentDot`.
- **Circular filament, LIE, orbit manifold, and screw motions**: `VortexFilament.circleProfile`,
  `VortexFilament.frenetTangent`, `VortexFilament.frenetNormal`,
  `VortexFilament.frenetBinormalSobolev`, `VortexFilament.circularFilament`,
  `VortexFilament.IsLIESolution`, `VortexFilament.isLIESolution_circularFilament`,
  `VortexFilament.orbitManifold`, `VortexFilament.distToOrbit`,
  `VortexFilament.IsUnitSpeedProfile`, `VortexFilament.screwMotion`,
  `VortexFilament.IsAxialScrewMotion`,
  `VortexFilament.screwMotion_circleProfile_eq_circularFilament`,
  `VortexFilament.isAxialScrewMotion_circularFilament`, `VortexFilament.criticalAngVel`.
- **Sobolev Frenet–Serret perturbation operators**: `VortexFilament.frenetPertProfile`,
  `VortexFilament.pertQuadSobolev`, `VortexFilament.pertArcDefectSobolev`,
  `VortexFilament.pertTangentialSobolev`, `VortexFilament.pertNormalSobolev`,
  `VortexFilament.pertBinormalSobolev`.

## Source correspondence

Read against `arXiv_Manuscript.tex` (`arXiv:2604.15655v2`):
- Localized Induction Equation `\label{eq.LIE}`: `VortexFilament.filamentPeriod`,
  `VortexFilament.FilamentSobolev`, `VortexFilament.circleProfile`,
  `VortexFilament.circularFilament`, `VortexFilament.IsLIESolution`,
  `VortexFilament.isLIESolution_circularFilament`.
- Orbit manifold `\label{def.Sigma}` and orbital distance `\label{def.dist}`:
  `VortexFilament.orbitManifold`, `VortexFilament.distToOrbit`,
  `VortexFilament.distToOrbit_eq_iInf`, `VortexFilament.distToOrbit_axialRotSobolev`,
  `VortexFilament.distToOrbit_add_filamentConst`, `VortexFilament.distToOrbit_filamentShift`.
- Axial screw motions `\label{def.screw}`, `\label{rem1.def.screw}`:
  `VortexFilament.IsUnitSpeedProfile`, `VortexFilament.screwMotion`,
  `VortexFilament.IsAxialScrewMotion`,
  `VortexFilament.screwMotion_circleProfile_eq_circularFilament`,
  `VortexFilament.isUnitSpeedProfile_circleProfile`,
  `VortexFilament.isAxialScrewMotion_circularFilament`.
- Critical angular velocity `\label{def.Omegak}`: `VortexFilament.criticalAngVel`.
- Frenet–Serret frame and perturbation operators `\label{def.frame}`, `\label{def.C}`:
  `VortexFilament.frenetTangent`,
  `VortexFilament.frenetNormal`, `VortexFilament.frenetBinormalSobolev`,
  `VortexFilament.frenetPertProfile`, `VortexFilament.pertQuadSobolev`,
  `VortexFilament.pertArcDefectSobolev`, `VortexFilament.pertTangentialSobolev`,
  `VortexFilament.pertNormalSobolev`, `VortexFilament.pertBinormalSobolev`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_15655

namespace VortexFilament

open AddCircle Real WithLp
open scoped InnerProductSpace

/-! ### 1. Periodic Sobolev Filament Space and Continuous Evaluation -/

section SpaceAndEval
/-- The filament circumference $L = 2\pi R$ parametrizing $\mathbb{T} = \mathbb{R}/L\mathbb{Z}$. -/
def filamentPeriod (R : ℝ) : ℝ := 2 * Real.pi * R

/-- Definitional unfolding of `filamentPeriod`. -/
theorem filamentPeriod_def (R : ℝ) : filamentPeriod R = 2 * Real.pi * R := by rfl

/-- Strict positivity of `filamentPeriod R` for `0 < R`. -/
theorem filamentPeriod_pos (R : ℝ) [hR : Fact (0 < R)] : 0 < filamentPeriod R :=
  mul_pos (by positivity) hR.out

/-- Nonvanishing of `filamentPeriod R` for `0 < R`. -/
theorem filamentPeriod_ne_zero (R : ℝ) [Fact (0 < R)] : filamentPeriod R ≠ 0 :=
  (filamentPeriod_pos R).ne'

/-- Typeclass witness `0 < filamentPeriod R` derived from `[Fact (0 < R)]`. -/
instance instFactFilamentPeriodPos (R : ℝ) [Fact (0 < R)] : Fact (0 < filamentPeriod R) :=
  ⟨filamentPeriod_pos R⟩

private theorem two_pi_div_filamentPeriod {R : ℝ} [hR : Fact (0 < R)] :
    2 * Real.pi / filamentPeriod R = R⁻¹ := by
  have : 2 * Real.pi ≠ 0 := by positivity
  have := hR.out.ne'; rw [filamentPeriod_def]; field_simp

private theorem two_pi_mul_div_filamentPeriod {R : ℝ} [hR : Fact (0 < R)] (s : ℝ) :
    2 * Real.pi * s / filamentPeriod R = s / R := by
  have : 2 * Real.pi ≠ 0 := by positivity
  have := hR.out.ne'; rw [filamentPeriod_def]; field_simp

/-- The real periodic Hilbert Sobolev space $H^m(\mathbb{T})^3$ of closed filaments of length
$L = 2\pi R$, modeled with the Euclidean `PiLp 2` product norm and inner product. -/
abbrev FilamentSobolev (R : ℝ) (m : ℕ) :=
  PiLp 2 fun _ : Fin 3 ↦ Sobolev (filamentPeriod R) m

/-- Coordinate extensionality on `FilamentSobolev R m`. -/
theorem filamentSobolev_ext {R : ℝ} {m : ℕ} {f g : FilamentSobolev R m}
    (h : ∀ i : Fin 3, f.ofLp i = g.ofLp i) : f = g := PiLp.ext h

/-- Three-component extensionality on `FilamentSobolev R m`. -/
theorem filamentSobolev_ext_three {R : ℝ} {m : ℕ} {f g : FilamentSobolev R m}
    (h0 : f.ofLp 0 = g.ofLp 0) (h1 : f.ofLp 1 = g.ofLp 1) (h2 : f.ofLp 2 = g.ofLp 2) : f = g :=
  filamentSobolev_ext fun i ↦ by fin_cases i <;> assumption

/-- Continuous linear projection onto the `i`-th coordinate of `FilamentSobolev R m`. -/
def filamentCoordCLM (R : ℝ) [Fact (0 < R)] (m : ℕ) (i : Fin 3) :
    FilamentSobolev R m →L[ℝ] Sobolev (filamentPeriod R) m :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ Sobolev (filamentPeriod R) m) i

/-- Definitional unfolding of `filamentCoordCLM`. -/
theorem filamentCoordCLM_def (R : ℝ) [Fact (0 < R)] (m : ℕ) (i : Fin 3) :
    filamentCoordCLM R m i = PiLp.proj 2 (fun _ : Fin 3 ↦ Sobolev (filamentPeriod R) m) i := by rfl

@[simp, grind =] theorem filamentCoordCLM_apply (R : ℝ) [Fact (0 < R)] (m : ℕ) (i : Fin 3)
    (f : FilamentSobolev R m) : filamentCoordCLM R m i f = f.ofLp i := by rfl

/-- Constructor building an element of `FilamentSobolev R m` from its three scalar coordinates. -/
def ofFilamentCoords (R : ℝ) (m : ℕ) (f₀ f₁ f₂ : Sobolev (filamentPeriod R) m) :
    FilamentSobolev R m := WithLp.toLp 2 ![f₀, f₁, f₂]

/-- Definitional unfolding of `ofFilamentCoords`. -/
theorem ofFilamentCoords_def (R : ℝ) (m : ℕ) (f₀ f₁ f₂ : Sobolev (filamentPeriod R) m) :
    ofFilamentCoords R m f₀ f₁ f₂ = WithLp.toLp 2 ![f₀, f₁, f₂] := by rfl

@[simp, grind =] theorem ofLp_ofFilamentCoords (R : ℝ) (m : ℕ)
    (f₀ f₁ f₂ : Sobolev (filamentPeriod R) m) (i : Fin 3) :
    (ofFilamentCoords R m f₀ f₁ f₂).ofLp i = ![f₀, f₁, f₂] i := by rfl

/-- Inner product on `FilamentSobolev R m` as the sum over `Fin 3` of coordinate inner products. -/
theorem inner_filamentSobolev (R : ℝ) [Fact (0 < R)] {m : ℕ} (f g : FilamentSobolev R m) :
    ⟪f, g⟫_ℝ = ∑ i : Fin 3, ⟪f.ofLp i, g.ofLp i⟫_ℝ := by rfl

/-- Squared norm on `FilamentSobolev R m` as the sum over `Fin 3` of squared coordinate norms. -/
theorem norm_sq_filamentSobolev (R : ℝ) [Fact (0 < R)] {m : ℕ} (f : FilamentSobolev R m) :
    ‖f‖ ^ 2 = ∑ i : Fin 3, ‖f.ofLp i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_filamentSobolev]
  exact Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- Three-term coordinate expansion of the squared norm on `FilamentSobolev R m`. -/
theorem norm_sq_filamentSobolev_three (R : ℝ) [Fact (0 < R)] {m : ℕ} (f : FilamentSobolev R m) :
    ‖f‖ ^ 2 = ‖f.ofLp 0‖ ^ 2 + ‖f.ofLp 1‖ ^ 2 + ‖f.ofLp 2‖ ^ 2 := by
  rw [norm_sq_filamentSobolev, Fin.sum_univ_three]

private def toPiLpCLM (R : ℝ) [Fact (0 < R)] (m : ℕ) :
    (Fin 3 → Sobolev (filamentPeriod R) m) →L[ℝ] FilamentSobolev R m :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ Sobolev (filamentPeriod R) m)).symm.toContinuousLinearMap

private def singleFilamentCLM (R : ℝ) [Fact (0 < R)] (m : ℕ) (i : Fin 3) :
    Sobolev (filamentPeriod R) m →L[ℝ] FilamentSobolev R m :=
  (toPiLpCLM R m).comp
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 3 ↦ Sobolev (filamentPeriod R) m) i)

private def mkFilamentUnary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) [Fact (0 < R)] (m : ℕ) (L : Fin 3 → E →L[ℝ] Sobolev (filamentPeriod R) m) :
    E →L[ℝ] FilamentSobolev R m := (toPiLpCLM R m).comp (ContinuousLinearMap.pi L)

private def mkFilamentBilin3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ℝ) [Fact (0 < R)] (m : ℕ)
    (B₀ B₁ B₂ : E →L[ℝ] F →L[ℝ] Sobolev (filamentPeriod R) m) :
    E →L[ℝ] F →L[ℝ] FilamentSobolev R m :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y ↦ ofFilamentCoords R m (B₀ x y) (B₁ x y) (B₂ x y))
      (fun _ _ _ ↦ filamentSobolev_ext_three (by simp) (by simp) (by simp))
      (fun _ _ _ ↦ filamentSobolev_ext_three (by simp) (by simp) (by simp))
      (fun _ _ _ ↦ filamentSobolev_ext_three (by simp) (by simp) (by simp))
      (fun _ _ _ ↦ filamentSobolev_ext_three (by simp) (by simp) (by simp)))
    (‖B₀‖ + ‖B₁‖ + ‖B₂‖) fun x y ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      change ‖ofFilamentCoords R m (B₀ x y) (B₁ x y) (B₂ x y)‖ ^ 2 ≤ _
      rw [norm_sq_filamentSobolev_three]; simp only [ofLp_ofFilamentCoords, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (B₀.le_opNorm₂ x y) 2
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (B₁.le_opNorm₂ x y) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (B₂.le_opNorm₂ x y) 2
      have hsum : ‖B₀‖ ^ 2 + ‖B₁‖ ^ 2 + ‖B₂‖ ^ 2 ≤ (‖B₀‖ + ‖B₁‖ + ‖B₂‖) ^ 2 := by
        nlinarith [norm_nonneg B₀, norm_nonneg B₁, norm_nonneg B₂]
      calc ‖B₀ x y‖ ^ 2 + ‖B₁ x y‖ ^ 2 + ‖B₂ x y‖ ^ 2
          ≤ (‖B₀‖ ^ 2 + ‖B₁‖ ^ 2 + ‖B₂‖ ^ 2) * (‖x‖ * ‖y‖) ^ 2 := by linarith
        _ ≤ (‖B₀‖ + ‖B₁‖ + ‖B₂‖) ^ 2 * (‖x‖ * ‖y‖) ^ 2 :=
            mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
        _ = ((‖B₀‖ + ‖B₁‖ + ‖B₂‖) * ‖x‖ * ‖y‖) ^ 2 := by ring

private theorem hasDerivAt_filamentSobolev {R : ℝ} [Fact (0 < R)] {m : ℕ}
    {g : ℝ → FilamentSobolev R m} {g' : FilamentSobolev R m} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun τ ↦ (g τ).ofLp i) (g'.ofLp i) t) : HasDerivAt g g' t := by
  have hi (i : Fin 3) := (singleFilamentCLM R m i).hasFDerivAt.comp_hasDerivAt t (h i)
  refine ((((hi 0).add (hi 1)).add (hi 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_ <;>
    refine filamentSobolev_ext_three ?_ ?_ ?_ <;> simp [singleFilamentCLM, toPiLpCLM]

private theorem hasDerivAt_ofLp {R : ℝ} [Fact (0 < R)] {m : ℕ}
    {g : ℝ → FilamentSobolev R m} {g' : FilamentSobolev R m} {t : ℝ}
    (hg : HasDerivAt g g' t) (i : Fin 3) : HasDerivAt (fun τ ↦ (g τ).ofLp i) (g'.ofLp i) t :=
  (filamentCoordCLM R m i).hasFDerivAt.comp_hasDerivAt t hg

private def filamentEvalLM (R : ℝ) [Fact (0 < R)] {m : ℕ} (hm : 1 ≤ m) :
    FilamentSobolev R m →ₗ[ℝ] C(AddCircle (filamentPeriod R), EuclideanSpace ℝ (Fin 3)) where
  toFun f := ⟨fun s ↦ WithLp.toLp 2 fun i : Fin 3 ↦
      Sobolev.toContinuousMap (filamentPeriod R) hm (f.ofLp i) s,
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ (Sobolev.toContinuousMap (filamentPeriod R) hm (f.ofLp i)).continuous)⟩
  map_add' f g := ContinuousMap.ext fun s ↦ PiLp.ext fun i ↦ by
    change Sobolev.toContinuousMap _ hm ((f + g).ofLp i) s =
      Sobolev.toContinuousMap _ hm (f.ofLp i) s + Sobolev.toContinuousMap _ hm (g.ofLp i) s; simp
  map_smul' c f := ContinuousMap.ext fun s ↦ PiLp.ext fun i ↦ by
    change Sobolev.toContinuousMap _ hm ((c • f).ofLp i) s =
      c • Sobolev.toContinuousMap _ hm (f.ofLp i) s; simp

/-- Continuous linear evaluation embedding `FilamentSobolev R m →L[ℝ] C(AddCircle L, ℝ³)`
for `1 ≤ m`, sending `f` to its continuous representative in `EuclideanSpace ℝ (Fin 3)`. -/
def filamentEval (R : ℝ) [Fact (0 < R)] {m : ℕ} (hm : 1 ≤ m) :
    FilamentSobolev R m →L[ℝ] C(AddCircle (filamentPeriod R), EuclideanSpace ℝ (Fin 3)) :=
  (filamentEvalLM R hm).mkContinuous
    ‖(Sobolev.toContinuousMap (filamentPeriod R) hm :
        Sobolev (filamentPeriod R) m →L[ℝ] C(AddCircle (filamentPeriod R), ℝ))‖
    fun f ↦ by
      set C := ‖(Sobolev.toContinuousMap (filamentPeriod R) hm :
        Sobolev (filamentPeriod R) m →L[ℝ] C(AddCircle (filamentPeriod R), ℝ))‖
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg f))).2 fun s ↦ ?_
      refine (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg f)) two_ne_zero).1 ?_
      rw [mul_pow, norm_sq_filamentSobolev R f, Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpt : ‖Sobolev.toContinuousMap (filamentPeriod R) hm (f.ofLp i) s‖ ≤ C * ‖f.ofLp i‖ :=
        (ContinuousMap.norm_coe_le_norm _ s).trans
          ((Sobolev.toContinuousMap (filamentPeriod R) hm).le_opNorm (f.ofLp i))
      change (Sobolev.toContinuousMap (filamentPeriod R) hm (f.ofLp i) s) ^ 2 ≤ _
      rw [← sq_abs, ← Real.norm_eq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hpt 2

/-- Pointwise unfolding of `filamentEval`. -/
theorem filamentEval_apply (R : ℝ) [Fact (0 < R)] {m : ℕ} (hm : 1 ≤ m)
    (f : FilamentSobolev R m) (s : AddCircle (filamentPeriod R)) :
    filamentEval R hm f s =
      WithLp.toLp 2 fun i : Fin 3 ↦ Sobolev.toContinuousMap (filamentPeriod R) hm (f.ofLp i) s := by
  rfl

@[simp, grind =] theorem filamentEval_apply_coord (R : ℝ) [Fact (0 < R)] {m : ℕ} (hm : 1 ≤ m)
    (f : FilamentSobolev R m) (s : AddCircle (filamentPeriod R)) (i : Fin 3) :
    filamentEval R hm f s i = Sobolev.toContinuousMap (filamentPeriod R) hm (f.ofLp i) s := by rfl

/-- Injectivity of `filamentEval R hm` for `1 ≤ m`. -/
theorem filamentEval_injective (R : ℝ) [Fact (0 < R)] {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (filamentEval R hm) := by
  intro f g hfg
  refine filamentSobolev_ext fun i ↦ Sobolev.toContinuousMap_injective (filamentPeriod R) hm ?_
  ext s
  simpa using congrArg
    (fun F : C(AddCircle (filamentPeriod R), EuclideanSpace ℝ (Fin 3)) ↦ F s i) hfg
end SpaceAndEval

/-! ### 2. Spatial Calculus, Symmetries, Cross/Dot Products, and Scalar Action -/

section Inclusion
variable {R : ℝ} [Fact (0 < R)]

/-- Continuous linear Sobolev inclusion `FilamentSobolev R m₂ →L[ℝ] FilamentSobolev R m₁`. -/
def filamentInclusion {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : FilamentSobolev R m₂ →L[ℝ] FilamentSobolev R m₁ :=
  mkFilamentUnary R m₁ fun i ↦ (Sobolev.inclusion h).comp (filamentCoordCLM R m₂ i)

/-- Coordinatewise unfolding of `filamentInclusion`. -/
theorem filamentInclusion_def {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : FilamentSobolev R m₂) :
    filamentInclusion h f = WithLp.toLp 2 fun i : Fin 3 ↦ Sobolev.inclusion h (f.ofLp i) := by rfl

@[simp, grind =] theorem ofLp_filamentInclusion {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (f : FilamentSobolev R m₂) (i : Fin 3) :
    (filamentInclusion h f).ofLp i = Sobolev.inclusion h (f.ofLp i) := by rfl

@[simp, grind =] theorem filamentInclusion_refl {m : ℕ} (f : FilamentSobolev R m) :
    filamentInclusion (le_refl m) f = f := filamentSobolev_ext fun _ ↦ by simp

@[simp, grind =] theorem filamentInclusion_filamentInclusion {m₁ m₂ m₃ : ℕ}
    (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃) (f : FilamentSobolev R m₃) :
    filamentInclusion h₁ (filamentInclusion h₂ f) = filamentInclusion (h₁.trans h₂) f :=
  filamentSobolev_ext fun _ ↦ by simp

/-- Density of `FilamentSobolev R m₂` inside `FilamentSobolev R m₁` along `filamentInclusion h`. -/
theorem denseRange_filamentInclusion {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    DenseRange (filamentInclusion (R := R) h) := by
  rw [Metric.denseRange_iff]; intro f ε hε
  have hd (i : Fin 3) := Metric.denseRange_iff.1 (Sobolev.denseRange_inclusion h)
    (f.ofLp i) (ε / 3) (by positivity)
  obtain ⟨g₀, hg₀⟩ := hd 0; obtain ⟨g₁, hg₁⟩ := hd 1; obtain ⟨g₂, hg₂⟩ := hd 2
  refine ⟨ofFilamentCoords R m₂ g₀ g₁ g₂, ?_⟩
  rw [dist_eq_norm] at hg₀ hg₁ hg₂ ⊢
  refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 ?_
  rw [norm_sq_filamentSobolev_three]
  simp only [PiLp.sub_apply, ofLp_filamentInclusion, ofLp_ofFilamentCoords,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h0 := pow_lt_pow_left₀ hg₀ (norm_nonneg _) two_ne_zero
  have h1 := pow_lt_pow_left₀ hg₁ (norm_nonneg _) two_ne_zero
  have h2 := pow_lt_pow_left₀ hg₂ (norm_nonneg _) two_ne_zero
  nlinarith [sq_pos_of_pos hε]
end Inclusion

private def axialRotFun (R : ℝ) (m : ℕ) (θ : ℝ) (f : FilamentSobolev R m) : FilamentSobolev R m :=
  ofFilamentCoords R m (Real.cos θ • f.ofLp 0 - Real.sin θ • f.ofLp 1)
    (Real.sin θ • f.ofLp 0 + Real.cos θ • f.ofLp 1) (f.ofLp 2)

private theorem axialRotFun_add (R : ℝ) (m : ℕ) (θ₁ θ₂ : ℝ) (f : FilamentSobolev R m) :
    axialRotFun R m (θ₁ + θ₂) f = axialRotFun R m θ₁ (axialRotFun R m θ₂ f) := by
  refine filamentSobolev_ext_three ?_ ?_ rfl <;>
    simp only [axialRotFun, ofLp_ofFilamentCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.cos_add, Real.sin_add, smul_add, smul_sub, smul_smul, sub_smul, add_smul] <;> module

section CalculusAndSymmetries
variable (R : ℝ) [Fact (0 < R)]

@[simp] theorem filamentEval_filamentInclusion {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂)
    (f : FilamentSobolev R m₂) :
    filamentEval R hm₁ (filamentInclusion h f) = filamentEval R (hm₁.trans h) f := by ext s i; simp

/-- First-order periodic arc-length derivative $\partial_s$ on `FilamentSobolev R (m + 1)`. -/
def filamentDeriv {m : ℕ} : FilamentSobolev R (m + 1) →L[ℝ] FilamentSobolev R m :=
  mkFilamentUnary R m fun i ↦ (Sobolev.derivCLM (filamentPeriod R)).comp
    (filamentCoordCLM R (m + 1) i)

/-- Coordinatewise unfolding of `filamentDeriv`. -/
theorem filamentDeriv_def {m : ℕ} (f : FilamentSobolev R (m + 1)) :
    filamentDeriv R f =
      WithLp.toLp 2 fun i : Fin 3 ↦ Sobolev.derivCLM (filamentPeriod R) (f.ofLp i) := by rfl

@[simp, grind =] theorem ofLp_filamentDeriv {m : ℕ} (f : FilamentSobolev R (m + 1)) (i : Fin 3) :
    (filamentDeriv R f).ofLp i = Sobolev.derivCLM (filamentPeriod R) (f.ofLp i) := by rfl

/-- Second-order periodic arc-length derivative $\partial_s^2$ on `FilamentSobolev R (m + 2)`. -/
def filamentDeriv2 {m : ℕ} : FilamentSobolev R (m + 2) →L[ℝ] FilamentSobolev R m :=
  (filamentDeriv R (m := m)).comp (filamentDeriv R (m := m + 1))

/-- Definitional unfolding of `filamentDeriv2`. -/
theorem filamentDeriv2_def {m : ℕ} :
    (filamentDeriv2 R : FilamentSobolev R (m + 2) →L[ℝ] FilamentSobolev R m) =
      (filamentDeriv R (m := m)).comp (filamentDeriv R (m := m + 1)) := by rfl

@[simp, grind =] theorem filamentDeriv2_apply {m : ℕ} (f : FilamentSobolev R (m + 2)) :
    filamentDeriv2 R f = filamentDeriv R (filamentDeriv R f) := by rfl

/-- Classical differentiability of `τ ↦ filamentEval R _ y (τ : AddCircle (filamentPeriod R))`
for `y : FilamentSobolev R (m + 1)` and `1 ≤ m`, with derivative matching `filamentDeriv R y`. -/
theorem hasDerivAt_filamentEval {m : ℕ} (hm : 1 ≤ m) (y : FilamentSobolev R (m + 1)) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ filamentEval R (by omega) y (τ : AddCircle (filamentPeriod R)))
      (filamentEval R hm (filamentDeriv R y) (s : AddCircle (filamentPeriod R))) s := by
  have h0 := (Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) hm (y.ofLp 0) s).smul_const
    basisVec1
  have h1 := (Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) hm (y.ofLp 1) s).smul_const
    basisVec2
  have h2 := (Sobolev.hasDerivAt_toContinuousMap (filamentPeriod R) hm (y.ofLp 2) s).smul_const
    basisVec3
  refine (((h0.add h1).add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · simpa using eq_sum_basisVec (filamentEval R (by omega) y (τ : AddCircle (filamentPeriod R)))
  · simpa using (eq_sum_basisVec
      (filamentEval R hm (filamentDeriv R y) (s : AddCircle (filamentPeriod R)))).symm

/-- Constant vector embedding `EuclideanSpace ℝ (Fin 3) →L[ℝ] FilamentSobolev R m`. -/
def filamentConst (m : ℕ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] FilamentSobolev R m :=
  mkFilamentUnary R m fun i ↦ (Sobolev.constCLM (filamentPeriod R) m).comp (EuclideanSpace.proj i)

/-- Coordinatewise unfolding of `filamentConst`. -/
theorem filamentConst_def (m : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    filamentConst R m v =
      WithLp.toLp 2 fun i : Fin 3 ↦ Sobolev.constCLM (filamentPeriod R) m (v i) := by rfl

@[simp, grind =] theorem ofLp_filamentConst (m : ℕ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (filamentConst R m v).ofLp i = Sobolev.constCLM (filamentPeriod R) m (v i) := by rfl

@[simp] theorem filamentEval_filamentConst {m : ℕ} (hm : 1 ≤ m) (v : EuclideanSpace ℝ (Fin 3))
    (s : AddCircle (filamentPeriod R)) : filamentEval R hm (filamentConst R m v) s = v := by
  ext i; simp

@[simp] theorem filamentDeriv_filamentConst (m : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    filamentDeriv R (filamentConst R (m + 1) v) = 0 := filamentSobolev_ext fun _ ↦ by simp

/-- Isometric circle translation `(filamentShift R m θ f)(s) = f(s + θ)` on `FilamentSobolev R m`.
-/
def filamentShift (m : ℕ) (θ : AddCircle (filamentPeriod R)) :
    FilamentSobolev R m ≃ₗᵢ[ℝ] FilamentSobolev R m where
  toFun f := WithLp.toLp 2 fun i : Fin 3 ↦ Sobolev.shift (filamentPeriod R) m θ (f.ofLp i)
  invFun f := WithLp.toLp 2 fun i : Fin 3 ↦ Sobolev.shift (filamentPeriod R) m (-θ) (f.ofLp i)
  map_add' f g := filamentSobolev_ext fun i ↦ map_add _ (f.ofLp i) (g.ofLp i)
  map_smul' c f := filamentSobolev_ext fun i ↦ map_smul _ c (f.ofLp i)
  left_inv f := filamentSobolev_ext fun i ↦ by
    change Sobolev.shift _ m (-θ) (Sobolev.shift _ m θ (f.ofLp i)) = f.ofLp i
    rw [← Sobolev.shift_add, neg_add_cancel, Sobolev.shift_zero]
  right_inv f := filamentSobolev_ext fun i ↦ by
    change Sobolev.shift _ m θ (Sobolev.shift _ m (-θ) (f.ofLp i)) = f.ofLp i
    rw [← Sobolev.shift_add, add_neg_cancel, Sobolev.shift_zero]
  norm_map' f := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_filamentSobolev, norm_sq_filamentSobolev]
    exact Finset.sum_congr rfl fun i _ ↦ by
      change ‖Sobolev.shift (filamentPeriod R) m θ (f.ofLp i)‖ ^ 2 = ‖f.ofLp i‖ ^ 2
      rw [LinearIsometryEquiv.norm_map]

/-- Coordinatewise unfolding of `filamentShift`. -/
theorem filamentShift_def (m : ℕ) (θ : AddCircle (filamentPeriod R)) (f : FilamentSobolev R m) :
    filamentShift R m θ f =
      WithLp.toLp 2 fun i : Fin 3 ↦ Sobolev.shift (filamentPeriod R) m θ (f.ofLp i) := by rfl

@[simp, grind =] theorem ofLp_filamentShift (m : ℕ) (θ : AddCircle (filamentPeriod R))
    (f : FilamentSobolev R m) (i : Fin 3) :
    (filamentShift R m θ f).ofLp i = Sobolev.shift (filamentPeriod R) m θ (f.ofLp i) := by rfl

@[simp] theorem filamentShift_zero (m : ℕ) (f : FilamentSobolev R m) :
    filamentShift R m 0 f = f := filamentSobolev_ext fun _ ↦ by simp

/-- Group action law for `filamentShift`. -/
theorem filamentShift_add (m : ℕ) (θ φ : AddCircle (filamentPeriod R)) (f : FilamentSobolev R m) :
    filamentShift R m (θ + φ) f = filamentShift R m θ (filamentShift R m φ f) :=
  filamentSobolev_ext fun i ↦ Sobolev.shift_add (filamentPeriod R) m θ φ (f.ofLp i)

@[simp] theorem filamentShift_symm (m : ℕ) (θ : AddCircle (filamentPeriod R)) :
    (filamentShift R m θ).symm = filamentShift R m (-θ) := by ext f : 1; rfl

@[simp] theorem filamentEval_filamentShift {m : ℕ} (hm : 1 ≤ m) (θ : AddCircle (filamentPeriod R))
    (f : FilamentSobolev R m) (s : AddCircle (filamentPeriod R)) :
    filamentEval R hm (filamentShift R m θ f) s = filamentEval R hm f (s + θ) := by ext i; simp

@[simp] theorem filamentDeriv_filamentShift (m : ℕ) (θ : AddCircle (filamentPeriod R))
    (f : FilamentSobolev R (m + 1)) :
    filamentDeriv R (filamentShift R (m + 1) θ f) = filamentShift R m θ (filamentDeriv R f) :=
  filamentSobolev_ext fun _ ↦ by simp

@[simp] theorem filamentShift_filamentConst (m : ℕ) (θ : AddCircle (filamentPeriod R))
    (v : EuclideanSpace ℝ (Fin 3)) :
    filamentShift R m θ (filamentConst R m v) = filamentConst R m v :=
  filamentSobolev_ext fun _ ↦ by simp

/-- Time-derivative formula along a constant-speed translation line
`τ ↦ filamentShift R m (c * τ : ℝ) (filamentInclusion (Nat.le_succ m) y)`. -/
theorem hasDerivAt_filamentShift_line {m : ℕ} (y : FilamentSobolev R (m + 1)) (c t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ filamentShift R m (c * τ : ℝ) (filamentInclusion (Nat.le_succ m) y))
      (c • filamentShift R m (c * t : ℝ) (filamentDeriv R y)) t :=
  hasDerivAt_filamentSobolev fun i ↦ Sobolev.hasDerivAt_shift_line (filamentPeriod R) (y.ofLp i) c t

/-- Continuous linear cross product `f ↦ v × f` with a constant vector `v : ℝ³` on the left,
defined for all Sobolev orders `m : ℕ` (including `m = 0`). -/
def filamentCrossConstLeft (m : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    FilamentSobolev R m →L[ℝ] FilamentSobolev R m :=
  mkFilamentUnary R m
    ![v 1 • filamentCoordCLM R m 2 - v 2 • filamentCoordCLM R m 1,
      v 2 • filamentCoordCLM R m 0 - v 0 • filamentCoordCLM R m 2,
      v 0 • filamentCoordCLM R m 1 - v 1 • filamentCoordCLM R m 0]

/-- Coordinate expansion of `filamentCrossConstLeft`. -/
theorem filamentCrossConstLeft_def (m : ℕ) (v : EuclideanSpace ℝ (Fin 3))
    (f : FilamentSobolev R m) :
    filamentCrossConstLeft R m v f =
      ofFilamentCoords R m (v 1 • f.ofLp 2 - v 2 • f.ofLp 1)
        (v 2 • f.ofLp 0 - v 0 • f.ofLp 2) (v 0 • f.ofLp 1 - v 1 • f.ofLp 0) :=
  filamentSobolev_ext_three rfl rfl rfl

@[simp, grind =] theorem ofLp_filamentCrossConstLeft (m : ℕ) (v : EuclideanSpace ℝ (Fin 3))
    (f : FilamentSobolev R m) (i : Fin 3) :
    (filamentCrossConstLeft R m v f).ofLp i =
      ![v 1 • f.ofLp 2 - v 2 • f.ofLp 1, v 2 • f.ofLp 0 - v 0 • f.ofLp 2,
        v 0 • f.ofLp 1 - v 1 • f.ofLp 0] i := by fin_cases i <;> rfl

@[simp] theorem filamentEval_filamentCrossConstLeft {m : ℕ} (hm : 1 ≤ m)
    (v : EuclideanSpace ℝ (Fin 3)) (f : FilamentSobolev R m) (s : AddCircle (filamentPeriod R)) :
    filamentEval R hm (filamentCrossConstLeft R m v f) s =
      euclidCross v (filamentEval R hm f s) := by ext i; fin_cases i <;> simp

@[simp] theorem filamentDeriv_filamentCrossConstLeft (m : ℕ) (v : EuclideanSpace ℝ (Fin 3))
    (f : FilamentSobolev R (m + 1)) :
    filamentDeriv R (filamentCrossConstLeft R (m + 1) v f) =
      filamentCrossConstLeft R m v (filamentDeriv R f) :=
  filamentSobolev_ext_three (by simp [map_sub, map_smul]) (by simp [map_sub, map_smul])
    (by simp [map_sub, map_smul])

@[simp] theorem filamentShift_filamentCrossConstLeft (m : ℕ) (θ : AddCircle (filamentPeriod R))
    (v : EuclideanSpace ℝ (Fin 3)) (f : FilamentSobolev R m) :
    filamentShift R m θ (filamentCrossConstLeft R m v f) =
      filamentCrossConstLeft R m v (filamentShift R m θ f) :=
  filamentSobolev_ext_three (by simp [map_sub, map_smul]) (by simp [map_sub, map_smul])
    (by simp [map_sub, map_smul])

/-- Isometric axial rotation $Q_z^\alpha$ around $\bm{e}_3$ lifted to `FilamentSobolev R m`. -/
def axialRotSobolev (m : ℕ) (α : ℝ) : FilamentSobolev R m ≃ₗᵢ[ℝ] FilamentSobolev R m where
  toFun := axialRotFun R m α
  invFun := axialRotFun R m (-α)
  map_add' f g := by
    refine filamentSobolev_ext_three ?_ ?_ rfl <;>
      simp only [axialRotFun, ofLp_ofFilamentCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, smul_add] <;> abel
  map_smul' c f := by
    refine filamentSobolev_ext_three ?_ ?_ rfl <;>
      simp only [axialRotFun, ofLp_ofFilamentCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.smul_apply, RingHom.id_apply, smul_sub, smul_add, smul_comm (Real.cos α) c,
        smul_comm (Real.sin α) c]
  left_inv f := by
    rw [← axialRotFun_add, neg_add_cancel]
    exact filamentSobolev_ext_three (by simp [axialRotFun]) (by simp [axialRotFun]) rfl
  right_inv f := by
    rw [← axialRotFun_add, add_neg_cancel]
    exact filamentSobolev_ext_three (by simp [axialRotFun]) (by simp [axialRotFun]) rfl
  norm_map' f := by
    change ‖axialRotFun R m α f‖ = ‖f‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_filamentSobolev_three, norm_sq_filamentSobolev_three]
    simp only [axialRotFun, ofLp_ofFilamentCoords, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    linear_combination (‖f.ofLp 0‖ ^ 2 + ‖f.ofLp 1‖ ^ 2) * Real.cos_sq_add_sin_sq α

/-- Coordinate expansion of `axialRotSobolev`. -/
theorem axialRotSobolev_def (m : ℕ) (α : ℝ) (f : FilamentSobolev R m) :
    axialRotSobolev R m α f =
      ofFilamentCoords R m (Real.cos α • f.ofLp 0 - Real.sin α • f.ofLp 1)
        (Real.sin α • f.ofLp 0 + Real.cos α • f.ofLp 1) (f.ofLp 2) := by rfl

@[simp, grind =] theorem ofLp_axialRotSobolev_two (m : ℕ) (α : ℝ) (f : FilamentSobolev R m) :
    (axialRotSobolev R m α f).ofLp 2 = f.ofLp 2 := by rfl

@[simp] theorem axialRotSobolev_zero (m : ℕ) :
    axialRotSobolev R m 0 = LinearIsometryEquiv.refl ℝ (FilamentSobolev R m) := by
  ext f : 1; refine filamentSobolev_ext_three ?_ ?_ rfl <;> simp [axialRotSobolev_def]

/-- Group action law for `axialRotSobolev`. -/
theorem axialRotSobolev_add (m : ℕ) (α β : ℝ) (f : FilamentSobolev R m) :
    axialRotSobolev R m (α + β) f = axialRotSobolev R m α (axialRotSobolev R m β f) :=
  axialRotFun_add R m α β f

@[simp] theorem axialRotSobolev_symm (m : ℕ) (α : ℝ) :
    (axialRotSobolev R m α).symm = axialRotSobolev R m (-α) := by ext f : 1; rfl

@[simp] theorem filamentEval_axialRotSobolev {m : ℕ} (hm : 1 ≤ m) (α : ℝ)
    (f : FilamentSobolev R m) (s : AddCircle (filamentPeriod R)) :
    filamentEval R hm (axialRotSobolev R m α f) s = axialRot α (filamentEval R hm f s) := by
  ext i; fin_cases i <;> simp [axialRotSobolev_def, axialRot_apply_zero, axialRot_apply_one]

@[simp] theorem axialRotSobolev_filamentConst (m : ℕ) (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    axialRotSobolev R m α (filamentConst R m v) = filamentConst R m (axialRot α v) :=
  filamentSobolev_ext_three
    (by simp [axialRotSobolev_def, axialRot_apply_zero, ← map_smul, ← map_sub])
    (by simp [axialRotSobolev_def, axialRot_apply_one, ← map_smul, ← map_add]) (by simp)

@[simp] theorem filamentDeriv_axialRotSobolev (m : ℕ) (α : ℝ) (f : FilamentSobolev R (m + 1)) :
    filamentDeriv R (axialRotSobolev R (m + 1) α f) = axialRotSobolev R m α (filamentDeriv R f) :=
  filamentSobolev_ext_three (by simp [axialRotSobolev_def, map_sub, map_smul])
    (by simp [axialRotSobolev_def, map_add, map_smul]) rfl

/-- Commutation of `filamentDeriv2` and `axialRotSobolev`. -/
theorem filamentDeriv2_axialRotSobolev (m : ℕ) (α : ℝ) (f : FilamentSobolev R (m + 2)) :
    filamentDeriv2 R (axialRotSobolev R (m + 2) α f) =
      axialRotSobolev R m α (filamentDeriv2 R f) := by simp

/-- Commutation of circle translation `filamentShift` and axial rotation `axialRotSobolev`. -/
theorem filamentShift_axialRotSobolev (m : ℕ) (θ : AddCircle (filamentPeriod R)) (α : ℝ)
    (f : FilamentSobolev R m) :
    filamentShift R m θ (axialRotSobolev R m α f) =
      axialRotSobolev R m α (filamentShift R m θ f) :=
  filamentSobolev_ext_three (by simp [axialRotSobolev_def, map_sub, map_smul])
    (by simp [axialRotSobolev_def, map_add, map_smul]) rfl

/-- Equivariance of `filamentCrossConstLeft R m basisVec3` under `axialRotSobolev`. -/
theorem axialRotSobolev_filamentCrossConstLeft_basisVec3 (m : ℕ) (α : ℝ)
    (f : FilamentSobolev R m) :
    axialRotSobolev R m α (filamentCrossConstLeft R m basisVec3 f) =
      filamentCrossConstLeft R m basisVec3 (axialRotSobolev R m α f) := by
  refine filamentSobolev_ext_three ?_ ?_ ?_ <;> simp [axialRotSobolev_def, smul_neg] <;> abel

/-- Time-derivative rule for `τ ↦ axialRotSobolev R m (Ω * τ) (g τ)` along a differentiable
curve `g : ℝ → FilamentSobolev R m`. -/
theorem hasDerivAt_axialRotSobolev_line (m : ℕ) (Ω t : ℝ)
    {g : ℝ → FilamentSobolev R m} {g' : FilamentSobolev R m} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun τ ↦ axialRotSobolev R m (Ω * τ) (g τ))
      (Ω • filamentCrossConstLeft R m basisVec3 (axialRotSobolev R m (Ω * t) (g t)) +
        axialRotSobolev R m (Ω * t) g') t := by
  have hα : HasDerivAt (fun τ : ℝ ↦ Ω * τ) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  have hcos := (Real.hasDerivAt_cos (Ω * t)).comp t hα
  have hsin := (Real.hasDerivAt_sin (Ω * t)).comp t hα
  have hg0 := hasDerivAt_ofLp hg 0
  have hg1 := hasDerivAt_ofLp hg 1
  have hg2 := hasDerivAt_ofLp hg 2
  refine hasDerivAt_filamentSobolev fun i ↦ ?_
  fin_cases i
  · refine ((hcos.smul hg0).sub (hsin.smul hg1)).congr_deriv ?_
    simp only [Function.comp_apply, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply,
      ofLp_filamentCrossConstLeft, axialRotSobolev_def, ofLp_ofFilamentCoords,
      Matrix.cons_val_zero, Matrix.cons_val_one, basisVec3_apply, Fin.reduceEq, ↓reduceIte,
      zero_smul, one_smul, zero_sub, neg_mul, neg_smul, smul_neg, smul_add, mul_smul]
    rw [smul_comm (Real.sin (Ω * t)) Ω, smul_comm (Real.cos (Ω * t)) Ω]
    abel
  · refine ((hsin.smul hg0).add (hcos.smul hg1)).congr_deriv ?_
    simp only [Function.comp_apply, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
      ofLp_filamentCrossConstLeft, axialRotSobolev_def, ofLp_ofFilamentCoords,
      Matrix.cons_val_zero, Matrix.cons_val_one, basisVec3_apply, Fin.reduceEq, ↓reduceIte,
      zero_smul, one_smul, sub_zero, neg_mul, neg_smul, smul_sub, mul_smul]
    rw [smul_comm (Real.cos (Ω * t)) Ω, smul_comm (Real.sin (Ω * t)) Ω]
    abel
  · exact hg2.congr_deriv (by simp)

/-- Continuous bilinear Sobolev cross product on `FilamentSobolev R m` for `1 ≤ m`. -/
def filamentCross {m : ℕ} (hm : 1 ≤ m) :
    FilamentSobolev R m →L[ℝ] FilamentSobolev R m →L[ℝ] FilamentSobolev R m :=
  let M := Sobolev.mulCLM (filamentPeriod R) hm
  let p := filamentCoordCLM R m
  mkFilamentBilin3 R m (M.bilinearComp (p 1) (p 2) - M.bilinearComp (p 2) (p 1))
    (M.bilinearComp (p 2) (p 0) - M.bilinearComp (p 0) (p 2))
    (M.bilinearComp (p 0) (p 1) - M.bilinearComp (p 1) (p 0))

/-- Coordinate expansion of `filamentCross`. -/
theorem filamentCross_def {m : ℕ} (hm : 1 ≤ m) (f g : FilamentSobolev R m) :
    filamentCross R hm f g =
      ofFilamentCoords R m
        (Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 1) (g.ofLp 2) -
          Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 2) (g.ofLp 1))
        (Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 2) (g.ofLp 0) -
          Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 0) (g.ofLp 2))
        (Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 0) (g.ofLp 1) -
          Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 1) (g.ofLp 0)) := by rfl

@[simp, grind =] theorem ofLp_filamentCross {m : ℕ} (hm : 1 ≤ m)
    (f g : FilamentSobolev R m) (i : Fin 3) :
    (filamentCross R hm f g).ofLp i =
      ![Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 1) (g.ofLp 2) -
          Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 2) (g.ofLp 1),
        Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 2) (g.ofLp 0) -
          Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 0) (g.ofLp 2),
        Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 0) (g.ofLp 1) -
          Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 1) (g.ofLp 0)] i := by rfl

@[simp] theorem filamentEval_filamentCross {m : ℕ} (hm : 1 ≤ m) (f g : FilamentSobolev R m)
    (s : AddCircle (filamentPeriod R)) :
    filamentEval R hm (filamentCross R hm f g) s =
      euclidCross (filamentEval R hm f s) (filamentEval R hm g s) := by ext i; fin_cases i <;> simp

/-- $SO(3)$ equivariance of `filamentCross` under `axialRotSobolev`. -/
theorem axialRotSobolev_filamentCross {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (f g : FilamentSobolev R m) :
    axialRotSobolev R m α (filamentCross R hm f g) =
      filamentCross R hm (axialRotSobolev R m α f) (axialRotSobolev R m α g) := by
  apply filamentEval_injective R hm; ext s i; simp [axialRot_euclidCross]

/-- Continuous bilinear cross product `H¹(𝕋)³ × L²(𝕋)³ → L²(𝕋)³` governing the right-hand side
$\bm{x}_s \times \bm{x}_{ss}$ of the Localized Induction Equation on $H^2(\mathbb{T})^3$. -/
def filamentCrossL2 : FilamentSobolev R 1 →L[ℝ] FilamentSobolev R 0 →L[ℝ] FilamentSobolev R 0 :=
  let M := Sobolev.mulL2CLM (filamentPeriod R)
  let p := filamentCoordCLM R 1
  let q := filamentCoordCLM R 0
  mkFilamentBilin3 R 0 (M.bilinearComp (p 1) (q 2) - M.bilinearComp (p 2) (q 1))
    (M.bilinearComp (p 2) (q 0) - M.bilinearComp (p 0) (q 2))
    (M.bilinearComp (p 0) (q 1) - M.bilinearComp (p 1) (q 0))

/-- Coordinate expansion of `filamentCrossL2`. -/
theorem filamentCrossL2_def (f : FilamentSobolev R 1) (g : FilamentSobolev R 0) :
    filamentCrossL2 R f g =
      ofFilamentCoords R 0
        (Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 1) (g.ofLp 2) -
          Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 2) (g.ofLp 1))
        (Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 2) (g.ofLp 0) -
          Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 0) (g.ofLp 2))
        (Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 0) (g.ofLp 1) -
          Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 1) (g.ofLp 0)) := by rfl

@[simp, grind =] theorem ofLp_filamentCrossL2 (f : FilamentSobolev R 1) (g : FilamentSobolev R 0)
    (i : Fin 3) :
    (filamentCrossL2 R f g).ofLp i =
      ![Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 1) (g.ofLp 2) -
          Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 2) (g.ofLp 1),
        Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 2) (g.ofLp 0) -
          Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 0) (g.ofLp 2),
        Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 0) (g.ofLp 1) -
          Sobolev.mulL2CLM (filamentPeriod R) (f.ofLp 1) (g.ofLp 0)] i := by rfl

/-- Compatibility of `filamentCrossL2` with `filamentCross` along `filamentInclusion`. -/
theorem filamentCrossL2_filamentInclusion_right (f g : FilamentSobolev R 1) :
    filamentCrossL2 R f (filamentInclusion (Nat.zero_le 1) g) =
      filamentInclusion (Nat.zero_le 1) (filamentCross R le_rfl f g) := by
  refine filamentSobolev_ext_three ?_ ?_ ?_ <;> simp [Sobolev.mulL2CLM_inclusion_right, map_sub]

/-- Equivariance of `filamentCrossL2` under circle translations `filamentShift`. -/
theorem filamentShift_filamentCrossL2 (θ : AddCircle (filamentPeriod R))
    (f : FilamentSobolev R 1) (g : FilamentSobolev R 0) :
    filamentShift R 0 θ (filamentCrossL2 R f g) =
      filamentCrossL2 R (filamentShift R 1 θ f) (filamentShift R 0 θ g) := by
  refine filamentSobolev_ext_three ?_ ?_ ?_ <;> simp [Sobolev.shift_mulL2CLM, map_sub]

/-- Continuous bilinear scalar action `Sobolev L m →L[ℝ] FilamentSobolev R m →L[ℝ]
FilamentSobolev R m` for `1 ≤ m`. -/
def filamentSMul {m : ℕ} (hm : 1 ≤ m) :
    Sobolev (filamentPeriod R) m →L[ℝ] FilamentSobolev R m →L[ℝ] FilamentSobolev R m :=
  let M := Sobolev.mulCLM (filamentPeriod R) hm
  let I := ContinuousLinearMap.id ℝ (Sobolev (filamentPeriod R) m)
  mkFilamentBilin3 R m (M.bilinearComp I (filamentCoordCLM R m 0))
    (M.bilinearComp I (filamentCoordCLM R m 1)) (M.bilinearComp I (filamentCoordCLM R m 2))

/-- Coordinatewise unfolding of `filamentSMul`. -/
theorem filamentSMul_def {m : ℕ} (hm : 1 ≤ m) (u : Sobolev (filamentPeriod R) m)
    (f : FilamentSobolev R m) :
    filamentSMul R hm u f =
      ofFilamentCoords R m (Sobolev.mulCLM (filamentPeriod R) hm u (f.ofLp 0))
        (Sobolev.mulCLM (filamentPeriod R) hm u (f.ofLp 1))
        (Sobolev.mulCLM (filamentPeriod R) hm u (f.ofLp 2)) := by rfl

@[simp, grind =] theorem ofLp_filamentSMul {m : ℕ} (hm : 1 ≤ m) (u : Sobolev (filamentPeriod R) m)
    (f : FilamentSobolev R m) (i : Fin 3) :
    (filamentSMul R hm u f).ofLp i = Sobolev.mulCLM (filamentPeriod R) hm u (f.ofLp i) := by
  fin_cases i <;> rfl

@[simp] theorem filamentEval_filamentSMul {m : ℕ} (hm : 1 ≤ m) (u : Sobolev (filamentPeriod R) m)
    (f : FilamentSobolev R m) (s : AddCircle (filamentPeriod R)) :
    filamentEval R hm (filamentSMul R hm u f) s =
      Sobolev.toContinuousMap (filamentPeriod R) hm u s • filamentEval R hm f s := by ext i; simp

/-- Leibniz product rule for `filamentDeriv` applied to `filamentSMul`. -/
theorem filamentDeriv_filamentSMul {m : ℕ} (hm : 1 ≤ m) (u : Sobolev (filamentPeriod R) (m + 1))
    (f : FilamentSobolev R (m + 1)) :
    filamentDeriv R (filamentSMul R (by omega) u f) =
      filamentSMul R hm (Sobolev.derivCLM (filamentPeriod R) u)
          (filamentInclusion (Nat.le_succ m) f) +
        filamentSMul R hm (Sobolev.inclusion (Nat.le_succ m) u) (filamentDeriv R f) :=
  filamentSobolev_ext fun _ ↦ by simp [Sobolev.derivCLM_mulCLM (filamentPeriod R) hm]

/-- Continuous bilinear Euclidean dot product on `FilamentSobolev R m` valued in
`Sobolev (filamentPeriod R) m` for `1 ≤ m`. -/
def filamentDot {m : ℕ} (hm : 1 ≤ m) :
    FilamentSobolev R m →L[ℝ] FilamentSobolev R m →L[ℝ] Sobolev (filamentPeriod R) m :=
  let M := Sobolev.mulCLM (filamentPeriod R) hm
  let p := filamentCoordCLM R m
  M.bilinearComp (p 0) (p 0) + M.bilinearComp (p 1) (p 1) + M.bilinearComp (p 2) (p 2)

/-- Coordinate expansion of `filamentDot`. -/
theorem filamentDot_def {m : ℕ} (hm : 1 ≤ m) (f g : FilamentSobolev R m) :
    filamentDot R hm f g =
      Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 0) (g.ofLp 0) +
        Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 1) (g.ofLp 1) +
        Sobolev.mulCLM (filamentPeriod R) hm (f.ofLp 2) (g.ofLp 2) := by rfl

@[simp] theorem toContinuousMap_filamentDot {m : ℕ} (hm : 1 ≤ m) (f g : FilamentSobolev R m)
    (s : AddCircle (filamentPeriod R)) :
    Sobolev.toContinuousMap (filamentPeriod R) hm (filamentDot R hm f g) s =
      ⟪filamentEval R hm f s, filamentEval R hm g s⟫_ℝ := by
  rw [filamentDot_def, inner_eq_sum_coords]; simp

/-- Leibniz product rule for `derivCLM` applied to `filamentDot`. -/
theorem derivCLM_filamentDot {m : ℕ} (hm : 1 ≤ m) (f g : FilamentSobolev R (m + 1)) :
    Sobolev.derivCLM (filamentPeriod R) (filamentDot R (by omega) f g) =
      filamentDot R hm (filamentDeriv R f) (filamentInclusion (Nat.le_succ m) g) +
        filamentDot R hm (filamentInclusion (Nat.le_succ m) f) (filamentDeriv R g) := by
  simp only [filamentDot_def, map_add, Sobolev.derivCLM_mulCLM (filamentPeriod R) hm,
    ofLp_filamentDeriv, ofLp_filamentInclusion]
  abel
end CalculusAndSymmetries

section InclusionComm
variable {R : ℝ} [Fact (0 < R)]

@[simp] theorem filamentInclusion_filamentDeriv {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (f : FilamentSobolev R (m₂ + 1)) :
    filamentInclusion h (filamentDeriv R f) =
      filamentDeriv R (filamentInclusion (Nat.add_le_add_right h 1) f) :=
  filamentSobolev_ext fun _ ↦ by simp

@[simp] theorem filamentInclusion_filamentConst {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (v : EuclideanSpace ℝ (Fin 3)) :
    filamentInclusion h (filamentConst R m₂ v) = filamentConst R m₁ v :=
  filamentSobolev_ext fun _ ↦ by simp

@[simp] theorem filamentInclusion_filamentShift {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (θ : AddCircle (filamentPeriod R)) (f : FilamentSobolev R m₂) :
    filamentInclusion h (filamentShift R m₂ θ f) = filamentShift R m₁ θ (filamentInclusion h f) :=
  filamentSobolev_ext fun _ ↦ by simp

@[simp] theorem filamentInclusion_filamentCrossConstLeft {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (v : EuclideanSpace ℝ (Fin 3)) (f : FilamentSobolev R m₂) :
    filamentInclusion h (filamentCrossConstLeft R m₂ v f) =
      filamentCrossConstLeft R m₁ v (filamentInclusion h f) :=
  filamentSobolev_ext_three (by simp [map_sub, map_smul]) (by simp [map_sub, map_smul])
    (by simp [map_sub, map_smul])

@[simp] theorem filamentInclusion_axialRotSobolev {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (α : ℝ)
    (f : FilamentSobolev R m₂) :
    filamentInclusion h (axialRotSobolev R m₂ α f) =
      axialRotSobolev R m₁ α (filamentInclusion h f) :=
  filamentSobolev_ext_three (by simp [axialRotSobolev_def, map_sub, map_smul])
    (by simp [axialRotSobolev_def, map_add, map_smul]) rfl

@[simp] theorem filamentInclusion_filamentSMul {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂)
    (u : Sobolev (filamentPeriod R) m₂) (f : FilamentSobolev R m₂) :
    filamentInclusion h (filamentSMul R (hm₁.trans h) u f) =
      filamentSMul R hm₁ (Sobolev.inclusion h u) (filamentInclusion h f) :=
  filamentSobolev_ext fun i ↦ by
    simpa using Sobolev.inclusion_mulCLM (filamentPeriod R) hm₁ h u (f.ofLp i)

@[simp] theorem inclusion_filamentDot {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂)
    (f g : FilamentSobolev R m₂) :
    Sobolev.inclusion h (filamentDot R (hm₁.trans h) f g) =
      filamentDot R hm₁ (filamentInclusion h f) (filamentInclusion h g) := by
  apply Sobolev.toContinuousMap_injective (filamentPeriod R) hm₁; ext s; simp
end InclusionComm

/-- $SO(3)$ equivariance of `filamentCrossL2` under `axialRotSobolev`. -/
theorem axialRotSobolev_filamentCrossL2 (R : ℝ) [Fact (0 < R)] (α : ℝ)
    (f : FilamentSobolev R 1) (g : FilamentSobolev R 0) :
    axialRotSobolev R 0 α (filamentCrossL2 R f g) =
      filamentCrossL2 R (axialRotSobolev R 1 α f) (axialRotSobolev R 0 α g) := by
  let L₁ : FilamentSobolev R 0 →L[ℝ] FilamentSobolev R 0 :=
    (axialRotSobolev R 0 α).toContinuousLinearEquiv.toContinuousLinearMap.comp (filamentCrossL2 R f)
  let L₂ : FilamentSobolev R 0 →L[ℝ] FilamentSobolev R 0 :=
    (filamentCrossL2 R (axialRotSobolev R 1 α f)).comp
      (axialRotSobolev R 0 α).toContinuousLinearEquiv.toContinuousLinearMap
  have hagree : ∀ w : FilamentSobolev R 1,
      L₁ (filamentInclusion (Nat.zero_le 1) w) = L₂ (filamentInclusion (Nat.zero_le 1) w) :=
    fun w ↦ by
      change axialRotSobolev R 0 α (filamentCrossL2 R f (filamentInclusion (Nat.zero_le 1) w)) =
        filamentCrossL2 R (axialRotSobolev R 1 α f)
          (axialRotSobolev R 0 α (filamentInclusion (Nat.zero_le 1) w))
      rw [filamentCrossL2_filamentInclusion_right, ← filamentInclusion_axialRotSobolev,
        axialRotSobolev_filamentCross, ← filamentCrossL2_filamentInclusion_right,
        filamentInclusion_axialRotSobolev]
  exact congrFun ((denseRange_filamentInclusion (R := R) (Nat.zero_le 1)).equalizer
    L₁.continuous L₂.continuous (funext hagree)) g

/-! ### 3. Circular Filament, Frenet–Serret Sobolev Frame, LIE, Orbit Manifold, and Screw Motions -/

/-- The stationary circular filament profile $\bm{x}_0^R \in H^m(\mathbb{T})^3$ of radius $R$. -/
def circleProfile (R : ℝ) (m : ℕ) : FilamentSobolev R m :=
  ofFilamentCoords R m (R • Sobolev.cosMode (filamentPeriod R) m 1)
    (R • Sobolev.sinMode (filamentPeriod R) m 1) 0

/-- The Sobolev Frenet unit tangent field $\bm{t} = \bm{x}_{0s}^R \in H^m(\mathbb{T})^3$. -/
def frenetTangent (R : ℝ) (m : ℕ) : FilamentSobolev R m :=
  ofFilamentCoords R m (-Sobolev.sinMode (filamentPeriod R) m 1)
    (Sobolev.cosMode (filamentPeriod R) m 1) 0

/-- The Sobolev Frenet inward unit normal field $\bm{n} = -\frac{1}{R}\bm{x}_0^R \in
H^m(\mathbb{T})^3$. -/
def frenetNormal (R : ℝ) (m : ℕ) : FilamentSobolev R m :=
  ofFilamentCoords R m (-Sobolev.cosMode (filamentPeriod R) m 1)
    (-Sobolev.sinMode (filamentPeriod R) m 1) 0

/-- Definitional unfolding of `circleProfile`. -/
theorem circleProfile_def (R : ℝ) (m : ℕ) :
    circleProfile R m = ofFilamentCoords R m (R • Sobolev.cosMode (filamentPeriod R) m 1)
      (R • Sobolev.sinMode (filamentPeriod R) m 1) 0 := by rfl

/-- Definitional unfolding of `frenetTangent`. -/
theorem frenetTangent_def (R : ℝ) (m : ℕ) :
    frenetTangent R m = ofFilamentCoords R m (-Sobolev.sinMode (filamentPeriod R) m 1)
      (Sobolev.cosMode (filamentPeriod R) m 1) 0 := by rfl

/-- Definitional unfolding of `frenetNormal`. -/
theorem frenetNormal_def (R : ℝ) (m : ℕ) :
    frenetNormal R m = ofFilamentCoords R m (-Sobolev.cosMode (filamentPeriod R) m 1)
      (-Sobolev.sinMode (filamentPeriod R) m 1) 0 := by rfl

/-- The constant Sobolev Frenet unit binormal field $\bm{b} = \bm{e}_3 \in H^m(\mathbb{T})^3$. -/
def frenetBinormalSobolev (R : ℝ) [Fact (0 < R)] (m : ℕ) : FilamentSobolev R m :=
  filamentConst R m frenetBinormal

section FrameInclusion
variable {R : ℝ} [Fact (0 < R)]

@[simp] theorem filamentInclusion_circleProfile {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    filamentInclusion h (circleProfile R m₂) = circleProfile R m₁ := by
  refine filamentSobolev_ext_three ?_ ?_ ?_ <;> simp [circleProfile]

@[simp] theorem filamentInclusion_frenetTangent {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    filamentInclusion h (frenetTangent R m₂) = frenetTangent R m₁ := by
  refine filamentSobolev_ext_three ?_ ?_ ?_ <;> simp [frenetTangent]

@[simp] theorem filamentInclusion_frenetNormal {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    filamentInclusion h (frenetNormal R m₂) = frenetNormal R m₁ := by
  refine filamentSobolev_ext_three ?_ ?_ ?_ <;> simp [frenetNormal]

@[simp] theorem filamentInclusion_frenetBinormalSobolev {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    filamentInclusion h (frenetBinormalSobolev R m₂) = frenetBinormalSobolev R m₁ := by
  simp [frenetBinormalSobolev]
end FrameInclusion

section FilamentAndScrew
variable (R : ℝ) [Fact (0 < R)]

/-- Definitional unfolding of `frenetBinormalSobolev`. -/
theorem frenetBinormalSobolev_def (m : ℕ) :
    frenetBinormalSobolev R m = filamentConst R m frenetBinormal := by rfl

/-- Pointwise evaluation of `circleProfile R m` at `(s : ℝ)` recovers `circleProfileCurve R s`. -/
@[simp] theorem filamentEval_circleProfile {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    filamentEval R hm (circleProfile R m) (s : AddCircle (filamentPeriod R)) =
      circleProfileCurve R s := by
  ext i; fin_cases i <;> simp [circleProfile_def, Sobolev.toContinuousMap_cosMode_apply,
    Sobolev.toContinuousMap_sinMode_apply, two_pi_mul_div_filamentPeriod]

/-- Pointwise evaluation of `frenetTangent R m` at `(s : ℝ)` recovers `frenetTangentCurve R s`. -/
@[simp] theorem filamentEval_frenetTangent {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    filamentEval R hm (frenetTangent R m) (s : AddCircle (filamentPeriod R)) =
      frenetTangentCurve R s := by
  ext i; fin_cases i <;> simp [frenetTangent_def, Sobolev.toContinuousMap_cosMode_apply,
    Sobolev.toContinuousMap_sinMode_apply, two_pi_mul_div_filamentPeriod]

/-- Pointwise evaluation of `frenetNormal R m` at `(s : ℝ)` recovers `frenetNormalCurve R s`. -/
@[simp] theorem filamentEval_frenetNormal {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    filamentEval R hm (frenetNormal R m) (s : AddCircle (filamentPeriod R)) =
      frenetNormalCurve R s := by
  ext i; fin_cases i <;> simp [frenetNormal_def, Sobolev.toContinuousMap_cosMode_apply,
    Sobolev.toContinuousMap_sinMode_apply, two_pi_mul_div_filamentPeriod]

/-- Pointwise evaluation of `frenetBinormalSobolev R m` equals `frenetBinormal`. -/
@[simp] theorem filamentEval_frenetBinormalSobolev {m : ℕ} (hm : 1 ≤ m)
    (s : AddCircle (filamentPeriod R)) :
    filamentEval R hm (frenetBinormalSobolev R m) s = frenetBinormal := by
  simp [frenetBinormalSobolev_def]

/-- Sobolev derivative of `circleProfile`: $\bm{x}_{0s}^R = \bm{t}$. -/
@[simp] theorem filamentDeriv_circleProfile (m : ℕ) :
    filamentDeriv R (circleProfile R (m + 1)) = frenetTangent R m := by
  have hR0 : R ≠ 0 := (Fact.out : 0 < R).ne'
  refine filamentSobolev_ext_three ?_ ?_ (by simp [circleProfile_def, frenetTangent_def]) <;>
    simp [circleProfile_def, frenetTangent_def, two_pi_div_filamentPeriod, smul_smul, hR0]

/-- First Sobolev Frenet–Serret formula: $\bm{t}_s = \frac{1}{R}\bm{n}$. -/
@[simp] theorem filamentDeriv_frenetTangent (m : ℕ) :
    filamentDeriv R (frenetTangent R (m + 1)) = (1 / R) • frenetNormal R m := by
  refine filamentSobolev_ext_three ?_ ?_ (by simp [frenetTangent_def, frenetNormal_def]) <;>
    simp [frenetTangent_def, frenetNormal_def, two_pi_div_filamentPeriod]

/-- Second Sobolev Frenet–Serret formula: $\bm{n}_s = -\frac{1}{R}\bm{t}$. -/
@[simp] theorem filamentDeriv_frenetNormal (m : ℕ) :
    filamentDeriv R (frenetNormal R (m + 1)) = -(1 / R) • frenetTangent R m := by
  refine filamentSobolev_ext_three ?_ ?_ (by simp [frenetTangent_def, frenetNormal_def]) <;>
    simp [frenetTangent_def, frenetNormal_def, two_pi_div_filamentPeriod]

@[simp] theorem filamentDeriv_frenetBinormalSobolev (m : ℕ) :
    filamentDeriv R (frenetBinormalSobolev R (m + 1)) = 0 :=
  filamentDeriv_filamentConst R m frenetBinormal

/-- Axial rotation of `circleProfile` equals circle translation by `R * α`. -/
theorem axialRotSobolev_circleProfile (m : ℕ) (α : ℝ) :
    axialRotSobolev R m α (circleProfile R m) =
      filamentShift R m (R * α : ℝ) (circleProfile R m) := by
  have hsucc : axialRotSobolev R (m + 1) α (circleProfile R (m + 1)) =
      filamentShift R (m + 1) (R * α : ℝ) (circleProfile R (m + 1)) := by
    apply filamentEval_injective R (Nat.le_add_left 1 m); ext x i
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [filamentEval_axialRotSobolev, filamentEval_circleProfile, filamentEval_filamentShift,
      ← QuotientAddGroup.mk_add, filamentEval_circleProfile,
      axialRot_circleProfileCurve (Fact.out : 0 < R).ne']
  simpa using congrArg (filamentInclusion (Nat.le_succ m)) hsucc

/-- Circle translation of `circleProfile` by `(a : ℝ)` equals axial rotation by `a / R`. -/
theorem filamentShift_circleProfile (m : ℕ) (a : ℝ) :
    filamentShift R m (a : ℝ) (circleProfile R m) =
      axialRotSobolev R m (a / R) (circleProfile R m) := by
  rw [axialRotSobolev_circleProfile, mul_div_cancel₀ _ (Fact.out : 0 < R).ne']

/-- The uniformly translating circular vortex filament $\bm{x}^R(t) = \bm{x}_0^R + \frac{t}{R}
\bm{e}_3$ in $H^2(\mathbb{T})^3$. -/
def circularFilament (t : ℝ) : FilamentSobolev R 2 :=
  circleProfile R 2 + filamentConst R 2 ((t / R) • basisVec3)

/-- Definitional unfolding of `circularFilament`. -/
theorem circularFilament_def (t : ℝ) :
    circularFilament R t = circleProfile R 2 + filamentConst R 2 ((t / R) • basisVec3) := by rfl

/-- Pointwise evaluation of `circularFilament R t` at `(s : ℝ)`. -/
theorem filamentEval_circularFilament {hm : 1 ≤ 2} (t s : ℝ) :
    filamentEval R hm (circularFilament R t) (s : AddCircle (filamentPeriod R)) =
      circleProfileCurve R s + (t / R) • basisVec3 := by simp [circularFilament_def]

/-- Classical $H^2(\mathbb{T})^3$-valued solution predicate for the Localized Induction Equation
$\bm{x}_t = \bm{x}_s \times \bm{x}_{ss}$ on $(0, \infty)$, differentiated in $L^2(\mathbb{T})^3$.
-/
def IsLIESolution (x : ℝ → FilamentSobolev R 2) : Prop :=
  ∀ t > (0 : ℝ), HasDerivAt (fun τ ↦ filamentInclusion (Nat.zero_le 2) (x τ))
    (filamentCrossL2 R (filamentDeriv R (x t)) (filamentDeriv2 R (x t))) t

/-- Definitional unfolding of `IsLIESolution`. -/
theorem isLIESolution_def (x : ℝ → FilamentSobolev R 2) :
    IsLIESolution R x ↔ ∀ t > (0 : ℝ), HasDerivAt (fun τ ↦ filamentInclusion (Nat.zero_le 2) (x τ))
      (filamentCrossL2 R (filamentDeriv R (x t)) (filamentDeriv2 R (x t))) t := by rfl

/-- The circular filament `circularFilament R` solves the Localized Induction Equation on
$(0, \infty)$. -/
theorem isLIESolution_circularFilament : IsLIESolution R (circularFilament R) := by
  intro t _
  have hvec : HasDerivAt (fun τ : ℝ ↦ (τ / R) • basisVec3) ((1 / R) • basisVec3) t :=
    ((hasDerivAt_id t).div_const R).smul_const basisVec3
  have hconst := ((filamentConst R 0).hasFDerivAt.comp_hasDerivAt t hvec).const_add
    (circleProfile R 0)
  refine (hconst.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · simp [circularFilament_def]
  · have hcross1 : filamentCross R le_rfl (frenetTangent R 1) ((1 / R) • frenetNormal R 1) =
        filamentConst R 1 ((1 / R) • basisVec3) := by
      apply filamentEval_injective R le_rfl; ext x i
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      rw [filamentEval_filamentCross, map_smul, ContinuousMap.smul_apply,
        filamentEval_frenetTangent, filamentEval_frenetNormal,
        euclidCross_frenetTangent_smul_frenetNormal, filamentEval_filamentConst]
    have hx2 : filamentDeriv2 R (circularFilament R t) =
        filamentInclusion (Nat.zero_le 1) ((1 / R) • frenetNormal R 1) := by
      simp [circularFilament_def, map_smul]
    rw [show filamentDeriv R (circularFilament R t) = frenetTangent R 1 by
      simp [circularFilament_def], hx2, filamentCrossL2_filamentInclusion_right, hcross1,
      filamentInclusion_filamentConst]

/-- The symmetry orbit manifold $\Sigma = \{Q_z^\alpha \bm{x}_0^R + \tau \mid \alpha \in
\mathbb{R},\, \tau \in \mathbb{R}^3\} \subset H^2(\mathbb{T})^3$. -/
def orbitManifold : Set (FilamentSobolev R 2) :=
  {z | ∃ (α : ℝ) (τ : EuclideanSpace ℝ (Fin 3)),
    z = axialRotSobolev R 2 α (circleProfile R 2) + filamentConst R 2 τ}

/-- Definitional unfolding of `orbitManifold`. -/
theorem orbitManifold_def :
    orbitManifold R = {z | ∃ (α : ℝ) (τ : EuclideanSpace ℝ (Fin 3)),
      z = axialRotSobolev R 2 α (circleProfile R 2) + filamentConst R 2 τ} := by rfl

@[simp, grind =] theorem mem_orbitManifold_iff (z : FilamentSobolev R 2) :
    z ∈ orbitManifold R ↔ ∃ (α : ℝ) (τ : EuclideanSpace ℝ (Fin 3)),
      z = axialRotSobolev R 2 α (circleProfile R 2) + filamentConst R 2 τ := by rfl

/-- The reference circular profile `circleProfile R 2` belongs to `orbitManifold R`. -/
theorem circleProfile_mem_orbitManifold : circleProfile R 2 ∈ orbitManifold R := ⟨0, 0, by simp⟩

/-- `orbitManifold R` is nonempty. -/
theorem orbitManifold_nonempty : (orbitManifold R).Nonempty :=
  ⟨circleProfile R 2, circleProfile_mem_orbitManifold R⟩

private theorem image_axialRotSobolev_orbitManifold (β : ℝ) :
    axialRotSobolev R 2 β '' orbitManifold R = orbitManifold R := by
  ext z; constructor
  · rintro ⟨w, ⟨α, τ, rfl⟩, rfl⟩
    exact ⟨β + α, axialRot β τ, by simp [axialRotSobolev_add, map_add]⟩
  · rintro ⟨α, τ, rfl⟩
    refine ⟨axialRotSobolev R 2 (-β + α) (circleProfile R 2) +
      filamentConst R 2 (axialRot (-β) τ), ⟨-β + α, axialRot (-β) τ, rfl⟩, ?_⟩
    simp [map_add, ← axialRotSobolev_add, ← axialRot_add]

private theorem image_add_filamentConst_orbitManifold (σ : EuclideanSpace ℝ (Fin 3)) :
    (fun w ↦ w + filamentConst R 2 σ) '' orbitManifold R = orbitManifold R := by
  ext z; constructor
  · rintro ⟨w, ⟨α, τ, rfl⟩, rfl⟩; exact ⟨α, τ + σ, by simp [map_add, add_assoc]⟩
  · rintro ⟨α, τ, rfl⟩; exact ⟨_, ⟨α, τ - σ, rfl⟩, by simp [map_sub, add_assoc]⟩

private theorem image_filamentShift_orbitManifold (θ : AddCircle (filamentPeriod R)) :
    filamentShift R 2 θ '' orbitManifold R = orbitManifold R := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective θ
  ext z; constructor
  · rintro ⟨w, ⟨α, τ, rfl⟩, rfl⟩
    exact ⟨α + a / R, τ, by rw [map_add, filamentShift_axialRotSobolev, filamentShift_circleProfile,
      ← axialRotSobolev_add, filamentShift_filamentConst]⟩
  · rintro ⟨α, τ, rfl⟩
    refine ⟨_, ⟨α - a / R, τ, rfl⟩, ?_⟩
    rw [map_add, filamentShift_axialRotSobolev, filamentShift_circleProfile,
      ← axialRotSobolev_add, sub_add_cancel, filamentShift_filamentConst]

/-- The $H^2(\mathbb{T})^3$-distance $\mathrm{dist}(f, \Sigma)$ from `f : FilamentSobolev R 2`
to the circular symmetry orbit manifold `orbitManifold R`. -/
def distToOrbit (f : FilamentSobolev R 2) : ℝ := Metric.infDist f (orbitManifold R)

/-- Definitional unfolding of `distToOrbit`. -/
theorem distToOrbit_def (f : FilamentSobolev R 2) :
    distToOrbit R f = Metric.infDist f (orbitManifold R) := by rfl

/-- Set-infimum characterization of `distToOrbit R f` over `orbitManifold R`. -/
theorem distToOrbit_eq_sInf (f : FilamentSobolev R 2) :
    distToOrbit R f = sInf ((fun z ↦ ‖f - z‖) '' orbitManifold R) := by
  rw [distToOrbit_def, ← (Metric.isGLB_infDist (orbitManifold_nonempty R)).csInf_eq
    ((orbitManifold_nonempty R).image _)]
  simp_rw [dist_eq_norm]

/-- Indexed-infimum formula `\label{def.dist}` for `distToOrbit R f` over `(α, τ) ∈ ℝ × ℝ³`. -/
theorem distToOrbit_eq_iInf (f : FilamentSobolev R 2) :
    distToOrbit R f = ⨅ (α : ℝ) (τ : EuclideanSpace ℝ (Fin 3)),
      ‖f - (axialRotSobolev R 2 α (circleProfile R 2) + filamentConst R 2 τ)‖ := by
  have hbdd1 (α : ℝ) : BddBelow (Set.range fun τ : EuclideanSpace ℝ (Fin 3) ↦
      ‖f - (axialRotSobolev R 2 α (circleProfile R 2) + filamentConst R 2 τ)‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hbdd0 : BddBelow (Set.range fun α : ℝ ↦ ⨅ τ : EuclideanSpace ℝ (Fin 3),
      ‖f - (axialRotSobolev R 2 α (circleProfile R 2) + filamentConst R 2 τ)‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact le_ciInf fun _ ↦ norm_nonneg _⟩
  refine le_antisymm (le_ciInf fun α ↦ le_ciInf fun τ ↦ ?_) ?_
  · rw [distToOrbit_def, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ⟨α, τ, rfl⟩
  · rw [distToOrbit_def, Metric.le_infDist (orbitManifold_nonempty R)]
    rintro z ⟨α, τ, rfl⟩; rw [dist_eq_norm]
    exact (ciInf_le hbdd0 α).trans (ciInf_le (hbdd1 α) τ)

/-- Nonnegativity of `distToOrbit R f`. -/
theorem distToOrbit_nonneg (f : FilamentSobolev R 2) : 0 ≤ distToOrbit R f := Metric.infDist_nonneg

/-- Upper bound comparing `distToOrbit R f` against `‖f - circleProfile R 2‖`. -/
theorem distToOrbit_le_norm_sub_circleProfile (f : FilamentSobolev R 2) :
    distToOrbit R f ≤ ‖f - circleProfile R 2‖ := by
  rw [distToOrbit_def, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (circleProfile_mem_orbitManifold R)

/-- Invariance of `distToOrbit` under axial rotations `axialRotSobolev`. -/
@[simp] theorem distToOrbit_axialRotSobolev (α : ℝ) (f : FilamentSobolev R 2) :
    distToOrbit R (axialRotSobolev R 2 α f) = distToOrbit R f := by
  conv_lhs => rw [distToOrbit_def, ← image_axialRotSobolev_orbitManifold R α]
  rw [Metric.infDist_image (axialRotSobolev R 2 α).isometry, ← distToOrbit_def]

/-- Invariance of `distToOrbit` under spatial translations `filamentConst`. -/
@[simp] theorem distToOrbit_add_filamentConst (f : FilamentSobolev R 2)
    (τ : EuclideanSpace ℝ (Fin 3)) :
    distToOrbit R (f + filamentConst R 2 τ) = distToOrbit R f := by
  have hiso : Isometry fun w : FilamentSobolev R 2 ↦ w + filamentConst R 2 τ :=
    fun x y ↦ by simp [edist_dist]
  conv_lhs => rw [distToOrbit_def, ← image_add_filamentConst_orbitManifold R τ]
  rw [Metric.infDist_image hiso, ← distToOrbit_def]

/-- Invariance of `distToOrbit` under circle reparametrizations `filamentShift`. -/
@[simp] theorem distToOrbit_filamentShift (θ : AddCircle (filamentPeriod R))
    (f : FilamentSobolev R 2) :
    distToOrbit R (filamentShift R 2 θ f) = distToOrbit R f := by
  conv_lhs => rw [distToOrbit_def, ← image_filamentShift_orbitManifold R θ]
  rw [Metric.infDist_image (filamentShift R 2 θ).isometry, ← distToOrbit_def]

/-- Pointwise arc-length (unit-speed) condition $|\bm{y}_s(s)| = 1$ on $\mathbb{T}$ for a profile
`y : FilamentSobolev R 4`. -/
def IsUnitSpeedProfile (y : FilamentSobolev R 4) : Prop :=
  ∀ s : AddCircle (filamentPeriod R),
    ‖filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s‖ = 1

/-- Definitional unfolding of `IsUnitSpeedProfile`. -/
theorem isUnitSpeedProfile_def (y : FilamentSobolev R 4) :
    IsUnitSpeedProfile R y ↔ ∀ s : AddCircle (filamentPeriod R),
      ‖filamentEval R (by decide : 1 ≤ 3) (filamentDeriv R y) s‖ = 1 := by rfl

/-- The axial screw motion ansatz $\bm{x}(s, t) = Q_z^{\Omega t}\bm{y}(s + ct) + Vt\bm{e}_3$ in
$H^2(\mathbb{T})^3$ generated by `(Ω, y, c, V)` at time `t`. -/
def screwMotion (Ω : ℝ) (y : FilamentSobolev R 4) (c V t : ℝ) : FilamentSobolev R 2 :=
  axialRotSobolev R 2 (Ω * t)
    (filamentShift R 2 (c * t : ℝ) (filamentInclusion (by decide : 2 ≤ 4) y)) +
    filamentConst R 2 ((V * t) • basisVec3)

/-- Definitional unfolding of `screwMotion`. -/
theorem screwMotion_def (Ω : ℝ) (y : FilamentSobolev R 4) (c V t : ℝ) :
    screwMotion R Ω y c V t =
      axialRotSobolev R 2 (Ω * t)
        (filamentShift R 2 (c * t : ℝ) (filamentInclusion (by decide : 2 ≤ 4) y)) +
        filamentConst R 2 ((V * t) • basisVec3) := by rfl

@[simp] theorem screwMotion_zero (Ω : ℝ) (y : FilamentSobolev R 4) (c V : ℝ) :
    screwMotion R Ω y c V 0 = filamentInclusion (by decide : 2 ≤ 4) y := by simp [screwMotion_def]

/-- Pointwise evaluation of `screwMotion R Ω y c V t` on `AddCircle (filamentPeriod R)`. -/
theorem filamentEval_screwMotion {hm : 1 ≤ 2} (Ω : ℝ) (y : FilamentSobolev R 4) (c V t : ℝ)
    (s : AddCircle (filamentPeriod R)) :
    filamentEval R hm (screwMotion R Ω y c V t) s =
      axialRot (Ω * t) (filamentEval R (by decide : 1 ≤ 4) y (s + (c * t : ℝ))) +
        (V * t) • basisVec3 := by simp [screwMotion_def]

/-- First spatial derivative of `screwMotion`. -/
theorem filamentDeriv_screwMotion (Ω : ℝ) (y : FilamentSobolev R 4) (c V t : ℝ) :
    filamentDeriv R (screwMotion R Ω y c V t) =
      axialRotSobolev R 1 (Ω * t)
        (filamentShift R 1 (c * t : ℝ)
          (filamentInclusion (by decide : 1 ≤ 3) (filamentDeriv R y))) := by
  simp [screwMotion_def]

/-- Second spatial derivative of `screwMotion`. -/
theorem filamentDeriv2_screwMotion (Ω : ℝ) (y : FilamentSobolev R 4) (c V t : ℝ) :
    filamentDeriv2 R (screwMotion R Ω y c V t) =
      axialRotSobolev R 0 (Ω * t)
        (filamentShift R 0 (c * t : ℝ)
          (filamentInclusion (by decide : 0 ≤ 2) (filamentDeriv2 R y))) := by
  simp [screwMotion_def]

/-- An axial screw motion is a solution `x : ℝ → FilamentSobolev R 2` of the Localized Induction
Equation admitting a unit-speed profile `y : FilamentSobolev R 4` and parameters `Ω, c, V : ℝ`
such that `x t = screwMotion R Ω y c V t` for all `t ≥ 0`. -/
def IsAxialScrewMotion (x : ℝ → FilamentSobolev R 2) : Prop :=
  IsLIESolution R x ∧ ∃ (Ω : ℝ) (y : FilamentSobolev R 4) (c V : ℝ),
    IsUnitSpeedProfile R y ∧ ∀ t ≥ (0 : ℝ), x t = screwMotion R Ω y c V t

/-- Definitional unfolding of `IsAxialScrewMotion`. -/
theorem isAxialScrewMotion_def (x : ℝ → FilamentSobolev R 2) :
    IsAxialScrewMotion R x ↔ IsLIESolution R x ∧ ∃ (Ω : ℝ) (y : FilamentSobolev R 4) (c V : ℝ),
      IsUnitSpeedProfile R y ∧ ∀ t ≥ (0 : ℝ), x t = screwMotion R Ω y c V t := by rfl

/-- Screw-ansatz representation of the circular filament for any angular velocity `Ω : ℝ`:
`screwMotion R Ω (circleProfile R 4) (-R * Ω) (1 / R) t = circularFilament R t`. -/
theorem screwMotion_circleProfile_eq_circularFilament (Ω t : ℝ) :
    screwMotion R Ω (circleProfile R 4) (-R * Ω) (1 / R) t = circularFilament R t := by
  have hdiv : -R * Ω * t / R = -(Ω * t) := by have := (Fact.out : 0 < R).ne'; field_simp
  rw [screwMotion_def, filamentInclusion_circleProfile, filamentShift_circleProfile, hdiv,
    ← axialRotSobolev_add, add_neg_cancel, axialRotSobolev_zero, one_div_mul_eq_div,
    circularFilament_def]
  rfl

/-- The circular profile `circleProfile R 4` is unit-speed (`|x_{0s}^R| = 1` on `𝕋`). -/
theorem isUnitSpeedProfile_circleProfile : IsUnitSpeedProfile R (circleProfile R 4) := by
  intro x; obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x; simp

/-- The circular filament `circularFilament R` is an axial screw motion. -/
theorem isAxialScrewMotion_circularFilament : IsAxialScrewMotion R (circularFilament R) :=
  ⟨isLIESolution_circularFilament R, 0, circleProfile R 4, -R * 0, 1 / R,
    isUnitSpeedProfile_circleProfile R,
    fun t _ ↦ (screwMotion_circleProfile_eq_circularFilament R 0 t).symm⟩
end FilamentAndScrew

/-- Critical bifurcation angular velocity $\Omega_k = \frac{\sqrt{k^2 - 1}}{R^2}$ at integer
wavenumber `k : ℕ`. -/
def criticalAngVel (R : ℝ) (k : ℕ) : ℝ := Real.sqrt ((k : ℝ) ^ 2 - 1) / R ^ 2

/-- Definitional unfolding of `criticalAngVel`. -/
theorem criticalAngVel_def (R : ℝ) (k : ℕ) :
    criticalAngVel R k = Real.sqrt ((k : ℝ) ^ 2 - 1) / R ^ 2 := by rfl

/-- Exact square of `criticalAngVel R k` for `1 ≤ k`. -/
theorem criticalAngVel_sq (R : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    criticalAngVel R k ^ 2 = ((k : ℝ) ^ 2 - 1) / R ^ 4 := by
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  rw [criticalAngVel_def, div_pow, Real.sq_sqrt (by nlinarith), ← pow_mul]

/-! ### 4. Scalar Perturbation Operators in Sobolev Spaces -/

section PerturbationOperators
variable (R : ℝ) [Fact (0 < R)]

/-- Perturbed filament profile $\bm{y} = \bm{x}_0^R + u\bm{t} + v\bm{n} + w\bm{b}$ in
`FilamentSobolev R 4` expanded in the Frenet–Serret frame for `u, v, w : H^4(𝕋)`. -/
def frenetPertProfile (u v w : Sobolev (filamentPeriod R) 4) : FilamentSobolev R 4 :=
  circleProfile R 4 + filamentSMul R (by decide) u (frenetTangent R 4) +
    filamentSMul R (by decide) v (frenetNormal R 4) +
    filamentSMul R (by decide) w (frenetBinormalSobolev R 4)

/-- Definitional unfolding of `frenetPertProfile`. -/
theorem frenetPertProfile_def (u v w : Sobolev (filamentPeriod R) 4) :
    frenetPertProfile R u v w =
      circleProfile R 4 + filamentSMul R (by decide) u (frenetTangent R 4) +
        filamentSMul R (by decide) v (frenetNormal R 4) +
        filamentSMul R (by decide) w (frenetBinormalSobolev R 4) := by rfl

@[simp] theorem frenetPertProfile_zero : frenetPertProfile R 0 0 0 = circleProfile R 4 := by
  simp [frenetPertProfile_def]

/-- Pointwise evaluation of `frenetPertProfile R u v w` at `(s : ℝ)`. -/
theorem filamentEval_frenetPertProfile {hm : 1 ≤ 4} (u v w : Sobolev (filamentPeriod R) 4)
    (s : ℝ) :
    filamentEval R hm (frenetPertProfile R u v w) (s : AddCircle (filamentPeriod R)) =
      circleProfileCurve R s +
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u
            (s : AddCircle (filamentPeriod R)) • frenetTangentCurve R s +
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v
            (s : AddCircle (filamentPeriod R)) • frenetNormalCurve R s +
        Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) w
            (s : AddCircle (filamentPeriod R)) • frenetBinormal := by
  obtain rfl : hm = (by decide : 1 ≤ 4) := Subsingleton.elim _ _; simp [frenetPertProfile_def]

/-- Quadratic arc-length nonlinearity
$\mathcal{Q} = \frac{1}{2}\bigl((u_s - \frac{1}{R}v)^2 + (v_s + \frac{1}{R}u)^2 + w_s^2\bigr)$
in `Sobolev (filamentPeriod R) 3`. -/
def pertQuadSobolev (u v w : Sobolev (filamentPeriod R) 4) : Sobolev (filamentPeriod R) 3 :=
  let T := filamentPeriod R
  let M := Sobolev.mulCLM T (by decide : 1 ≤ 3)
  let a := Sobolev.derivCLM T u - (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) v
  let b := Sobolev.derivCLM T v + (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) u
  (1 / 2 : ℝ) • (M a a + M b b + M (Sobolev.derivCLM T w) (Sobolev.derivCLM T w))

/-- Definitional unfolding of `pertQuadSobolev`. -/
theorem pertQuadSobolev_def (u v w : Sobolev (filamentPeriod R) 4) :
    pertQuadSobolev R u v w =
      let T := filamentPeriod R
      let M := Sobolev.mulCLM T (by decide : 1 ≤ 3)
      let a := Sobolev.derivCLM T u - (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) v
      let b := Sobolev.derivCLM T v + (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) u
      (1 / 2 : ℝ) • (M a a + M b b + M (Sobolev.derivCLM T w) (Sobolev.derivCLM T w)) := by rfl

/-- Pointwise evaluation of `pertQuadSobolev`. -/
theorem toContinuousMap_pertQuadSobolev {hm : 1 ≤ 3} (u v w : Sobolev (filamentPeriod R) 4)
    (s : AddCircle (filamentPeriod R)) :
    Sobolev.toContinuousMap (filamentPeriod R) hm (pertQuadSobolev R u v w) s =
      (1 / 2) *
        ((Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
              (Sobolev.derivCLM (filamentPeriod R) u) s -
            (1 / R) * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v s) ^ 2 +
          (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
              (Sobolev.derivCLM (filamentPeriod R) v) s +
            (1 / R) * Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u s) ^ 2 +
          Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
              (Sobolev.derivCLM (filamentPeriod R) w) s ^ 2) := by
  obtain rfl : hm = (by decide : 1 ≤ 3) := Subsingleton.elim _ _
  rw [pertQuadSobolev_def]; dsimp only
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, map_add, map_add,
    ContinuousMap.add_apply, ContinuousMap.add_apply, Sobolev.toContinuousMap_mulCLM_apply,
    Sobolev.toContinuousMap_mulCLM_apply, Sobolev.toContinuousMap_mulCLM_apply]
  simp only [map_sub, map_add, map_smul, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Sobolev.toContinuousMap_inclusion]
  ring

/-- Arc-length perturbation defect $\mathcal{C} = u_s - \frac{1}{R}v + \mathcal{Q}$ in
`Sobolev (filamentPeriod R) 3`. -/
def pertArcDefectSobolev (u v w : Sobolev (filamentPeriod R) 4) : Sobolev (filamentPeriod R) 3 :=
  Sobolev.derivCLM (filamentPeriod R) u -
    (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) v + pertQuadSobolev R u v w

/-- Definitional unfolding of `pertArcDefectSobolev`. -/
theorem pertArcDefectSobolev_def (u v w : Sobolev (filamentPeriod R) 4) :
    pertArcDefectSobolev R u v w = Sobolev.derivCLM (filamentPeriod R) u -
      (1 / R) • Sobolev.inclusion (by decide : 3 ≤ 4) v + pertQuadSobolev R u v w := by rfl

/-- Pointwise evaluation of `pertArcDefectSobolev` matches `pertArcDefect`. -/
@[simp] theorem toContinuousMap_pertArcDefectSobolev {hm : 1 ≤ 3}
    (u v w : Sobolev (filamentPeriod R) 4) (s : AddCircle (filamentPeriod R)) :
    Sobolev.toContinuousMap (filamentPeriod R) hm (pertArcDefectSobolev R u v w) s =
      pertArcDefect R
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v) s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) w) s) := by
  obtain rfl : hm = (by decide : 1 ≤ 3) := Subsingleton.elim _ _
  rw [pertArcDefectSobolev_def, map_add, map_sub, map_smul, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Sobolev.toContinuousMap_inclusion, toContinuousMap_pertQuadSobolev, pertArcDefect_def]

/-- Tangential Sobolev residual
$\mathcal{T} = -u_{ss} + \frac{1}{R}v_s + \Omega u w_s - \delta V(v_s + \frac{1}{R}u)$
in `Sobolev (filamentPeriod R) 2`. -/
def pertTangentialSobolev (Ω δV : ℝ) (u v w : Sobolev (filamentPeriod R) 4) :
    Sobolev (filamentPeriod R) 2 :=
  let T := filamentPeriod R
  let M := Sobolev.mulCLM T (by decide : 1 ≤ 2)
  let u₂ := Sobolev.inclusion (by decide : 2 ≤ 4) u
  let vs := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T v)
  let ws := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T w)
  (-Sobolev.deriv2CLM T u + (1 / R) • vs + Ω • M u₂ ws - δV • (vs + (1 / R) • u₂))

/-- Definitional unfolding of `pertTangentialSobolev`. -/
theorem pertTangentialSobolev_def (Ω δV : ℝ) (u v w : Sobolev (filamentPeriod R) 4) :
    pertTangentialSobolev R Ω δV u v w =
      let T := filamentPeriod R
      let M := Sobolev.mulCLM T (by decide : 1 ≤ 2)
      let u₂ := Sobolev.inclusion (by decide : 2 ≤ 4) u
      let vs := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T v)
      let ws := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T w)
      (-Sobolev.deriv2CLM T u + (1 / R) • vs + Ω • M u₂ ws - δV • (vs + (1 / R) • u₂)) := by rfl

/-- Pointwise evaluation of `pertTangentialSobolev` matches `pertTangential`. -/
@[simp] theorem toContinuousMap_pertTangentialSobolev {hm : 1 ≤ 2} (Ω δV : ℝ)
    (u v w : Sobolev (filamentPeriod R) 4) (s : AddCircle (filamentPeriod R)) :
    Sobolev.toContinuousMap (filamentPeriod R) hm (pertTangentialSobolev R Ω δV u v w) s =
      pertTangential R Ω δV
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) u) s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v) s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) w) s) := by
  obtain rfl : hm = (by decide : 1 ≤ 2) := Subsingleton.elim _ _
  rw [pertTangentialSobolev_def, pertTangential_def]; dsimp only
  simp only [map_add, map_sub, map_neg, map_smul, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Sobolev.toContinuousMap_mulCLM_apply, Sobolev.toContinuousMap_inclusion]
  ring

/-- Normal Sobolev residual
$\mathcal{N} = -v_{ss} - \frac{1}{R}u_s - R\Omega w_s + \Omega v w_s +
\delta V(1 + u_s - \frac{1}{R}v)$ in `Sobolev (filamentPeriod R) 2`. -/
def pertNormalSobolev (Ω δV : ℝ) (u v w : Sobolev (filamentPeriod R) 4) :
    Sobolev (filamentPeriod R) 2 :=
  let T := filamentPeriod R
  let M := Sobolev.mulCLM T (by decide : 1 ≤ 2)
  let v₂ := Sobolev.inclusion (by decide : 2 ≤ 4) v
  let us := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T u)
  let ws := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T w)
  (-Sobolev.deriv2CLM T v - (1 / R) • us - (R * Ω) • ws + Ω • M v₂ ws +
    δV • (Sobolev.constCLM T 2 1 + us - (1 / R) • v₂))

/-- Definitional unfolding of `pertNormalSobolev`. -/
theorem pertNormalSobolev_def (Ω δV : ℝ) (u v w : Sobolev (filamentPeriod R) 4) :
    pertNormalSobolev R Ω δV u v w =
      let T := filamentPeriod R
      let M := Sobolev.mulCLM T (by decide : 1 ≤ 2)
      let v₂ := Sobolev.inclusion (by decide : 2 ≤ 4) v
      let us := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T u)
      let ws := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T w)
      (-Sobolev.deriv2CLM T v - (1 / R) • us - (R * Ω) • ws + Ω • M v₂ ws +
        δV • (Sobolev.constCLM T 2 1 + us - (1 / R) • v₂)) := by rfl

/-- Pointwise evaluation of `pertNormalSobolev` matches `pertNormal`. -/
@[simp] theorem toContinuousMap_pertNormalSobolev {hm : 1 ≤ 2} (Ω δV : ℝ)
    (u v w : Sobolev (filamentPeriod R) 4) (s : AddCircle (filamentPeriod R)) :
    Sobolev.toContinuousMap (filamentPeriod R) hm (pertNormalSobolev R Ω δV u v w) s =
      pertNormal R Ω δV
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) v) s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) w) s) := by
  obtain rfl : hm = (by decide : 1 ≤ 2) := Subsingleton.elim _ _
  rw [pertNormalSobolev_def, pertNormal_def]; dsimp only
  simp only [map_add, map_sub, map_neg, map_smul, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Sobolev.toContinuousMap_mulCLM_apply, Sobolev.toContinuousMap_constCLM_apply,
    Sobolev.toContinuousMap_inclusion]
  ring

/-- Binormal Sobolev residual
$\mathcal{B} = -w_{ss} + R\Omega v_s - \Omega u u_s - \Omega v v_s$
in `Sobolev (filamentPeriod R) 2`. -/
def pertBinormalSobolev (Ω : ℝ) (u v w : Sobolev (filamentPeriod R) 4) :
    Sobolev (filamentPeriod R) 2 :=
  let T := filamentPeriod R
  let M := Sobolev.mulCLM T (by decide : 1 ≤ 2)
  let u₂ := Sobolev.inclusion (by decide : 2 ≤ 4) u
  let v₂ := Sobolev.inclusion (by decide : 2 ≤ 4) v
  let us := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T u)
  let vs := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T v)
  (-Sobolev.deriv2CLM T w + (R * Ω) • vs - Ω • M u₂ us - Ω • M v₂ vs)

/-- Definitional unfolding of `pertBinormalSobolev`. -/
theorem pertBinormalSobolev_def (Ω : ℝ) (u v w : Sobolev (filamentPeriod R) 4) :
    pertBinormalSobolev R Ω u v w =
      let T := filamentPeriod R
      let M := Sobolev.mulCLM T (by decide : 1 ≤ 2)
      let u₂ := Sobolev.inclusion (by decide : 2 ≤ 4) u
      let v₂ := Sobolev.inclusion (by decide : 2 ≤ 4) v
      let us := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T u)
      let vs := Sobolev.inclusion (by decide : 2 ≤ 3) (Sobolev.derivCLM T v)
      (-Sobolev.deriv2CLM T w + (R * Ω) • vs - Ω • M u₂ us - Ω • M v₂ vs) := by rfl

/-- Pointwise evaluation of `pertBinormalSobolev` matches `pertBinormal`. -/
@[simp] theorem toContinuousMap_pertBinormalSobolev {hm : 1 ≤ 2} (Ω : ℝ)
    (u v w : Sobolev (filamentPeriod R) 4) (s : AddCircle (filamentPeriod R)) :
    Sobolev.toContinuousMap (filamentPeriod R) hm (pertBinormalSobolev R Ω u v w) s =
      pertBinormal R Ω
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) u s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) u) s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 4) v s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 3)
          (Sobolev.derivCLM (filamentPeriod R) v) s)
        (Sobolev.toContinuousMap (filamentPeriod R) (by decide : 1 ≤ 2)
          (Sobolev.deriv2CLM (filamentPeriod R) w) s) := by
  obtain rfl : hm = (by decide : 1 ≤ 2) := Subsingleton.elim _ _
  rw [pertBinormalSobolev_def, pertBinormal_def]; dsimp only
  simp only [map_add, map_sub, map_neg, map_smul, ContinuousMap.add_apply,
    ContinuousMap.sub_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Sobolev.toContinuousMap_mulCLM_apply, Sobolev.toContinuousMap_inclusion]
  ring
end PerturbationOperators

end VortexFilament

end Papers.arxiv_2604_15655

end
