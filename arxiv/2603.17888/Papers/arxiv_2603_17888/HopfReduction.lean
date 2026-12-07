module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Topology.ComplexProjectiveSpace.HopfMap
public import Papers.arxiv_2603_17888.Model

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Hopf Reduction and Stereographic Charts for the Maxwell--Bloch Equations

Formalization of Sections 2--3 of A. I. Komech and E. A. Kopylova, *On single-frequency
asymptotics for the Maxwell--Bloch equations: pure states* (`arXiv:2603.17888v5`, 2026-03-30):

1. **$U(1)$ gauge invariance (`\ref{U1}`)**: circle and phase actions `circleAction`, `u1Action`,
   and `u1AmbientAction` preserving `current` and commuting with `mbeField`, `IsMBESolutionOn`,
   `mbeSol`, and `mbePhaseSol`.
2. **Reduced phase space `CP¹ ≃ₜ S²` (`\ref{Hr}`, `\ref{z0}`, `\ref{popul2}`, `\ref{mode}`,
   `\ref{popul4}`)**: projection `piReduce : PhasePoint → ReducedState` with `U(1)`-orbit fibers,
   Hopf coordinate `hopfZ`, `populationInversion`, and `reducedToSphere : ReducedState ≃ₜ ℂ × S²`.
3. **Reduced sphere ODE and well-posedness (`\ref{ItZ}`, `\ref{ItZb}`, `\ref{lwpr}`)**: smooth
   global vector field `sphereMBEField` on `ℂ × ℝ³` tangent to `S²`, bounded Lipschitzness,
   `existsUnique_reducedSphereSolution`, and lift-independent `reducedPhaseSol`.
4. **North and South Pole stereographic charts (`\ref{Sp}`--`\ref{ItS1s}`, `\ref{syst}`,
   `\ref{HMB2M}`)**: `northStereo`, `southStereo`, inversion overlap `Q = 1 / conj Σ`, reduced
   ODEs `northReducedField` and `southReducedField` derived both from `IsMBESolutionOn` and from
   `sphereMBEField`, concrete witnesses, and the `\ref{ItS1s}` sign counterexample.

## Main declarations

- **Symmetry**: `u1AmbientAction`, `circleAction`, `u1Action`, `current_u1`, `mbeField_u1`,
  `IsMBESolutionOn.u1Action`, `mbeSol_u1Action`, `mbePhaseSol_u1Action`.
- **Hopf reduction**: `ReducedState`, `piReduce`, `piReduce_eq_iff`, `hopfZ`,
  `populationInversion`, `SpherePhasePoint`, `maxwellComplexHomeomorph`, `reducedToSphere`,
  `sphereMBEField`, `sphereMBEField_snd_inner_eq_zero`,
  `hasDerivWithinAt_sphereMBE_of_isMBESolutionOn`, `exists_lipschitzOn_sphereMBEField`,
  `reducedPhaseSol`, `reducedSphereSol`, `existsUnique_reducedSphereSolution`.
- **Stereographic charts**: `northStereo`, `southStereo`, `northStereoOfSphere`,
  `southStereoOfSphere`, `northReducedField`, `southReducedField`,
  `hasDerivWithinAt_northReduced_of_isMBESolutionOn`, `hasDerivWithinAt_northReduced_of_sphereMBE`,
  `hasDerivWithinAt_southReduced_of_isMBESolutionOn`, `hasDerivWithinAt_southReduced_of_sphereMBE`,
  `unitGroundState_stereographic_witness`, `equatorial_stereographic_witness`,
  `southReduced_sign_erratum_counterexample`.

## Source correspondence

- `\label{U1}`: `u1AmbientAction`, `circleAction`, `u1Action`, `current_u1`, `mbeField_u1`,
  `IsMBESolutionOn.u1Action`, `mbeSol_u1Action`, `mbePhaseSol_u1Action`.
- `\label{Hr}`: `ReducedState`, `piReduce`, `piReduce_eq_iff`, `reducedToSphere`.
- `\label{lwpr}`: `reducedPhaseSol`, `reducedSphereSol`, `existsUnique_reducedSphereSolution`.
- `\label{z0}`, `\label{popul4}`: `hopfZ`,
  `populationInversion`, `normSq_C_and_hopfZ_eq_one`, `normSq_C₁_eq_of_hopfZ`,
  `normSq_C₂_eq_of_hopfZ`, `populationInversion_eq_sqrt_of_nonneg`,
  `populationInversion_eq_neg_sqrt_of_nonpos`, `hemisphere_iff_populationInversion`.
- `\label{ItZ}`, `\label{ItZb}`: `hasDerivWithinAt_hopfZ_of_isMBESolutionOn`,
  `hasDerivWithinAt_hopfZ_sqrt_of_isMBESolutionOn`.
- `\label{Sp}`, `\label{IS}`: `northStereo`,
  `northStereoOfSphere`, `hemisphere_iff_norm_northStereo`, `one_sub_two_eq_div_normSq_northStereo`,
  `two_eq_normSq_northStereo_sub_one_div`, `normSq_C_and_hopfZ_of_northStereo`.
- `\label{Sps}`, `\label{rNS}`: `southStereo`, `southStereoOfSphere`,
  `northStereo_eq_inv_conj_southStereo`, `northStereoOfSphere_eq_inv_conj_southStereoOfSphere`.
- `\label{ItS1}`, `\label{syst}`: `northReducedField`,
  `hasDerivWithinAt_northReduced_of_isMBESolutionOn`, `hasDerivWithinAt_northReduced_of_sphereMBE`.
- `\label{ItS1s}`: `southReducedField`, `hasDerivWithinAt_southReduced_of_isMBESolutionOn`,
  `hasDerivWithinAt_southReduced_of_sphereMBE`, `southReduced_sign_erratum_counterexample`.

## Formalization Notes

- In `\ref{ItS1s}` of `arXiv:2603.17888v5` (Section 3, line 1134), the equation for the South Pole
  stereographic coordinate $\Sigma = Z / (1/2 + \mathbf{Z}_3) = \overline{C_1 / C_2}$ is written
  with $+i\omega\Sigma$ instead of $-i\omega\Sigma$: since $\dot{Z} = -i\omega Z + \dots$ in
  `\ref{ItZ}` (and $\dot{\Sigma} = \overline{(C_1 / C_2)\dot{}} = \overline{i\omega(C_1/C_2) +
  b(A+A^e)((C_1/C_2)^2+1)} = -i\omega\Sigma + b(A+A^e)(\Sigma^2+1)$), the linear frequency term
  remains $-i\omega\Sigma$. `southReducedField` uses the corrected sign `-Complex.I * P.ω * σ`, and
  `southReduced_sign_erratum_counterexample` exhibits a concrete `PhasePoint` trajectory where
  `+Complex.I * P.ω * σ` fails.
-/

@[expose] public section

open Filter Metric Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

open HopfMap TauCeti.ComplexProjectiveSpace

private lemma conj_mul_self_eq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']; push_cast; rfl

/-! ### 1. U(1) Gauge Action and Equivariance of the Maxwell--Bloch Flow -/

section GaugeSymmetry

/-- Ambient `U(1)` gauge action `(A, B, C₁, C₂) ↦ (A, B, e^{iθ} C₁, e^{iθ} C₂)` (`\ref{U1}`). -/
noncomputable def u1AmbientAction (θ : ℝ) (X : AmbientState) : AmbientState :=
  (X.1, X.2.1, Complex.exp (Complex.I * (θ : ℂ)) * X.2.2.1,
    Complex.exp (Complex.I * (θ : ℂ)) * X.2.2.2)

lemma u1AmbientAction_def (θ : ℝ) (X : AmbientState) : u1AmbientAction θ X =
    (X.1, X.2.1, Complex.exp (Complex.I * (θ : ℂ)) * X.2.2.1,
      Complex.exp (Complex.I * (θ : ℂ)) * X.2.2.2) := rfl
@[simp, grind =] lemma u1AmbientAction_fst (θ : ℝ) (X : AmbientState) :
    (u1AmbientAction θ X).1 = X.1 := rfl
@[simp, grind =] lemma u1AmbientAction_snd_fst (θ : ℝ) (X : AmbientState) :
    (u1AmbientAction θ X).2.1 = X.2.1 := rfl
@[simp, grind =] lemma u1AmbientAction_snd_snd_fst (θ : ℝ) (X : AmbientState) :
    (u1AmbientAction θ X).2.2.1 = Complex.exp (Complex.I * (θ : ℂ)) * X.2.2.1 := rfl
@[simp, grind =] lemma u1AmbientAction_snd_snd_snd (θ : ℝ) (X : AmbientState) :
    (u1AmbientAction θ X).2.2.2 = Complex.exp (Complex.I * (θ : ℂ)) * X.2.2.2 := rfl
@[simp, grind =] theorem u1AmbientAction_zero (X : AmbientState) : u1AmbientAction 0 X = X := by
  simp [u1AmbientAction_def]
@[simp, grind =] theorem u1AmbientAction_add (θ₁ θ₂ : ℝ) (X : AmbientState) :
    u1AmbientAction (θ₁ + θ₂) X = u1AmbientAction θ₁ (u1AmbientAction θ₂ X) := by
  simp only [u1AmbientAction_def, Complex.ofReal_add, mul_add, Complex.exp_add]
  ext <;> simp [mul_assoc]

/-- Circle group action `S¹` on the pure-state phase space `PhasePoint = ℝ² × S³`. -/
noncomputable def circleAction (c : sphere (0 : ℂ) 1) (X : PhasePoint) : PhasePoint :=
  (X.1, X.2.1, c • X.2.2)
lemma circleAction_def (c : sphere (0 : ℂ) 1) (X : PhasePoint) :
    circleAction c X = (X.1, X.2.1, c • X.2.2) := rfl
@[simp, grind =] lemma circleAction_A (c : sphere (0 : ℂ) 1) (X : PhasePoint) :
    (circleAction c X).A = X.A := rfl
@[simp, grind =] lemma circleAction_B (c : sphere (0 : ℂ) 1) (X : PhasePoint) :
    (circleAction c X).B = X.B := rfl
@[simp, grind =] lemma circleAction_C₁ (c : sphere (0 : ℂ) 1) (X : PhasePoint) :
    (circleAction c X).C₁ = (c : ℂ) * X.C₁ := rfl
@[simp, grind =] lemma circleAction_C₂ (c : sphere (0 : ℂ) 1) (X : PhasePoint) :
    (circleAction c X).C₂ = (c : ℂ) * X.C₂ := rfl
@[simp, grind =] theorem circleAction_one (X : PhasePoint) : circleAction 1 X = X := by
  rw [circleAction_def, one_smul]
@[simp, grind =] theorem circleAction_mul (c₁ c₂ : sphere (0 : ℂ) 1) (X : PhasePoint) :
    circleAction (c₁ * c₂) X = circleAction c₁ (circleAction c₂ X) := by
  rw [circleAction_def, circleAction_def, circleAction_def, mul_smul]

/-- Parameterized `U(1)` gauge action `g(θ)` on `PhasePoint = ℝ² × S³` (`\ref{U1}`). -/
noncomputable def u1Action (θ : ℝ) (X : PhasePoint) : PhasePoint :=
  circleAction ⟨Complex.exp (Complex.I * (θ : ℂ)),
    mem_sphere_zero_iff_norm.2 (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])⟩ X
lemma u1Action_def (θ : ℝ) (X : PhasePoint) : u1Action θ X =
    circleAction ⟨Complex.exp (Complex.I * (θ : ℂ)),
      mem_sphere_zero_iff_norm.2 (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])⟩ X := rfl
@[simp, grind =] lemma u1Action_A (θ : ℝ) (X : PhasePoint) : (u1Action θ X).A = X.A := rfl
@[simp, grind =] lemma u1Action_B (θ : ℝ) (X : PhasePoint) : (u1Action θ X).B = X.B := rfl
@[simp, grind =] lemma u1Action_C₁ (θ : ℝ) (X : PhasePoint) :
    (u1Action θ X).C₁ = Complex.exp (Complex.I * (θ : ℂ)) * X.C₁ := rfl
@[simp, grind =] lemma u1Action_C₂ (θ : ℝ) (X : PhasePoint) :
    (u1Action θ X).C₂ = Complex.exp (Complex.I * (θ : ℂ)) * X.C₂ := rfl
@[simp, grind =] theorem u1Action_toAmbient (θ : ℝ) (X : PhasePoint) :
    (u1Action θ X).toAmbient = u1AmbientAction θ X.toAmbient := rfl
@[simp, grind =] theorem u1Action_zero (X : PhasePoint) : u1Action 0 X = X := by
  apply PhasePoint.toAmbient_injective; simp [u1Action_toAmbient]
@[simp, grind =] theorem u1Action_add (θ₁ θ₂ : ℝ) (X : PhasePoint) :
    u1Action (θ₁ + θ₂) X = u1Action θ₁ (u1Action θ₂ X) := by
  apply PhasePoint.toAmbient_injective; simp [u1AmbientAction_add]

@[fun_prop] theorem continuous_u1AmbientAction (θ : ℝ) : Continuous (u1AmbientAction θ) := by
  have h1 : Continuous fun X : AmbientState ↦ X.1 := continuous_fst
  have h2 : Continuous fun X : AmbientState ↦ X.2.1 := continuous_fst.comp continuous_snd
  have h3 : Continuous fun X : AmbientState ↦ X.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have h4 : Continuous fun X : AmbientState ↦ X.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  exact h1.prodMk (h2.prodMk ((continuous_const.mul h3).prodMk (continuous_const.mul h4)))
@[fun_prop] theorem continuous_circleAction : Continuous (Function.uncurry circleAction) :=
  (continuous_fst.comp continuous_snd).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp (continuous_snd.comp continuous_snd))))
@[fun_prop] theorem continuous_u1Action (θ : ℝ) : Continuous (u1Action θ) :=
  continuous_circleAction.comp (continuous_const.prodMk continuous_id)

/-- Circle invariance of the quantum current `current P`. -/
@[simp, grind =] theorem current_circle (P : MBEParams) (c : sphere (0 : ℂ) 1) (C₁ C₂ : ℂ) :
    current P ((c : ℂ) * C₁) ((c : ℂ) * C₂) = current P C₁ C₂ := by
  have hc : starRingEnd ℂ (c : ℂ) * (c : ℂ) = 1 := by
    rw [conj_mul_self_eq, mem_sphere_zero_iff_norm.1 c.2]; norm_num
  have hmul : starRingEnd ℂ ((c : ℂ) * C₁) * ((c : ℂ) * C₂) = starRingEnd ℂ C₁ * C₂ := by
    rw [map_mul]; calc starRingEnd ℂ (c : ℂ) * starRingEnd ℂ C₁ * ((c : ℂ) * C₂)
        = (starRingEnd ℂ (c : ℂ) * (c : ℂ)) * (starRingEnd ℂ C₁ * C₂) := by ring
      _ = starRingEnd ℂ C₁ * C₂ := by rw [hc, one_mul]
  rw [current_def, current_def, hmul]

/-- `U(1)` gauge invariance of the quantum current `current P` (`\ref{U1}`). -/
@[simp, grind =] theorem current_u1 (P : MBEParams) (θ : ℝ) (C₁ C₂ : ℂ) :
    current P (Complex.exp (Complex.I * (θ : ℂ)) * C₁)
      (Complex.exp (Complex.I * (θ : ℂ)) * C₂) = current P C₁ C₂ :=
  current_circle P ⟨Complex.exp (Complex.I * (θ : ℂ)),
    mem_sphere_zero_iff_norm.2 (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])⟩ C₁ C₂

/-- `U(1)` equivariance of the Maxwell--Bloch vector field `mbeField` (`\ref{U1}`). -/
theorem mbeField_u1 (P : MBEParams) (A_ext : ℝ → ℝ) (t θ : ℝ) (X : AmbientState) :
    mbeField P A_ext t (u1AmbientAction θ X) = u1AmbientAction θ (mbeField P A_ext t X) := by
  rw [mbeField_def, mbeField_def, u1AmbientAction_def]
  dsimp only; rw [current_u1]
  ext
  · rfl
  · rfl
  · simp [u1AmbientAction_def]; ring
  · simp [u1AmbientAction_def]; ring

/-- If `X` solves the Maxwell--Bloch system on `s`, so does `t ↦ u1AmbientAction θ (X t)`. -/
theorem IsMBESolutionOn.u1Action {P : MBEParams} {A_ext : ℝ → ℝ} {X : ℝ → AmbientState}
    {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) (θ : ℝ) :
    IsMBESolutionOn P A_ext (fun t ↦ u1AmbientAction θ (X t)) s := fun t ht ↦ by
  rcases (isMBESolutionOn_iff P A_ext X s).mp hX t ht with ⟨hA, hB, hC₁, hC₂⟩
  have hid := hA.prodMk (hB.prodMk ((hC₁.const_mul (Complex.exp (Complex.I * (θ : ℂ)))).prodMk
    (hC₂.const_mul (Complex.exp (Complex.I * (θ : ℂ))))))
  refine hid.congr_deriv ?_; rw [mbeField_u1, u1AmbientAction_def, mbeField_def]

/-- `mbeSol` commutes with the `U(1)` gauge action on initial data for `t ≥ 0`. -/
theorem mbeSol_u1Action (P : MBEParams) {A_ext : ℝ → ℝ} (hA_ext : ContinuousOn A_ext (Ici 0))
    (θ : ℝ) (X₀ : PhasePoint) {t : ℝ} (ht : 0 ≤ t) :
    mbeSol P A_ext (u1Action θ X₀) t = u1AmbientAction θ (mbeSol P A_ext X₀ t) :=
  (eq_mbeSol_of_isMBESolution hA_ext ((isMBESolution_mbeSol hA_ext X₀).u1Action θ)
    (by simp [mbeSol_zero]) ht).symm

/-- `mbePhaseSol` commutes with the `U(1)` gauge action on `PhasePoint` for `t ≥ 0`. -/
theorem mbePhaseSol_u1Action (P : MBEParams) {A_ext : ℝ → ℝ} (hA_ext : ContinuousOn A_ext (Ici 0))
    (θ : ℝ) (X₀ : PhasePoint) {t : ℝ} (ht : 0 ≤ t) :
    mbePhaseSol P A_ext (u1Action θ X₀) t = u1Action θ (mbePhaseSol P A_ext X₀ t) :=
  PhasePoint.toAmbient_injective <| by
    rw [mbePhaseSol_toAmbient hA_ext _ ht, u1Action_toAmbient,
      mbePhaseSol_toAmbient hA_ext _ ht, mbeSol_u1Action P hA_ext θ X₀ ht]

end GaugeSymmetry

/-! ### 2. Reduced Phase Space `CP¹ ≃ₜ S²`, Hopf Coordinate `Z`, and Populations -/

section ReducedSpace

/-- Reduced phase space `ℝ² × CP¹ = PhasePoint / U(1)` (`\ref{Hr}`). -/
abbrev ReducedState := ℝ × ℝ × TauCeti.ComplexProjectiveSpace 1

/-- Reduction projection `Π : PhasePoint → ReducedState` (`\ref{Hr}`). -/
noncomputable def piReduce (X : PhasePoint) : ReducedState := (X.1, X.2.1, mk 1 X.2.2)

lemma piReduce_def (X : PhasePoint) : piReduce X = (X.1, X.2.1, mk 1 X.2.2) := rfl
@[simp, grind =] lemma piReduce_fst (X : PhasePoint) : (piReduce X).1 = X.1 := rfl
@[simp, grind =] lemma piReduce_snd_fst (X : PhasePoint) : (piReduce X).2.1 = X.2.1 := rfl
@[simp, grind =] lemma piReduce_snd_snd (X : PhasePoint) : (piReduce X).2.2 = mk 1 X.2.2 := rfl

@[fun_prop] theorem continuous_piReduce : Continuous piReduce :=
  continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    ((continuous_mk 1).comp (continuous_snd.comp continuous_snd)))

theorem surjective_piReduce : Function.Surjective piReduce := fun Y ↦ by
  obtain ⟨C, hC⟩ := mk_surjective 1 Y.2.2; exact ⟨(Y.1, Y.2.1, C), by simp [piReduce_def, hC]⟩

theorem isOpenQuotientMap_piReduce : IsOpenQuotientMap piReduce :=
  IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk 1))

@[simp, grind =] theorem piReduce_circleAction (c : sphere (0 : ℂ) 1) (X : PhasePoint) :
    piReduce (circleAction c X) = piReduce X := by simp [piReduce_def, circleAction_def]

@[simp, grind =] theorem piReduce_u1Action (θ : ℝ) (X : PhasePoint) :
    piReduce (u1Action θ X) = piReduce X := by simp [u1Action_def]

/-- Fiber characterization of `piReduce`: two phase points project equally iff they lie in the
same `S¹` orbit. -/
theorem piReduce_eq_iff (X Y : PhasePoint) :
    piReduce X = piReduce Y ↔ ∃ c : sphere (0 : ℂ) 1, circleAction c Y = X := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ piReduce_circleAction c Y⟩
  have hA : X.1 = Y.1 := congrArg (fun Z : ReducedState ↦ Z.1) h
  have hB : X.2.1 = Y.2.1 := congrArg (fun Z : ReducedState ↦ Z.2.1) h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff 1 X.2.2 Y.2.2).1 (congrArg (fun Z : ReducedState ↦ Z.2.2) h)
  exact ⟨c, Prod.ext hA.symm (Prod.ext hB.symm hc)⟩

/-- `U(1)`-orbit fiber characterization of `piReduce`. -/
theorem piReduce_eq_iff_u1 (X Y : PhasePoint) :
    piReduce X = piReduce Y ↔ ∃ θ : ℝ, u1Action θ Y = X := by
  rw [piReduce_eq_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨(c : ℂ).arg, ?_⟩, fun ⟨θ, hθ⟩ ↦ ⟨_, hθ⟩⟩
  have hexp : Complex.exp (Complex.I * ((c : ℂ).arg : ℂ)) = (c : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (c : ℂ)
    simp only [mem_sphere_zero_iff_norm.1 c.2, Complex.ofReal_one, one_mul] at h
    rwa [mul_comm]
  rw [← hc, u1Action_def]; congr 1; exact Subtype.ext hexp

/-- Complex Hopf coordinate `Z = conj C₁ * C₂` (`\ref{z0}`). -/
def hopfZ (C₁ C₂ : ℂ) : ℂ := starRingEnd ℂ C₁ * C₂
lemma hopfZ_def (C₁ C₂ : ℂ) : hopfZ C₁ C₂ = starRingEnd ℂ C₁ * C₂ := rfl

@[simp, grind =] theorem hopfZ_circle (c : sphere (0 : ℂ) 1) (C₁ C₂ : ℂ) :
    hopfZ ((c : ℂ) * C₁) ((c : ℂ) * C₂) = hopfZ C₁ C₂ := by
  have hc : starRingEnd ℂ (c : ℂ) * (c : ℂ) = 1 := by
    rw [conj_mul_self_eq, mem_sphere_zero_iff_norm.1 c.2]; norm_num
  rw [hopfZ_def, hopfZ_def, map_mul]
  calc starRingEnd ℂ (c : ℂ) * starRingEnd ℂ C₁ * ((c : ℂ) * C₂)
      = (starRingEnd ℂ (c : ℂ) * (c : ℂ)) * (starRingEnd ℂ C₁ * C₂) := by ring
    _ = starRingEnd ℂ C₁ * C₂ := by rw [hc, one_mul]

@[simp, grind =] theorem hopfZ_u1 (θ : ℝ) (C₁ C₂ : ℂ) :
    hopfZ (Complex.exp (Complex.I * (θ : ℂ)) * C₁) (Complex.exp (Complex.I * (θ : ℂ)) * C₂) =
      hopfZ C₁ C₂ :=
  hopfZ_circle ⟨Complex.exp (Complex.I * (θ : ℂ)),
    mem_sphere_zero_iff_norm.2 (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])⟩ C₁ C₂

theorem norm_hopfZ_le_half {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) : ‖hopfZ C₁ C₂‖ ≤ 1 / 2 := by
  rw [hopfZ_def, norm_mul, Complex.norm_conj]; nlinarith [sq_nonneg (‖C₁‖ - ‖C₂‖)]

/-- Population inversion `I = |C₂|² - |C₁|²` (`\ref{popul2}`). -/
noncomputable def populationInversion (C₁ C₂ : ℂ) : ℝ := ‖C₂‖ ^ 2 - ‖C₁‖ ^ 2
lemma populationInversion_def (C₁ C₂ : ℂ) : populationInversion C₁ C₂ = ‖C₂‖ ^ 2 - ‖C₁‖ ^ 2 := rfl

@[simp, grind =] theorem populationInversion_circle (c : sphere (0 : ℂ) 1) (C₁ C₂ : ℂ) :
    populationInversion ((c : ℂ) * C₁) ((c : ℂ) * C₂) = populationInversion C₁ C₂ := by
  simp [populationInversion_def, mem_sphere_zero_iff_norm.1 c.2]

@[simp, grind =] theorem populationInversion_u1 (θ : ℝ) (C₁ C₂ : ℂ) :
    populationInversion (Complex.exp (Complex.I * (θ : ℂ)) * C₁)
      (Complex.exp (Complex.I * (θ : ℂ)) * C₂) = populationInversion C₁ C₂ :=
  populationInversion_circle ⟨Complex.exp (Complex.I * (θ : ℂ)),
    mem_sphere_zero_iff_norm.2 (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])⟩ C₁ C₂

theorem hopfVec_zero_add_I_mul_one (C : EuclideanSpace ℂ (Fin 2)) :
    (hopfVec C 0 : ℂ) + Complex.I * (hopfVec C 1 : ℂ) = 2 * hopfZ (C 0) (C 1) :=
  hopfVec_complex_add_mul_I C

theorem hopfVec_two_eq_populationInversion (C : EuclideanSpace ℂ (Fin 2)) :
    hopfVec C 2 = populationInversion (C 0) (C 1) := rfl

/-- Fundamental sphere identity `I² + 4 |Z|² = 1` on `S³` (`\ref{popul2}`). -/
theorem normSq_C_and_hopfZ_eq_one {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) :
    populationInversion C₁ C₂ ^ 2 + 4 * ‖hopfZ C₁ C₂‖ ^ 2 = 1 := by
  rw [populationInversion_def, hopfZ_def, norm_mul, Complex.norm_conj, mul_pow]
  have h1 : (‖C₁‖ ^ 2 + ‖C₂‖ ^ 2) ^ 2 = 1 := by rw [hC, one_pow]
  linarith [show (‖C₂‖ ^ 2 - ‖C₁‖ ^ 2) ^ 2 + 4 * (‖C₁‖ ^ 2 * ‖C₂‖ ^ 2) =
    (‖C₁‖ ^ 2 + ‖C₂‖ ^ 2) ^ 2 by ring]

/-- Upper-hemisphere sign of population inversion (`\ref{popul2}`): `I = √(1 - 4 |Z|²)`. -/
theorem populationInversion_eq_sqrt_of_nonneg {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1)
    (hI : 0 ≤ populationInversion C₁ C₂) :
    populationInversion C₁ C₂ = Real.sqrt (1 - 4 * ‖hopfZ C₁ C₂‖ ^ 2) := by
  rw [← Real.sqrt_sq hI, ← normSq_C_and_hopfZ_eq_one hC]; ring_nf

/-- Lower-hemisphere sign of population inversion (`\ref{popul2}`): `I = -√(1 - 4 |Z|²)`. -/
theorem populationInversion_eq_neg_sqrt_of_nonpos {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1)
    (hI : populationInversion C₁ C₂ ≤ 0) :
    populationInversion C₁ C₂ = -Real.sqrt (1 - 4 * ‖hopfZ C₁ C₂‖ ^ 2) := by
  have hneg : 0 ≤ -populationInversion C₁ C₂ := neg_nonneg.2 hI
  have hsq : (-populationInversion C₁ C₂) ^ 2 = 1 - 4 * ‖hopfZ C₁ C₂‖ ^ 2 := by
    linarith [normSq_C_and_hopfZ_eq_one hC]
  rw [← hsq, Real.sqrt_sq hneg]; ring

theorem normSq_C₁_eq_of_hopfZ {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) :
    ‖C₁‖ ^ 2 = (1 - populationInversion C₁ C₂) / 2 := by rw [populationInversion_def]; linarith

theorem normSq_C₂_eq_of_hopfZ {C₁ C₂ : ℂ} (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) :
    ‖C₂‖ ^ 2 = (1 + populationInversion C₁ C₂) / 2 := by rw [populationInversion_def]; linarith

/-- Hemisphere characterization (`\ref{mode}`, `\ref{popul4}`). -/
theorem hemisphere_iff_populationInversion (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ((hopfSphereMap C : EuclideanSpace ℝ (Fin 3)) 2 > 0 ↔
      0 < populationInversion (C.1 0) (C.1 1)) ∧
    ((hopfSphereMap C : EuclideanSpace ℝ (Fin 3)) 2 < 0 ↔
      populationInversion (C.1 0) (C.1 1) < 0) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Sphere model of the reduced phase space `ℂ × S²` (`\ref{Hr}`, `\ref{mode}`). -/
abbrev SpherePhasePoint := ℂ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Homeomorphism `(A, B) ↦ M = A + i B / Ω` between `ℝ × ℝ` and `ℂ`. -/
noncomputable def maxwellComplexHomeomorph (P : MBEParams) : ℝ × ℝ ≃ₜ ℂ where
  toFun p := maxwellComplex P p.1 p.2
  invFun M := (M.re, P.Ω * M.im)
  left_inv p := Prod.ext (maxwellComplex_re P p.1 p.2)
    (by change P.Ω * (maxwellComplex P p.1 p.2).im = p.2
        rw [maxwellComplex_im, mul_div_cancel₀ p.2 P.hΩ.ne'])
  right_inv M := by
    change maxwellComplex P M.re (P.Ω * M.im) = M
    rw [maxwellComplex_def, mul_div_cancel_left₀ M.im P.hΩ.ne', mul_comm Complex.I _]
    exact Complex.re_add_im M
  continuous_toFun := by
    have h : (fun p : ℝ × ℝ ↦ maxwellComplex P p.1 p.2) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * ((p.2 / P.Ω : ℝ) : ℂ) :=
      funext fun p ↦ maxwellComplex_def P p.1 p.2
    rw [h]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((continuous_const (y := Complex.I)).mul
        (Complex.continuous_ofReal.comp (continuous_snd.div_const P.Ω)))
  continuous_invFun :=
    Complex.continuous_re.prodMk ((continuous_const (y := P.Ω)).mul Complex.continuous_im)

@[simp, grind =] theorem maxwellComplexHomeomorph_apply (P : MBEParams) (p : ℝ × ℝ) :
    maxwellComplexHomeomorph P p = maxwellComplex P p.1 p.2 := rfl

@[simp, grind =] theorem maxwellComplexHomeomorph_symm_apply (P : MBEParams) (M : ℂ) :
    (maxwellComplexHomeomorph P).symm M = (M.re, P.Ω * M.im) := rfl

/-- Canonical homeomorphism `ReducedState ≃ₜ SpherePhasePoint = ℂ × S²`
(`\ref{Hr}`, `\ref{mode}`). -/
noncomputable def reducedToSphere (P : MBEParams) : ReducedState ≃ₜ SpherePhasePoint :=
  (Homeomorph.prodAssoc ℝ ℝ (TauCeti.ComplexProjectiveSpace 1)).symm.trans
    ((maxwellComplexHomeomorph P).prodCongr cpOneHomeomorphSphere)

@[simp, grind =] theorem reducedToSphere_apply (P : MBEParams) (Y : ReducedState) :
    reducedToSphere P Y = (maxwellComplex P Y.1 Y.2.1, cpOneHomeomorphSphere Y.2.2) := rfl

@[simp, grind =] theorem reducedToSphere_symm_apply (P : MBEParams) (Z : SpherePhasePoint) :
    (reducedToSphere P).symm Z =
      (Z.1.re, P.Ω * Z.1.im, cpOneHomeomorphSphere.symm Z.2) := rfl

@[grind =] theorem reducedToSphere_piReduce (P : MBEParams) (X : PhasePoint) :
    reducedToSphere P (piReduce X) = (maxwellComplex P X.A X.B, hopfSphereMap X.2.2) := by
  rw [reducedToSphere_apply, piReduce_fst, piReduce_snd_fst, piReduce_snd_snd,
    cpOneHomeomorphSphere_mk]; rfl

end ReducedSpace

/-! ### 3. Reduced Sphere ODE on `ℂ × ℝ³` and Lemma `\ref{lwpr}` -/

section ReducedODE

private lemma hasDerivWithinAt_re' {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun τ ↦ (f τ).re) f'.re s t := by
  simpa only [Function.comp_def, Complex.reCLM_apply] using!
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_im' {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) : HasDerivWithinAt (fun τ ↦ (f τ).im) f'.im s t := by
  simpa only [Function.comp_def, Complex.imCLM_apply] using!
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_conj' {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ starRingEnd ℂ (f τ)) (starRingEnd ℂ f') s t := by
  simpa only [Function.comp_def, Complex.conjCLE_apply] using!
    Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t hf

private lemma hasDerivWithinAt_euclidean3_iff {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {y' : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt y y' s t ↔ ∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ y τ i) (y' i) s t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  refine ⟨fun h i ↦ hasDerivWithinAt_pi.1 (e.hasFDerivAt.comp_hasDerivWithinAt t h) i,
    fun h ↦ ?_⟩
  have hpi := hasDerivWithinAt_pi.2 h
  convert e.symm.hasFDerivAt.comp_hasDerivWithinAt t hpi <;> rfl

/-- Global reduced Maxwell--Bloch vector field on `ℂ × ℝ³` (`\ref{HMB2red}`, `\ref{Max}`,
`\ref{ItZ}`). -/
noncomputable def sphereMBEField (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M : ℂ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (-Complex.I * ((P.Ω : ℂ) * M + (P.γ : ℂ) * (M.im : ℂ) -
      ((P.c * P.vka / P.Ω : ℝ) : ℂ) * (y 1 : ℂ)),
    WithLp.toLp 2 ![P.ω * y 1 + 2 * P.b * (M.re + A_ext t) * y 2,
      -P.ω * y 0, -2 * P.b * (M.re + A_ext t) * y 0])

lemma sphereMBEField_def (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M : ℂ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    sphereMBEField P A_ext t M y =
      (-Complex.I * ((P.Ω : ℂ) * M + (P.γ : ℂ) * (M.im : ℂ) -
          ((P.c * P.vka / P.Ω : ℝ) : ℂ) * (y 1 : ℂ)),
        WithLp.toLp 2 ![P.ω * y 1 + 2 * P.b * (M.re + A_ext t) * y 2,
          -P.ω * y 0, -2 * P.b * (M.re + A_ext t) * y 0]) := rfl

@[simp, grind =] lemma sphereMBEField_fst (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M : ℂ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    (sphereMBEField P A_ext t M y).1 = -Complex.I * ((P.Ω : ℂ) * M + (P.γ : ℂ) * (M.im : ℂ) -
      ((P.c * P.vka / P.Ω : ℝ) : ℂ) * (y 1 : ℂ)) := rfl

@[simp, grind =] lemma sphereMBEField_snd_apply (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M : ℂ)
    (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (sphereMBEField P A_ext t M y).2 i =
      ![P.ω * y 1 + 2 * P.b * (M.re + A_ext t) * y 2,
        -P.ω * y 0, -2 * P.b * (M.re + A_ext t) * y 0] i := rfl

/-- Orthogonality / tangency of the reduced Bloch flow to `S²`: `⟪y, y'⟫_ℝ = 0`. -/
theorem sphereMBEField_snd_inner_eq_zero (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M : ℂ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ y (sphereMBEField P A_ext t M y).2 = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, sphereMBEField_snd_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

/-- Complex Hopf coordinate equation `\ref{ItZ}` along any Maxwell--Bloch solution. -/
theorem hasDerivWithinAt_hopfZ_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ}
    {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ hopfZ (X τ).2.2.1 (X τ).2.2.2)
      (-Complex.I * (P.ω : ℂ) * hopfZ (X t).2.2.1 (X t).2.2.2 +
        ((P.b * ((X t).1 + A_ext t) : ℝ) : ℂ) *
          (populationInversion (X t).2.2.1 (X t).2.2.2 : ℂ)) s t := by
  rcases (isMBESolutionOn_iff P A_ext X s).mp hX t ht with ⟨_, _, hC₁, hC₂⟩
  refine ((hasDerivWithinAt_conj' hC₁).mul hC₂).congr_deriv ?_
  have h1 := conj_mul_self_eq (X t).2.2.1
  have h2 := conj_mul_self_eq (X t).2.2.2
  simp only [hopfZ_def, populationInversion_def, MBEParams.ω_def, MBEParams.b_def, coupling_def,
    map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast at h1 h2 ⊢
  linear_combination (-(P.vka / P.c * ((X t).1 + A_ext t) / P.hbar : ℂ)) * h1 +
    ((P.vka / P.c * ((X t).1 + A_ext t) / P.hbar : ℂ)) * h2

/-- Hemisphere square-root form `\ref{ItZb}` of the `Z`-equation on `S³`. -/
theorem hasDerivWithinAt_hopfZ_sqrt_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ}
    {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s)
    (hC : ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 = 1) :
    (0 ≤ populationInversion (X t).2.2.1 (X t).2.2.2 →
      HasDerivWithinAt (fun τ ↦ hopfZ (X τ).2.2.1 (X τ).2.2.2)
        (-Complex.I * (P.ω : ℂ) * hopfZ (X t).2.2.1 (X t).2.2.2 +
          ((P.b * ((X t).1 + A_ext t) *
            Real.sqrt (1 - 4 * ‖hopfZ (X t).2.2.1 (X t).2.2.2‖ ^ 2) : ℝ) : ℂ)) s t) ∧
    (populationInversion (X t).2.2.1 (X t).2.2.2 ≤ 0 →
      HasDerivWithinAt (fun τ ↦ hopfZ (X τ).2.2.1 (X τ).2.2.2)
        (-Complex.I * (P.ω : ℂ) * hopfZ (X t).2.2.1 (X t).2.2.2 -
          ((P.b * ((X t).1 + A_ext t) *
            Real.sqrt (1 - 4 * ‖hopfZ (X t).2.2.1 (X t).2.2.2‖ ^ 2) : ℝ) : ℂ)) s t) := by
  have hZ := hasDerivWithinAt_hopfZ_of_isMBESolutionOn hX ht
  refine ⟨fun hpos ↦ hZ.congr_deriv ?_, fun hneg ↦ hZ.congr_deriv ?_⟩
  · rw [populationInversion_eq_sqrt_of_nonneg hC hpos]; push_cast; ring
  · rw [populationInversion_eq_neg_sqrt_of_nonpos hC hneg]; push_cast; ring

/-- Any Maxwell--Bloch solution projects under `(maxwellComplex, hopfVec)` to a solution of
`sphereMBEField` on `ℂ × ℝ³`. -/
theorem hasDerivWithinAt_sphereMBE_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ}
    {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s) :
    let M : ℝ → ℂ := fun τ ↦ maxwellComplex P (X τ).1 (X τ).2.1
    let y : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun τ ↦ hopfVec (WithLp.toLp 2 ![(X τ).2.2.1, (X τ).2.2.2])
    HasDerivWithinAt (fun τ ↦ (M τ, y τ)) (sphereMBEField P A_ext t (M t) (y t)) s t := by
  intro M y
  have hM0 := hasDerivWithinAt_maxwellComplex_of_isMBESolutionOn hX ht
  have hM : HasDerivWithinAt M (sphereMBEField P A_ext t (M t) (y t)).1 s t := by
    refine hM0.congr_deriv ?_
    have hy1 : y t 1 = 2 * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im := rfl
    rw [sphereMBEField_fst, hy1, MBEParams.vka_def]; push_cast; ring
  have hZ := hasDerivWithinAt_hopfZ_of_isMBESolutionOn hX ht
  have hy_re := (hasDerivWithinAt_re' hZ).const_mul (2 : ℝ)
  have hy_im := (hasDerivWithinAt_im' hZ).const_mul (2 : ℝ)
  rcases (isMBESolutionOn_iff P A_ext X s).mp hX t ht with ⟨_, _, hC₁, hC₂⟩
  have hnormsq {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivWithinAt f f' s t) :
      HasDerivWithinAt (fun τ ↦ ‖f τ‖ ^ 2) (2 * (starRingEnd ℂ (f t) * f').re) s t := by
    refine (((hasDerivWithinAt_re' hf).pow 2).add ((hasDerivWithinAt_im' hf).pow 2)).congr
      (fun τ _ ↦ by simp only [Pi.add_apply, Pi.pow_apply]; rw [← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, sq, sq])
      (by simp only [Pi.add_apply, Pi.pow_apply]; rw [← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, sq, sq]) |>.congr_deriv ?_
    simp [Complex.mul_re]; ring
  have hy2 : HasDerivWithinAt (fun τ ↦ y τ 2) ((sphereMBEField P A_ext t (M t) (y t)).2 2) s t := by
    refine ((hnormsq hC₂).sub (hnormsq hC₁)).congr_deriv ?_
    change _ = -2 * P.b * ((M t).re + A_ext t) * y t 0
    have hy0 : y t 0 = 2 * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).re := rfl
    have hMre : (M t).re = (X t).1 := maxwellComplex_re P _ _
    rw [hMre, hy0, coupling_def, MBEParams.b_def]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.add_im,
      Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hy : HasDerivWithinAt y (sphereMBEField P A_ext t (M t) (y t)).2 s t := by
    refine hasDerivWithinAt_euclidean3_iff.2 fun i ↦ ?_
    fin_cases i
    · refine hy_re.congr (fun τ _ ↦ rfl) rfl |>.congr_deriv ?_
      change _ = P.ω * y t 1 + 2 * P.b * ((M t).re + A_ext t) * y t 2
      have hMre : (M t).re = (X t).1 := maxwellComplex_re P _ _
      have hy1 : y t 1 = 2 * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im := rfl
      have hy2v : y t 2 = ‖(X t).2.2.2‖ ^ 2 - ‖(X t).2.2.1‖ ^ 2 := rfl
      rw [hMre, hy1, hy2v, hopfZ_def, populationInversion_def]
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    · refine hy_im.congr (fun τ _ ↦ rfl) rfl |>.congr_deriv ?_
      change _ = -P.ω * y t 0
      have hy0 : y t 0 = 2 * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).re := rfl
      rw [hy0, hopfZ_def]
      simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im]
      ring
    · exact hy2
  exact hM.prodMk hy

/-- Continuity of `(t, z) ↦ sphereMBEField P A_ext t z.1 z.2` on `s ×ˢ univ`. -/
theorem continuousOn_sphereMBEField {P : MBEParams} {A_ext : ℝ → ℝ} {s : Set ℝ}
    (hA_ext : ContinuousOn A_ext s) :
    ContinuousOn (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦
      sphereMBEField P A_ext p.1 p.2.1 p.2.2) (s ×ˢ univ) := by
  have hM : Continuous (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦ p.2.1) :=
    continuous_fst.comp continuous_snd
  have hy : Continuous (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦ p.2.2) :=
    continuous_snd.comp continuous_snd
  have hyi (i : Fin 3) : Continuous (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦ p.2.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp hy
  have hA : ContinuousOn (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦ A_ext p.1) (s ×ˢ univ) :=
    hA_ext.comp continuousOn_fst fun _ hp ↦ hp.1
  have h1 : Continuous (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦
      (sphereMBEField P A_ext p.1 p.2.1 p.2.2).1) :=
    continuous_const.mul (((continuous_const.mul hM).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Complex.continuous_im.comp hM)))).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (hyi 1))))
  have hcoup : ContinuousOn (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦
      2 * P.b * ((p.2.1).re + A_ext p.1)) (s ×ˢ univ) :=
    continuousOn_const.mul ((Complex.continuous_re.comp hM).continuousOn.add hA)
  have h2 : ContinuousOn (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦
      (sphereMBEField P A_ext p.1 p.2.1 p.2.2).2) (s ×ˢ univ) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousOn.comp
      (continuousOn_pi.2 fun i ↦ ?_) (fun _ _ ↦ mem_univ _)
    fin_cases i
    · exact (continuous_const.mul (hyi 1)).continuousOn.add (hcoup.mul (hyi 2).continuousOn)
    · exact (continuous_const.mul (hyi 0)).continuousOn
    · exact (hcoup.neg.mul (hyi 0).continuousOn).congr fun _ _ ↦ by
        simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact h1.continuousOn.prodMk h2

private lemma norm_euclidean3_le_sum_abs (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ≤ |y 0| + |y 1| + |y 2| := by
  have hsq : ‖y‖ ^ 2 ≤ (|y 0| + |y 1| + |y 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2),
      abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]
  nlinarith [norm_nonneg y, abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]

/-- Explicit Lipschitz bound for `sphereMBEField` on any bounded ball `closedBall 0 R`. -/
theorem lipschitzOnWith_sphereMBEField_of_bound (P : MBEParams) {A_ext : ℝ → ℝ} {s : Set ℝ}
    {M₀ R : ℝ} (hA : ∀ t ∈ s, |A_ext t| ≤ M₀) (hM₀ : 0 ≤ M₀) (hR : 0 ≤ R) :
    let K : ℝ≥0 := ⟨(P.Ω + P.γ + |P.c * P.vka / P.Ω|) +
      2 * (|P.ω| + 2 * |P.b| * (2 * R + M₀)),
      by have := P.hΩ; have := P.hγ; positivity⟩
    ∀ t ∈ s, LipschitzOnWith K
      (fun z : ℂ × EuclideanSpace ℝ (Fin 3) ↦ sphereMBEField P A_ext t z.1 z.2)
      (closedBall 0 R) := by
  intro K t ht
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  have hu' := mem_closedBall_zero_iff.mp hu; have hv' := mem_closedBall_zero_iff.mp hv
  have hure : |u.1.re| ≤ R := (Complex.abs_re_le_norm u.1).trans ((le_max_left _ _).trans hu')
  have hv2 : |v.2 2| ≤ R :=
    (show |v.2 2| ≤ ‖v.2‖ from PiLp.norm_apply_le v.2 2).trans ((le_max_right _ _).trans hv')
  have hv0 : |v.2 0| ≤ R :=
    (show |v.2 0| ≤ ‖v.2‖ from PiLp.norm_apply_le v.2 0).trans ((le_max_right _ _).trans hv')
  set d := dist u v
  have hd_nn : 0 ≤ d := dist_nonneg
  have hdM : ‖u.1 - v.1‖ ≤ d := by
    dsimp [d]; rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
  have hd_snd : ‖u.2 - v.2‖ ≤ d := by
    dsimp [d]; rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
  have hdMre : |u.1.re - v.1.re| ≤ d := (Complex.abs_re_le_norm (u.1 - v.1)).trans hdM
  have hdMim : |u.1.im - v.1.im| ≤ d := (Complex.abs_im_le_norm (u.1 - v.1)).trans hdM
  have hdy (i : Fin 3) : |u.2 i - v.2 i| ≤ d :=
    (show |u.2 i - v.2 i| ≤ ‖u.2 - v.2‖ from PiLp.norm_apply_le (u.2 - v.2) i).trans hd_snd
  have hfst : ‖(sphereMBEField P A_ext t u.1 u.2).1 -
      (sphereMBEField P A_ext t v.1 v.2).1‖ ≤ (P.Ω + P.γ + |P.c * P.vka / P.Ω|) * d := by
    have hsp : (sphereMBEField P A_ext t u.1 u.2).1 - (sphereMBEField P A_ext t v.1 v.2).1 =
        -Complex.I * ((P.Ω : ℂ) * (u.1 - v.1) + (P.γ : ℂ) * ((u.1.im - v.1.im : ℝ) : ℂ) -
          ((P.c * P.vka / P.Ω : ℝ) : ℂ) * ((u.2 1 - v.2 1 : ℝ) : ℂ)) := by
      simp only [sphereMBEField_fst]; push_cast; ring
    rw [hsp, norm_mul, norm_neg, Complex.norm_I, one_mul]
    calc _ ≤ ‖(P.Ω : ℂ) * (u.1 - v.1) + (P.γ : ℂ) * ((u.1.im - v.1.im : ℝ) : ℂ)‖ +
          ‖((P.c * P.vka / P.Ω : ℝ) : ℂ) * ((u.2 1 - v.2 1 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ (‖(P.Ω : ℂ) * (u.1 - v.1)‖ + ‖(P.γ : ℂ) * ((u.1.im - v.1.im : ℝ) : ℂ)‖) +
          |P.c * P.vka / P.Ω| * |u.2 1 - v.2 1| :=
          add_le_add (norm_add_le _ _) (by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs])
      _ ≤ (P.Ω * d + P.γ * d) + |P.c * P.vka / P.Ω| * d := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hΩ,
            abs_of_pos P.hγ]
          have hΩ := P.hΩ.le; have hγ := P.hγ.le; have h1 := hdy 1; gcongr
      _ = (P.Ω + P.γ + |P.c * P.vka / P.Ω|) * d := by ring
  have hprod_diff (i : Fin 3) (hi : |v.2 i| ≤ R) :
      |2 * P.b * (u.1.re + A_ext t) * u.2 i - 2 * P.b * (v.1.re + A_ext t) * v.2 i| ≤
        2 * |P.b| * (2 * R + M₀) * d := by
    have hsp : 2 * P.b * (u.1.re + A_ext t) * u.2 i - 2 * P.b * (v.1.re + A_ext t) * v.2 i =
        2 * P.b * ((u.1.re + A_ext t) * (u.2 i - v.2 i) + (u.1.re - v.1.re) * v.2 i) := by ring
    have h2b : 0 ≤ 2 * |P.b| := by positivity
    rw [hsp, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc (2 * |P.b|)]
    refine mul_le_mul_of_nonneg_left ?_ h2b
    calc _ ≤ |u.1.re + A_ext t| * |u.2 i - v.2 i| + |u.1.re - v.1.re| * |v.2 i| :=
          (abs_add_le _ _).trans (by simp only [abs_mul]; rfl)
      _ ≤ (|u.1.re| + |A_ext t|) * d + d * R :=
          add_le_add (mul_le_mul (abs_add_le _ _) (hdy i) (abs_nonneg _) (by positivity))
            (mul_le_mul hdMre hi (abs_nonneg _) hd_nn)
      _ ≤ (R + M₀) * d + d * R := by gcongr; exact hA t ht
      _ = (2 * R + M₀) * d := by ring
  have hsnd0 : |(sphereMBEField P A_ext t u.1 u.2).2 0 - (sphereMBEField P A_ext t v.1 v.2).2 0| ≤
      (|P.ω| + 2 * |P.b| * (2 * R + M₀)) * d := by
    have hsp : (sphereMBEField P A_ext t u.1 u.2).2 0 - (sphereMBEField P A_ext t v.1 v.2).2 0 =
        P.ω * (u.2 1 - v.2 1) + (2 * P.b * (u.1.re + A_ext t) * u.2 2 -
          2 * P.b * (v.1.re + A_ext t) * v.2 2) := by simp [sphereMBEField_snd_apply]; ring
    rw [hsp]; calc _ ≤ |P.ω| * |u.2 1 - v.2 1| +
          |2 * P.b * (u.1.re + A_ext t) * u.2 2 - 2 * P.b * (v.1.re + A_ext t) * v.2 2| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
      _ ≤ |P.ω| * d + 2 * |P.b| * (2 * R + M₀) * d :=
          add_le_add (mul_le_mul_of_nonneg_left (hdy 1) (abs_nonneg _)) (hprod_diff 2 hv2)
      _ = (|P.ω| + 2 * |P.b| * (2 * R + M₀)) * d := by ring
  have hsnd1 : |(sphereMBEField P A_ext t u.1 u.2).2 1 - (sphereMBEField P A_ext t v.1 v.2).2 1| ≤
      |P.ω| * d := by
    rw [show (sphereMBEField P A_ext t u.1 u.2).2 1 - (sphereMBEField P A_ext t v.1 v.2).2 1 =
      -P.ω * (u.2 0 - v.2 0) by simp [sphereMBEField_snd_apply]; ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left (hdy 0) (abs_nonneg _)
  have hsnd2 : |(sphereMBEField P A_ext t u.1 u.2).2 2 - (sphereMBEField P A_ext t v.1 v.2).2 2| ≤
      2 * |P.b| * (2 * R + M₀) * d := by
    rw [show (sphereMBEField P A_ext t u.1 u.2).2 2 - (sphereMBEField P A_ext t v.1 v.2).2 2 =
      -(2 * P.b * (u.1.re + A_ext t) * u.2 0 - 2 * P.b * (v.1.re + A_ext t) * v.2 0) by
      simp [sphereMBEField_snd_apply]; ring, abs_neg]
    exact hprod_diff 0 hv0
  have hsnd : ‖(sphereMBEField P A_ext t u.1 u.2).2 - (sphereMBEField P A_ext t v.1 v.2).2‖ ≤
      2 * (|P.ω| + 2 * |P.b| * (2 * R + M₀)) * d := by
    refine (norm_euclidean3_le_sum_abs _).trans ?_
    have hd0 : (sphereMBEField P A_ext t u.1 u.2).2 0 - (sphereMBEField P A_ext t v.1 v.2).2 0 =
        ((sphereMBEField P A_ext t u.1 u.2).2 - (sphereMBEField P A_ext t v.1 v.2).2) 0 := rfl
    have hd1 : (sphereMBEField P A_ext t u.1 u.2).2 1 - (sphereMBEField P A_ext t v.1 v.2).2 1 =
        ((sphereMBEField P A_ext t u.1 u.2).2 - (sphereMBEField P A_ext t v.1 v.2).2) 1 := rfl
    have hd2 : (sphereMBEField P A_ext t u.1 u.2).2 2 - (sphereMBEField P A_ext t v.1 v.2).2 2 =
        ((sphereMBEField P A_ext t u.1 u.2).2 - (sphereMBEField P A_ext t v.1 v.2).2) 2 := rfl
    linarith [hd0 ▸ hsnd0, hd1 ▸ hsnd1, hd2 ▸ hsnd2]
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  refine max_le (hfst.trans (mul_le_mul_of_nonneg_right ?_ hd_nn))
    (hsnd.trans (mul_le_mul_of_nonneg_right ?_ hd_nn))
  · change P.Ω + P.γ + |P.c * P.vka / P.Ω| ≤
      (P.Ω + P.γ + |P.c * P.vka / P.Ω|) + 2 * (|P.ω| + 2 * |P.b| * (2 * R + M₀))
    linarith [show 0 ≤ 2 * (|P.ω| + 2 * |P.b| * (2 * R + M₀)) by positivity]
  · change 2 * (|P.ω| + 2 * |P.b| * (2 * R + M₀)) ≤
      (P.Ω + P.γ + |P.c * P.vka / P.Ω|) + 2 * (|P.ω| + 2 * |P.b| * (2 * R + M₀))
    linarith [P.hΩ, P.hγ, abs_nonneg (P.c * P.vka / P.Ω)]

/-- Lipschitz property of `sphereMBEField` on bounded subsets `Icc 0 T ×ˢ closedBall 0 R`. -/
theorem exists_lipschitzOn_sphereMBEField {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) {T R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, LipschitzOnWith K
      (fun z : ℂ × EuclideanSpace ℝ (Fin 3) ↦ sphereMBEField P A_ext t z.1 z.2)
      (closedBall 0 R) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T)
    (f := A_ext) (hA_ext.mono Icc_subset_Ici_self)
  refine ⟨_, lipschitzOnWith_sphereMBEField_of_bound P (M₀ := max M₀ 0) (R := R) ?_
    (le_max_right M₀ 0) hR⟩
  intro t ht; exact le_trans (by simpa [Real.norm_eq_abs] using hM₀ t ht) (le_max_left M₀ 0)

/-- Canonical reduced phase flow `ℝ → ReducedState` (`\ref{lwpr}`). -/
noncomputable def reducedPhaseSol (P : MBEParams) (A_ext : ℝ → ℝ) (Y₀ : ReducedState) (t : ℝ) :
    ReducedState :=
  piReduce (mbePhaseSol P A_ext (Classical.choose (surjective_piReduce Y₀)) t)

@[simp, grind =] theorem reducedPhaseSol_zero (P : MBEParams) (A_ext : ℝ → ℝ) (Y₀ : ReducedState) :
    reducedPhaseSol P A_ext Y₀ 0 = Y₀ := by
  rw [reducedPhaseSol, mbePhaseSol_zero, Classical.choose_spec (surjective_piReduce Y₀)]

/-- Independence of `reducedPhaseSol` from the choice of `U(1)` lift `X₀ ∈ piReduce ⁻¹' {Y₀}`. -/
theorem reducedPhaseSol_piReduce (P : MBEParams) {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (X₀ : PhasePoint) {t : ℝ} (ht : 0 ≤ t) :
    reducedPhaseSol P A_ext (piReduce X₀) t = piReduce (mbePhaseSol P A_ext X₀ t) := by
  obtain ⟨θ, hθ⟩ := (piReduce_eq_iff_u1 _ X₀).1
    (Classical.choose_spec (surjective_piReduce (piReduce X₀)))
  rw [reducedPhaseSol, ← hθ, mbePhaseSol_u1Action P hA_ext θ X₀ ht, piReduce_u1Action]

/-- Canonical global reduced sphere solution `ℝ → ℂ × ℝ³` (`\ref{lwpr}`). -/
noncomputable def reducedSphereSol (P : MBEParams) (A_ext : ℝ → ℝ) (Y₀ : SpherePhasePoint)
    (t : ℝ) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  let Y := reducedToSphere P (reducedPhaseSol P A_ext ((reducedToSphere P).symm Y₀) t)
  (Y.1, Y.2.1)

@[simp, grind =] theorem reducedSphereSol_zero (P : MBEParams) (A_ext : ℝ → ℝ)
    (Y₀ : SpherePhasePoint) : reducedSphereSol P A_ext Y₀ 0 = (Y₀.1, Y₀.2.1) := by
  dsimp only [reducedSphereSol]
  rw [reducedPhaseSol_zero, (reducedToSphere P).apply_symm_apply Y₀]

theorem reducedSphereSol_mem_sphere (P : MBEParams) (A_ext : ℝ → ℝ) (Y₀ : SpherePhasePoint)
    (t : ℝ) : (reducedSphereSol P A_ext Y₀ t).2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (reducedToSphere P (reducedPhaseSol P A_ext ((reducedToSphere P).symm Y₀) t)).2.2

theorem reducedSphereSol_eq_of_piReduce {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) {X₀ : PhasePoint} {Y₀ : SpherePhasePoint}
    (hY₀ : reducedToSphere P (piReduce X₀) = Y₀) {t : ℝ} (ht : 0 ≤ t) :
    reducedSphereSol P A_ext Y₀ t =
      (maxwellComplex P (mbeSol P A_ext X₀ t).1 (mbeSol P A_ext X₀ t).2.1,
        hopfVec (WithLp.toLp 2 ![(mbeSol P A_ext X₀ t).2.2.1, (mbeSol P A_ext X₀ t).2.2.2])) := by
  have hsym : (reducedToSphere P).symm Y₀ = piReduce X₀ := by
    rw [← hY₀, (reducedToSphere P).symm_apply_apply]
  rw [reducedSphereSol, hsym, reducedPhaseSol_piReduce P hA_ext X₀ ht, reducedToSphere_piReduce]
  have hm := mbePhaseSol_toAmbient (P := P) hA_ext X₀ ht
  have hA : (mbePhaseSol P A_ext X₀ t).A = (mbeSol P A_ext X₀ t).1 := by
    simpa only [PhasePoint.toAmbient_fst] using congrArg Prod.fst hm
  have hB : (mbePhaseSol P A_ext X₀ t).B = (mbeSol P A_ext X₀ t).2.1 := by
    simpa only [PhasePoint.toAmbient_snd_fst] using congrArg (fun z : AmbientState ↦ z.2.1) hm
  have hC₁ : (mbePhaseSol P A_ext X₀ t).C₁ = (mbeSol P A_ext X₀ t).2.2.1 := by
    simpa only [PhasePoint.toAmbient_snd_snd_fst] using
      congrArg (fun z : AmbientState ↦ z.2.2.1) hm
  have hC₂ : (mbePhaseSol P A_ext X₀ t).C₂ = (mbeSol P A_ext X₀ t).2.2.2 := by
    simpa only [PhasePoint.toAmbient_snd_snd_snd] using
      congrArg (fun z : AmbientState ↦ z.2.2.2) hm
  refine Prod.ext ?_ ?_
  · change maxwellComplex P (mbePhaseSol P A_ext X₀ t).A (mbePhaseSol P A_ext X₀ t).B = _
    rw [hA, hB]
  · change hopfVec (mbePhaseSol P A_ext X₀ t).2.2.1 = _
    congr 1; refine PiLp.ext fun i ↦ ?_; fin_cases i
    · exact hC₁
    · exact hC₂

/-- Global existence of `sphereMBEField` solutions along `reducedSphereSol`. -/
theorem hasDerivWithinAt_reducedSphereSol (P : MBEParams) {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (Y₀ : SpherePhasePoint) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (reducedSphereSol P A_ext Y₀)
      (sphereMBEField P A_ext t (reducedSphereSol P A_ext Y₀ t).1
        (reducedSphereSol P A_ext Y₀ t).2) (Ici 0) t := by
  obtain ⟨X₀, hX₀⟩ := surjective_piReduce ((reducedToSphere P).symm Y₀)
  have hY₀ : reducedToSphere P (piReduce X₀) = Y₀ := by
    rw [hX₀, (reducedToSphere P).apply_symm_apply]
  have hev : reducedSphereSol P A_ext Y₀ =ᶠ[𝓝[Ici 0] t] fun τ ↦
      (maxwellComplex P (mbeSol P A_ext X₀ τ).1 (mbeSol P A_ext X₀ τ).2.1,
        hopfVec (WithLp.toLp 2 ![(mbeSol P A_ext X₀ τ).2.2.1,
          (mbeSol P A_ext X₀ τ).2.2.2])) :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦
      reducedSphereSol_eq_of_piReduce hA_ext hY₀ hτ
  have hder := hasDerivWithinAt_sphereMBE_of_isMBESolutionOn
    (isMBESolution_mbeSol (P := P) hA_ext X₀) ht
  have heq_t := reducedSphereSol_eq_of_piReduce hA_ext hY₀ ht
  refine (hder.congr_of_eventuallyEq hev heq_t).congr_deriv ?_; rw [heq_t]

/-- Uniqueness of solutions to `sphereMBEField` on `[0, ∞)` by local boundedness + truncation. -/
theorem eq_reducedSphereSol_of_hasDerivWithinAt {P : MBEParams} {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) {Y₀ : SpherePhasePoint}
    {γ : ℝ → ℂ × EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t ≥ 0, HasDerivWithinAt γ (sphereMBEField P A_ext t (γ t).1 (γ t).2) (Ici 0) t)
    (hγ0 : γ 0 = (Y₀.1, Y₀.2.1)) {t : ℝ} (ht : 0 ≤ t) :
    γ t = reducedSphereSol P A_ext Y₀ t := by
  let T := t + 1; have hT : 0 < T := by linarith
  let δ := reducedSphereSol P A_ext Y₀
  have hγ_cont : ContinuousOn γ (Icc 0 T) := fun s hs ↦
    ((hγ s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
  have hδ_cont : ContinuousOn δ (Icc 0 T) := fun s hs ↦
    ((hasDerivWithinAt_reducedSphereSol P hA_ext Y₀ hs.1).mono
      Icc_subset_Ici_self).continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hδ_cont
  let R := max (max R₁ R₂) 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K, hLip⟩ := exists_lipschitzOn_sphereMBEField (P := P) hA_ext (T := T) hR_pos.le
  let F_tr : ℝ → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ × EuclideanSpace ℝ (Fin 3) :=
    fun s z ↦ let w := TauCeti.radialRetraction R z; sphereMBEField P A_ext s w.1 w.2
  have hF_cont : ContinuousOn (Function.uncurry F_tr) (Icc 0 T ×ˢ univ) := by
    have hg : Continuous (fun p : ℝ × (ℂ × EuclideanSpace ℝ (Fin 3)) ↦
        (p.1, TauCeti.radialRetraction R p.2)) :=
      continuous_fst.prodMk ((TauCeti.lipschitzWith_radialRetraction hR_pos.le).continuous.comp
        continuous_snd)
    exact (continuousOn_sphereMBEField hA_ext).comp hg.continuousOn
      fun p hp ↦ ⟨Icc_subset_Ici_self hp.1, mem_univ _⟩
  have hF_lip : ∀ s ∈ Icc 0 T, ∀ z₁ z₂, ‖F_tr s z₁ - F_tr s z₂‖ ≤ (K * 2 : ℝ≥0) * ‖z₁ - z₂‖ :=
    fun s hs z₁ z₂ ↦ by
      simpa only [dist_eq_norm, Function.comp_apply, F_tr] using
        ((hLip s hs).comp_radialRetraction hR_pos.le).dist_le_mul z₁ z₂
  have hγ_tr : EqOn γ (ODE.nonautFlow F_tr 0 T 0 (Y₀.1, Y₀.2.1)) (Icc 0 T) :=
    ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT.le⟩ hF_cont hF_lip hγ_cont hγ0 fun s hs ↦ by
      have hs_norm : ‖γ s‖ ≤ R := (hR₁ s (Ioo_subset_Icc_self hs)).trans
        ((le_max_left _ _).trans (le_max_left _ _))
      have hd := (hγ s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      rwa [← TauCeti.radialRetraction_of_norm_le hs_norm] at hd
  have hδ_tr : EqOn δ (ODE.nonautFlow F_tr 0 T 0 (Y₀.1, Y₀.2.1)) (Icc 0 T) :=
    ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT.le⟩ hF_cont hF_lip hδ_cont
      (reducedSphereSol_zero P A_ext Y₀) fun s hs ↦ by
      have hs_norm : ‖δ s‖ ≤ R := (hR₂ s (Ioo_subset_Icc_self hs)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
      have hd : HasDerivAt δ (sphereMBEField P A_ext s (δ s).1 (δ s).2) s :=
        (hasDerivWithinAt_reducedSphereSol P hA_ext Y₀ hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      rwa [← TauCeti.radialRetraction_of_norm_le hs_norm] at hd
  exact (hγ_tr ⟨ht, by linarith⟩).trans (hδ_tr ⟨ht, by linarith⟩).symm

/-- **Lemma `\ref{lwpr}`**: Global existence and uniqueness of the reduced sphere flow on
`[0, ∞)` in `ℂ × S²` for every initial state `(M₀, y₀) ∈ SpherePhasePoint`. -/
theorem existsUnique_reducedSphereSolution (P : MBEParams) {A_ext : ℝ → ℝ}
    (hA_ext : ContinuousOn A_ext (Ici 0)) (Y₀ : SpherePhasePoint) :
    ∃ γ : ℝ → ℂ × EuclideanSpace ℝ (Fin 3),
      (∀ t ≥ 0, HasDerivWithinAt γ (sphereMBEField P A_ext t (γ t).1 (γ t).2) (Ici 0) t) ∧
      γ 0 = (Y₀.1, Y₀.2.1) ∧
      (∀ t ≥ 0, (γ t).2 ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ∀ δ : ℝ → ℂ × EuclideanSpace ℝ (Fin 3),
        (∀ t ≥ 0, HasDerivWithinAt δ (sphereMBEField P A_ext t (δ t).1 (δ t).2) (Ici 0) t) →
        δ 0 = (Y₀.1, Y₀.2.1) → ∀ t ≥ 0, δ t = γ t :=
  ⟨reducedSphereSol P A_ext Y₀,
    fun _ ht ↦ hasDerivWithinAt_reducedSphereSol P hA_ext Y₀ ht,
    reducedSphereSol_zero P A_ext Y₀,
    fun t _ ↦ reducedSphereSol_mem_sphere P A_ext Y₀ t,
    fun _ hδ hδ0 _ ht ↦ eq_reducedSphereSol_of_hasDerivWithinAt hA_ext hδ hδ0 ht⟩

end ReducedODE

/-! ### 4. North and South Pole Stereographic Charts, Reduced ODEs, and Erratum Witness -/

section StereographicCharts

/-- North Pole stereographic coordinate `Q = affineChart 0 (mk 1 C) 0 = C₂ / C₁` (`\ref{Sp}`). -/
noncomputable def northStereo (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ℂ :=
  TauCeti.ComplexProjectiveSpace.affineChart 0 (mk 1 C) 0
lemma northStereo_def (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    northStereo C = TauCeti.ComplexProjectiveSpace.affineChart 0 (mk 1 C) 0 := rfl

@[simp, grind =] theorem northStereo_eq_div (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    northStereo C = C.1 1 / C.1 0 := by rw [northStereo_def, affineChart_apply, ratio_mk]; rfl

@[grind =] theorem northStereo_circle (c : sphere (0 : ℂ) 1)
    (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : northStereo (c • C) = northStereo C := by
  rw [northStereo_def, northStereo_def, mk_smul]

/-- Complex stereographic projection from the north pole on `ℝ³` (`\ref{Sp}`). -/
noncomputable def northStereoOfSphere (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) / ((1 : ℂ) - (y 2 : ℂ))
lemma northStereoOfSphere_def (y : EuclideanSpace ℝ (Fin 3)) :
    northStereoOfSphere y = ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) / ((1 : ℂ) - (y 2 : ℂ)) := rfl

/-- South Pole stereographic coordinate `σ = conj (C₁ / C₂)` (`\ref{Sps}`). -/
noncomputable def southStereo (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : ℂ :=
  starRingEnd ℂ (TauCeti.ComplexProjectiveSpace.affineChart 1 (mk 1 C) 0)
lemma southStereo_def (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    southStereo C = starRingEnd ℂ (TauCeti.ComplexProjectiveSpace.affineChart 1 (mk 1 C) 0) := rfl

@[simp, grind =] theorem southStereo_eq_conj_div (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    southStereo C = starRingEnd ℂ (C.1 0 / C.1 1) := by
  rw [southStereo_def, affineChart_apply, ratio_mk]; rfl

@[grind =] theorem southStereo_circle (c : sphere (0 : ℂ) 1)
    (C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : southStereo (c • C) = southStereo C := by
  rw [southStereo_def, southStereo_def, mk_smul]

/-- Complex stereographic projection from the south pole on `ℝ³` (`\ref{Sps}`). -/
noncomputable def southStereoOfSphere (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) / ((1 : ℂ) + (y 2 : ℂ))
lemma southStereoOfSphere_def (y : EuclideanSpace ℝ (Fin 3)) :
    southStereoOfSphere y = ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) / ((1 : ℂ) + (y 2 : ℂ)) := rfl

theorem northStereo_eq_northStereoOfSphere {C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hC : C.1 0 ≠ 0) : northStereo C = northStereoOfSphere (hopfVec C.1) := by
  have hv : mk 1 C ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩ := fun h ↦ by
    have h0 := (mk_mem_affineOpen_iff 0 C).2 hC
    rw [mem_affineOpen_zero_iff_ne_northPole, h, cpOneHomeomorphSphere_mk_single_one] at h0
    exact h0 rfl
  rw [northStereo_eq_div, northStereoOfSphere_def, hopfVec_stereo_north_complex hv]

theorem southStereo_eq_southStereoOfSphere {C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hC : C.1 1 ≠ 0) : southStereo C = southStereoOfSphere (hopfVec C.1) := by
  have hv : mk 1 C ≠ basePoint 1 := fun h ↦ by
    have h1 := (mk_mem_affineOpen_iff 1 C).2 hC
    rw [mem_affineOpen_one_iff_ne_southPole, h, cpOneHomeomorphSphere_basePoint] at h1
    exact h1 rfl
  rw [southStereo_eq_conj_div, southStereoOfSphere_def, hopfVec_stereo_south_complex hv]

/-- Compatibility of `northStereoOfSphere` with Mathlib's `stereographic` at `northPole3`. -/
theorem stereographic_northPole3_eq_northStereo {C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hC : C.1 0 ≠ 0) :
    let st := ((stereographic (norm_eq_of_mem_sphere northPole3) (hopfSphereMap C) : _) :
      EuclideanSpace ℝ (Fin 3))
    st 0 = 2 * (northStereo C).re ∧ st 1 = 2 * (northStereo C).im ∧ st 2 = 0 := by
  have hv : mk 1 C ≠ mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩ := fun h ↦ by
    have h0 := (mk_mem_affineOpen_iff 0 C).2 hC
    rw [mem_affineOpen_zero_iff_ne_northPole, h, cpOneHomeomorphSphere_mk_single_one] at h0
    exact h0 rfl
  exact ⟨stereographic_northPole3_hopfSphereMap_apply_zero hv,
    stereographic_northPole3_hopfSphereMap_apply_one hv,
    stereographic_northPole3_hopfSphereMap_apply_two C⟩

/-- Compatibility of `southStereoOfSphere` with Mathlib's `stereographic` at `southPole3`. -/
theorem stereographic_southPole3_eq_southStereo {C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hC : C.1 1 ≠ 0) :
    let st := ((stereographic (norm_eq_of_mem_sphere southPole3) (hopfSphereMap C) : _) :
      EuclideanSpace ℝ (Fin 3))
    st 0 = 2 * (southStereo C).re ∧ st 1 = 2 * (southStereo C).im ∧ st 2 = 0 := by
  have hv : mk 1 C ≠ basePoint 1 := fun h ↦ by
    have h1 := (mk_mem_affineOpen_iff 1 C).2 hC
    rw [mem_affineOpen_one_iff_ne_southPole, h, cpOneHomeomorphSphere_basePoint] at h1
    exact h1 rfl
  refine ⟨?_, ?_, stereographic_southPole3_hopfSphereMap_apply_two C⟩
  · rw [stereographic_southPole3_hopfSphereMap_apply_zero hv, southStereo_def, Complex.conj_re]
  · rw [stereographic_southPole3_hopfSphereMap_apply_one hv, southStereo_def, Complex.conj_im]
    ring

private lemma sphere_sq_sum_eq_one {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
  have hsq : ‖y‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 hy, one_pow]
  rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq

/-- Squared norm identity `‖Q‖² = (1 + y₂) / (1 - y₂)` on `S² \ {northPole3}`. -/
theorem normSq_northStereoOfSphere {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ 1) :
    ‖northStereoOfSphere y‖ ^ 2 = (1 + y 2) / (1 - y 2) := by
  have h1 : 1 - y 2 ≠ 0 := sub_ne_zero.2 hy2.symm
  have hnum : ‖(y 0 : ℂ) + Complex.I * (y 1 : ℂ)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hsum : y 0 ^ 2 + y 1 ^ 2 = (1 - y 2) * (1 + y 2) := by linarith [sphere_sq_sum_eq_one hy]
  rw [northStereoOfSphere_def, norm_div, div_pow, hnum, hsum,
    show (1 : ℂ) - (y 2 : ℂ) = ((1 - y 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  field_simp [h1]

/-- Stereographic sphere height identities (`\ref{Z3}`, `\ref{IS}`) on `S² \ {northPole3}`. -/
theorem one_sub_two_eq_div_normSq_northStereo {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ 1) :
    1 - y 2 = 2 / (‖northStereoOfSphere y‖ ^ 2 + 1) := by
  have h1 : 1 - y 2 ≠ 0 := sub_ne_zero.2 hy2.symm
  rw [normSq_northStereoOfSphere hy hy2]; field_simp [h1]; ring

theorem two_eq_normSq_northStereo_sub_one_div {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ 1) :
    y 2 = (‖northStereoOfSphere y‖ ^ 2 - 1) / (‖northStereoOfSphere y‖ ^ 2 + 1) := by
  have h1 : 1 - y 2 ≠ 0 := sub_ne_zero.2 hy2.symm
  rw [normSq_northStereoOfSphere hy hy2]; field_simp [h1]; ring

theorem complex_horiz_eq_northStereo_div {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ 1) :
    (y 0 : ℂ) + Complex.I * (y 1 : ℂ) =
      2 * northStereoOfSphere y / ((‖northStereoOfSphere y‖ ^ 2 + 1 : ℝ) : ℂ) := by
  have hden : (1 : ℂ) - (y 2 : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (y 2 : ℂ) = ((1 - y 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hy2.symm)
  have h1 : (1 : ℂ) - (y 2 : ℂ) = (2 : ℂ) / ((‖northStereoOfSphere y‖ ^ 2 + 1 : ℝ) : ℂ) := by
    have hr := congrArg Complex.ofReal (one_sub_two_eq_div_normSq_northStereo hy hy2)
    push_cast at hr ⊢; exact hr
  have hlhs : (y 0 : ℂ) + Complex.I * (y 1 : ℂ) =
      northStereoOfSphere y * ((1 : ℂ) - (y 2 : ℂ)) := by
    rw [northStereoOfSphere_def, div_mul_cancel₀ _ hden]
  have hpos : ((‖northStereoOfSphere y‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  rw [hlhs, h1]; field_simp [hpos]

/-- Hemisphere characterization (`\ref{Sdiff}`, `\ref{IS2}`): `y 2 ≷ 0 ↔ ‖Q‖ ≷ 1`. -/
theorem hemisphere_iff_norm_northStereo {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ 1) :
    (0 < y 2 ↔ 1 < ‖northStereoOfSphere y‖) ∧ (y 2 < 0 ↔ ‖northStereoOfSphere y‖ < 1) := by
  have hpos : 0 < ‖northStereoOfSphere y‖ ^ 2 + 1 := by positivity
  have hy_eq := two_eq_normSq_northStereo_sub_one_div hy hy2
  have hnn : 0 ≤ ‖northStereoOfSphere y‖ := norm_nonneg _
  constructor
  · rw [hy_eq, div_pos_iff_of_pos_right hpos, sub_pos,
      ← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hnn, one_pow]
  · rw [hy_eq, div_neg_iff]; constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact absurd h (not_lt.2 hpos.le)
      · have hsq : ‖northStereoOfSphere y‖ ^ 2 < 1 ^ 2 := by linarith
        exact (sq_lt_sq₀ hnn (by norm_num)).mp hsq
    · intro hlt; right; exact ⟨by nlinarith [sq_lt_sq₀ hnn (by norm_num) |>.mpr hlt], hpos⟩

/-- Orbit populations, `hopfZ`, and `populationInversion` in terms of `Q = northStereo C`
(`\ref{IS}`, `\ref{HMB2M}`). -/
theorem normSq_C_and_hopfZ_of_northStereo {C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (hC : C.1 0 ≠ 0) :
    let Q := northStereo C
    ‖C.1 0‖ ^ 2 = 1 / (‖Q‖ ^ 2 + 1) ∧
    ‖C.1 1‖ ^ 2 = ‖Q‖ ^ 2 / (‖Q‖ ^ 2 + 1) ∧
    hopfZ (C.1 0) (C.1 1) = Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ) ∧
    populationInversion (C.1 0) (C.1 1) = (‖Q‖ ^ 2 - 1) / (‖Q‖ ^ 2 + 1) := by
  intro Q
  have h1 : ‖C.1 0‖ ^ 2 + ‖C.1 1‖ ^ 2 = 1 := by
    have hsq : ‖C.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 C.2, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  have h0_pos : 0 < ‖C.1 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hC)
  have hQ_sq : ‖Q‖ ^ 2 = ‖C.1 1‖ ^ 2 / ‖C.1 0‖ ^ 2 := by
    dsimp [Q]; rw [northStereo_eq_div, norm_div, div_pow]
  have hden_pos : 0 < ‖C.1 1‖ ^ 2 / ‖C.1 0‖ ^ 2 + 1 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQ_sq]; field_simp [h0_pos.ne', hden_pos.ne']; linarith
  · rw [hQ_sq]; field_simp [h0_pos.ne', hden_pos.ne']
    rw [add_comm (‖C.1 1‖ ^ 2) (‖C.1 0‖ ^ 2), h1, mul_one]
  · have hden_r : ‖Q‖ ^ 2 + 1 = (‖C.1 0‖ ^ 2)⁻¹ := by
      rw [hQ_sq]; field_simp [h0_pos.ne']; linarith
    have hden_c : ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ) = (((‖C.1 0‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
      rw [hden_r]; push_cast; rfl
    rw [hden_c, div_inv_eq_mul, hopfZ_def, ← conj_mul_self_eq (C.1 0)]
    dsimp [Q]; rw [northStereo_eq_div]; field_simp [hC]
  · rw [hQ_sq, populationInversion_def]; field_simp [h0_pos.ne', hden_pos.ne']
    rw [add_comm (‖C.1 1‖ ^ 2) (‖C.1 0‖ ^ 2), h1, mul_one]

/-- South Pole squared norm identity `‖σ‖² = (1 - y₂) / (1 + y₂)` on `S² \ {southPole3}`. -/
theorem normSq_southStereoOfSphere {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ -1) :
    ‖southStereoOfSphere y‖ ^ 2 = (1 - y 2) / (1 + y 2) := by
  have h1 : 1 + y 2 ≠ 0 := by intro h; exact hy2 (by linarith)
  have hnum : ‖(y 0 : ℂ) + Complex.I * (y 1 : ℂ)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  have hsum : y 0 ^ 2 + y 1 ^ 2 = (1 + y 2) * (1 - y 2) := by linarith [sphere_sq_sum_eq_one hy]
  rw [southStereoOfSphere_def, norm_div, div_pow, hnum, hsum,
    show (1 : ℂ) + (y 2 : ℂ) = ((1 + y 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  field_simp [h1]

theorem one_add_two_eq_div_normSq_southStereo {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ -1) :
    1 + y 2 = 2 / (‖southStereoOfSphere y‖ ^ 2 + 1) := by
  have h1 : 1 + y 2 ≠ 0 := by intro h; exact hy2 (by linarith)
  rw [normSq_southStereoOfSphere hy hy2]; field_simp [h1]; ring

theorem complex_horiz_eq_southStereo_div {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y 2 ≠ -1) :
    (y 0 : ℂ) + Complex.I * (y 1 : ℂ) =
      2 * southStereoOfSphere y / ((‖southStereoOfSphere y‖ ^ 2 + 1 : ℝ) : ℂ) := by
  have hden : (1 : ℂ) + (y 2 : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) + (y 2 : ℂ) = ((1 + y 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (by intro h; exact hy2 (by linarith))
  have h1 : (1 : ℂ) + (y 2 : ℂ) = (2 : ℂ) / ((‖southStereoOfSphere y‖ ^ 2 + 1 : ℝ) : ℂ) := by
    have hr := congrArg Complex.ofReal (one_add_two_eq_div_normSq_southStereo hy hy2)
    push_cast at hr ⊢; exact hr
  have hlhs : (y 0 : ℂ) + Complex.I * (y 1 : ℂ) =
      southStereoOfSphere y * ((1 : ℂ) + (y 2 : ℂ)) := by
    rw [southStereoOfSphere_def, div_mul_cancel₀ _ hden]
  have hpos : ((‖southStereoOfSphere y‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (by positivity)
  rw [hlhs, h1]; field_simp [hpos]

/-- Chart overlap transition law `Q = 1 / conj σ` (`\ref{rNS}`) on `S³`. -/
theorem northStereo_eq_inv_conj_southStereo {C : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h0 : C.1 0 ≠ 0) (h1 : C.1 1 ≠ 0) :
    northStereo C = 1 / starRingEnd ℂ (southStereo C) := by
  rw [northStereo_eq_div, southStereo_eq_conj_div, Complex.conj_conj]; field_simp [h0, h1]

/-- Chart overlap transition law `Q = 1 / conj σ` (`\ref{rNS}`) on `S²`. -/
theorem northStereoOfSphere_eq_inv_conj_southStereoOfSphere {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hyN : y 2 ≠ 1) (hyS : y 2 ≠ -1) :
    northStereoOfSphere y = 1 / starRingEnd ℂ (southStereoOfSphere y) := by
  rw [northStereoOfSphere_def, southStereoOfSphere_def]
  simp only [map_div₀, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hdenN : (1 : ℂ) - (y 2 : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (y 2 : ℂ) = ((1 - y 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hyN.symm)
  have hsum : y 0 ^ 2 + y 1 ^ 2 = (1 - y 2) * (1 + y 2) := by linarith [sphere_sq_sum_eq_one hy]
  have hprod : ((y 0 : ℂ) + Complex.I * (y 1 : ℂ)) * ((y 0 : ℂ) - Complex.I * (y 1 : ℂ)) =
      ((1 - y 2 : ℝ) : ℂ) * ((1 + y 2 : ℝ) : ℂ) := by
    have hr := congrArg Complex.ofReal hsum
    calc _ = (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 := by ring_nf; rw [Complex.I_sq]; ring
      _ = ((1 - y 2 : ℝ) : ℂ) * ((1 + y 2 : ℝ) : ℂ) := by push_cast at hr ⊢; exact hr
  have hconj_ne : (y 0 : ℂ) - Complex.I * (y 1 : ℂ) ≠ 0 := fun h ↦ by
    have h0 : ((1 - y 2 : ℝ) : ℂ) * ((1 + y 2 : ℝ) : ℂ) = 0 := by rw [← hprod, h, mul_zero]
    rcases mul_eq_zero.1 h0 with hN | hS
    · exact hyN (by linarith [Complex.ofReal_eq_zero.1 hN])
    · exact hyS (by linarith [Complex.ofReal_eq_zero.1 hS])
  have hsub : (y 0 : ℂ) + -Complex.I * (y 1 : ℂ) = (y 0 : ℂ) - Complex.I * (y 1 : ℂ) := by ring
  rw [hsub]; field_simp [hdenN, hconj_ne]
  have hsum_c : (y 0 : ℂ) ^ 2 + (y 1 : ℂ) ^ 2 + (y 2 : ℂ) ^ 2 = 1 := by
    exact_mod_cast sphere_sq_sum_eq_one hy
  ring_nf; rw [Complex.I_sq]; linear_combination hsum_c

/-- North Pole stereographic reduced Maxwell--Bloch vector field (`\ref{ItS1}`, `\ref{HMB2M}`,
`\ref{syst}`). -/
noncomputable def northReducedField (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M Q : ℂ) : ℂ × ℂ :=
  (-Complex.I * ((P.Ω : ℂ) * M + (P.γ : ℂ) * (M.im : ℂ) -
      ((P.vkaTilde : ℂ) * ((Q.im / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ))),
    -Complex.I * (P.ω : ℂ) * Q - ((P.b * (M.re + A_ext t) : ℝ) : ℂ) * (Q ^ 2 + 1))

lemma northReducedField_def (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M Q : ℂ) :
    northReducedField P A_ext t M Q =
      (-Complex.I * ((P.Ω : ℂ) * M + (P.γ : ℂ) * (M.im : ℂ) -
          ((P.vkaTilde : ℂ) * ((Q.im / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ))),
        -Complex.I * (P.ω : ℂ) * Q - ((P.b * (M.re + A_ext t) : ℝ) : ℂ) * (Q ^ 2 + 1)) := rfl

private lemma two_mul_im_div_normSq_add_one (C₁ C₂ : ℂ) (hC₁ : C₁ ≠ 0)
    (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) :
    2 * (starRingEnd ℂ C₁ * C₂).im = 2 * ((C₂ / C₁).im / (‖C₂ / C₁‖ ^ 2 + 1)) := by
  have h0_pos : 0 < ‖C₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hC₁)
  have hdiv : C₂ / C₁ = (starRingEnd ℂ C₁ * C₂) / ((‖C₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [← conj_mul_self_eq C₁]; field_simp [hC₁]
  have him : (C₂ / C₁).im = (starRingEnd ℂ C₁ * C₂).im / ‖C₁‖ ^ 2 := by
    rw [hdiv, Complex.div_ofReal_im]
  rw [him, norm_div, div_pow]; field_simp [h0_pos.ne']
  rw [add_comm (‖C₂‖ ^ 2) (‖C₁‖ ^ 2), hC, mul_one]

private lemma im_add_mul_I (a b : ℝ) : ((a : ℂ) + Complex.I * (b : ℂ)).im = b := by simp
private lemma im_two_mul_div_ofReal (z : ℂ) (r : ℝ) :
    (2 * z / (r : ℂ)).im = 2 * z.im / r := by
  rw [Complex.div_ofReal_im]; simp [mul_div_assoc]

/-- Derivation of the North Pole reduced system (`\ref{ItS1}`, `\ref{syst}`) directly from an
MBE solution `X` when `C₁(t) ≠ 0` and `‖C₁(t)‖² + ‖C₂(t)‖² = 1`. -/
theorem hasDerivWithinAt_northReduced_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ}
    {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s)
    (hC₁ : (X t).2.2.1 ≠ 0) (hC : ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 = 1) :
    let M : ℝ → ℂ := fun τ ↦ maxwellComplex P (X τ).1 (X τ).2.1
    let Q : ℝ → ℂ := fun τ ↦ (X τ).2.2.2 / (X τ).2.2.1
    HasDerivWithinAt (fun τ ↦ (M τ, Q τ)) (northReducedField P A_ext t (M t) (Q t)) s t := by
  intro M Q
  have hM0 := hasDerivWithinAt_maxwellComplex_of_isMBESolutionOn hX ht
  have hM : HasDerivWithinAt M (northReducedField P A_ext t (M t) (Q t)).1 s t := by
    refine hM0.congr_deriv ?_
    rw [northReducedField_def]
    rw [show (P.vkaTilde : ℂ) = 2 * (P.c : ℂ) * ((P.p : ℂ) * (P.ω : ℂ)) / (P.Ω : ℂ) by
      rw [MBEParams.vkaTilde_def, MBEParams.vka_def]; push_cast; rfl]
    have him := two_mul_im_div_normSq_add_one (X t).2.2.1 (X t).2.2.2 hC₁ hC
    have hr : 2 * P.c * P.p * P.ω * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω =
        (2 * P.c * P.p * P.ω / P.Ω) * ((Q t).im / (‖Q t‖ ^ 2 + 1)) := by
      dsimp [Q]
      rw [show 2 * P.c * P.p * P.ω * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω =
        (P.c * P.p * P.ω / P.Ω) * (2 * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im) by ring, him]
      ring
    have hc : ((2 * P.c * P.p * P.ω *
          (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω : ℝ) : ℂ) =
        (2 * (P.c : ℂ) * (P.p : ℂ) * (P.ω : ℂ) / (P.Ω : ℂ)) *
          (((Q t).im / (‖Q t‖ ^ 2 + 1) : ℝ) : ℂ) := by
      rw [hr]; simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hc]; ring
  rcases (isMBESolutionOn_iff P A_ext X s).mp hX t ht with ⟨_, _, dC₁, dC₂⟩
  have hQ : HasDerivWithinAt Q (northReducedField P A_ext t (M t) (Q t)).2 s t := by
    refine (dC₂.div dC₁ hC₁).congr_deriv ?_
    dsimp [Q, northReducedField]
    rw [MBEParams.ω_def, MBEParams.b_def, coupling_def, maxwellComplex_re]
    push_cast; field_simp [hC₁]; ring
  exact hM.prodMk hQ

/-- Derivation of the North Pole reduced system (`\ref{ItS1}`, `\ref{syst}`) along any solution
of `sphereMBEField` avoiding `northPole3`. -/
theorem hasDerivWithinAt_northReduced_of_sphereMBE {P : MBEParams} {A_ext : ℝ → ℝ}
    {M : ℝ → ℂ} {y : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hsol : HasDerivWithinAt (fun τ ↦ (M τ, y τ)) (sphereMBEField P A_ext t (M t) (y t)) s t)
    (hy : y t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y t 2 ≠ 1) :
    let Q : ℝ → ℂ := fun τ ↦ northStereoOfSphere (y τ)
    HasDerivWithinAt (fun τ ↦ (M τ, Q τ)) (northReducedField P A_ext t (M t) (Q t)) s t := by
  intro Q
  have hM0 : HasDerivWithinAt M (sphereMBEField P A_ext t (M t) (y t)).1 s t := hsol.fst
  have hyi := hasDerivWithinAt_euclidean3_iff.1 hsol.snd
  have hy1_im : y t 1 = 2 * (Q t).im / (‖Q t‖ ^ 2 + 1) := by
    have h := congrArg Complex.im (complex_horiz_eq_northStereo_div hy hy2)
    rw [im_add_mul_I, im_two_mul_div_ofReal] at h; exact h
  have hM : HasDerivWithinAt M (northReducedField P A_ext t (M t) (Q t)).1 s t := by
    refine hM0.congr_deriv ?_
    rw [sphereMBEField_fst, northReducedField_def, MBEParams.vkaTilde_def, hy1_im]
    push_cast; ring
  have hW : HasDerivWithinAt (fun τ ↦ (y τ 0 : ℂ) + Complex.I * (y τ 1 : ℂ))
      (((sphereMBEField P A_ext t (M t) (y t)).2 0 : ℝ) +
        Complex.I * ((sphereMBEField P A_ext t (M t) (y t)).2 1 : ℝ)) s t :=
    (hyi 0).ofReal_comp.add (((hyi 1).ofReal_comp).const_mul Complex.I)
  have hD : HasDerivWithinAt (fun τ ↦ (1 : ℂ) - (y τ 2 : ℂ))
      (-((sphereMBEField P A_ext t (M t) (y t)).2 2 : ℂ)) s t :=
    ((hasDerivWithinAt_const t s (1 : ℂ)).sub (hyi 2).ofReal_comp).congr_deriv (zero_sub _)
  have hD_ne : (1 : ℂ) - (y t 2 : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (y t 2 : ℂ) = ((1 - y t 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hy2.symm)
  have hQ : HasDerivWithinAt Q (northReducedField P A_ext t (M t) (Q t)).2 s t := by
    refine (hW.div hD hD_ne).congr_deriv ?_
    dsimp [Q, northStereoOfSphere, northReducedField]
    have hsum : ((y t 0 : ℂ) ^ 2 + (y t 1 : ℂ) ^ 2 + (y t 2 : ℂ) ^ 2) = 1 := by
      exact_mod_cast sphere_sq_sum_eq_one hy
    push_cast; field_simp [hD_ne]
    ring_nf; rw [Complex.I_sq]
    linear_combination -(P.b * ((M t).re + A_ext t) : ℂ) * hsum
  exact hM.prodMk hQ

/-- Corrected South Pole stereographic reduced Maxwell--Bloch vector field (`\ref{ItS1s}` with
corrected linear frequency sign `-i ω σ`). -/
noncomputable def southReducedField (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M σ : ℂ) : ℂ × ℂ :=
  (-Complex.I * ((P.Ω : ℂ) * M + (P.γ : ℂ) * (M.im : ℂ) -
      ((P.vkaTilde : ℂ) * ((σ.im / (‖σ‖ ^ 2 + 1) : ℝ) : ℂ))),
    -Complex.I * (P.ω : ℂ) * σ + ((P.b * (M.re + A_ext t) : ℝ) : ℂ) * (σ ^ 2 + 1))

lemma southReducedField_def (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M σ : ℂ) :
    southReducedField P A_ext t M σ =
      (-Complex.I * ((P.Ω : ℂ) * M + (P.γ : ℂ) * (M.im : ℂ) -
          ((P.vkaTilde : ℂ) * ((σ.im / (‖σ‖ ^ 2 + 1) : ℝ) : ℂ))),
        -Complex.I * (P.ω : ℂ) * σ + ((P.b * (M.re + A_ext t) : ℝ) : ℂ) * (σ ^ 2 + 1)) := rfl

private lemma two_mul_im_div_normSq_add_one_south (C₁ C₂ : ℂ) (hC₂ : C₂ ≠ 0)
    (hC : ‖C₁‖ ^ 2 + ‖C₂‖ ^ 2 = 1) :
    2 * (starRingEnd ℂ C₁ * C₂).im =
      2 * ((starRingEnd ℂ (C₁ / C₂)).im / (‖starRingEnd ℂ (C₁ / C₂)‖ ^ 2 + 1)) := by
  have h2_pos : 0 < ‖C₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hC₂)
  have hdiv : starRingEnd ℂ (C₁ / C₂) = (starRingEnd ℂ C₁ * C₂) / ((‖C₂‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_div₀, ← conj_mul_self_eq C₂]; field_simp [hC₂, (map_ne_zero (starRingEnd ℂ)).2 hC₂]
  have him : (starRingEnd ℂ (C₁ / C₂)).im = (starRingEnd ℂ C₁ * C₂).im / ‖C₂‖ ^ 2 := by
    rw [hdiv, Complex.div_ofReal_im]
  rw [him, Complex.norm_conj, norm_div, div_pow]; field_simp [h2_pos.ne']; rw [hC, mul_one]

/-- Derivation of the corrected South Pole reduced system (`\ref{ItS1s}`) from an MBE solution
`X` when `C₂(t) ≠ 0` and `‖C₁(t)‖² + ‖C₂(t)‖² = 1`. -/
theorem hasDerivWithinAt_southReduced_of_isMBESolutionOn {P : MBEParams} {A_ext : ℝ → ℝ}
    {X : ℝ → AmbientState} {s : Set ℝ} (hX : IsMBESolutionOn P A_ext X s) {t : ℝ} (ht : t ∈ s)
    (hC₂ : (X t).2.2.2 ≠ 0) (hC : ‖(X t).2.2.1‖ ^ 2 + ‖(X t).2.2.2‖ ^ 2 = 1) :
    let M : ℝ → ℂ := fun τ ↦ maxwellComplex P (X τ).1 (X τ).2.1
    let σ : ℝ → ℂ := fun τ ↦ starRingEnd ℂ ((X τ).2.2.1 / (X τ).2.2.2)
    HasDerivWithinAt (fun τ ↦ (M τ, σ τ)) (southReducedField P A_ext t (M t) (σ t)) s t := by
  intro M σ
  have hM0 := hasDerivWithinAt_maxwellComplex_of_isMBESolutionOn hX ht
  have hM : HasDerivWithinAt M (southReducedField P A_ext t (M t) (σ t)).1 s t := by
    refine hM0.congr_deriv ?_
    rw [southReducedField_def]
    rw [show (P.vkaTilde : ℂ) = 2 * (P.c : ℂ) * ((P.p : ℂ) * (P.ω : ℂ)) / (P.Ω : ℂ) by
      rw [MBEParams.vkaTilde_def, MBEParams.vka_def]; push_cast; rfl]
    have him := two_mul_im_div_normSq_add_one_south (X t).2.2.1 (X t).2.2.2 hC₂ hC
    have hr : 2 * P.c * P.p * P.ω * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω =
        (2 * P.c * P.p * P.ω / P.Ω) * ((σ t).im / (‖σ t‖ ^ 2 + 1)) := by
      change _ = (2 * P.c * P.p * P.ω / P.Ω) *
        ((starRingEnd ℂ ((X t).2.2.1 / (X t).2.2.2)).im /
          (‖starRingEnd ℂ ((X t).2.2.1 / (X t).2.2.2)‖ ^ 2 + 1))
      rw [show 2 * P.c * P.p * P.ω * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω =
        (P.c * P.p * P.ω / P.Ω) * (2 * (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im) by ring, him]
      ring
    have hc : ((2 * P.c * P.p * P.ω *
          (starRingEnd ℂ (X t).2.2.1 * (X t).2.2.2).im / P.Ω : ℝ) : ℂ) =
        (2 * (P.c : ℂ) * (P.p : ℂ) * (P.ω : ℂ) / (P.Ω : ℂ)) *
          (((σ t).im / (‖σ t‖ ^ 2 + 1) : ℝ) : ℂ) := by
      rw [hr]; simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [hc]; ring
  rcases (isMBESolutionOn_iff P A_ext X s).mp hX t ht with ⟨_, _, dC₁, dC₂⟩
  have hσ : HasDerivWithinAt σ (southReducedField P A_ext t (M t) (σ t)).2 s t := by
    refine (hasDerivWithinAt_conj' (dC₁.div dC₂ hC₂)).congr_deriv ?_
    dsimp [σ, southReducedField]
    rw [MBEParams.ω_def, MBEParams.b_def, coupling_def, maxwellComplex_re]
    simp only [map_div₀, map_sub, map_add, map_neg, map_mul, map_pow, Complex.conj_I,
      Complex.conj_ofReal]
    have hconj_ne : starRingEnd ℂ (X t).2.2.2 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hC₂
    push_cast; field_simp [hC₂, hconj_ne]; ring
  exact hM.prodMk hσ

/-- Derivation of the corrected South Pole reduced system (`\ref{ItS1s}`) along any solution
of `sphereMBEField` avoiding `southPole3`. -/
theorem hasDerivWithinAt_southReduced_of_sphereMBE {P : MBEParams} {A_ext : ℝ → ℝ}
    {M : ℝ → ℂ} {y : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hsol : HasDerivWithinAt (fun τ ↦ (M τ, y τ)) (sphereMBEField P A_ext t (M t) (y t)) s t)
    (hy : y t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hy2 : y t 2 ≠ -1) :
    let σ : ℝ → ℂ := fun τ ↦ southStereoOfSphere (y τ)
    HasDerivWithinAt (fun τ ↦ (M τ, σ τ)) (southReducedField P A_ext t (M t) (σ t)) s t := by
  intro σ
  have hM0 : HasDerivWithinAt M (sphereMBEField P A_ext t (M t) (y t)).1 s t := hsol.fst
  have hyi := hasDerivWithinAt_euclidean3_iff.1 hsol.snd
  have hy1_im : y t 1 = 2 * (σ t).im / (‖σ t‖ ^ 2 + 1) := by
    have h := congrArg Complex.im (complex_horiz_eq_southStereo_div hy hy2)
    rw [im_add_mul_I, im_two_mul_div_ofReal] at h; exact h
  have hM : HasDerivWithinAt M (southReducedField P A_ext t (M t) (σ t)).1 s t := by
    refine hM0.congr_deriv ?_
    rw [sphereMBEField_fst, southReducedField_def, MBEParams.vkaTilde_def, hy1_im]
    push_cast; ring
  have hW : HasDerivWithinAt (fun τ ↦ (y τ 0 : ℂ) + Complex.I * (y τ 1 : ℂ))
      (((sphereMBEField P A_ext t (M t) (y t)).2 0 : ℝ) +
        Complex.I * ((sphereMBEField P A_ext t (M t) (y t)).2 1 : ℝ)) s t :=
    (hyi 0).ofReal_comp.add (((hyi 1).ofReal_comp).const_mul Complex.I)
  have hE : HasDerivWithinAt (fun τ ↦ (1 : ℂ) + (y τ 2 : ℂ))
      ((sphereMBEField P A_ext t (M t) (y t)).2 2 : ℂ) s t :=
    ((hasDerivWithinAt_const t s (1 : ℂ)).add (hyi 2).ofReal_comp).congr_deriv (zero_add _)
  have hE_ne : (1 : ℂ) + (y t 2 : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) + (y t 2 : ℂ) = ((1 + y t 2 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.2 (by intro h; exact hy2 (by linarith))
  have hσ : HasDerivWithinAt σ (southReducedField P A_ext t (M t) (σ t)).2 s t := by
    refine (hW.div hE hE_ne).congr_deriv ?_
    dsimp [σ, southStereoOfSphere, southReducedField]
    have hsum : ((y t 0 : ℂ) ^ 2 + (y t 1 : ℂ) ^ 2 + (y t 2 : ℂ) ^ 2) = 1 := by
      exact_mod_cast sphere_sq_sum_eq_one hy
    push_cast; field_simp [hE_ne]
    ring_nf; rw [Complex.I_sq]
    linear_combination (P.b * ((M t).re + A_ext t) : ℂ) * hsum
  exact hM.prodMk hσ

/-! ### 5. Concrete Stereographic Witnesses and `\ref{ItS1s}` Erratum Counterexample -/

/-- Concrete ground-state witness `unitGroundState = (0, 0, (1, 0))`: `Q = 0`, `y = southPole3`,
and `I = -1`. -/
theorem unitGroundState_stereographic_witness (P : MBEParams) :
    reducedToSphere P (piReduce unitGroundState) = (0, southPole3) ∧
      northStereo unitGroundState.2.2 = 0 ∧
      populationInversion unitGroundState.C₁ unitGroundState.C₂ = -1 := by
  have hA : unitGroundState.A = 0 := rfl; have hB : unitGroundState.B = 0 := rfl
  have hC₁ : unitGroundState.C₁ = 1 := rfl; have hC₂ : unitGroundState.C₂ = 0 := rfl
  have h0 : reducedToSphere P (piReduce unitGroundState) = (0, southPole3) := by
    rw [reducedToSphere_piReduce, hA, hB]
    refine Prod.ext (by simp [maxwellComplex_def]) ?_
    ext i; fin_cases i
    · change hopfVec unitGroundState.2.2.1 0 = (southPole3 : EuclideanSpace ℝ (Fin 3)) 0
      rw [hopfVec_apply_zero, show unitGroundState.2.2.1 0 = 1 from hC₁,
        show unitGroundState.2.2.1 1 = 0 from hC₂]; simp
    · change hopfVec unitGroundState.2.2.1 1 = (southPole3 : EuclideanSpace ℝ (Fin 3)) 1
      rw [hopfVec_apply_one, show unitGroundState.2.2.1 0 = 1 from hC₁,
        show unitGroundState.2.2.1 1 = 0 from hC₂]; simp
    · change hopfVec unitGroundState.2.2.1 2 = (southPole3 : EuclideanSpace ℝ (Fin 3)) 2
      rw [hopfVec_apply_two, show unitGroundState.2.2.1 0 = 1 from hC₁,
        show unitGroundState.2.2.1 1 = 0 from hC₂]; simp
  refine ⟨h0, ?_, ?_⟩
  · rw [northStereo_eq_div]; change unitGroundState.C₂ / unitGroundState.C₁ = 0
    rw [hC₁, hC₂, zero_div]
  · rw [populationInversion_def, hC₁, hC₂]; norm_num

/-- Concrete equatorial witness `(0, 0, (1/√2, i/√2))`: `Q = i`, `σ = i`, `Q = 1 / conj σ`,
and `y = (0, 1, 0)`. -/
theorem equatorial_stereographic_witness (P : MBEParams) :
    ∃ X : PhasePoint,
      X.A = 0 ∧ X.B = 0 ∧
      reducedToSphere P (piReduce X) = (0, ⟨EuclideanSpace.single 1 1, by simp⟩) ∧
      northStereo X.2.2 = Complex.I ∧ southStereo X.2.2 = Complex.I ∧
      northStereo X.2.2 = 1 / starRingEnd ℂ (southStereo X.2.2) := by
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hinv : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 := inv_ne_zero hsqrt_ne
  have hnorm : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 + ‖Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 =
      1 := by simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let X := PhasePoint.ofCoords 0 0 ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    (Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) hnorm
  have hXA : X.A = 0 := PhasePoint.ofCoords_A hnorm
  have hXB : X.B = 0 := PhasePoint.ofCoords_B hnorm
  have hXC₁ : X.C₁ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := PhasePoint.ofCoords_C₁ hnorm
  have hXC₂ : X.C₂ = Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := PhasePoint.ofCoords_C₂ hnorm
  have hhopf : hopfSphereMap X.2.2 = ⟨EuclideanSpace.single 1 1, by simp⟩ := by
    have hprod : starRingEnd ℂ (X.2.2.1 0) * X.2.2.1 1 = Complex.I / 2 := by
      change starRingEnd ℂ X.C₁ * X.C₂ = Complex.I / 2
      rw [hXC₁, hXC₂]; simp only [map_inv₀, Complex.conj_ofReal]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_cast
      field_simp [hsqrt_ne]; rw [hsq]
    ext i; fin_cases i
    · change hopfVec X.2.2.1 0 = (EuclideanSpace.single (𝕜 := ℝ) 1 1 : EuclideanSpace ℝ (Fin 3)) 0
      rw [hopfVec_apply_zero, hprod]; simp
    · change hopfVec X.2.2.1 1 = (EuclideanSpace.single (𝕜 := ℝ) 1 1 : EuclideanSpace ℝ (Fin 3)) 1
      rw [hopfVec_apply_one, hprod]; simp
    · change hopfVec X.2.2.1 2 = (EuclideanSpace.single (𝕜 := ℝ) 1 1 : EuclideanSpace ℝ (Fin 3)) 2
      rw [hopfVec_apply_two]; change ‖X.C₂‖ ^ 2 - ‖X.C₁‖ ^ 2 = _; rw [hXC₁, hXC₂]; simp
  have hQ : northStereo X.2.2 = Complex.I := by
    rw [northStereo_eq_div]; change X.C₂ / X.C₁ = Complex.I
    rw [hXC₁, hXC₂, mul_div_cancel_right₀ _ hinv]
  have hσ : southStereo X.2.2 = Complex.I := by
    rw [southStereo_eq_conj_div]; change starRingEnd ℂ (X.C₁ / X.C₂) = Complex.I
    have hd : X.C₁ / X.C₂ = -Complex.I := by rw [hXC₁, hXC₂]; field_simp [hinv]; simp
    rw [hd, map_neg, Complex.conj_I, neg_neg]
  refine ⟨X, hXA, hXB, ?_, hQ, hσ, ?_⟩
  · rw [reducedToSphere_piReduce, hXA, hXB, hhopf]; simp [maxwellComplex_def]
  · rw [hQ, hσ, Complex.conj_I]; simp

/-- Counterexample witnessing the sign discrepancy in `\ref{ItS1s}` of `arXiv:2603.17888v5`:
for `P = unitResonantParams`, zero external field `A_ext = 0`, and initial state
`X₀ = (0, 0, (1/√2, 1/√2))` (`M₀ = 0`, `σ₀ = 1`, `C₂(0) ≠ 0`), the true derivative of
`σ(t) = starRingEnd ℂ (C₁(t) / C₂(t))` at `t = 0` is `-Complex.I * P.ω * σ₀ + 0 = -i`, whereas
the printed `+Complex.I * P.ω * σ₀ + ... = +i` formula fails. -/
theorem southReduced_sign_erratum_counterexample :
    ∃ (P : MBEParams) (A_ext : ℝ → ℝ) (X₀ : PhasePoint),
      X₀.C₂ ≠ 0 ∧
      let X := mbeSol P A_ext X₀
      let σ : ℝ → ℂ := fun t ↦ starRingEnd ℂ ((X t).2.2.1 / (X t).2.2.2)
      IsMBESolution P A_ext X ∧
      HasDerivWithinAt σ
        (-Complex.I * (P.ω : ℂ) * σ 0 +
          ((P.b * ((X 0).1 + A_ext 0) : ℝ) : ℂ) * (σ 0 ^ 2 + 1)) (Ici 0) 0 ∧
      ¬ HasDerivWithinAt σ
        (Complex.I * (P.ω : ℂ) * σ 0 +
          ((P.b * ((X 0).1 + A_ext 0) : ℝ) : ℂ) * (σ 0 ^ 2 + 1)) (Ici 0) 0 := by
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hinv : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 := inv_ne_zero hsqrt_ne
  have hnorm : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 + ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 := by
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let X₀ := PhasePoint.ofCoords 0 0 ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) hnorm
  have hX₀C₁ : X₀.C₁ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := PhasePoint.ofCoords_C₁ hnorm
  have hX₀C₂ : X₀.C₂ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := PhasePoint.ofCoords_C₂ hnorm
  have hX₀A : X₀.A = 0 := PhasePoint.ofCoords_A hnorm
  let A_ext : ℝ → ℝ := fun _ ↦ 0
  have hA : ContinuousOn A_ext (Ici 0) := continuousOn_const
  have hsol := isMBESolution_mbeSol (P := unitResonantParams) hA X₀
  have hX0 := mbeSol_zero unitResonantParams A_ext X₀
  have hC₂0 : (mbeSol unitResonantParams A_ext X₀ 0).2.2.2 ≠ 0 := by
    rw [hX0, PhasePoint.toAmbient_snd_snd_snd, hX₀C₂]; exact hinv
  have hC0 : ‖(mbeSol unitResonantParams A_ext X₀ 0).2.2.1‖ ^ 2 +
      ‖(mbeSol unitResonantParams A_ext X₀ 0).2.2.2‖ ^ 2 = 1 := by
    rw [hX0]; exact X₀.normSq_C_eq_one
  have hderiv : HasDerivWithinAt
      (fun t ↦ starRingEnd ℂ ((mbeSol unitResonantParams A_ext X₀ t).2.2.1 /
        (mbeSol unitResonantParams A_ext X₀ t).2.2.2))
      (southReducedField unitResonantParams A_ext 0
        (maxwellComplex unitResonantParams (mbeSol unitResonantParams A_ext X₀ 0).1
          (mbeSol unitResonantParams A_ext X₀ 0).2.1)
        (starRingEnd ℂ ((mbeSol unitResonantParams A_ext X₀ 0).2.2.1 /
          (mbeSol unitResonantParams A_ext X₀ 0).2.2.2))).2 (Ici 0) 0 :=
    (hasDerivWithinAt_southReduced_of_isMBESolutionOn hsol (mem_Ici.2 le_rfl) hC₂0 hC0).snd
  have hσ0 : starRingEnd ℂ ((mbeSol unitResonantParams A_ext X₀ 0).2.2.1 /
      (mbeSol unitResonantParams A_ext X₀ 0).2.2.2) = 1 := by
    rw [hX0, PhasePoint.toAmbient_snd_snd_fst, PhasePoint.toAmbient_snd_snd_snd, hX₀C₁, hX₀C₂,
      div_self hinv, map_one]
  have hM0 : (maxwellComplex unitResonantParams (mbeSol unitResonantParams A_ext X₀ 0).1
      (mbeSol unitResonantParams A_ext X₀ 0).2.1).re = 0 := by
    rw [maxwellComplex_re, hX0, PhasePoint.toAmbient_fst, hX₀A]
  have hA0 : (mbeSol unitResonantParams A_ext X₀ 0).1 = 0 := by
    rw [hX0, PhasePoint.toAmbient_fst, hX₀A]
  have hω : (unitResonantParams.ω : ℂ) = 1 := by
    have hr : unitResonantParams.ω = 1 := by rw [MBEParams.ω_def]; change (1 : ℝ) - 0 = 1; norm_num
    rw [hr, Complex.ofReal_one]
  refine ⟨unitResonantParams, A_ext, X₀, by rw [hX₀C₂]; exact hinv, hsol, ?_, ?_⟩
  · rw [southReducedField_def] at hderiv; rw [hM0] at hderiv; rw [hA0]; exact hderiv
  · intro hbad
    have heq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hderiv hbad
    dsimp only at heq; rw [southReducedField_def, hσ0, hM0, hA0] at heq
    simp only [A_ext, hω, add_zero, mul_zero, Complex.ofReal_zero, zero_mul, mul_one] at heq
    have him := congrArg Complex.im heq; norm_num at him

end StereographicCharts
end Papers.arxiv_2603_17888
