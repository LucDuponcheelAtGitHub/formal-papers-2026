module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18221.EulerEquations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Two-Parameter Scaling Symmetry of 1D and 2D Compressible Euler Equations

Mathematical formalization of Remark 3.3 and the symmetry-consistent scaling analysis in
Appendix A of Hao Wang, Chi-Wang Shu, and Qi Tang, *LGNO: A Local--Global
Neural Operator for Hyperbolic Conservation Laws* (`arXiv:2606.18221v2`), proved under the standard
Lean axioms:

1. **Two-parameter primitive and conserved scaling actions**: `scalePrim1D`, `scaleCons1D`,
   `scalePrim2D`, and `scaleCons2D` mapping $(\rho, \mathbf{u}, p) \mapsto
   (s\rho, \mathbf{u}/k, (s/k^2)p)$, group-action laws, bundled equivalences, admissibility
   preservation, commutation with `primToCons1D/2D` and `consToPrim1D/2D`, flux/energy/sound-speed
   identities, and exact Mach-number invariance (`machNumber1D_scalePrim1D`,
   `machNumber2D_scalePrim2D`).
2. **Classical and distributional weak PDE scaling equivalences on arbitrary $\Omega$**:
   spatio-temporal trajectory rescalings `rescaleEulerField1D` and `rescaleEulerField`
   ($t \mapsto t/k$) preserving both classical solutions
   (`isClassicalEuler1D_rescaleEulerField1D_iff`, `isClassicalEuler2D_rescaleEulerField_iff`)
   and discontinuous distributional weak solutions
   (`isWeakEuler1D_rescaleEulerField1D_iff`, `isWeakEuler2D_rescaleEulerField_iff`) on the same
   spatial domain $\Omega$ for $s, k > 0$, instantiated on concrete non-constant moving traveling
   entropy waves (`rescaled_entropyWave2D_nonconstant_on_unitSquare2D`).
3. **Two-stage decomposition, rollout conjugation, and integer-$k$ horizon recovery**:
   `scalePrim2D_two_stage`, `iterate_flow_scalePrim2D_conj`,
   `scalePrim2D_rescaleEulerField_nat_mul_dt`, and `rescaleEulerField_final_horizon`.

## Main declarations

- `Papers.arxiv_2606_18221.Euler`: `scalePrim1D`, `scaleCons1D`, `scalePrim2D`, `scaleCons2D`,
  `primToCons1D_scalePrim1D`, `primToCons2D_scalePrim2D`, `machNumber1D_scalePrim1D`,
  `machNumber2D_scalePrim2D`, `rescaleEulerField1D`, `rescaleEulerField`,
  `isClassicalEuler1D_rescaleEulerField1D_iff`, `isClassicalEuler2D_rescaleEulerField_iff`,
  `isWeakEuler1D_rescaleEulerField1D_iff`, `isWeakEuler2D_rescaleEulerField_iff`,
  `rescaled_entropyWave2D_nonconstant_on_unitSquare2D`, `scalePrim2D_two_stage`,
  `iterate_flow_scalePrim2D_conj`, `scalePrim2D_rescaleEulerField_nat_mul_dt`,
  `rescaleEulerField_final_horizon`.

## Source correspondence

- `secs/methods.tex`: Remark 3.3 (lines 355–357).
- `secs/appendix.tex`: Appendix A (`\label{app:euler2d_shock_tests}`,
  lines 127–181).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

namespace Euler

open Filter MeasureTheory NumericalAnalysis.FiniteVolume Set Topology

/-! ### 1. 1D Primitive and Conserved Two-Parameter Scaling Actions -/

/-- Two-parameter 1D primitive scaling $(\rho, u, p) \mapsto (s\rho, u/k, (s/k^2)p)$. -/
noncomputable def scalePrim1D (s k : ℝ) (w : EulerPrim1D) : EulerPrim1D :=
  ⟨s * w.rho, w.u / k, (s / k ^ 2) * w.p⟩
theorem scalePrim1D_def (s k : ℝ) (w : EulerPrim1D) :
    scalePrim1D s k w = ⟨s * w.rho, w.u / k, (s / k ^ 2) * w.p⟩ := by rfl
@[simp, grind =] theorem scalePrim1D_rho (s k : ℝ) (w : EulerPrim1D) :
    (scalePrim1D s k w).rho = s * w.rho := by rfl
@[simp, grind =] theorem scalePrim1D_u (s k : ℝ) (w : EulerPrim1D) :
    (scalePrim1D s k w).u = w.u / k := by rfl
@[simp, grind =] theorem scalePrim1D_p (s k : ℝ) (w : EulerPrim1D) :
    (scalePrim1D s k w).p = (s / k ^ 2) * w.p := by rfl

/-- Two-parameter 1D conserved scaling $(\rho, m, E) \mapsto (s\rho, (s/k)m, (s/k^2)E)$. -/
noncomputable def scaleCons1D (s k : ℝ) (U : EulerCons1D) : EulerCons1D :=
  ⟨s * U.rho, (s / k) * U.m, (s / k ^ 2) * U.energy⟩
theorem scaleCons1D_def (s k : ℝ) (U : EulerCons1D) :
    scaleCons1D s k U = ⟨s * U.rho, (s / k) * U.m, (s / k ^ 2) * U.energy⟩ := by rfl
@[simp, grind =] theorem scaleCons1D_rho (s k : ℝ) (U : EulerCons1D) :
    (scaleCons1D s k U).rho = s * U.rho := by rfl
@[simp, grind =] theorem scaleCons1D_m (s k : ℝ) (U : EulerCons1D) :
    (scaleCons1D s k U).m = (s / k) * U.m := by rfl
@[simp, grind =] theorem scaleCons1D_energy (s k : ℝ) (U : EulerCons1D) :
    (scaleCons1D s k U).energy = (s / k ^ 2) * U.energy := by rfl

@[simp, grind =] theorem scalePrim1D_one_one (w : EulerPrim1D) : scalePrim1D 1 1 w = w := by
  ext <;> simp [scalePrim1D_def]
@[simp, grind =] theorem scalePrim1D_scalePrim1D (s₁ k₁ s₂ k₂ : ℝ) (w : EulerPrim1D) :
    scalePrim1D s₁ k₁ (scalePrim1D s₂ k₂ w) = scalePrim1D (s₁ * s₂) (k₁ * k₂) w := by
  ext <;> simp only [scalePrim1D_rho, scalePrim1D_u, scalePrim1D_p] <;> ring

/-- Two-stage 1D scaling decomposition: density/pressure scaling followed by velocity scaling. -/
theorem scalePrim1D_two_stage (s k : ℝ) (w : EulerPrim1D) :
    scalePrim1D 1 k (scalePrim1D s 1 w) = scalePrim1D s k w := by
  rw [scalePrim1D_scalePrim1D, one_mul, mul_one]

theorem scalePrim1D_inv_cancel_left {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (w : EulerPrim1D) :
    scalePrim1D s⁻¹ k⁻¹ (scalePrim1D s k w) = w := by
  rw [scalePrim1D_scalePrim1D, inv_mul_cancel₀ hs, inv_mul_cancel₀ hk, scalePrim1D_one_one]
theorem scalePrim1D_inv_cancel_right {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (w : EulerPrim1D) :
    scalePrim1D s k (scalePrim1D s⁻¹ k⁻¹ w) = w := by
  rw [scalePrim1D_scalePrim1D, mul_inv_cancel₀ hs, mul_inv_cancel₀ hk, scalePrim1D_one_one]

/-- Pointwise 1D primitive scaling bundled as an equivalence for $s \neq 0$ and $k \neq 0$. -/
noncomputable def scalePrim1DEquiv {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) :
    EulerPrim1D ≃ EulerPrim1D where
  toFun := scalePrim1D s k
  invFun := scalePrim1D s⁻¹ k⁻¹
  left_inv := scalePrim1D_inv_cancel_left hs hk
  right_inv := scalePrim1D_inv_cancel_right hs hk
@[simp, grind =] theorem scalePrim1DEquiv_apply {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (w : EulerPrim1D) : scalePrim1DEquiv hs hk w = scalePrim1D s k w := by rfl
@[simp, grind =] theorem scalePrim1DEquiv_symm_apply {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (w : EulerPrim1D) : (scalePrim1DEquiv hs hk).symm w = scalePrim1D s⁻¹ k⁻¹ w := by rfl

@[simp, grind =] theorem scaleCons1D_one_one (U : EulerCons1D) : scaleCons1D 1 1 U = U := by
  ext <;> simp [scaleCons1D_def]
@[simp, grind =] theorem scaleCons1D_scaleCons1D (s₁ k₁ s₂ k₂ : ℝ) (U : EulerCons1D) :
    scaleCons1D s₁ k₁ (scaleCons1D s₂ k₂ U) = scaleCons1D (s₁ * s₂) (k₁ * k₂) U := by
  ext <;> simp only [scaleCons1D_rho, scaleCons1D_m, scaleCons1D_energy] <;> ring
theorem scaleCons1D_inv_cancel_left {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (U : EulerCons1D) :
    scaleCons1D s⁻¹ k⁻¹ (scaleCons1D s k U) = U := by
  rw [scaleCons1D_scaleCons1D, inv_mul_cancel₀ hs, inv_mul_cancel₀ hk, scaleCons1D_one_one]
theorem scaleCons1D_inv_cancel_right {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (U : EulerCons1D) :
    scaleCons1D s k (scaleCons1D s⁻¹ k⁻¹ U) = U := by
  rw [scaleCons1D_scaleCons1D, mul_inv_cancel₀ hs, mul_inv_cancel₀ hk, scaleCons1D_one_one]

/-- Pointwise 1D conserved scaling bundled as an equivalence for $s \neq 0$ and $k \neq 0$. -/
noncomputable def scaleCons1DEquiv {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) :
    EulerCons1D ≃ EulerCons1D where
  toFun := scaleCons1D s k
  invFun := scaleCons1D s⁻¹ k⁻¹
  left_inv := scaleCons1D_inv_cancel_left hs hk
  right_inv := scaleCons1D_inv_cancel_right hs hk
@[simp, grind =] theorem scaleCons1DEquiv_apply {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (U : EulerCons1D) : scaleCons1DEquiv hs hk U = scaleCons1D s k U := by rfl
@[simp, grind =] theorem scaleCons1DEquiv_symm_apply {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (U : EulerCons1D) : (scaleCons1DEquiv hs hk).symm U = scaleCons1D s⁻¹ k⁻¹ U := by rfl

/-- Physical admissibility preservation under `scalePrim1D` for $s > 0$ and $k \neq 0$. -/
@[grind =] theorem isPhysical_scalePrim1D_iff {s k : ℝ} (hs : 0 < s) (hk : k ≠ 0)
    (w : EulerPrim1D) : (scalePrim1D s k w).IsPhysical ↔ w.IsPhysical := by
  have hsk2 : 0 < s / k ^ 2 := div_pos hs (sq_pos_of_ne_zero hk)
  simp only [EulerPrim1D.isPhysical_iff, scalePrim1D_rho, scalePrim1D_p,
    mul_pos_iff_of_pos_left hs, mul_pos_iff_of_pos_left hsk2]

private lemma internalEnergy1D_scaleCons1D {s : ℝ} (hs : s ≠ 0) (k : ℝ) (U : EulerCons1D) :
    (scaleCons1D s k U).energy - (scaleCons1D s k U).m ^ 2 / (2 * (scaleCons1D s k U).rho) =
      (s / k ^ 2) * (U.energy - U.m ^ 2 / (2 * U.rho)) := by
  simp only [scaleCons1D_energy, scaleCons1D_m, scaleCons1D_rho]
  by_cases hρ : U.rho = 0
  · simp [hρ]
  · by_cases hk : k = 0
    · simp [hk]
    · field_simp [hs, hk, hρ]

/-- Physical admissibility preservation under `scaleCons1D` for $s > 0$ and $k \neq 0$. -/
@[grind =] theorem isPhysical_scaleCons1D_iff {s k : ℝ} (hs : 0 < s) (hk : k ≠ 0)
    (U : EulerCons1D) : (scaleCons1D s k U).IsPhysical ↔ U.IsPhysical := by
  have hsk2 : 0 < s / k ^ 2 := div_pos hs (sq_pos_of_ne_zero hk)
  rw [EulerCons1D.isPhysical_iff, EulerCons1D.isPhysical_iff,
    internalEnergy1D_scaleCons1D hs.ne' k U, scaleCons1D_rho,
    mul_pos_iff_of_pos_left hs, mul_pos_iff_of_pos_left hsk2]

theorem totalEnergy1D_scalePrim1D (γ s k : ℝ) (w : EulerPrim1D) :
    totalEnergy1D γ (scalePrim1D s k w) = (s / k ^ 2) * totalEnergy1D γ w := by
  simp only [totalEnergy1D_def, scalePrim1D_rho, scalePrim1D_u, scalePrim1D_p]; ring

theorem pressureFromCons1D_scaleCons1D (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (k : ℝ) (U : EulerCons1D) :
    pressureFromCons1D γ (scaleCons1D s k U) = (s / k ^ 2) * pressureFromCons1D γ U := by
  rw [pressureFromCons1D_def, pressureFromCons1D_def, internalEnergy1D_scaleCons1D hs k U]; ring

/-- Exact commutation of `primToCons1D` with two-parameter scaling. -/
theorem primToCons1D_scalePrim1D (γ s k : ℝ) (w : EulerPrim1D) :
    primToCons1D γ (scalePrim1D s k w) = scaleCons1D s k (primToCons1D γ w) := by
  ext
  · simp
  · simp; ring
  · simp [totalEnergy1D_scalePrim1D]

/-- Exact commutation of `consToPrim1D` with two-parameter scaling for $s \neq 0$. -/
theorem consToPrim1D_scaleCons1D (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (k : ℝ) (U : EulerCons1D) :
    consToPrim1D γ (scaleCons1D s k U) = scalePrim1D s k (consToPrim1D γ U) := by
  ext
  · simp
  · simp only [consToPrim1D_u, scaleCons1D_m, scaleCons1D_rho, scalePrim1D_u]
    by_cases hρ : U.rho = 0
    · simp [hρ]
    · by_cases hk : k = 0
      · simp [hk]
      · field_simp [hs, hk, hρ]
  · simp [pressureFromCons1D_scaleCons1D γ hs k U]

theorem soundSpeed1D_scalePrim1D {γ s k : ℝ} (hs : 0 < s) (hk : 0 < k) (hγ : 0 < γ)
    {w : EulerPrim1D} (hw : w.IsPhysical) :
    soundSpeed1D γ (scalePrim1D s k w) = soundSpeed1D γ w / k := by
  rcases (EulerPrim1D.isPhysical_iff w).mp hw with ⟨hρ, hp⟩
  have hgp : 0 ≤ γ * w.p / w.rho := div_nonneg (mul_nonneg hγ.le hp.le) hρ.le
  have harg : γ * (scalePrim1D s k w).p / (scalePrim1D s k w).rho = (γ * w.p / w.rho) / k ^ 2 := by
    simp only [scalePrim1D_p, scalePrim1D_rho]; field_simp [hs.ne', hρ.ne']
  rw [soundSpeed1D_def, harg, Real.sqrt_div hgp, Real.sqrt_sq hk.le, ← soundSpeed1D_def]

/-- Exact 1D Mach-number invariance $\mathrm{Ma}(\tilde{w}) = \mathrm{Ma}(w)$ under `scalePrim1D`.
-/
theorem machNumber1D_scalePrim1D {γ s k : ℝ} (hs : 0 < s) (hk : 0 < k) (hγ : 0 < γ)
    {w : EulerPrim1D} (hw : w.IsPhysical) :
    machNumber1D γ (scalePrim1D s k w) = machNumber1D γ w := by
  rw [machNumber1D_def, scalePrim1D_u, abs_div, abs_of_pos hk,
    soundSpeed1D_scalePrim1D hs hk hγ hw, div_div_div_cancel_right₀ hk.ne', ← machNumber1D_def]

/-- Componentwise scaling multipliers $(s, s/k, s/k^2)$ for the 1D conserved variables. -/
noncomputable def scaleFactorCons1D (s k : ℝ) : Fin 3 → ℝ := ![s, s / k, s / k ^ 2]
theorem scaleFactorCons1D_def (s k : ℝ) : scaleFactorCons1D s k = ![s, s / k, s / k ^ 2] := by rfl
@[simp, grind =] theorem scaleFactorCons1D_zero (s k : ℝ) : scaleFactorCons1D s k 0 = s := by rfl
@[simp, grind =] theorem scaleFactorCons1D_one (s k : ℝ) :
    scaleFactorCons1D s k 1 = s / k := by rfl
@[simp, grind =] theorem scaleFactorCons1D_two (s k : ℝ) :
    scaleFactorCons1D s k 2 = s / k ^ 2 := by rfl

theorem eulerConsVec1D_scalePrim1D (γ s k : ℝ) (w : EulerPrim1D) (c : Fin 3) :
    eulerConsVec1D γ (scalePrim1D s k w) c = scaleFactorCons1D s k c * eulerConsVec1D γ w c := by
  fin_cases c <;> simp [totalEnergy1D_scalePrim1D]; ring

theorem fluxPrim1D_scalePrim1D (γ s k : ℝ) (w : EulerPrim1D) (c : Fin 3) :
    fluxPrim1D γ (scalePrim1D s k w) c = (scaleFactorCons1D s k c / k) * fluxPrim1D γ w c := by
  fin_cases c <;> simp [totalEnergy1D_scalePrim1D] <;> ring

theorem flux1D_scaleCons1D (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (k : ℝ) (U : EulerCons1D) (c : Fin 3) :
    flux1D γ (scaleCons1D s k U) c = (scaleFactorCons1D s k c / k) * flux1D γ U c := by
  fin_cases c
  · simp
  · simp only [Fin.mk_one, flux1D_one, scaleCons1D_m, scaleCons1D_rho,
      pressureFromCons1D_scaleCons1D γ hs k U, scaleFactorCons1D_one]
    by_cases hρ : U.rho = 0
    · simp only [hρ, mul_zero, div_zero, zero_add]; ring
    · by_cases hk : k = 0
      · simp [hk]
      · field_simp [hs, hk, hρ]
  · simp only [Fin.reduceFinMk, flux1D_two, scaleCons1D_energy, scaleCons1D_m, scaleCons1D_rho,
      pressureFromCons1D_scaleCons1D γ hs k U, scaleFactorCons1D_two]
    by_cases hρ : U.rho = 0
    · simp [hρ]
    · by_cases hk : k = 0
      · simp [hk]
      · field_simp [hs, hk, hρ]

/-! ### 2. 2D Primitive and Conserved Two-Parameter Scaling Actions -/

/-- Two-parameter 2D primitive scaling $(\rho, u, v, p) \mapsto (s\rho, u/k, v/k, (s/k^2)p)$. -/
noncomputable def scalePrim2D (s k : ℝ) (w : EulerPrim2D) : EulerPrim2D :=
  ⟨s * w.rho, w.u / k, w.v / k, (s / k ^ 2) * w.p⟩
theorem scalePrim2D_def (s k : ℝ) (w : EulerPrim2D) :
    scalePrim2D s k w = ⟨s * w.rho, w.u / k, w.v / k, (s / k ^ 2) * w.p⟩ := by rfl
@[simp, grind =] theorem scalePrim2D_rho (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).rho = s * w.rho := by rfl
@[simp, grind =] theorem scalePrim2D_u (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).u = w.u / k := by rfl
@[simp, grind =] theorem scalePrim2D_v (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).v = w.v / k := by rfl
@[simp, grind =] theorem scalePrim2D_p (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).p = (s / k ^ 2) * w.p := by rfl

/-- Two-parameter 2D conserved scaling
$(\rho, m_x, m_y, E) \mapsto (s\rho, (s/k)m_x, (s/k)m_y, (s/k^2)E)$. -/
noncomputable def scaleCons2D (s k : ℝ) (U : EulerCons2D) : EulerCons2D :=
  ⟨s * U.rho, (s / k) * U.mx, (s / k) * U.my, (s / k ^ 2) * U.energy⟩
theorem scaleCons2D_def (s k : ℝ) (U : EulerCons2D) :
    scaleCons2D s k U = ⟨s * U.rho, (s / k) * U.mx, (s / k) * U.my, (s / k ^ 2) * U.energy⟩ := by
  rfl
@[simp, grind =] theorem scaleCons2D_rho (s k : ℝ) (U : EulerCons2D) :
    (scaleCons2D s k U).rho = s * U.rho := by rfl
@[simp, grind =] theorem scaleCons2D_mx (s k : ℝ) (U : EulerCons2D) :
    (scaleCons2D s k U).mx = (s / k) * U.mx := by rfl
@[simp, grind =] theorem scaleCons2D_my (s k : ℝ) (U : EulerCons2D) :
    (scaleCons2D s k U).my = (s / k) * U.my := by rfl
@[simp, grind =] theorem scaleCons2D_energy (s k : ℝ) (U : EulerCons2D) :
    (scaleCons2D s k U).energy = (s / k ^ 2) * U.energy := by rfl

@[simp, grind =] theorem scalePrim2D_one_one (w : EulerPrim2D) : scalePrim2D 1 1 w = w := by
  ext <;> simp [scalePrim2D_def]
@[simp, grind =] theorem scalePrim2D_scalePrim2D (s₁ k₁ s₂ k₂ : ℝ) (w : EulerPrim2D) :
    scalePrim2D s₁ k₁ (scalePrim2D s₂ k₂ w) = scalePrim2D (s₁ * s₂) (k₁ * k₂) w := by
  ext <;> simp only [scalePrim2D_rho, scalePrim2D_u, scalePrim2D_v, scalePrim2D_p] <;> ring

/-- Appendix A two-stage scaling decomposition: scaling density and pressure by `s` followed by
velocity rescaling by `k` equals `scalePrim2D s k`. -/
theorem scalePrim2D_two_stage (s k : ℝ) (w : EulerPrim2D) :
    scalePrim2D 1 k (scalePrim2D s 1 w) = scalePrim2D s k w := by
  rw [scalePrim2D_scalePrim2D, one_mul, mul_one]

theorem scalePrim2D_inv_cancel_left {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (w : EulerPrim2D) :
    scalePrim2D s⁻¹ k⁻¹ (scalePrim2D s k w) = w := by
  rw [scalePrim2D_scalePrim2D, inv_mul_cancel₀ hs, inv_mul_cancel₀ hk, scalePrim2D_one_one]
theorem scalePrim2D_inv_cancel_right {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (w : EulerPrim2D) :
    scalePrim2D s k (scalePrim2D s⁻¹ k⁻¹ w) = w := by
  rw [scalePrim2D_scalePrim2D, mul_inv_cancel₀ hs, mul_inv_cancel₀ hk, scalePrim2D_one_one]

/-- Pointwise 2D primitive scaling bundled as an equivalence for $s \neq 0$ and $k \neq 0$. -/
noncomputable def scalePrim2DEquiv {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) :
    EulerPrim2D ≃ EulerPrim2D where
  toFun := scalePrim2D s k
  invFun := scalePrim2D s⁻¹ k⁻¹
  left_inv := scalePrim2D_inv_cancel_left hs hk
  right_inv := scalePrim2D_inv_cancel_right hs hk
@[simp, grind =] theorem scalePrim2DEquiv_apply {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (w : EulerPrim2D) : scalePrim2DEquiv hs hk w = scalePrim2D s k w := by rfl
@[simp, grind =] theorem scalePrim2DEquiv_symm_apply {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (w : EulerPrim2D) : (scalePrim2DEquiv hs hk).symm w = scalePrim2D s⁻¹ k⁻¹ w := by rfl

@[simp, grind =] theorem scaleCons2D_one_one (U : EulerCons2D) : scaleCons2D 1 1 U = U := by
  ext <;> simp [scaleCons2D_def]
@[simp, grind =] theorem scaleCons2D_scaleCons2D (s₁ k₁ s₂ k₂ : ℝ) (U : EulerCons2D) :
    scaleCons2D s₁ k₁ (scaleCons2D s₂ k₂ U) = scaleCons2D (s₁ * s₂) (k₁ * k₂) U := by
  ext <;> simp only [scaleCons2D_rho, scaleCons2D_mx, scaleCons2D_my, scaleCons2D_energy] <;> ring
theorem scaleCons2D_inv_cancel_left {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (U : EulerCons2D) :
    scaleCons2D s⁻¹ k⁻¹ (scaleCons2D s k U) = U := by
  rw [scaleCons2D_scaleCons2D, inv_mul_cancel₀ hs, inv_mul_cancel₀ hk, scaleCons2D_one_one]
theorem scaleCons2D_inv_cancel_right {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) (U : EulerCons2D) :
    scaleCons2D s k (scaleCons2D s⁻¹ k⁻¹ U) = U := by
  rw [scaleCons2D_scaleCons2D, mul_inv_cancel₀ hs, mul_inv_cancel₀ hk, scaleCons2D_one_one]

/-- Pointwise 2D conserved scaling bundled as an equivalence for $s \neq 0$ and $k \neq 0$. -/
noncomputable def scaleCons2DEquiv {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0) :
    EulerCons2D ≃ EulerCons2D where
  toFun := scaleCons2D s k
  invFun := scaleCons2D s⁻¹ k⁻¹
  left_inv := scaleCons2D_inv_cancel_left hs hk
  right_inv := scaleCons2D_inv_cancel_right hs hk
@[simp, grind =] theorem scaleCons2DEquiv_apply {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (U : EulerCons2D) : scaleCons2DEquiv hs hk U = scaleCons2D s k U := by rfl
@[simp, grind =] theorem scaleCons2DEquiv_symm_apply {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (U : EulerCons2D) : (scaleCons2DEquiv hs hk).symm U = scaleCons2D s⁻¹ k⁻¹ U := by rfl

/-- Physical admissibility preservation under `scalePrim2D` for $s > 0$ and $k \neq 0$. -/
@[grind =] theorem isPhysical_scalePrim2D_iff {s k : ℝ} (hs : 0 < s) (hk : k ≠ 0)
    (w : EulerPrim2D) : (scalePrim2D s k w).IsPhysical ↔ w.IsPhysical := by
  have hsk2 : 0 < s / k ^ 2 := div_pos hs (sq_pos_of_ne_zero hk)
  simp only [EulerPrim2D.isPhysical_iff, scalePrim2D_rho, scalePrim2D_p,
    mul_pos_iff_of_pos_left hs, mul_pos_iff_of_pos_left hsk2]

private lemma internalEnergy2D_scaleCons2D {s : ℝ} (hs : s ≠ 0) (k : ℝ) (U : EulerCons2D) :
    (scaleCons2D s k U).energy -
      ((scaleCons2D s k U).mx ^ 2 + (scaleCons2D s k U).my ^ 2) / (2 * (scaleCons2D s k U).rho) =
      (s / k ^ 2) * (U.energy - (U.mx ^ 2 + U.my ^ 2) / (2 * U.rho)) := by
  simp only [scaleCons2D_energy, scaleCons2D_mx, scaleCons2D_my, scaleCons2D_rho]
  by_cases hρ : U.rho = 0
  · simp [hρ]
  · by_cases hk : k = 0
    · simp [hk]
    · field_simp [hs, hk, hρ]

/-- Physical admissibility preservation under `scaleCons2D` for $s > 0$ and $k \neq 0$. -/
@[grind =] theorem isPhysical_scaleCons2D_iff {s k : ℝ} (hs : 0 < s) (hk : k ≠ 0)
    (U : EulerCons2D) : (scaleCons2D s k U).IsPhysical ↔ U.IsPhysical := by
  have hsk2 : 0 < s / k ^ 2 := div_pos hs (sq_pos_of_ne_zero hk)
  rw [EulerCons2D.isPhysical_iff, EulerCons2D.isPhysical_iff,
    internalEnergy2D_scaleCons2D hs.ne' k U, scaleCons2D_rho,
    mul_pos_iff_of_pos_left hs, mul_pos_iff_of_pos_left hsk2]

theorem scalePrim2D_momentum_x (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).rho * (scalePrim2D s k w).u = (s / k) * (w.rho * w.u) := by
  simp only [scalePrim2D_rho, scalePrim2D_u]; ring
theorem scalePrim2D_momentum_y (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).rho * (scalePrim2D s k w).v = (s / k) * (w.rho * w.v) := by
  simp only [scalePrim2D_rho, scalePrim2D_v]; ring
theorem scalePrim2D_momentumFlux_xx (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).rho * (scalePrim2D s k w).u ^ 2 + (scalePrim2D s k w).p =
      (s / k ^ 2) * (w.rho * w.u ^ 2 + w.p) := by
  simp only [scalePrim2D_rho, scalePrim2D_u, scalePrim2D_p]; ring
theorem scalePrim2D_momentumFlux_xy (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).rho * (scalePrim2D s k w).u * (scalePrim2D s k w).v =
      (s / k ^ 2) * (w.rho * w.u * w.v) := by
  simp only [scalePrim2D_rho, scalePrim2D_u, scalePrim2D_v]; ring
theorem scalePrim2D_momentumFlux_yy (s k : ℝ) (w : EulerPrim2D) :
    (scalePrim2D s k w).rho * (scalePrim2D s k w).v ^ 2 + (scalePrim2D s k w).p =
      (s / k ^ 2) * (w.rho * w.v ^ 2 + w.p) := by
  simp only [scalePrim2D_rho, scalePrim2D_v, scalePrim2D_p]; ring

theorem totalEnergy2D_scalePrim2D (γ s k : ℝ) (w : EulerPrim2D) :
    totalEnergy2D γ (scalePrim2D s k w) = (s / k ^ 2) * totalEnergy2D γ w := by
  simp only [totalEnergy2D_def, scalePrim2D_rho, scalePrim2D_u, scalePrim2D_v, scalePrim2D_p]; ring
theorem scalePrim2D_energyFlux_x (γ s k : ℝ) (w : EulerPrim2D) :
    (totalEnergy2D γ (scalePrim2D s k w) + (scalePrim2D s k w).p) * (scalePrim2D s k w).u =
      (s / k ^ 3) * ((totalEnergy2D γ w + w.p) * w.u) := by
  rw [totalEnergy2D_scalePrim2D, scalePrim2D_p, scalePrim2D_u]; ring
theorem scalePrim2D_energyFlux_y (γ s k : ℝ) (w : EulerPrim2D) :
    (totalEnergy2D γ (scalePrim2D s k w) + (scalePrim2D s k w).p) * (scalePrim2D s k w).v =
      (s / k ^ 3) * ((totalEnergy2D γ w + w.p) * w.v) := by
  rw [totalEnergy2D_scalePrim2D, scalePrim2D_p, scalePrim2D_v]; ring

theorem pressureFromCons2D_scaleCons2D (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (k : ℝ) (U : EulerCons2D) :
    pressureFromCons2D γ (scaleCons2D s k U) = (s / k ^ 2) * pressureFromCons2D γ U := by
  rw [pressureFromCons2D_def, pressureFromCons2D_def, internalEnergy2D_scaleCons2D hs k U]; ring

/-- Exact commutation of `primToCons2D` with two-parameter scaling. -/
theorem primToCons2D_scalePrim2D (γ s k : ℝ) (w : EulerPrim2D) :
    primToCons2D γ (scalePrim2D s k w) = scaleCons2D s k (primToCons2D γ w) := by
  ext
  · simp
  · simp; ring
  · simp; ring
  · simp [totalEnergy2D_scalePrim2D]

/-- Exact commutation of `consToPrim2D` with two-parameter scaling for $s \neq 0$. -/
theorem consToPrim2D_scaleCons2D (γ : ℝ) {s : ℝ} (hs : s ≠ 0) (k : ℝ) (U : EulerCons2D) :
    consToPrim2D γ (scaleCons2D s k U) = scalePrim2D s k (consToPrim2D γ U) := by
  ext
  · simp
  · simp only [consToPrim2D_u, scaleCons2D_mx, scaleCons2D_rho, scalePrim2D_u]
    by_cases hρ : U.rho = 0
    · simp [hρ]
    · by_cases hk : k = 0
      · simp [hk]
      · field_simp [hs, hk, hρ]
  · simp only [consToPrim2D_v, scaleCons2D_my, scaleCons2D_rho, scalePrim2D_v]
    by_cases hρ : U.rho = 0
    · simp [hρ]
    · by_cases hk : k = 0
      · simp [hk]
      · field_simp [hs, hk, hρ]
  · simp [pressureFromCons2D_scaleCons2D γ hs k U]

theorem flowSpeed2D_scalePrim2D (s : ℝ) {k : ℝ} (hk : 0 < k) (w : EulerPrim2D) :
    flowSpeed2D (scalePrim2D s k w) = flowSpeed2D w / k := by
  have hsq : (w.u / k) ^ 2 + (w.v / k) ^ 2 = (w.u ^ 2 + w.v ^ 2) / k ^ 2 := by ring
  rw [flowSpeed2D_def, scalePrim2D_u, scalePrim2D_v, hsq, Real.sqrt_div (by positivity),
    Real.sqrt_sq hk.le, ← flowSpeed2D_def]

theorem soundSpeed2D_scalePrim2D {γ s k : ℝ} (hs : 0 < s) (hk : 0 < k) (hγ : 0 < γ)
    {w : EulerPrim2D} (hw : w.IsPhysical) :
    soundSpeed2D γ (scalePrim2D s k w) = soundSpeed2D γ w / k := by
  rcases (EulerPrim2D.isPhysical_iff w).mp hw with ⟨hρ, hp⟩
  have hgp : 0 ≤ γ * w.p / w.rho := div_nonneg (mul_nonneg hγ.le hp.le) hρ.le
  have harg : γ * (scalePrim2D s k w).p / (scalePrim2D s k w).rho = (γ * w.p / w.rho) / k ^ 2 := by
    simp only [scalePrim2D_p, scalePrim2D_rho]; field_simp [hs.ne', hρ.ne']
  rw [soundSpeed2D_def, harg, Real.sqrt_div hgp, Real.sqrt_sq hk.le, ← soundSpeed2D_def]

/-- Exact 2D Mach-number invariance $\mathrm{Ma}(\tilde{w}) = \mathrm{Ma}(w)$ under `scalePrim2D`.
-/
theorem machNumber2D_scalePrim2D {γ s k : ℝ} (hs : 0 < s) (hk : 0 < k) (hγ : 0 < γ)
    {w : EulerPrim2D} (hw : w.IsPhysical) :
    machNumber2D γ (scalePrim2D s k w) = machNumber2D γ w := by
  rw [machNumber2D_def, flowSpeed2D_scalePrim2D s hk w, soundSpeed2D_scalePrim2D hs hk hγ hw,
    div_div_div_cancel_right₀ hk.ne', ← machNumber2D_def]

/-- Componentwise scaling multipliers $(s, s/k, s/k, s/k^2)$ for the 2D conserved variables. -/
noncomputable def scaleFactorCons2D (s k : ℝ) : Fin 4 → ℝ := ![s, s / k, s / k, s / k ^ 2]
theorem scaleFactorCons2D_def (s k : ℝ) :
    scaleFactorCons2D s k = ![s, s / k, s / k, s / k ^ 2] := by rfl
@[simp, grind =] theorem scaleFactorCons2D_zero (s k : ℝ) : scaleFactorCons2D s k 0 = s := by rfl
@[simp, grind =] theorem scaleFactorCons2D_one (s k : ℝ) :
    scaleFactorCons2D s k 1 = s / k := by rfl
@[simp, grind =] theorem scaleFactorCons2D_two (s k : ℝ) :
    scaleFactorCons2D s k 2 = s / k := by rfl
@[simp, grind =] theorem scaleFactorCons2D_three (s k : ℝ) :
    scaleFactorCons2D s k 3 = s / k ^ 2 := by rfl

theorem eulerConsVec2D_scalePrim2D (γ s k : ℝ) (w : EulerPrim2D) (c : Fin 4) :
    eulerConsVec2D γ (scalePrim2D s k w) c = scaleFactorCons2D s k c * eulerConsVec2D γ w c := by
  fin_cases c <;> simp [totalEnergy2D_scalePrim2D] <;> ring

theorem fluxFPrim2D_scalePrim2D (γ s k : ℝ) (w : EulerPrim2D) (c : Fin 4) :
    fluxFPrim2D γ (scalePrim2D s k w) c = (scaleFactorCons2D s k c / k) * fluxFPrim2D γ w c := by
  fin_cases c <;> simp [totalEnergy2D_scalePrim2D] <;> ring

theorem fluxGPrim2D_scalePrim2D (γ s k : ℝ) (w : EulerPrim2D) (c : Fin 4) :
    fluxGPrim2D γ (scalePrim2D s k w) c = (scaleFactorCons2D s k c / k) * fluxGPrim2D γ w c := by
  fin_cases c <;> simp [totalEnergy2D_scalePrim2D] <;> ring

/-! ### 3. Spatio-Temporal Rescaling: Classical and Weak PDE Equivalences -/

/-- Space-time rescaled 1D primitive field $\widetilde{W}(t, x) = S_{s, k}(W(t / k, x))$. -/
noncomputable def rescaleEulerField1D (s k : ℝ) (W : ℝ → ℝ → EulerPrim1D) (t x : ℝ) :
    EulerPrim1D := scalePrim1D s k (W (t / k) x)
theorem rescaleEulerField1D_def (s k : ℝ) (W : ℝ → ℝ → EulerPrim1D) (t x : ℝ) :
    rescaleEulerField1D s k W t x = scalePrim1D s k (W (t / k) x) := by rfl
@[simp, grind =] theorem rescaleEulerField1D_apply (s k : ℝ) (W : ℝ → ℝ → EulerPrim1D) (t x : ℝ) :
    rescaleEulerField1D s k W t x = scalePrim1D s k (W (t / k) x) := by rfl
@[simp, grind =] theorem rescaleEulerField1D_one_one (W : ℝ → ℝ → EulerPrim1D) :
    rescaleEulerField1D 1 1 W = W := by funext t x; simp
theorem rescaleEulerField1D_rescaleEulerField1D (s₁ k₁ s₂ k₂ : ℝ) (W : ℝ → ℝ → EulerPrim1D) :
    rescaleEulerField1D s₁ k₁ (rescaleEulerField1D s₂ k₂ W) =
      rescaleEulerField1D (s₁ * s₂) (k₁ * k₂) W := by
  funext t x; simp only [rescaleEulerField1D_apply, scalePrim1D_scalePrim1D, div_div, mul_comm k₁]
theorem rescaleEulerField1D_inv_cancel {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (W : ℝ → ℝ → EulerPrim1D) :
    rescaleEulerField1D s⁻¹ k⁻¹ (rescaleEulerField1D s k W) = W := by
  rw [rescaleEulerField1D_rescaleEulerField1D, inv_mul_cancel₀ hs, inv_mul_cancel₀ hk,
    rescaleEulerField1D_one_one]

/-- Space-time rescaled 2D primitive field $\widetilde{W}(t, x) = S_{s, k}(W(t / k, x))$. -/
noncomputable def rescaleEulerField (s k : ℝ) (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D)
    (t : ℝ) (x : Fin 2 → ℝ) : EulerPrim2D := scalePrim2D s k (W (t / k) x)
theorem rescaleEulerField_def (s k : ℝ) (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D)
    (t : ℝ) (x : Fin 2 → ℝ) :
    rescaleEulerField s k W t x = scalePrim2D s k (W (t / k) x) := by rfl
@[simp, grind =] theorem rescaleEulerField_apply (s k : ℝ) (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D)
    (t : ℝ) (x : Fin 2 → ℝ) :
    rescaleEulerField s k W t x = scalePrim2D s k (W (t / k) x) := by rfl
@[simp, grind =] theorem rescaleEulerField_one_one (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) :
    rescaleEulerField 1 1 W = W := by funext t x; simp
theorem rescaleEulerField_rescaleEulerField (s₁ k₁ s₂ k₂ : ℝ)
    (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) :
    rescaleEulerField s₁ k₁ (rescaleEulerField s₂ k₂ W) =
      rescaleEulerField (s₁ * s₂) (k₁ * k₂) W := by
  funext t x; simp only [rescaleEulerField_apply, scalePrim2D_scalePrim2D, div_div, mul_comm k₁ k₂]
theorem rescaleEulerField_inv_cancel {s k : ℝ} (hs : s ≠ 0) (hk : k ≠ 0)
    (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) :
    rescaleEulerField s⁻¹ k⁻¹ (rescaleEulerField s k W) = W := by
  rw [rescaleEulerField_rescaleEulerField, inv_mul_cancel₀ hs, inv_mul_cancel₀ hk,
    rescaleEulerField_one_one]

/-- Forward scaling invariance of classical 1D Euler solutions on any spatial domain
$\Omega \subseteq \mathbb{R}$ for $k > 0$. -/
theorem IsClassicalEuler1D.rescaleEulerField1D {γ : ℝ} {Ω : Set ℝ} (s : ℝ) {k : ℝ} (hk : 0 < k)
    {W : ℝ → ℝ → EulerPrim1D} (hW : IsClassicalEuler1D γ Ω W) :
    IsClassicalEuler1D γ Ω (Euler.rescaleEulerField1D s k W) := by
  rcases isClassicalEuler1D_iff.mp hW with ⟨hUt, hFx, hpde⟩
  have hdiv_diff : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ τ / k) k⁻¹ t := fun t ↦ by
    simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' t).mul_const k⁻¹
  rw [isClassicalEuler1D_iff]
  simp only [rescaleEulerField1D_apply, eulerConsVec1D_scalePrim1D, fluxPrim1D_scalePrim1D]
  refine ⟨fun t ht x hx c ↦
      ((hUt (t / k) (div_pos ht hk) x hx c).comp t (hdiv_diff t).differentiableAt).const_mul _,
    fun t ht x hx c ↦ (hFx (t / k) (div_pos ht hk) x hx c).const_mul _, fun t ht x hx c ↦ ?_⟩
  have hd := (((hUt (t / k) (div_pos ht hk) x hx c).hasDerivAt.comp t (hdiv_diff t)).const_mul
    (scaleFactorCons1D s k c)).deriv
  dsimp only [Function.comp_def] at hd
  rw [hd, ((hFx (t / k) (div_pos ht hk) x hx c).hasDerivAt.const_mul _).deriv]
  linear_combination (scaleFactorCons1D s k c / k) * hpde (t / k) (div_pos ht hk) x hx c

/-- Exact two-parameter scaling equivalence for classical 1D Euler solutions on any spatial domain
$\Omega \subseteq \mathbb{R}$ when $s, k > 0$. -/
theorem isClassicalEuler1D_rescaleEulerField1D_iff {γ s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    (Ω : Set ℝ) (W : ℝ → ℝ → EulerPrim1D) :
    IsClassicalEuler1D γ Ω (rescaleEulerField1D s k W) ↔ IsClassicalEuler1D γ Ω W := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rescaleEulerField1D s hk⟩
  have hinv := h.rescaleEulerField1D s⁻¹ (inv_pos.mpr hk)
  rwa [rescaleEulerField1D_inv_cancel hs.ne' hk.ne'] at hinv

/-- Forward scaling invariance of classical 2D Euler solutions on any spatial domain
$\Omega \subseteq \mathbb{R}^2$ for $k > 0$ (Appendix A: *"on the same spatial domain"*). -/
theorem IsClassicalEuler2D.rescaleEulerField {γ : ℝ} {Ω : Set (Fin 2 → ℝ)}
    (s : ℝ) {k : ℝ} (hk : 0 < k) {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D}
    (hW : IsClassicalEuler2D γ Ω W) :
    IsClassicalEuler2D γ Ω (Euler.rescaleEulerField s k W) := by
  rcases isClassicalEuler2D_iff.mp hW with ⟨hUt, hFx, hGy, hpde⟩
  have hdiv_diff : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ τ / k) k⁻¹ t := fun t ↦ by
    simpa only [div_eq_mul_inv, one_mul] using (hasDerivAt_id' t).mul_const k⁻¹
  rw [isClassicalEuler2D_iff]
  simp only [rescaleEulerField_apply, eulerConsVec2D_scalePrim2D, fluxFPrim2D_scalePrim2D,
    fluxGPrim2D_scalePrim2D]
  refine ⟨fun t ht x hx c ↦
      ((hUt (t / k) (div_pos ht hk) x hx c).comp t (hdiv_diff t).differentiableAt).const_mul _,
    fun t ht x hx c ↦ (hFx (t / k) (div_pos ht hk) x hx c).const_mul _,
    fun t ht x hx c ↦ (hGy (t / k) (div_pos ht hk) x hx c).const_mul _, fun t ht x hx c ↦ ?_⟩
  have hd := (((hUt (t / k) (div_pos ht hk) x hx c).hasDerivAt.comp t (hdiv_diff t)).const_mul
    (scaleFactorCons2D s k c)).deriv
  dsimp only [Function.comp_def] at hd
  rw [hd, ((hFx (t / k) (div_pos ht hk) x hx c).hasFDerivAt.const_mul _).fderiv,
    ((hGy (t / k) (div_pos ht hk) x hx c).hasFDerivAt.const_mul _).fderiv]
  change scaleFactorCons2D s k c * (deriv (fun τ ↦ eulerConsVec2D γ (W τ x) c) (t / k) * k⁻¹) +
    (scaleFactorCons2D s k c / k) * fderiv ℝ (fun y ↦ fluxFPrim2D γ (W (t / k) y) c) x
      (Pi.single 0 1) +
    (scaleFactorCons2D s k c / k) * fderiv ℝ (fun y ↦ fluxGPrim2D γ (W (t / k) y) c) x
      (Pi.single 1 1) = 0
  linear_combination (scaleFactorCons2D s k c / k) * hpde (t / k) (div_pos ht hk) x hx c

/-- Exact two-parameter scaling equivalence for classical 2D Euler solutions on any spatial domain
$\Omega \subseteq \mathbb{R}^2$ when $s, k > 0$. -/
theorem isClassicalEuler2D_rescaleEulerField_iff {γ s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    (Ω : Set (Fin 2 → ℝ)) (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) :
    IsClassicalEuler2D γ Ω (rescaleEulerField s k W) ↔ IsClassicalEuler2D γ Ω W := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rescaleEulerField s hk⟩
  have hinv := h.rescaleEulerField s⁻¹ (inv_pos.mpr hk)
  rwa [rescaleEulerField_inv_cancel hs.ne' hk.ne'] at hinv

private lemma deriv_timeScale_testFun {d : ℕ} {k : ℝ} (hk : k ≠ 0) {φ : ℝ → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (t : ℝ) (x : Fin d → ℝ) :
    deriv (fun r ↦ φ r x) t = k⁻¹ * deriv (fun r ↦ φ (k * r) x) (t / k) := by
  have hslice := testFun_timeSlice_contDiff hφ x
  have hdφ : HasDerivAt (fun r ↦ φ r x) (deriv (fun r ↦ φ r x) (k * (t / k))) (k * (t / k)) :=
    (hslice.differentiable one_ne_zero (k * (t / k))).hasDerivAt
  have hmul : HasDerivAt (fun r : ℝ ↦ k * r) k (t / k) := by
    simpa only [mul_one] using (hasDerivAt_id' (t / k)).const_mul k
  have hdψ : deriv (fun r ↦ φ (k * r) x) (t / k) = deriv (fun r ↦ φ r x) (k * (t / k)) * k :=
    (hdφ.comp (t / k) hmul).deriv
  rw [mul_div_cancel₀ t hk] at hdψ; rw [hdψ]; field_simp [hk]

private lemma tsupport_timeScale_subset {d : ℕ} (k : ℝ) {S : Set (Fin d → ℝ)}
    {φ : ℝ → (Fin d → ℝ) → ℝ} (hsuppS : tsupport (Function.uncurry φ) ⊆ Set.univ ×ˢ S) :
    tsupport (Function.uncurry fun τ x ↦ φ (k * τ) x) ⊆ Set.univ ×ˢ S := by
  let Φk : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) := fun p ↦ (k * p.1, p.2)
  have hΦk : Continuous Φk := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hpre : tsupport (Function.uncurry fun τ x ↦ φ (k * τ) x) ⊆
      Φk ⁻¹' tsupport (Function.uncurry φ) :=
    closure_minimal (fun p hp ↦ subset_tsupport (Function.uncurry φ) hp)
      ((isClosed_tsupport (Function.uncurry φ)).preimage hΦk)
  exact fun p hp ↦ ⟨trivial, (hsuppS (hpre hp)).2⟩

/-- Forward distributional scaling invariance of weak 1D Euler solutions on any spatial domain
$\Omega \subseteq \mathbb{R}$ for $k > 0$. -/
theorem IsWeakEuler1D.rescaleEulerField1D {γ : ℝ} {Ω : Set ℝ} (s : ℝ) {k : ℝ} (hk : 0 < k)
    {W₀ : ℝ → EulerPrim1D} {W : ℝ → ℝ → EulerPrim1D} (hW : IsWeakEuler1D γ Ω W₀ W) :
    IsWeakEuler1D γ Ω (fun x ↦ scalePrim1D s k (W₀ x)) (Euler.rescaleEulerField1D s k W) := by
  rw [isWeakEuler1D_iff] at hW ⊢
  intro c φ hφ hsupp hsuppΩ
  let ψ : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ φ (k * τ) x
  have hψ : ContDiff ℝ 1 (Function.uncurry ψ) :=
    hφ.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hψ_supp : HasCompactSupport (Function.uncurry ψ) := hsupp.comp_homeomorph
    ((Homeomorph.mulLeft₀ k hk.ne').prodCongr (Homeomorph.refl (Fin 1 → ℝ)))
  have hψ_Ω : tsupport (Function.uncurry ψ) ⊆ Set.univ ×ˢ {x : Fin 1 → ℝ | x 0 ∈ Ω} :=
    tsupport_timeScale_subset k hsuppΩ
  let α : ℝ := scaleFactorCons1D s k c
  have hinit : (∫ x : Fin 1 → ℝ, eulerConsVec1D γ (scalePrim1D s k (W₀ (x 0))) c * φ 0 x) =
      α * ∫ x : Fin 1 → ℝ, eulerConsVec1D γ (W₀ (x 0)) c * ψ 0 x := by
    have h0 : ∀ x : Fin 1 → ℝ, eulerConsVec1D γ (scalePrim1D s k (W₀ (x 0))) c * φ 0 x =
        α * (eulerConsVec1D γ (W₀ (x 0)) c * ψ 0 x) := fun x ↦ by
      dsimp only [ψ, α]; rw [mul_zero, eulerConsVec1D_scalePrim1D, mul_assoc]
    simp_rw [h0, integral_const_mul]
  let I : ℝ → ℝ := fun τ ↦ ∫ x : Fin 1 → ℝ,
    (eulerConsVec1D γ (W τ (x 0)) c * deriv (fun r ↦ ψ r x) τ +
      fluxPrim1D γ (W τ (x 0)) c * fderiv ℝ (ψ τ) x (Pi.single 0 1))
  have hinner : ∀ t : ℝ, (∫ x : Fin 1 → ℝ,
      (eulerConsVec1D γ (Euler.rescaleEulerField1D s k W t (x 0)) c * deriv (fun τ ↦ φ τ x) t +
        fluxPrim1D γ (Euler.rescaleEulerField1D s k W t (x 0)) c *
          fderiv ℝ (φ t) x (Pi.single 0 1))) = (α / k) * I (t / k) := fun t ↦ by
    rw [← integral_const_mul]; refine congrArg (integral volume) (funext fun x ↦ ?_)
    have hf : fderiv ℝ (φ t) x = fderiv ℝ (ψ (t / k)) x := by
      rw [show ψ (t / k) = φ t from funext fun y ↦ by simp [ψ, mul_div_cancel₀ t hk.ne']]
    rw [rescaleEulerField1D_apply, eulerConsVec1D_scalePrim1D, fluxPrim1D_scalePrim1D,
      deriv_timeScale_testFun hk.ne' hφ t x, hf]; dsimp only [α, ψ]; ring
  have houter :
      (∫ t in Set.Ioi (0 : ℝ), (α / k) * I (t / k)) = α * ∫ τ in Set.Ioi (0 : ℝ), I τ := by
    rw [integral_const_mul]
    have hchg := integral_comp_mul_right_Ioi I 0 (inv_pos.mpr hk)
    simp only [div_eq_mul_inv, zero_mul, inv_inv, smul_eq_mul] at hchg ⊢
    rw [hchg]; field_simp [hk.ne']
  rw [hinit]; simp_rw [hinner]; rw [houter, ← mul_add, hW c ψ hψ hψ_supp hψ_Ω, mul_zero]

/-- Exact two-parameter scaling equivalence for distributional weak 1D Euler solutions on any
spatial domain $\Omega \subseteq \mathbb{R}$ when $s, k > 0$. -/
theorem isWeakEuler1D_rescaleEulerField1D_iff {γ s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    (Ω : Set ℝ) (W₀ : ℝ → EulerPrim1D) (W : ℝ → ℝ → EulerPrim1D) :
    IsWeakEuler1D γ Ω (fun x ↦ scalePrim1D s k (W₀ x)) (rescaleEulerField1D s k W) ↔
      IsWeakEuler1D γ Ω W₀ W := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rescaleEulerField1D s hk⟩
  have hinv := h.rescaleEulerField1D s⁻¹ (inv_pos.mpr hk)
  have h0 : (fun x ↦ scalePrim1D s⁻¹ k⁻¹ (scalePrim1D s k (W₀ x))) = W₀ :=
    funext fun x ↦ scalePrim1D_inv_cancel_left hs.ne' hk.ne' (W₀ x)
  rwa [h0, rescaleEulerField1D_inv_cancel hs.ne' hk.ne'] at hinv

/-- Forward distributional scaling invariance of weak 2D Euler solutions on any spatial domain
$\Omega \subseteq \mathbb{R}^2$ for $k > 0$ (Appendix A: *"on the same spatial domain"*). -/
theorem IsWeakEuler2D.rescaleEulerField {γ : ℝ} {Ω : Set (Fin 2 → ℝ)} (s : ℝ) {k : ℝ} (hk : 0 < k)
    {W₀ : (Fin 2 → ℝ) → EulerPrim2D} {W : ℝ → (Fin 2 → ℝ) → EulerPrim2D}
    (hW : IsWeakEuler2D γ Ω W₀ W) :
    IsWeakEuler2D γ Ω (fun x ↦ scalePrim2D s k (W₀ x)) (Euler.rescaleEulerField s k W) := by
  rw [isWeakEuler2D_iff] at hW ⊢
  intro c φ hφ hsupp hsuppΩ
  let ψ : ℝ → (Fin 2 → ℝ) → ℝ := fun τ x ↦ φ (k * τ) x
  have hψ : ContDiff ℝ 1 (Function.uncurry ψ) :=
    hφ.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hψ_supp : HasCompactSupport (Function.uncurry ψ) := hsupp.comp_homeomorph
    ((Homeomorph.mulLeft₀ k hk.ne').prodCongr (Homeomorph.refl (Fin 2 → ℝ)))
  have hψ_Ω : tsupport (Function.uncurry ψ) ⊆ Set.univ ×ˢ Ω :=
    tsupport_timeScale_subset k hsuppΩ
  let α : ℝ := scaleFactorCons2D s k c
  have hinit : (∫ x : Fin 2 → ℝ, eulerConsVec2D γ (scalePrim2D s k (W₀ x)) c * φ 0 x) =
      α * ∫ x : Fin 2 → ℝ, eulerConsVec2D γ (W₀ x) c * ψ 0 x := by
    have h0 : ∀ x, eulerConsVec2D γ (scalePrim2D s k (W₀ x)) c * φ 0 x =
        α * (eulerConsVec2D γ (W₀ x) c * ψ 0 x) := fun x ↦ by
      dsimp only [ψ, α]; rw [mul_zero, eulerConsVec2D_scalePrim2D, mul_assoc]
    simp_rw [h0, integral_const_mul]
  let I : ℝ → ℝ := fun τ ↦ ∫ x : Fin 2 → ℝ,
    (eulerConsVec2D γ (W τ x) c * deriv (fun r ↦ ψ r x) τ +
      fluxFPrim2D γ (W τ x) c * fderiv ℝ (ψ τ) x (Pi.single 0 1) +
      fluxGPrim2D γ (W τ x) c * fderiv ℝ (ψ τ) x (Pi.single 1 1))
  have hinner : ∀ t : ℝ, (∫ x : Fin 2 → ℝ,
      (eulerConsVec2D γ (Euler.rescaleEulerField s k W t x) c * deriv (fun τ ↦ φ τ x) t +
        fluxFPrim2D γ (Euler.rescaleEulerField s k W t x) c * fderiv ℝ (φ t) x (Pi.single 0 1) +
        fluxGPrim2D γ (Euler.rescaleEulerField s k W t x) c * fderiv ℝ (φ t) x (Pi.single 1 1))) =
      (α / k) * I (t / k) := fun t ↦ by
    rw [← integral_const_mul]; refine congrArg (integral volume) (funext fun x ↦ ?_)
    have hf : fderiv ℝ (φ t) x = fderiv ℝ (ψ (t / k)) x := by
      rw [show ψ (t / k) = φ t from funext fun y ↦ by simp [ψ, mul_div_cancel₀ t hk.ne']]
    rw [rescaleEulerField_apply, eulerConsVec2D_scalePrim2D, fluxFPrim2D_scalePrim2D,
      fluxGPrim2D_scalePrim2D, deriv_timeScale_testFun hk.ne' hφ t x, hf]
    dsimp only [α, ψ]; ring
  have houter :
      (∫ t in Set.Ioi (0 : ℝ), (α / k) * I (t / k)) = α * ∫ τ in Set.Ioi (0 : ℝ), I τ := by
    rw [integral_const_mul]
    have hchg := integral_comp_mul_right_Ioi I 0 (inv_pos.mpr hk)
    simp only [div_eq_mul_inv, zero_mul, inv_inv, smul_eq_mul] at hchg ⊢
    rw [hchg]; field_simp [hk.ne']
  rw [hinit]; simp_rw [hinner]; rw [houter, ← mul_add, hW c ψ hψ hψ_supp hψ_Ω, mul_zero]

/-- Exact two-parameter scaling equivalence for distributional weak 2D Euler solutions (including
discontinuous 2D Riemann shock waves) on any spatial domain $\Omega \subseteq \mathbb{R}^2$ when
$s, k > 0$. -/
theorem isWeakEuler2D_rescaleEulerField_iff {γ s k : ℝ} (hs : 0 < s) (hk : 0 < k)
    (Ω : Set (Fin 2 → ℝ)) (W₀ : (Fin 2 → ℝ) → EulerPrim2D) (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) :
    IsWeakEuler2D γ Ω (fun x ↦ scalePrim2D s k (W₀ x)) (rescaleEulerField s k W) ↔
      IsWeakEuler2D γ Ω W₀ W := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rescaleEulerField s hk⟩
  have hinv := h.rescaleEulerField s⁻¹ (inv_pos.mpr hk)
  have h0 : (fun x ↦ scalePrim2D s⁻¹ k⁻¹ (scalePrim2D s k (W₀ x))) = W₀ :=
    funext fun x ↦ scalePrim2D_inv_cancel_left hs.ne' hk.ne' (W₀ x)
  rwa [h0, rescaleEulerField_inv_cancel hs.ne' hk.ne'] at hinv

/-- Concrete non-constant moving $(s, k)$-rescaled 1D traveling entropy-wave solution on any
spatial domain $\Omega \subseteq \mathbb{R}$. -/
theorem isClassical_and_weak_rescaleEulerField1D_entropyWave1D
    (γ : ℝ) (Ω : Set ℝ) (s : ℝ) {k : ℝ} (hk : 0 < k) (u₀ p₀ : ℝ) :
    IsClassicalEuler1D γ Ω (rescaleEulerField1D s k (entropyWave1D u₀ p₀)) ∧
      IsWeakEuler1D γ Ω (fun x ↦ scalePrim1D s k (entropyWave1D u₀ p₀ 0 x))
        (rescaleEulerField1D s k (entropyWave1D u₀ p₀)) :=
  ⟨(isClassicalEuler1D_entropyWave1D γ Ω u₀ p₀).rescaleEulerField1D s hk,
    (isWeakEuler1D_entropyWave1D γ Ω u₀ p₀).rescaleEulerField1D s hk⟩

/-- Intended-domain verification of Appendix A's two-parameter $(s, k)$ scaling symmetry on a
concrete non-constant, physically admissible moving 2D traveling entropy wave on both the bounded
outflow domain `unitSquare2D = (0, 1)^2` and whole space `Set.univ`. -/
theorem rescaled_entropyWave2D_nonconstant_on_unitSquare2D {s k : ℝ} (hs : 0 < s) (hk : 0 < k) :
    (∀ t x, (rescaleEulerField s k (entropyWave2D 1 (1 / 2) 1) t x).IsPhysical) ∧
      IsClassicalEuler2D idealGasGamma unitSquare2D
        (rescaleEulerField s k (entropyWave2D 1 (1 / 2) 1)) ∧
      IsClassicalEuler2D idealGasGamma Set.univ
        (rescaleEulerField s k (entropyWave2D 1 (1 / 2) 1)) ∧
      IsWeakEuler2D idealGasGamma unitSquare2D
        (fun x ↦ scalePrim2D s k (entropyWave2D 1 (1 / 2) 1 0 x))
        (rescaleEulerField s k (entropyWave2D 1 (1 / 2) 1)) ∧
      IsWeakEuler2D idealGasGamma Set.univ
        (fun x ↦ scalePrim2D s k (entropyWave2D 1 (1 / 2) 1 0 x))
        (rescaleEulerField s k (entropyWave2D 1 (1 / 2) 1)) ∧
      (∀ t x, machNumber2D idealGasGamma
          (rescaleEulerField s k (entropyWave2D 1 (1 / 2) 1) t x) =
        machNumber2D idealGasGamma (entropyWave2D 1 (1 / 2) 1 (t / k) x)) ∧
      rescaleEulerField s k (entropyWave2D 1 (1 / 2) 1) 0 ![(1 / 8 : ℝ), 1 / 8] ≠
        rescaleEulerField s k (entropyWave2D 1 (1 / 2) 1) 0 ![(3 / 8 : ℝ), 3 / 8] := by
  refine ⟨fun t x ↦ (isPhysical_scalePrim2D_iff hs hk.ne' _).mpr
      (isPhysical_entropyWave2D one_pos (t / k) x),
    (isClassicalEuler2D_entropyWave2D _ _ _ _ _).rescaleEulerField s hk,
    (isClassicalEuler2D_entropyWave2D _ _ _ _ _).rescaleEulerField s hk,
    (isWeakEuler2D_entropyWave2D _ _ _ _ _).rescaleEulerField s hk,
    (isWeakEuler2D_entropyWave2D _ _ _ _ _).rescaleEulerField s hk,
    fun t x ↦ machNumber2D_scalePrim2D hs hk zero_lt_idealGasGamma
      (isPhysical_entropyWave2D one_pos (t / k) x), ?_⟩
  intro h
  have h0 : (0 : ℝ) / k = 0 := zero_div k
  simp only [rescaleEulerField_apply, h0] at h
  exact entropyWave2D_nonconstant_on_unitSquare2D.2.2.2.2.2.2.1
    ((scalePrim2DEquiv hs.ne' hk.ne').injective h)

/-! ### 4. Integer-$k$ Rollout Conjugation, Discrete Sampling, and Final-Horizon Recovery -/

/-- Integer-$k$ discrete rollout conjugation (Appendix A): if a time-evolution family `S` satisfies
scaling equivariance $S_t(S_{s, k} \circ W) = S_{s, k} \circ S_{t / k}(W)$ together with semigroup
additivity $S_{t_1 + t_2} = S_{t_1} \circ S_{t_2}$ and $S_0 = \mathrm{id}$, then taking $k \cdot n$
steps of size `dt` on the $(s, k)$-rescaled initial state and applying the inverse scaling recovers
the $n$-step unscaled rollout $(S_{\mathrm{dt}})^n(W_0)$. -/
theorem iterate_flow_scalePrim2D_conj
    {S : ℝ → ((Fin 2 → ℝ) → EulerPrim2D) → ((Fin 2 → ℝ) → EulerPrim2D)}
    {s : ℝ} (hs : s ≠ 0) {k : ℕ} (hk : 0 < k)
    (hscale : ∀ (t : ℝ) (W : (Fin 2 → ℝ) → EulerPrim2D),
      S t (scalePrim2D s (k : ℝ) ∘ W) = scalePrim2D s (k : ℝ) ∘ S (t / (k : ℝ)) W)
    (hadd : ∀ t₁ t₂ : ℝ, S (t₁ + t₂) = S t₁ ∘ S t₂) (hzero : S 0 = id)
    (dt : ℝ) (n : ℕ) (W₀ : (Fin 2 → ℝ) → EulerPrim2D) :
    scalePrim2D s⁻¹ (k : ℝ)⁻¹ ∘ (S dt)^[k * n] (scalePrim2D s (k : ℝ) ∘ W₀) = (S dt)^[n] W₀ := by
  have hiter : ∀ (m : ℕ) (W : (Fin 2 → ℝ) → EulerPrim2D), (S dt)^[m] W = S ((m : ℝ) * dt) W := by
    intro m; induction m with
    | zero => intro W; simp [hzero]
    | succ m ih =>
      intro W; rw [Function.iterate_succ_apply', ih W]
      simpa [add_mul, one_mul, add_comm] using (congrFun (hadd dt ((m : ℝ) * dt)) W).symm
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [hiter (k * n), hscale, hiter n]
  have htime : (((k * n : ℕ) : ℝ) * dt) / (k : ℝ) = (n : ℝ) * dt := by push_cast; field_simp [hk0]
  rw [htime]; funext x; exact scalePrim2D_inv_cancel_left hs hk0 _

/-- Integer-$k$ 1D trajectory sampling identity: evaluating the rescaled 1D trajectory at
$k \cdot n$ steps of size `dt` and inverting `scalePrim1D` recovers $W(n\,\Delta t, x)$. -/
theorem scalePrim1D_rescaleEulerField1D_nat_mul_dt {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k)
    (W : ℝ → ℝ → EulerPrim1D) (dt : ℝ) (n : ℕ) (x : ℝ) :
    scalePrim1D s⁻¹ (k : ℝ)⁻¹ (rescaleEulerField1D s (k : ℝ) W (((k * n : ℕ) : ℝ) * dt) x) =
      W ((n : ℝ) * dt) x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [rescaleEulerField1D_apply, scalePrim1D_inv_cancel_left hs.ne' hk0]
  have htime : (((k * n : ℕ) : ℝ) * dt) / (k : ℝ) = (n : ℝ) * dt := by push_cast; field_simp [hk0]
  rw [htime]

/-- Integer-$k$ 2D trajectory sampling identity (Appendix A): sampling the rescaled 2D trajectory
at $k \cdot n$ steps of size `dt` and inverting `scalePrim2D` recovers $W(n\,\Delta t, x)$. -/
theorem scalePrim2D_rescaleEulerField_nat_mul_dt {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k)
    (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) (dt : ℝ) (n : ℕ) (x : Fin 2 → ℝ) :
    scalePrim2D s⁻¹ (k : ℝ)⁻¹ (rescaleEulerField s (k : ℝ) W (((k * n : ℕ) : ℝ) * dt) x) =
      W ((n : ℝ) * dt) x := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [rescaleEulerField_apply, scalePrim2D_inv_cancel_left hs.ne' hk0]
  have htime : (((k * n : ℕ) : ℝ) * dt) / (k : ℝ) = (n : ℝ) * dt := by push_cast; field_simp [hk0]
  rw [htime]

/-- Final-horizon recovery for integer-$k$ rollout sampling (Appendix A): taking $k \cdot M$ steps
of size $\Delta t = T / M$ reaches $\widetilde{T} = k T$ and inverting `scalePrim2D` recovers
$W(T, x)$ identically. -/
theorem rescaleEulerField_final_horizon {s : ℝ} (hs : 0 < s) {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (W : ℝ → (Fin 2 → ℝ) → EulerPrim2D) (T : ℝ) (x : Fin 2 → ℝ) :
    (((k * M : ℕ) : ℝ) * (T / (M : ℝ)) = (k : ℝ) * T) ∧
      scalePrim2D s⁻¹ (k : ℝ)⁻¹
        (rescaleEulerField s (k : ℝ) W (((k * M : ℕ) : ℝ) * (T / (M : ℝ))) x) = W T x ∧
      scalePrim2D s⁻¹ (k : ℝ)⁻¹ (rescaleEulerField s (k : ℝ) W ((k : ℝ) * T) x) = W T x := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hhor : ((k * M : ℕ) : ℝ) * (T / (M : ℝ)) = (k : ℝ) * T := by push_cast; field_simp [hM0]
  have hstep : scalePrim2D s⁻¹ (k : ℝ)⁻¹
      (rescaleEulerField s (k : ℝ) W (((k * M : ℕ) : ℝ) * (T / (M : ℝ))) x) = W T x := by
    rw [scalePrim2D_rescaleEulerField_nat_mul_dt hs hk W (T / (M : ℝ)) M x,
      mul_div_cancel₀ T hM0]
  exact ⟨hhor, hstep, hhor ▸ hstep⟩

end Euler

end Papers.arxiv_2606_18221
