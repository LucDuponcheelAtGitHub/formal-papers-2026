module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Guvendi, Omar Mustafa Semra Gurtas
   Dogan, Hassan Hassanabadi, "Electromagnetic wave propagation in static black hole spacetimes:
   an effective refractive index description in Schwarzschild geometry", arXiv:2604.07371 (v2),
   https://arxiv.org/abs/2604.07371, DOI: https://doi.org/10.1088/1402-4896/ae8726. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07371.HelmholtzReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Case-1 Source Discrepancy Counterexamples, Figure 1 Regimes, and Joint Non-Vacuity Witnesses

Formalizes rigorous counterexamples to every Case-1 printed typographical/analytical discrepancy in
the compiled source `main.tex` (`arXiv:2604.07371v2`), together
with strict multipole monotonicity properties for Figure 1, the
nine Figure 1 parameter regimes ($M = 1$, $\ell \in \{1, 2, 3\}$, $\omega \in \{0.1, 1, 10\}$),
and explicit joint non-vacuity witnesses on the genuine Schwarzschild Lorentzian manifold
`(schwSpacetimeDomain M, schwMetric M)`:

* **D1** (Eq. (2.8), $\nu = \theta$, L215): `errata_D1_axial_theta_witness` refutes both
  $\partial_r(f\partial_r A_\phi)$ and $(\partial_r f)\partial_r A_\phi$ on an exact Schwarzschild
  axial Maxwell solution ($M = 1, \ell = 1, m = 1, \psi(r,t) = r^2$).
* **D2** (Eq. (2.9), L236): `errata_D2_schwarzschild_axial_t0_witness` and
  `errata_D2_global_constant_lapse_witness` refute the omitted $f(r)^{-1}$ factor on
  $-\partial_t^2 \psi$.
* **D3** (Eq. (2.14), L315): `errata_D3_polar_sign_witness` refutes $+\frac{\ell(\ell+1)}{r^2}$
  on an exact Schwarzschild polar Maxwell solution ($M = 1, \ell = 1, \omega = 0, b(r,t) = r^2$).
* **D4** (Section 4, L410): `errata_D4_near_horizon_limit_ne_one` proves
  $f(r) n_{\mathrm{Schw}}(r, \omega) \not\to 1$ as $r \to 2M^+$ for all $M > 0, \omega \neq 0$.
* **D5** (Eq. (4.6), L428--435): `errata_D5_far_field_missing_redshift` proves the printed
  $\mathcal{O}(r^{-3})$ claim fails for every $M \neq 0, \omega \neq 0$.
* **D6** (Eqs. (4.7)--(4.8), L437--443): `errata_D6_threshold_missing_lapse_sq` refutes
  $\omega^2 \gtrless V_{\mathrm{EM}}$ at $(M, \ell, r, \omega) = (1, 1, 3, 1/2)$.
* **Figure 1 & Non-vacuity**: `schwEffectivePotential_strictMono_ell`,
  `schwRefractiveIndexSq_strictAnti_ell`, `fig1_multipole_ordering_witness`, `fig1_nine_regimes`,
  `joint_axial_schwarzschild_maxwell_nonvacuous`, `joint_polar_schwarzschild_maxwell_nonvacuous`,
  and `joint_harmonic_helmholtz_minkowski_nonvacuous`.

## Source correspondence

Corresponds to `main.tex` Eq. (2.8) (L215), Eq. (2.9) (L236),
Eq. (2.14) (L315), Section `\label{sec:refractive-index}` (L410, Eqs. (4.6)--(4.8) at L428--443),
and Figure `\label{fig:ref-index-SCHW}` (L467--476).

## Formalization Notes

Documents and witnesses Case-1 errata D1--D6 and the Figure 1 multipole prose sign reversal.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2604_07371

section CommonHelpers

private lemma cd_proj_w {n : WithTop ℕ∞} (i : Fin 4) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ n (fun y : Fin 4 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.contDiffAt

private lemma diff_proj_w (i : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y i) x :=
  (cd_proj_w (n := 1) i x).differentiableAt one_ne_zero

private lemma diff_ofReal_w {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y ↦ (g y : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x hg

private lemma diff_ang_deriv_theta {θ φ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    DifferentiableAt ℝ
      (Function.uncurry fun θ' φ' ↦ deriv (fun s ↦ sphericalHarmonicPhys 1 1 s φ') θ') (θ, φ) := by
  have hY : ContDiffAt ℝ 2 (Function.uncurry (sphericalHarmonicPhys 1 1)) (θ, φ) :=
    (contDiffAt_sphericalHarmonicPhys 1 1 hθ φ).of_le (by simp)
  have hcd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦
      deriv (fun s ↦ sphericalHarmonicPhys 1 1 s p.2) p.1) (θ, φ) :=
    ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (θ, φ)
      (hY.fderiv_right (m := (1 : WithTop ℕ∞)) le_rfl)).congr_of_eventuallyEq <|
      (hY.eventually (by simp)).mono fun p hp ↦ by
        simpa [Function.comp_def] using
          ((hp.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt p.1
            ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  exact hcd.differentiableAt one_ne_zero

private lemma diff_ang_g3 {y : Fin 4 → ℝ} (hy : y 2 ∈ Set.Ioo (0 : ℝ) Real.pi) :
    DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦
      (Real.sin (z 2) : ℂ) * deriv (fun θ' ↦ sphericalHarmonicPhys 1 1 θ' (z 3)) (z 2)) y := by
  have hd : DifferentiableAt ℝ
      (fun z : Fin 4 → ℝ ↦ deriv (fun θ' ↦ sphericalHarmonicPhys 1 1 θ' (z 3)) (z 2)) y := by
    have h := (diff_ang_deriv_theta hy).comp y ((diff_proj_w 2 y).prodMk (diff_proj_w 3 y))
    exact h
  exact (diff_ofReal_w (Real.differentiableAt_sin.comp y (diff_proj_w 2 y))).fun_mul hd

private lemma schw_witness_theta_mem : Real.pi / 4 ∈ Set.Ioo (0 : ℝ) Real.pi :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma schw_witness_pt_mem :
    (![0, 3, Real.pi / 4, 0] : Fin 4 → ℝ) ∈ schwSpacetimeDomain 1 :=
  (mem_schwSpacetimeDomain_iff_of_nonneg zero_le_one).mpr
    ⟨by norm_num, schw_witness_theta_mem⟩

private lemma schw_witness_set_mem :
    (![0, 3, Real.pi / 4, 0] : Fin 4 → ℝ) ∈
      staticSphericalSet (TauCeti.schwarzschildMetricCoeff 1) :=
  (mem_staticSphericalSet_iff).mpr ((mem_staticSphericalDomain_iff
    (contDiffOn_schwarzschildMetricCoeff 1).continuousOn).1 schw_witness_pt_mem)

private lemma schw_witness_diff :
    DifferentiableAt ℝ (TauCeti.schwarzschildMetricCoeff 1) 3 :=
  ((contDiffOn_schwarzschildMetricCoeff 1 3 (by norm_num)).contDiffAt
    (isOpen_Ioi.mem_nhds (by norm_num))).differentiableAt (by simp)

end CommonHelpers

/-! ### 1. Exact Static Schwarzschild Axial Solution and Erratum D1 (Eq. 2.8, L215) -/

section ErrataD1

private lemma schw_one_r_sq_master (r t : ℝ) (hr : r ≠ 0) :
    axialMasterPDE (TauCeti.schwarzschildMetricCoeff 1) 1 (fun ρ _ ↦ (ρ : ℂ) ^ 2) r t := by
  let f := TauCeti.schwarzschildMetricCoeff 1
  have hf_ev : (fun ρ : ℝ ↦ (f ρ : ℂ) * deriv (fun u : ℝ ↦ (u : ℂ) ^ 2) ρ) =ᶠ[𝓝 r]
      fun ρ : ℝ ↦ 2 * (ρ : ℂ) - 4 := by
    filter_upwards [isOpen_ne.mem_nhds hr] with ρ hρ
    have hdu : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (ρ : ℂ)) ρ := by
      simpa using (hasDerivAt_id ρ).ofReal_comp.fun_pow 2
    rw [hdu.deriv, show f ρ = (ρ - 2) / ρ by
      simpa [f] using schwarzschildMetricCoeff_eq_sub_div 1 hρ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hρ]
    ring
  have hd_const : deriv (fun ρ : ℝ ↦ 2 * (ρ : ℂ) - 4) r = 2 := by
    have hd : HasDerivAt (fun ρ : ℝ ↦ 2 * (ρ : ℂ) - 4) 2 r := by
      simpa using ((hasDerivAt_id r).ofReal_comp.const_mul (2 : ℂ)).sub_const (4 : ℂ)
    exact hd.deriv
  rw [axialMasterPDE_iff, deriv_const', deriv_const', mul_zero, zero_add, hf_ev.deriv_eq,
    hd_const]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr]
  ring

private lemma y11_at_phi_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    sphericalHarmonicPhys 1 1 θ 0 =
      ((-Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) := by
  have hθc : θ ∈ Set.Icc (0 : ℝ) Real.pi := Set.Ioo_subset_Icc_self hθ
  have hre : SphericalHarmonic.sphericalHarmonicRe 1 1 0 θ =
      -Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ := by
    simpa [SphericalHarmonic.realBasisN2_three] using
      SphericalHarmonic.realBasisN2_three_apply 0 hθc
  have him : SphericalHarmonic.sphericalHarmonicIm 1 1 0 θ = 0 := by
    simpa [SphericalHarmonic.realBasisN2_one] using SphericalHarmonic.realBasisN2_one_apply 0 hθc
  rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_eq_re_add_im, hre, him]
  simp

private lemma deriv_y11_phi_at_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    deriv (fun φ' ↦ sphericalHarmonicPhys 1 1 θ φ') 0 =
      Complex.I * ((-Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) := by
  rw [deriv_sphericalHarmonicPhys_phi, y11_at_phi_zero hθ]
  simp

private lemma deriv_y11_theta_at_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    deriv (fun θ' ↦ sphericalHarmonicPhys 1 1 θ' 0) θ =
      ((-SphericalHarmonic.normFactor 1 1 * Real.cos θ : ℝ) : ℂ) := by
  simpa [sphericalHarmonicPhys_apply] using
    SphericalHarmonic.deriv_sphericalHarmonic_phi_one_one_eq 0 hθ

/-- **Joint axial Schwarzschild Maxwell non-vacuity** and **D1 counterexample** (`Eq. (2.8)`,
$\nu = \theta$, `main.tex:215`): on `(schwSpacetimeDomain 1,
schwMetric 1)` at $x = (0, 3, \pi/4, 0)$, the nontrivial axial four-potential with
$\psi(r, t) = r^2$ and $Y = Y^{1,1}$ satisfies both `covariantDivAntisymChart (schwMetric 1)`
and `SatisfiesMaxwellEquations`, while both the operator-grouped printed Eq. (2.8) term
$\partial_r(f(r)\,\partial_r A_\phi)$ and the literal product term $(\partial_r f(r))\,\partial_r
A_\phi$ fail to vanish. -/
theorem errata_D1_axial_theta_witness :
    let f := TauCeti.schwarzschildMetricCoeff 1
    let ψ : ℝ → ℝ → ℂ := fun r _ ↦ (r : ℂ) ^ 2
    let Y := sphericalHarmonicPhys 1 1
    let A := axialPotential ψ Y
    let x₀ : Fin 4 → ℝ := ![0, 3, Real.pi / 4, 0]
    ∃ (hx_mem : x₀ ∈ schwSpacetimeDomain 1),
      let x : schwSpacetimeDomain 1 := ⟨x₀, hx_mem⟩
      A x₀ 2 ≠ 0 ∧ A x₀ 3 ≠ 0 ∧
        (∀ b, covariantDivAntisymChart (schwMetric 1) x
          (fun z ↦ contravariantFieldInFrame f A z.1) x b = 0) ∧
        SatisfiesMaxwellEquations f A x₀ ∧
        (-((f (x₀ 1) : ℂ)⁻¹) * partialCoord (partialCoord (fun z ↦ A z 2) 0) 0 x₀ +
          partialCoord (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 3) 1 y) 1 x₀ +
          ((x₀ 1 ^ 2 * Real.sin (x₀ 2) ^ 2 : ℝ) : ℂ)⁻¹ *
            partialCoord (fun y ↦ partialCoord (fun z ↦ A z 2) 3 y -
              partialCoord (fun z ↦ A z 3) 2 y) 3 x₀ ≠ 0) ∧
        (-((f (x₀ 1) : ℂ)⁻¹) * partialCoord (partialCoord (fun z ↦ A z 2) 0) 0 x₀ +
          ((deriv f (x₀ 1) : ℝ) : ℂ) * partialCoord (fun z ↦ A z 3) 1 x₀ +
          ((x₀ 1 ^ 2 * Real.sin (x₀ 2) ^ 2 : ℝ) : ℂ)⁻¹ *
            partialCoord (fun y ↦ partialCoord (fun z ↦ A z 2) 3 y -
              partialCoord (fun z ↦ A z 3) 2 y) 3 x₀ ≠ 0) := by
  intro f ψ Y A x₀
  refine ⟨schw_witness_pt_mem, ?_⟩
  intro x
  have hθ : x₀ 2 ∈ Set.Ioo (0 : ℝ) Real.pi := schw_witness_theta_mem
  have hsin_pos : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_mem_Ioo hθ
  have hcos_pos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hnorm_pos : 0 < SphericalHarmonic.normFactor 1 1 :=
    SphericalHarmonic.normFactor_pos (n := 1) (m := 1) (by norm_num)
  have hsq_pos : 0 < Real.sqrt (3 / (8 * Real.pi)) := by positivity
  have hψ_cd : ContDiffAt ℝ 2 (Function.uncurry ψ) (x₀ 1, x₀ 0) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).contDiffAt
  have hY : IsAngularHarmonicMode 1 Y := isAngularHarmonicMode_sphericalHarmonicPhys 1 1
  have hx_set : x₀ ∈ staticSphericalSet f := schw_witness_set_mem
  have hx_set' := mem_staticSphericalSet_iff.mp hx_set
  have hf_diff : DifferentiableAt ℝ f (x₀ 1) := schw_witness_diff
  have hmax : SatisfiesMaxwellEquations f A x₀ :=
    axialPotential_satisfiesMaxwellEquations hx_set'.1 hx_set'.2.1 hθ hf_diff hψ_cd hY
      (schw_one_r_sq_master (x₀ 1) (x₀ 0) hx_set'.1.ne')
  have hdiv : ∀ b, covariantDivAntisymChart (schwMetric 1) x
      (fun z ↦ contravariantFieldInFrame f A z.1) x b = 0 := by
    have hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x.1 :=
      fun μ ν ↦ differentiableAt_contravariantField_of_fieldStrength
        (contDiffOn_schwarzschildMetricCoeff 1) hx_set
        (differentiableAt_fieldStrength_axialPotential hθ hψ_cd hY) μ ν
    exact (satisfiesMaxwellEquations_iff_covariantDivAntisymChart
      (contDiffOn_schwarzschildMetricCoeff 1) x x hF).mp hmax
  have hθpi : Real.pi / 4 ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hA2_ne : A x₀ 2 ≠ 0 := by
    dsimp only [A, ψ, Y, x₀]
    rw [axialPotential_two]
    change (((3 : ℝ) : ℂ) ^ 2 / (Real.sin (Real.pi / 4) : ℂ)) *
      deriv (fun φ' ↦ sphericalHarmonicPhys 1 1 (Real.pi / 4) φ') 0 ≠ 0
    rw [deriv_y11_phi_at_zero hθpi]
    refine mul_ne_zero (div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hsin_pos.ne')) ?_
    exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hsq_pos.ne') hsin_pos.ne'))
  have hA3_ne : A x₀ 3 ≠ 0 := by
    dsimp only [A, ψ, Y, x₀]
    rw [axialPotential_three]
    change -((3 : ℝ) : ℂ) ^ 2 * (Real.sin (Real.pi / 4) : ℂ) *
      deriv (fun θ' ↦ sphericalHarmonicPhys 1 1 θ' 0) (Real.pi / 4) ≠ 0
    rw [deriv_y11_theta_at_zero hθpi]
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hsin_pos.ne')) ?_
    exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hnorm_pos.ne') hcos_pos.ne')
  have hA2_eq : ∀ z : Fin 4 → ℝ, A z 2 =
      ((z 1 : ℂ) ^ 2 * (Real.sin (z 2) : ℂ)⁻¹) * (Complex.I * Y (z 2) (z 3)) := fun z ↦ by
    change (((z 1 : ℂ) ^ 2) / (Real.sin (z 2) : ℂ)) * deriv (fun φ' ↦ Y (z 2) φ') (z 3) = _
    rw [deriv_sphericalHarmonicPhys_phi, Int.cast_one, mul_one, div_eq_mul_inv]
  have hA2_diff : ∀ y : Fin 4 → ℝ, y 2 ∈ Set.Ioo (0 : ℝ) Real.pi →
      DifferentiableAt ℝ (fun z ↦ A z 2) y := fun y hy ↦ by
    have hs := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hy).ne'
    have h1 := ((diff_ofReal_w (diff_proj_w 1 y)).fun_pow 2).fun_mul
      ((diff_ofReal_w (Real.differentiableAt_sin.comp y (diff_proj_w 2 y))).fun_inv hs)
    have hYcd : ContDiffAt ℝ 2 (Function.uncurry (sphericalHarmonicPhys 1 1)) (y 2, y 3) :=
      (contDiffAt_sphericalHarmonicPhys 1 1 hy (y 3)).of_le (by simp)
    have hYd : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ Y (z 2) (z 3)) y := by
      have h := (hYcd.differentiableAt two_ne_zero).comp y
        ((diff_proj_w 2 y).prodMk (diff_proj_w 3 y))
      exact h
    have h2 := (differentiableAt_const Complex.I).fun_mul hYd
    exact (h1.fun_mul h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp only [Function.comp_def, ← hA2_eq])
  have hU_theta : ∀ᶠ y in 𝓝 x₀, y 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ((continuous_apply 2).continuousAt (x := x₀)).tendsto.eventually (isOpen_Ioo.eventually_mem hθ)
  have h00_zero : partialCoord (partialCoord (fun z ↦ A z 2) 0) 0 x₀ = 0 := by
    have hev0 : partialCoord (fun z ↦ A z 2) 0 =ᶠ[𝓝 x₀] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hU_theta] with y hy
      rw [partialCoord_eq_deriv (hA2_diff y hy),
        show (fun s : ℝ ↦ A (Function.update y 0 s) 2) = fun _ ↦ A y 2 from funext fun s ↦ by
          simp only [A, ψ, axialPotential_two, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
            Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)], deriv_const']
    rw [partialCoord_congr_eventuallyEq hev0, partialCoord_const]
  let g₃ : ℝ → ℝ → ℂ := fun θ φ ↦ (Real.sin θ : ℂ) * deriv (fun θ' ↦ Y θ' φ) θ
  have hg₃_im : (g₃ (Real.pi / 4) 0).im = 0 := by
    dsimp only [g₃, Y]
    rw [deriv_y11_theta_at_zero hθpi]
    simp
  have hA3_eq : ∀ z : Fin 4 → ℝ, A z 3 = (-(z 1 : ℂ) ^ 2) * g₃ (z 2) (z 3) := fun z ↦ by
    change -(z 1 : ℂ) ^ 2 * (Real.sin (z 2) : ℂ) * deriv (fun θ' ↦ Y θ' (z 3)) (z 2) = _
    dsimp only [g₃]; ring
  have h1_ev : partialCoord (fun z ↦ A z 3) 1 =ᶠ[𝓝 x₀]
      fun y ↦ (-2 * (y 1 : ℂ)) * g₃ (y 2) (y 3) := by
    filter_upwards [hU_theta] with y hy
    have h1d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ -(z 1 : ℂ) ^ 2) y :=
      ((diff_ofReal_w (diff_proj_w 1 y)).pow 2).neg
    have h2d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ g₃ (z 2) (z 3)) y := diff_ang_g3 hy
    rw [show (fun z ↦ A z 3) = fun z ↦ (-(z 1 : ℂ) ^ 2) * g₃ (z 2) (z 3) from funext hA3_eq,
      partialCoord_mul h1d h2d]
    have hp1 : partialCoord (fun z : Fin 4 → ℝ ↦ -(z 1 : ℂ) ^ 2) 1 y = -2 * (y 1 : ℂ) := by
      rw [partialCoord_eq_deriv h1d,
        show (fun s : ℝ ↦ -((Function.update y 1 s 1 : ℝ) : ℂ) ^ 2) =
          fun s : ℝ ↦ -(s : ℂ) ^ 2 from funext fun s ↦ by simp]
      have hd : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) ^ 2) (-2 * (y 1 : ℂ)) (y 1) := by
        simpa using ((hasDerivAt_id (y 1)).ofReal_comp.fun_pow 2).fun_neg
      exact hd.deriv
    have hp2 : partialCoord (fun z ↦ g₃ (z 2) (z 3)) 1 y = 0 := by
      rw [partialCoord_eq_deriv h2d,
        show (fun s : ℝ ↦ g₃ (Function.update y 1 s 2) (Function.update y 1 s 3)) =
          fun _ ↦ g₃ (y 2) (y 3) from funext fun s ↦ by simp, deriv_const']
    rw [hp1, hp2, mul_zero, add_zero]
  have ht2a_im :
      (partialCoord (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 3) 1 y) 1 x₀).im = 0 := by
    have hev : (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 3) 1 y) =ᶠ[𝓝 x₀]
        fun y ↦ ((f (y 1) * (-2 * y 1) : ℝ) : ℂ) * g₃ (y 2) (y 3) :=
      h1_ev.mono fun y hy ↦ by dsimp only; rw [hy]; push_cast; ring
    have hf1_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (f (y 1) * (-2 * y 1) : ℝ)) x₀ :=
      (hf_diff.comp x₀ (diff_proj_w 1 x₀)).mul
        ((differentiableAt_const (-2 : ℝ)).mul (diff_proj_w 1 x₀))
    have hlin : DifferentiableAt ℝ
        (fun y : Fin 4 → ℝ ↦ ((f (y 1) * (-2 * y 1) : ℝ) : ℂ) * g₃ (y 2) (y 3)) x₀ :=
      (diff_ofReal_w hf1_d).mul (diff_ang_g3 hθ)
    rw [partialCoord_congr_eventuallyEq hev, partialCoord_eq_deriv hlin,
      show (fun s : ℝ ↦ ((f (Function.update x₀ 1 s 1) *
          (-2 * Function.update x₀ 1 s 1) : ℝ) : ℂ) *
          g₃ (Function.update x₀ 1 s 2) (Function.update x₀ 1 s 3)) =
        fun s ↦ ((f s * (-2 * s) : ℝ) : ℂ) * g₃ (Real.pi / 4) 0 from funext fun s ↦ by simp [x₀]]
    have hfr_d : DifferentiableAt ℝ (fun s : ℝ ↦ f s * (-2 * s)) (x₀ 1) :=
      hf_diff.mul ((differentiableAt_const (-2 : ℝ)).mul differentiableAt_id)
    rw [((hfr_d.hasDerivAt.ofReal_comp).mul_const (g₃ (Real.pi / 4) 0)).deriv, Complex.mul_im,
      hg₃_im, Complex.ofReal_im, Complex.ofReal_re]
    ring
  have ht2b_im :
      (((deriv f (x₀ 1) : ℝ) : ℂ) * partialCoord (fun z ↦ A z 3) 1 x₀).im = 0 := by
    rw [h1_ev.eq_of_nhds, show x₀ 2 = Real.pi / 4 from rfl, show x₀ 3 = 0 from rfl]
    simp [hg₃_im]
  have ht3_im :
      (((x₀ 1 ^ 2 * Real.sin (x₀ 2) ^ 2 : ℝ) : ℂ)⁻¹ *
        partialCoord (fun y ↦ partialCoord (fun z ↦ A z 2) 3 y -
          partialCoord (fun z ↦ A z 3) 2 y) 3 x₀).im =
        2 * Real.sqrt (3 / (8 * Real.pi)) := by
    have hsub_ev : (fun y ↦ partialCoord (fun z ↦ A z 2) 3 y -
        partialCoord (fun z ↦ A z 3) 2 y) =ᶠ[𝓝 x₀]
        fun y ↦ (-2 * (y 1 : ℂ) ^ 2 * (Real.sin (y 2) : ℂ)) * Y (y 2) (y 3) := by
      filter_upwards [hU_theta] with y hy
      have hYcd : ContDiffAt ℝ 2 (Function.uncurry (sphericalHarmonicPhys 1 1)) (y 2, y 3) :=
        (contDiffAt_sphericalHarmonicPhys 1 1 hy (y 3)).of_le (by simp)
      have hY_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ Y (z 2) (z 3)) y := by
        have h := (hYcd.differentiableAt two_ne_zero).comp y
          ((diff_proj_w 2 y).prodMk (diff_proj_w 3 y))
        exact h
      have hp23 : partialCoord (fun z ↦ A z 2) 3 y =
          ((y 1 : ℂ) ^ 2 / (Real.sin (y 2) : ℂ)) *
            deriv (fun φ' ↦ deriv (fun s ↦ Y (y 2) s) φ') (y 3) := by
        have hpart : partialCoord (fun z ↦ A z 2) 3 y =
            partialCoord (fun z ↦ ((z 1 : ℂ) ^ 2 / (Real.sin (z 2) : ℂ)) *
              deriv (fun s ↦ Y (z 2) s) (z 3)) 3 y := rfl
        have hs := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hy).ne'
        have h1d : DifferentiableAt ℝ
            (fun z : Fin 4 → ℝ ↦ (z 1 : ℂ) ^ 2 / (Real.sin (z 2) : ℂ)) y :=
          (((diff_ofReal_w (diff_proj_w 1 y)).pow 2).mul
            ((diff_ofReal_w (Real.differentiableAt_sin.comp y
              (diff_proj_w 2 y))).inv hs)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
        have h2d : DifferentiableAt ℝ
            (fun z : Fin 4 → ℝ ↦ deriv (fun s ↦ Y (z 2) s) (z 3)) y := by
          have heq : (fun z : Fin 4 → ℝ ↦ deriv (fun s ↦ Y (z 2) s) (z 3)) =
              fun z ↦ Complex.I * Y (z 2) (z 3) := funext fun z ↦ by
            dsimp only [Y]
            rw [deriv_sphericalHarmonicPhys_phi]
            simp
          rw [heq]; exact (differentiableAt_const _).mul hY_d
        rw [hpart, partialCoord_mul h1d h2d, partialCoord_eq_deriv h1d,
          show (fun s : ℝ ↦ (Function.update y 3 s 1 : ℂ) ^ 2 /
              (Real.sin (Function.update y 3 s 2) : ℂ)) =
            fun _ ↦ (y 1 : ℂ) ^ 2 / (Real.sin (y 2) : ℂ) from funext fun s ↦ by simp,
          deriv_const', zero_mul, zero_add, partialCoord_eq_deriv h2d,
          show (fun s : ℝ ↦ deriv (fun u ↦ Y (Function.update y 3 s 2) u)
              (Function.update y 3 s 3)) =
            fun φ' ↦ deriv (fun u ↦ Y (y 2) u) φ' from funext fun φ' ↦ by simp]
      have hp32 : partialCoord (fun z ↦ A z 3) 2 y =
          -(y 1 : ℂ) ^ 2 * deriv (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s (y 3)) θ')
            (y 2) := by
        have h1d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ -(z 1 : ℂ) ^ 2) y :=
          ((diff_ofReal_w (diff_proj_w 1 y)).pow 2).neg
        have h2d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ g₃ (z 2) (z 3)) y := diff_ang_g3 hy
        rw [show (fun z ↦ A z 3) = fun z ↦ (-(z 1 : ℂ) ^ 2) * g₃ (z 2) (z 3) from funext hA3_eq,
          partialCoord_mul h1d h2d, partialCoord_eq_deriv h1d,
          show (fun s : ℝ ↦ -((Function.update y 2 s 1 : ℝ) : ℂ) ^ 2) =
            fun _ ↦ -(y 1 : ℂ) ^ 2 from funext fun s ↦ by simp,
          deriv_const', zero_mul, zero_add, partialCoord_eq_deriv h2d,
          show (fun s : ℝ ↦ g₃ (Function.update y 2 s 2) (Function.update y 2 s 3)) =
            fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s (y 3)) θ' from funext fun θ' ↦ by
            simp [g₃]]
      have heig := angularLaplacian_sphericalHarmonicPhys 1 1 hy (y 3)
      rw [angularLaplacian_apply, Complex.ofReal_pow] at heig
      have hsinC := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hy).ne'
      dsimp only [Y] at hp23 hp32 ⊢
      rw [hp23, hp32]
      simp only [Nat.cast_one] at heig
      field_simp [hsinC] at heig ⊢
      linear_combination (y 1 : ℂ) ^ 2 * heig
    have hY0_cd : ContDiffAt ℝ 2 (Function.uncurry (sphericalHarmonicPhys 1 1)) (x₀ 2, x₀ 3) :=
      (contDiffAt_sphericalHarmonicPhys 1 1 hθ (x₀ 3)).of_le (by simp)
    have hY0_d : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ Y (z 2) (z 3)) x₀ := by
      have h := (hY0_cd.differentiableAt two_ne_zero).comp x₀
        ((diff_proj_w 2 x₀).prodMk (diff_proj_w 3 x₀))
      exact h
    have hd_all : DifferentiableAt ℝ
        (fun y : Fin 4 → ℝ ↦ (-2 * (y 1 : ℂ) ^ 2 * (Real.sin (y 2) : ℂ)) * Y (y 2) (y 3)) x₀ :=
      ((((diff_ofReal_w (diff_proj_w 1 x₀)).pow 2).const_mul _).mul
        (diff_ofReal_w (Real.differentiableAt_sin.comp x₀ (diff_proj_w 2 x₀)))).mul hY0_d
    rw [partialCoord_congr_eventuallyEq hsub_ev, partialCoord_eq_deriv hd_all,
      show (fun s : ℝ ↦ (-2 * (Function.update x₀ 3 s 1 : ℂ) ^ 2 *
          (Real.sin (Function.update x₀ 3 s 2) : ℂ)) *
          Y (Function.update x₀ 3 s 2) (Function.update x₀ 3 s 3)) =
        fun s ↦ (-2 * (x₀ 1 : ℂ) ^ 2 * (Real.sin (x₀ 2) : ℂ)) * Y (x₀ 2) s from
        funext fun s ↦ by simp,
      deriv_const_mul_field]
    have hx1C : (x₀ 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num [x₀])
    have hsinC' : (Real.sin (Real.pi / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    rw [show x₀ 2 = Real.pi / 4 from rfl, show x₀ 3 = 0 from rfl, deriv_y11_phi_at_zero hθpi]
    have hval : ((x₀ 1 ^ 2 * Real.sin (Real.pi / 4) ^ 2 : ℝ) : ℂ)⁻¹ *
        ((-2 * (x₀ 1 : ℂ) ^ 2 * (Real.sin (Real.pi / 4) : ℂ)) *
          (Complex.I * ((-Real.sqrt (3 / (8 * Real.pi)) * Real.sin (Real.pi / 4) : ℝ) : ℂ))) =
        ((2 * Real.sqrt (3 / (8 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
      field_simp [hx1C, hsinC']
    rw [hval]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  refine ⟨hA2_ne, hA3_ne, hdiv, hmax, ?_, ?_⟩
  · intro heq
    have him := congrArg Complex.im heq
    simp only [h00_zero, mul_zero, zero_add, Complex.add_im, ht2a_im, ht3_im,
      Complex.zero_im] at him
    linarith
  · intro heq
    have him := congrArg Complex.im heq
    simp only [h00_zero, mul_zero, zero_add, Complex.add_im, ht2b_im, ht3_im,
      Complex.zero_im] at him
    linarith

end ErrataD1

/-! ### 2. Omitted Temporal Factor $f(r)^{-1}$ in Eq. (2.9) (Erratum D2, L236) -/

section ErrataD2

private lemma j2_mul_r_ode {r : ℝ} (hr : r ≠ 0) :
    let u : ℝ → ℝ := fun ρ ↦ (3 / ρ ^ 2 - 1) * Real.sin ρ - 3 / ρ * Real.cos ρ
    deriv (deriv u) r + (1 - 6 / r ^ 2) * u r = 0 := by
  intro u
  let v : ℝ → ℝ := fun ρ ↦
    (-6 * (ρ ^ 3)⁻¹ + 3 * ρ⁻¹) * Real.sin ρ + (6 * (ρ ^ 2)⁻¹ - 1) * Real.cos ρ
  have hu_deriv : ∀ {ρ : ℝ}, ρ ≠ 0 → HasDerivAt u (v ρ) ρ := by
    intro ρ hρ
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 * (s ^ 2)⁻¹ - 1) (-6 * (ρ ^ 3)⁻¹) ρ := by
      have hp := ((hasDerivAt_pow 2 ρ).inv (pow_ne_zero 2 hρ)).const_mul (3 : ℝ)
      refine (hp.sub_const 1).congr_deriv ?_
      field_simp [hρ]; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s⁻¹) (3 * -(ρ ^ 2)⁻¹) ρ :=
      (hasDerivAt_inv hρ).const_mul (3 : ℝ)
    have htot := (h1.fun_mul (Real.hasDerivAt_sin ρ)).fun_sub (h2.fun_mul (Real.hasDerivAt_cos ρ))
    refine (htot.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s; dsimp only [u]; simp only [div_eq_mul_inv]
    · dsimp only [v]; ring
  have hev_deriv : deriv u =ᶠ[𝓝 r] v := by
    filter_upwards [isOpen_ne.mem_nhds hr] with ρ hρ
    exact (hu_deriv hρ).deriv
  have hv_deriv : HasDerivAt v (-(1 - 6 / r ^ 2) * u r) r := by
    have hA : HasDerivAt (fun ρ : ℝ ↦ -6 * (ρ ^ 3)⁻¹ + 3 * ρ⁻¹)
        (18 * (r ^ 4)⁻¹ - 3 * (r ^ 2)⁻¹) r := by
      have hp3 := ((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul (-6 : ℝ)
      have hp1 := (hasDerivAt_inv hr).const_mul (3 : ℝ)
      refine (hp3.add hp1).congr_deriv ?_
      field_simp [hr]; ring
    have hB : HasDerivAt (fun ρ : ℝ ↦ 6 * (ρ ^ 2)⁻¹ - 1) (-12 * (r ^ 3)⁻¹) r := by
      have hp2 := ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (6 : ℝ)
      refine (hp2.sub_const 1).congr_deriv ?_
      field_simp [hr]; ring
    refine ((hA.mul (Real.hasDerivAt_sin r)).add
      (hB.mul (Real.hasDerivAt_cos r))).congr_deriv ?_
    dsimp only [u]
    field_simp [hr]
    ring
  rw [hev_deriv.deriv_eq, hv_deriv.deriv]
  ring

/-- **D2 Schwarzschild counterexample** (Eq. (2.9), `main.tex:236`):
on `(schwSpacetimeDomain 1, schwMetric 1)`, the profile
$\psi_2(r, t) = r^3 + \frac{1}{2} t^2 f(r) (4r - 6)$ satisfies both `axialMasterPDE` and
`covariantDivAntisymChart (schwMetric 1)` at `(t, r, θ, φ) = (0, 3, π/4, 0)`, whereas printed
Eq. (2.9) without $f(r)^{-1}$ evaluates to `4 ≠ 0`. -/
theorem errata_D2_schwarzschild_axial_t0_witness :
    let f := TauCeti.schwarzschildMetricCoeff 1
    let ψ : ℝ → ℝ → ℂ := fun r t ↦
      (r : ℂ) ^ 3 + (1 / 2 : ℂ) * (t : ℂ) ^ 2 * ((f r : ℂ) * (4 * (r : ℂ) - 6))
    let Y := sphericalHarmonicPhys 1 1
    let A := axialPotential ψ Y
    let x₀ : Fin 4 → ℝ := ![0, 3, Real.pi / 4, 0]
    ∃ (hx_mem : x₀ ∈ schwSpacetimeDomain 1),
      let x : schwSpacetimeDomain 1 := ⟨x₀, hx_mem⟩
      axialMasterPDE f 1 ψ 3 0 ∧
        SatisfiesMaxwellEquations f A x₀ ∧
        (∀ b, covariantDivAntisymChart (schwMetric 1) x
          (fun z ↦ contravariantFieldInFrame f A z.1) x b = 0) ∧
        (-deriv (fun s ↦ deriv (fun u ↦ ψ 3 u) s) 0 +
          deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u 0) ρ) 3 -
          (((1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ) * ψ 3 0 = 4) ∧
        (-deriv (fun s ↦ deriv (fun u ↦ ψ 3 u) s) 0 +
          deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u 0) ρ) 3 -
          (((1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ) * ψ 3 0 ≠ 0) := by
  intro f ψ Y A x₀
  refine ⟨schw_witness_pt_mem, ?_⟩
  intro x
  have hθ : x₀ 2 ∈ Set.Ioo (0 : ℝ) Real.pi := schw_witness_theta_mem
  have hf_at_3 : f 3 = 1 / 3 := by
    rw [show f 3 = 1 - 2 * 1 / 3 from TauCeti.schwarzschildMetricCoeff_apply 1 3]; norm_num
  have hψ0_ev : (fun ρ : ℝ ↦ ψ ρ 0) = fun ρ : ℝ ↦ (ρ : ℂ) ^ 3 := by
    ext ρ; dsimp [ψ]; simp
  have hfr_ev : (fun ρ : ℝ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u 0) ρ) =ᶠ[𝓝 3]
      fun ρ : ℝ ↦ 3 * (ρ : ℂ) ^ 2 - 6 * (ρ : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (3 : ℝ) ≠ 0)] with ρ hρ
    rw [hψ0_ev]
    have hdu : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 3) (3 * (ρ : ℂ) ^ 2) ρ := by
      simpa using (hasDerivAt_id ρ).ofReal_comp.fun_pow 3
    rw [hdu.deriv, show f ρ = (ρ - 2) / ρ by
      simpa [f] using schwarzschildMetricCoeff_eq_sub_div 1 hρ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hρ]
    ring
  have hr_deriv : deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u 0) ρ) 3 = 12 := by
    have hd : HasDerivAt (fun ρ : ℝ ↦ 3 * (ρ : ℂ) ^ 2 - 6 * (ρ : ℂ)) 12 3 := by
      refine ((((hasDerivAt_id (3 : ℝ)).ofReal_comp.fun_pow 2).const_mul (3 : ℂ)).fun_sub
        ((hasDerivAt_id (3 : ℝ)).ofReal_comp.const_mul (6 : ℂ))).congr_deriv ?_
      norm_num
    rw [hfr_ev.deriv_eq, hd.deriv]
  have ht_ev : (fun s : ℝ ↦ deriv (fun u ↦ ψ 3 u) s) = fun s : ℝ ↦ 2 * (s : ℂ) := by
    ext s
    have hfn : (fun u : ℝ ↦ ψ 3 u) = fun u : ℝ ↦ 27 + (u : ℂ) ^ 2 := by
      ext u; dsimp [ψ]; rw [hf_at_3]; norm_num; ring
    rw [hfn]
    have hd : HasDerivAt (fun u : ℝ ↦ (27 : ℂ) + (u : ℂ) ^ 2) (2 * (s : ℂ)) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.fun_pow 2).const_add (27 : ℂ)
    exact hd.deriv
  have ht_deriv : deriv (fun s ↦ deriv (fun u ↦ ψ 3 u) s) 0 = 2 := by
    rw [ht_ev]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ)) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (2 : ℂ)
    exact hd.deriv
  have hψ_val : ψ 3 0 = 27 := by dsimp [ψ]; norm_num
  have hpde : axialMasterPDE f 1 ψ 3 0 := by
    rw [axialMasterPDE_iff, hf_at_3, ht_deriv, hr_deriv, hψ_val]
    norm_num
  have hcd_f3 : ContDiffAt ℝ 2 f 3 :=
    ((contDiffOn_schwarzschildMetricCoeff 1 3 (by norm_num)).contDiffAt
      (isOpen_Ioi.mem_nhds (by norm_num))).of_le (by simp)
  have hcd_f1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ f p.1) (3, 0) :=
    hcd_f3.comp (g := f) (3, 0) contDiffAt_fst
  have hcd_f : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (f p.1 : ℂ)) (3, 0) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (3, 0) hcd_f1
  have hψ_cd : ContDiffAt ℝ 2 (Function.uncurry ψ) (x₀ 1, x₀ 0) := by
    change ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ 3 +
        (1 / 2 : ℂ) * (p.2 : ℂ) ^ 2 * ((f p.1 : ℂ) * (4 * (p.1 : ℂ) - 6))) (3, 0)
    have hp1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) (3, 0) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
    have hp2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) (3, 0) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffAt
    exact (hp1.pow 3).add ((contDiffAt_const.mul (hp2.pow 2)).mul
      (hcd_f.mul ((contDiffAt_const.mul hp1).sub contDiffAt_const)))
  have hx_set : x₀ ∈ staticSphericalSet f := schw_witness_set_mem
  have hx_set' := mem_staticSphericalSet_iff.mp hx_set
  have hf_diff : DifferentiableAt ℝ f (x₀ 1) := schw_witness_diff
  have hY := isAngularHarmonicMode_sphericalHarmonicPhys 1 1
  have hmax : SatisfiesMaxwellEquations f A x₀ :=
    axialPotential_satisfiesMaxwellEquations hx_set'.1 hx_set'.2.1 hθ hf_diff hψ_cd hY hpde
  have hdiv : ∀ b, covariantDivAntisymChart (schwMetric 1) x
      (fun z ↦ contravariantFieldInFrame f A z.1) x b = 0 := by
    have hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x.1 :=
      fun μ ν ↦ differentiableAt_contravariantField_of_fieldStrength
        (contDiffOn_schwarzschildMetricCoeff 1) hx_set
        (differentiableAt_fieldStrength_axialPotential hθ hψ_cd hY) μ ν
    exact (satisfiesMaxwellEquations_iff_covariantDivAntisymChart
      (contDiffOn_schwarzschildMetricCoeff 1) x x hF).mp hmax
  have h4 : -deriv (fun s ↦ deriv (fun u ↦ ψ 3 u) s) 0 +
      deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u 0) ρ) 3 -
      (((1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ) * ψ 3 0 = 4 := by
    rw [ht_deriv, hr_deriv, hψ_val]; norm_num
  exact ⟨hpde, hmax, hdiv, h4, by rw [h4]; norm_num⟩

/-- **D2 global constant-lapse counterexample** (Eq. (2.9),
`main.tex:236`): on the constant-lapse spacetime with
$f(r) = 1/3$, $\ell = 1$, $\omega = 1/3$, the global harmonic spherical-Bessel solution
$\psi(r, t) = e^{-it/3}\big((3/r^2 - 1)\sin r - (3/r)\cos r\big)$ satisfies `axialMasterPDE`,
`SatisfiesMaxwellEquations`, and `covariantDivAntisymChart` everywhere on $r > 0$,
$\theta \in (0, \pi)$, while printed Eq. (2.9) is nonzero at $r = \pi$ (and wherever $\psi \neq 0$).
-/
theorem errata_D2_global_constant_lapse_witness :
    let f : ℝ → ℝ := fun _ ↦ 1 / 3
    let u : ℝ → ℝ := fun r ↦ (3 / r ^ 2 - 1) * Real.sin r - 3 / r * Real.cos r
    let ψ : ℝ → ℝ → ℂ := fun r t ↦
      Complex.exp (-Complex.I * ((1 / 3 : ℝ) : ℂ) * (t : ℂ)) * (u r : ℂ)
    let Y := sphericalHarmonicPhys 1 1
    let A := axialPotential ψ Y
    let hf_cont : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioi 0) := contDiffOn_const
    let x₀ : Fin 4 → ℝ := ![0, Real.pi, Real.pi / 4, 0]
    (∀ r > 0, ∀ t : ℝ, axialMasterPDE f 1 ψ r t) ∧
    (∀ t r θ φ : ℝ, 0 < r → θ ∈ Set.Ioo (0 : ℝ) Real.pi →
      SatisfiesMaxwellEquations f A ![t, r, θ, φ]) ∧
    (∀ hx_mem : x₀ ∈ staticSphericalDomain f hf_cont.continuousOn,
      ∀ b, covariantDivAntisymChart (staticSphericalMetric f hf_cont) ⟨x₀, hx_mem⟩
        (fun z ↦ contravariantFieldInFrame f A z.1) ⟨x₀, hx_mem⟩ b = 0) ∧
    (-deriv (fun s ↦ deriv (fun u' ↦ ψ Real.pi u') s) 0 +
      deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u' ↦ ψ u' 0) ρ) Real.pi -
      (((1 : ℝ) * (1 + 1) / Real.pi ^ 2 : ℝ) : ℂ) * ψ Real.pi 0 ≠ 0) := by
  intro f u ψ Y A hf_cont x₀
  have hucd_real : ∀ {r : ℝ}, r ≠ 0 → ContDiffAt ℝ 2 u r := fun {r} hr ↦ by
    have h_inv : ContDiffAt ℝ 2 (fun ρ : ℝ ↦ ρ⁻¹) r := contDiffAt_inv ℝ hr
    have h_inv2 : ContDiffAt ℝ 2 (fun ρ : ℝ ↦ (ρ ^ 2)⁻¹) r :=
      (contDiffAt_id.pow 2).inv (pow_ne_zero 2 hr)
    have h_u : ContDiffAt ℝ 2 (fun ρ : ℝ ↦ (3 * (ρ ^ 2)⁻¹ - 1) * Real.sin ρ -
        (3 * ρ⁻¹) * Real.cos ρ) r :=
      (((contDiffAt_const.mul h_inv2).sub contDiffAt_const).mul Real.contDiff_sin.contDiffAt).sub
        ((contDiffAt_const.mul h_inv).mul Real.contDiff_cos.contDiffAt)
    exact h_u.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ ↦ by
      simp [u, div_eq_mul_inv])
  have hucd : ∀ {r : ℝ}, r ≠ 0 → ContDiffAt ℝ 2 (fun ρ : ℝ ↦ (u ρ : ℂ)) r := fun {r} hr ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (hucd_real hr)
  have hpde : ∀ r > 0, ∀ t : ℝ, axialMasterPDE f 1 ψ r t := by
    intro r hr t
    have hR : ContDiffAt ℝ 2 (fun ρ : ℝ ↦ (u ρ : ℂ)) r := hucd hr.ne'
    rw [show ψ = fun ρ (s : ℝ) ↦
        Complex.exp (-Complex.I * ((1 / 3 : ℝ) : ℂ) * (s : ℂ)) * (u ρ : ℂ) from rfl,
      axialMasterPDE_harmonic_iff (by norm_num [f]) (differentiableAt_const (1 / 3 : ℝ)) hR,
      axialRadialODE_iff]
    have hu_deriv : deriv (fun ρ : ℝ ↦ (u ρ : ℂ)) r = ((deriv u r : ℝ) : ℂ) :=
      ((hucd_real hr.ne').differentiableAt two_ne_zero).hasDerivAt.ofReal_comp.deriv
    have hderiv_ev : (fun ρ : ℝ ↦ deriv (fun v : ℝ ↦ (u v : ℂ)) ρ) =ᶠ[𝓝 r]
        fun ρ ↦ ((deriv u ρ : ℝ) : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hr.ne'] with ρ hρ
      exact ((hucd_real hρ).differentiableAt two_ne_zero).hasDerivAt.ofReal_comp.deriv
    have hur2 : DifferentiableAt ℝ (deriv u) r :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp r
        ((hucd_real hr.ne').fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero
    rw [hderiv_ev.deriv_eq, hur2.hasDerivAt.ofReal_comp.deriv, hu_deriv]
    have hode := congrArg (fun x : ℝ ↦ (x : ℂ)) (j2_mul_r_ode hr.ne')
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_zero] at hode
    rw [deriv_const', zero_div, Complex.ofReal_zero, zero_mul, add_zero]
    dsimp only [u]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, Nat.cast_one]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne'] at hode ⊢
    linear_combination hode
  have hcd_ψ : ∀ {r t : ℝ}, r > 0 → ContDiffAt ℝ 2 (Function.uncurry ψ) (r, t) := by
    intro r t hr
    have h1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦
        Complex.exp (-Complex.I * ((1 / 3 : ℝ) : ℂ) * (p.2 : ℂ))) (r, t) :=
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (u p.1 : ℂ)) (r, t) :=
      (hucd hr.ne').comp (r, t) contDiffAt_fst
    exact h1.mul h2
  have hmax : ∀ t r θ φ : ℝ, 0 < r → θ ∈ Set.Ioo (0 : ℝ) Real.pi →
      SatisfiesMaxwellEquations f A ![t, r, θ, φ] := by
    intro t r θ φ hr hθ
    exact axialPotential_satisfiesMaxwellEquations hr (by norm_num [f]) hθ
      (differentiableAt_const (1 / 3 : ℝ)) (hcd_ψ hr)
      (isAngularHarmonicMode_sphericalHarmonicPhys 1 1) (hpde r hr t)
  have hdiv : ∀ hx_mem : x₀ ∈ staticSphericalDomain f hf_cont.continuousOn,
      ∀ b, covariantDivAntisymChart (staticSphericalMetric f hf_cont) ⟨x₀, hx_mem⟩
        (fun z ↦ contravariantFieldInFrame f A z.1) ⟨x₀, hx_mem⟩ b = 0 := by
    intro hx_mem
    have hx_set : x₀ ∈ staticSphericalSet f := (mem_staticSphericalSet_iff).mpr
      ((mem_staticSphericalDomain_iff hf_cont.continuousOn).1 hx_mem)
    have hx_set' := mem_staticSphericalSet_iff.mp hx_set
    have hθ0 : x₀ 2 ∈ Set.Ioo (0 : ℝ) Real.pi := hx_set'.2.2
    have hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x₀ :=
      fun μ ν ↦ differentiableAt_contravariantField_of_fieldStrength hf_cont hx_set
        (differentiableAt_fieldStrength_axialPotential hθ0 (hcd_ψ hx_set'.1)
          (isAngularHarmonicMode_sphericalHarmonicPhys 1 1)) μ ν
    exact (satisfiesMaxwellEquations_iff_covariantDivAntisymChart hf_cont ⟨x₀, hx_mem⟩
      ⟨x₀, hx_mem⟩ hF).mp (hmax 0 Real.pi (Real.pi / 4) 0 Real.pi_pos hθ0)
  have hpi_err : -deriv (fun s ↦ deriv (fun u' ↦ ψ Real.pi u') s) 0 +
      deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u' ↦ ψ u' 0) ρ) Real.pi -
      (((1 : ℝ) * (1 + 1) / Real.pi ^ 2 : ℝ) : ℂ) * ψ Real.pi 0 ≠ 0 := by
    have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_pos.ne'
    have h_true := (axialMasterPDE_iff f 1 ψ Real.pi 0).mp (hpde Real.pi Real.pi_pos 0)
    have hu_pi : ψ Real.pi 0 = ((3 / Real.pi : ℝ) : ℂ) := by
      dsimp [ψ, u]; simp [Real.sin_pi, Real.cos_pi]
    have hd_t : deriv (fun s ↦ deriv (fun u' ↦ ψ Real.pi u') s) 0 =
        -((1 / 3 : ℂ) ^ 2) * ψ Real.pi 0 := by
      have hd1 : ∀ s : ℝ, HasDerivAt (fun w : ℝ ↦
          Complex.exp (-Complex.I * ((1 / 3 : ℝ) : ℂ) * (w : ℂ)))
          (Complex.exp (-Complex.I * ((1 / 3 : ℝ) : ℂ) * (s : ℂ)) *
            (-Complex.I * ((1 / 3 : ℝ) : ℂ))) s := fun s ↦ by
        simpa [mul_assoc] using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul
          (-Complex.I * ((1 / 3 : ℝ) : ℂ))).cexp
      have h1 : (fun s : ℝ ↦ deriv (fun u' ↦ ψ Real.pi u') s) =
          fun s : ℝ ↦ (-Complex.I * (1 / 3 : ℂ) * ψ Real.pi 0) *
            Complex.exp (-Complex.I * ((1 / 3 : ℝ) : ℂ) * (s : ℂ)) := by
        ext s
        have hc : (fun w : ℝ ↦ ψ Real.pi w) =
            fun w : ℝ ↦ Complex.exp (-Complex.I * ((1 / 3 : ℝ) : ℂ) * (w : ℂ)) *
              (u Real.pi : ℂ) := rfl
        rw [hc, ((hd1 s).mul_const (u Real.pi : ℂ)).deriv, hu_pi]
        dsimp [ψ, u]; simp [Real.sin_pi, Real.cos_pi]; ring
      rw [h1, ((hd1 0).const_mul _).deriv, hu_pi]
      norm_num
      linear_combination (3 / (Real.pi : ℂ)) * (1 / 9 : ℂ) * Complex.I_sq
    intro herr
    have hdiff : ((1 / (f Real.pi : ℂ)) - 1) * deriv (fun s ↦ deriv (fun u' ↦ ψ Real.pi u') s) 0 =
        0 := by
      push_cast at h_true herr
      linear_combination herr - h_true
    rw [hd_t, hu_pi] at hdiff
    dsimp only [f] at hdiff
    norm_num at hdiff
  exact ⟨hpde, hmax, hdiv, hpi_err⟩

end ErrataD2

/-! ### 3. Polar Radial ODE Angular Sign Reversal (Erratum D3, Eq. 2.14, L315) -/

section ErrataD3

/-- **Joint polar Schwarzschild Maxwell non-vacuity** and **D3 counterexample** (Eq. (2.14),
`main.tex:315`): on `(schwSpacetimeDomain 1, schwMetric 1)` at
$x = (0, 3, \pi/4, 0)$, the nontrivial static ($M = 1, \ell = 1, \omega = 0$) $K = 0$-gauge polar
solution $Q_1(r, t) = -2(r - 2)$, $Q_2 = 0$, $K = 0$, $Y = Y^{1,0}$ recovers master variable
$b(r, t) = r^2$, solves `polarRadialODE`, `polarFirstOrderSystem`, `polarMaxwellSystem`,
`SatisfiesMaxwellEquations`, and `covariantDivAntisymChart (schwMetric 1)`, while both the
operator-grouped and literal-product printed Eq. (2.14) expressions (with $+\ell(\ell+1)/r^2$)
fail to vanish (`4 ≠ 0` and `10/3 ≠ 0`). -/
theorem errata_D3_polar_sign_witness :
    let f := TauCeti.schwarzschildMetricCoeff 1
    let Q₁ : ℝ → ℝ → ℂ := fun r _ ↦ -2 * ((r : ℂ) - 2)
    let Q₂ : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let K : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let B : ℝ → ℂ := fun r ↦ (r : ℂ) ^ 2
    let Y := sphericalHarmonicPhys 1 0
    let A := polarPotential Q₁ Q₂ K Y
    let x₀ : Fin 4 → ℝ := ![0, 3, Real.pi / 4, 0]
    ∃ (hx_mem : x₀ ∈ schwSpacetimeDomain 1),
      let x : schwSpacetimeDomain 1 := ⟨x₀, hx_mem⟩
      A x₀ 0 ≠ 0 ∧
        polarMasterVar 1 Q₁ Q₂ 3 0 = B 3 ∧
        polarRadialODE f 1 0 B 3 ∧
        polarFirstOrderSystem f Q₁ Q₂ K (fun r _ ↦ B r) 3 0 ∧
        polarMaxwellSystem f 1 Q₁ Q₂ K 3 0 ∧
        SatisfiesMaxwellEquations f A x₀ ∧
        (∀ b, covariantDivAntisymChart (schwMetric 1) x
          (fun z ↦ contravariantFieldInFrame f A z.1) x b = 0) ∧
        (deriv (fun ρ ↦ (f ρ : ℂ) * deriv B ρ) 3 +
          (((0 ^ 2 / f 3 + (1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ)) * B 3 = 4) ∧
        (deriv (fun ρ ↦ (f ρ : ℂ) * deriv B ρ) 3 +
          (((0 ^ 2 / f 3 + (1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ)) * B 3 ≠ 0) ∧
        (((deriv f 3 : ℝ) : ℂ) * deriv B 3 +
          (((0 ^ 2 / f 3 + (1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ)) * B 3 = 10 / 3) ∧
        (((deriv f 3 : ℝ) : ℂ) * deriv B 3 +
          (((0 ^ 2 / f 3 + (1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ)) * B 3 ≠ 0) := by
  intro f Q₁ Q₂ K B Y A x₀
  refine ⟨schw_witness_pt_mem, ?_⟩
  intro x
  have hθ : x₀ 2 ∈ Set.Ioo (0 : ℝ) Real.pi := schw_witness_theta_mem
  have hf_at_3 : f 3 = 1 / 3 := by
    rw [show f 3 = 1 - 2 * 1 / 3 from TauCeti.schwarzschildMetricCoeff_apply 1 3]; norm_num
  have hderiv_f3 : deriv f 3 = 2 / 9 := by
    dsimp [f]
    rw [deriv_schwarzschildMetricCoeff 1 (by norm_num)]
    norm_num
  have hdB : ∀ r : ℝ, deriv B r = 2 * (r : ℂ) := fun r ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa using (hasDerivAt_id r).ofReal_comp.fun_pow 2
    exact hd.deriv
  have hQ₁_deriv : ∀ r t : ℝ, deriv (fun u ↦ Q₁ u t) r = -2 := fun r _ ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -2 * ((u : ℂ) - 2)) (-2) r := by
      simpa using (((hasDerivAt_id r).ofReal_comp.sub_const 2).const_mul (-2 : ℂ))
    exact hd.deriv
  have hr2Q₁_deriv : deriv (fun ρ : ℝ ↦ (ρ : ℂ) ^ 2 *
      (deriv (fun u ↦ Q₁ u 0) ρ - deriv (fun u ↦ Q₂ ρ u) 0)) 3 = -12 := by
    have heq : (fun ρ : ℝ ↦ (ρ : ℂ) ^ 2 *
        (deriv (fun u ↦ Q₁ u 0) ρ - deriv (fun u ↦ Q₂ ρ u) 0)) =
        fun ρ : ℝ ↦ -2 * (ρ : ℂ) ^ 2 := by
      ext ρ; rw [hQ₁_deriv ρ 0]; dsimp [Q₂]; simp [deriv_const']; ring
    rw [heq]
    have hd : HasDerivAt (fun ρ : ℝ ↦ -2 * (ρ : ℂ) ^ 2) (-4 * (3 : ℂ)) 3 := by
      refine (((hasDerivAt_id (3 : ℝ)).ofReal_comp.fun_pow 2).const_mul (-2 : ℂ)).congr_deriv ?_
      simp [id]; ring
    rw [hd.deriv]; norm_num
  have hfB_ev : (fun ρ : ℝ ↦ (f ρ : ℂ) * deriv B ρ) =ᶠ[𝓝 3] fun ρ : ℝ ↦ 2 * (ρ : ℂ) - 4 := by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (3 : ℝ) ≠ 0)] with ρ hρ
    rw [hdB ρ, show f ρ = (ρ - 2) / ρ by simpa [f] using schwarzschildMetricCoeff_eq_sub_div 1 hρ]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hρ]; ring
  have hderiv_fB3 : deriv (fun ρ ↦ (f ρ : ℂ) * deriv B ρ) 3 = 2 := by
    have hd : HasDerivAt (fun ρ : ℝ ↦ 2 * (ρ : ℂ) - 4) 2 3 := by
      simpa using ((hasDerivAt_id (3 : ℝ)).ofReal_comp.const_mul (2 : ℂ)).sub_const 4
    rw [hfB_ev.deriv_eq, hd.deriv]
  have hY_val : Y (Real.pi / 4) 0 =
      ((Real.sqrt (3 / (4 * Real.pi)) * Real.cos (Real.pi / 4) : ℝ) : ℂ) := by
    dsimp [Y]; rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_zero_right]
    simp only [Nat.cast_one, Polynomial.legendre_one, Polynomial.eval_X]
    norm_num
  have hY_ne : Y (x₀ 2) (x₀ 3) ≠ 0 := by
    change Y (Real.pi / 4) 0 ≠ 0
    rw [hY_val, Real.cos_pi_div_four]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hY_theta : deriv (fun θ' ↦ Y θ' (x₀ 3)) (x₀ 2) ≠ 0 := by
    change deriv (fun θ' ↦ Y θ' 0) (Real.pi / 4) ≠ 0
    have heq : (fun θ' ↦ Y θ' 0) =
        fun θ' ↦ ((Real.sqrt (3 / (4 * Real.pi)) : ℝ) : ℂ) * (Real.cos θ' : ℂ) := by
      ext θ'
      dsimp [Y]
      rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_zero_right]
      simp [Complex.ofReal_mul]
      norm_num
    rw [heq]
    have hd : HasDerivAt
        (fun θ' : ℝ ↦ ((Real.sqrt (3 / (4 * Real.pi)) : ℝ) : ℂ) * (Real.cos θ' : ℂ))
        (((Real.sqrt (3 / (4 * Real.pi)) : ℝ) : ℂ) * (-Real.sin (Real.pi / 4) : ℂ))
        (Real.pi / 4) := by
      simpa using (Real.hasDerivAt_cos (Real.pi / 4)).ofReal_comp.const_mul _
    rw [hd.deriv, ne_eq, mul_eq_zero]
    push Not
    exact ⟨Complex.ofReal_ne_zero.mpr (by positivity),
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        (Real.sin_pos_of_mem_Ioo (show Real.pi / 4 ∈ Set.Ioo (0 : ℝ) Real.pi from hθ)).ne')⟩
  have hA0_ne : A x₀ 0 ≠ 0 := by
    dsimp only [A, x₀]
    rw [polarPotential_zero]
    exact mul_ne_zero (by dsimp [Q₁]; norm_num) hY_ne
  have hpmv : polarMasterVar 1 Q₁ Q₂ 3 0 = B 3 := by
    rw [polarMasterVar_apply, hQ₁_deriv 3 0]
    dsimp [Q₂, B]; simp [deriv_const']; norm_num
  have hode : polarRadialODE f 1 0 B 3 := by
    rw [polarRadialODE_iff, hderiv_fB3, hf_at_3]
    dsimp [B]; norm_num
  have hfos : polarFirstOrderSystem f Q₁ Q₂ K (fun r _ ↦ B r) 3 0 := by
    rw [polarFirstOrderSystem_iff, hf_at_3, hdB 3]
    dsimp [Q₁, Q₂, K, B]
    simp only [deriv_const', zero_sub, sub_zero, mul_zero]
    norm_num
  have hpol_max : polarMaxwellSystem f 1 Q₁ Q₂ K 3 0 := by
    rw [polarMaxwellSystem_iff, hr2Q₁_deriv, hf_at_3]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [Q₁, K]; simp only [deriv_const', zero_sub]; norm_num
    · have h0 : deriv (fun s : ℝ ↦ deriv (fun u ↦ Q₂ 3 u) s - deriv (fun u ↦ Q₁ u s) 3) 0 = 0 := by
        have heq : (fun s : ℝ ↦ deriv (fun u ↦ Q₂ 3 u) s - deriv (fun u ↦ Q₁ u s) 3) =
            fun _ ↦ (2 : ℂ) := by
          ext s; dsimp [Q₂]; rw [deriv_const', hQ₁_deriv 3 s]; ring
        rw [heq, deriv_const']
      rw [h0]; dsimp [Q₂, K]; simp only [deriv_const', sub_self, mul_zero, neg_zero, add_zero]
    · dsimp [Q₁, Q₂, K]; simp only [deriv_const', sub_zero, mul_zero, add_zero]
  have hQ₁_cd : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x₀ 1, x₀ 0) :=
    (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt.sub
      contDiffAt_const))
  have hQ₂_cd : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x₀ 1, x₀ 0) := contDiffAt_const
  have hK_cd : ContDiffAt ℝ 2 (Function.uncurry K) (x₀ 1, x₀ 0) := contDiffAt_const
  have hx_set : x₀ ∈ staticSphericalSet f := schw_witness_set_mem
  have hx_set' := mem_staticSphericalSet_iff.mp hx_set
  have hf_diff : DifferentiableAt ℝ f (x₀ 1) := schw_witness_diff
  have hY : IsAngularHarmonicMode 1 Y := isAngularHarmonicMode_sphericalHarmonicPhys 1 0
  have hmax : SatisfiesMaxwellEquations f A x₀ :=
    polarPotential_satisfiesMaxwellEquations hx_set'.1 hx_set'.2.1 hθ hf_diff
      hQ₁_cd hQ₂_cd hK_cd hY hpol_max
  have hdiv : ∀ b, covariantDivAntisymChart (schwMetric 1) x
      (fun z ↦ contravariantFieldInFrame f A z.1) x b = 0 :=
    (polarPotential_covariantDiv_schw_iff_polarMaxwellSystem zero_le_one (by norm_num [x₀]) hθ
      hQ₁_cd hQ₂_cd hK_cd hY hY_ne (Or.inl hY_theta) x).mpr hpol_max
  have h_op : deriv (fun ρ ↦ (f ρ : ℂ) * deriv B ρ) 3 +
      (((0 ^ 2 / f 3 + (1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ)) * B 3 = 4 := by
    rw [hderiv_fB3, hf_at_3]; dsimp [B]; norm_num
  have h_prod : ((deriv f 3 : ℝ) : ℂ) * deriv B 3 +
      (((0 ^ 2 / f 3 + (1 : ℝ) * (1 + 1) / 3 ^ 2 : ℝ) : ℂ)) * B 3 = 10 / 3 := by
    rw [hderiv_f3, hdB 3, hf_at_3]; dsimp [B]; norm_num
  exact ⟨hA0_ne, hpmv, hode, hfos, hpol_max, hmax, hdiv, h_op,
    by rw [h_op]; norm_num, h_prod, by rw [h_prod]; norm_num⟩

end ErrataD3

/-! ### 4. Refractive-Index Errata D4, D5, D6 (Section 4, L410--443) -/

section ErrataOptics

/-- **D4 counterexample** (Section 4, `main.tex:410`):
contrary to the printed claim $n(r, \omega) \simeq 1 / f(r)$ near the horizon,
$f(r) n_{\mathrm{Schw}}(r, \omega)$ converges to $\sqrt{1 + 1/(16 M^2 \omega^2)} > 1$ and
therefore never tends to $1$ as $r \to 2M^+$ for any $M > 0$, $\omega \neq 0$, and $\ell$. -/
theorem errata_D4_near_horizon_limit_ne_one {M ω : ℝ} (hM : 0 < M) (hω : ω ≠ 0) (ℓ : ℕ) :
    ¬ Filter.Tendsto
      (fun r ↦ TauCeti.schwarzschildMetricCoeff M r * schwRefractiveIndex M ℓ ω r)
      (𝓝[>] (2 * M)) (𝓝 1) := by
  intro h1
  have hL := tendsto_lapse_mul_schwRefractiveIndex_horizon hM hω ℓ
  have heq : (1 : ℝ) = Real.sqrt (1 + 1 / (16 * M ^ 2 * ω ^ 2)) :=
    tendsto_nhds_unique h1 hL
  have hlt : 1 < Real.sqrt (1 + 1 / (16 * M ^ 2 * ω ^ 2)) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    linarith [show (0 : ℝ) < 1 / (16 * M ^ 2 * ω ^ 2) by positivity]
  linarith

/-- **D5 counterexample** (Eq. (4.6), `main.tex:428--435`):
the printed far-field asymptotic expansion $1 - \frac{\ell(\ell+1)}{2\omega^2 r^2} +
\mathcal{O}(r^{-3})$ omits the gravitational-redshift terms $\frac{2M}{r} + \frac{4M^2}{r^2}$
and therefore fails for every $M \neq 0$, $\omega \neq 0$, and $\ell$. -/
theorem errata_D5_far_field_missing_redshift {M ω : ℝ} (hM : M ≠ 0) (hω : ω ≠ 0) (ℓ : ℕ) :
    ¬ ((fun r ↦ schwRefractiveIndex M ℓ ω r -
        (1 - (ℓ : ℝ) * (ℓ + 1) / (2 * ω ^ 2 * r ^ 2)))
        =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-3 : ℤ))) := by
  intro hbad
  have hgood := schwRefractiveIndex_isBigO_atTop M ℓ hω
  have hdiff : (fun r : ℝ ↦ 2 * M / r + 4 * M ^ 2 / r ^ 2) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
    have hsub := hbad.sub hgood
    refine hsub.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    ring
  have hmul : (fun r : ℝ ↦ 2 * M + 4 * M ^ 2 / r) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-2 : ℤ)) := by
    have hm := (isBigO_refl (fun r : ℝ ↦ r) Filter.atTop).mul hdiff
    refine hm.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp [hr.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have h1 : r * r ^ (-3 : ℤ) = r ^ (1 : ℤ) * r ^ (-3 : ℤ) := by simp
      rw [h1, ← zpow_add₀ hr.ne']
      norm_num
  have hr2 : Filter.Tendsto (fun r : ℝ ↦ r ^ (-2 : ℤ)) Filter.atTop (𝓝 0) := by
    have hev : (fun r : ℝ ↦ r ^ (-2 : ℤ)) = fun r ↦ (r ^ 2)⁻¹ := by
      ext r; rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    rw [hev]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hlim0 : Filter.Tendsto (fun r : ℝ ↦ 2 * M + 4 * M ^ 2 / r) Filter.atTop (𝓝 0) :=
    hmul.trans_tendsto hr2
  have hlimM : Filter.Tendsto (fun r : ℝ ↦ 2 * M + 4 * M ^ 2 / r) Filter.atTop (𝓝 (2 * M)) := by
    simpa using (tendsto_const_nhds (x := 2 * M)).add
      ((tendsto_const_nhds (x := 4 * M ^ 2)).div_atTop tendsto_id)
  have h2M : (2 * M : ℝ) = 0 := tendsto_nhds_unique hlimM hlim0
  exact hM (by linarith)

/-- **D6 counterexample** (Eqs. (4.7)--(4.8), `main.tex:437--443`):
at $(M, \ell, r, \omega) = (1, 1, 3, 1/2)$, the printed inequality $\omega^2 < V_{\mathrm{EM}}(r)$
holds ($1/4 < 1/3$), yet $n_{\mathrm{Schw}}^2(3, 1/2) = 23/3 > 0$ (the wave propagates rather than
being evanescent, because $\omega^2 = 1/4 > 1/27 = f(3)^2 V_{\mathrm{EM}}(3)$). -/
theorem errata_D6_threshold_missing_lapse_sq :
    let f := TauCeti.schwarzschildMetricCoeff 1
    let ω : ℝ := 1 / 2
    let r : ℝ := 3
    (0 < f r) ∧
      (ω ^ 2 < schwEffectivePotential 1 1 r) ∧
      (ω ^ 2 < emEffectivePotential f 1 r) ∧
      (f r ^ 2 * schwEffectivePotential 1 1 r < ω ^ 2) ∧
      (schwRefractiveIndexSq 1 1 ω r = 23 / 3) ∧
      (0 < schwRefractiveIndexSq 1 1 ω r) := by
  intro f ω r
  have hf3 : f r = 1 / 3 := by
    rw [show f r = 1 - 2 * 1 / 3 from TauCeti.schwarzschildMetricCoeff_apply 1 3]; norm_num
  have hV : schwEffectivePotential 1 1 r = 1 / 3 := by
    rw [schwEffectivePotential_apply]; dsimp only [r]
    rw [TauCeti.schwarzschildMetricCoeff_apply]; norm_num
  have hV_em : emEffectivePotential f 1 r = 1 / 3 := by
    rw [← hV]
    exact emEffectivePotential_schwarzschild 1 (by norm_num [r])
      (by change f r ≠ 0; rw [hf3]; norm_num)
  have hn2 : schwRefractiveIndexSq 1 1 ω r = 23 / 3 := by
    rw [schwRefractiveIndexSq_apply, show TauCeti.schwarzschildMetricCoeff 1 r = f r from rfl,
      hf3, hV]
    dsimp only [ω]; norm_num
  refine ⟨by rw [hf3]; norm_num, by rw [hV]; dsimp only [ω]; norm_num,
    by rw [hV_em]; dsimp only [ω]; norm_num, by rw [hf3, hV]; dsimp only [ω]; norm_num, hn2,
    by rw [hn2]; norm_num⟩

end ErrataOptics

/-! ### 5. Figure 1 Multipole Ordering, Nine Parameter Regimes, and Joint Non-Vacuity -/

section FigureOneAndNonVacuity

/-- For fixed $M \ge 0$ and $r > 2M$, the Schwarzschild effective potential
$V_{\mathrm{EM}}^{\mathrm{Schw}}(r)$ is strictly increasing in the multipole degree $\ell$. -/
theorem schwEffectivePotential_strictMono_ell {M r : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r)
    {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂) :
    schwEffectivePotential M ℓ₁ r < schwEffectivePotential M ℓ₂ r := by
  have hr0 : 0 < r := by linarith
  have hf : 0 < TauCeti.schwarzschildMetricCoeff M r := schwarzschildMetricCoeff_pos hM hr
  have hden : 0 < r ^ 2 * TauCeti.schwarzschildMetricCoeff M r := mul_pos (sq_pos_of_pos hr0) hf
  have hL : (ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + 1) < (ℓ₂ : ℝ) * ((ℓ₂ : ℝ) + 1) := by
    have hlt : (ℓ₁ : ℝ) < (ℓ₂ : ℝ) := Nat.cast_lt.mpr hℓ
    nlinarith [Nat.cast_nonneg (α := ℝ) ℓ₁, Nat.cast_nonneg (α := ℝ) ℓ₂]
  simp only [schwEffectivePotential_apply]
  gcongr

/-- For fixed $M \ge 0$, $r > 2M$, and $\omega \neq 0$, the Schwarzschild refractive index squared
$n_{\mathrm{Schw}}^2(r, \omega)$ is strictly decreasing in the multipole degree $\ell$ (contrary
to the prose remark at `main.tex:475`). -/
theorem schwRefractiveIndexSq_strictAnti_ell {M ω r : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r)
    (hω : ω ≠ 0) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ < ℓ₂) :
    schwRefractiveIndexSq M ℓ₂ ω r < schwRefractiveIndexSq M ℓ₁ ω r := by
  have hω2 : 0 < ω ^ 2 := sq_pos_iff.mpr hω
  have hV := schwEffectivePotential_strictMono_ell hM hr hℓ
  simp only [schwRefractiveIndexSq_apply]
  gcongr

/-- Explicit **Figure 1 multipole prose counterexample**
(`main.tex:475`):
at $(M, r, \omega) = (1, 3, 1)$, higher $\ell \in \{1, 2, 3\}$ yields strictly smaller positive
values of $n_{\mathrm{Schw}}^2(3, 1)$, namely $26/3 > 22/3 > 16/3 > 1$. -/
theorem fig1_multipole_ordering_witness :
    schwRefractiveIndexSq 1 1 1 3 = 26 / 3 ∧
      schwRefractiveIndexSq 1 2 1 3 = 22 / 3 ∧
      schwRefractiveIndexSq 1 3 1 3 = 16 / 3 ∧
      (∀ ℓ₁ ℓ₂ : ℕ, ℓ₁ < ℓ₂ → ∀ r > 2, ∀ ω : ℝ, ω ≠ 0 →
        schwRefractiveIndexSq 1 ℓ₂ ω r < schwRefractiveIndexSq 1 ℓ₁ ω r) := by
  refine ⟨?_, ?_, ?_, fun _ _ hℓ r hr ω hω ↦ ?_⟩
  · rw [schwRefractiveIndexSq_apply, schwEffectivePotential_apply,
      TauCeti.schwarzschildMetricCoeff_apply]; norm_num
  · rw [schwRefractiveIndexSq_apply, schwEffectivePotential_apply,
      TauCeti.schwarzschildMetricCoeff_apply]; norm_num
  · rw [schwRefractiveIndexSq_apply, schwEffectivePotential_apply,
      TauCeti.schwarzschildMetricCoeff_apply]; norm_num
  · exact schwRefractiveIndexSq_strictAnti_ell zero_le_one (by linarith) hω hℓ

/-- Complete rigorous characterization of the **nine Figure 1 regimes** ($M = 1$,
$\ell \in \{1, 2, 3\}$, $\omega \in \{1/10, 1, 10\}$):
* For $\omega = 1/10$, every $\ell \in \{1, 2, 3\}$ admits two turning points straddling $r = 3$
  and has a strictly negative refractive index squared at $r = 3$.
* For $\omega \in \{1, 10\}$, every $\ell \in \{1, 2, 3\}$ has strictly positive
  $n_{\mathrm{Schw}}^2(r, \omega) > 0$ on the entire exterior region $r > 2$. -/
theorem fig1_nine_regimes :
    (∀ ℓ ∈ ({1, 2, 3} : Set ℕ),
      (∃ r₁ ∈ Set.Ioo (2 : ℝ) 3, ∃ r₂ ∈ Set.Ioi (3 : ℝ),
        schwRefractiveIndexSq 1 ℓ (1 / 10) r₁ = 0 ∧
        schwRefractiveIndexSq 1 ℓ (1 / 10) r₂ = 0) ∧
      schwRefractiveIndexSq 1 ℓ (1 / 10) 3 < 0) ∧
    (∀ ℓ ∈ ({1, 2, 3} : Set ℕ), ∀ ω ∈ ({1, 10} : Set ℝ), ∀ r > (2 : ℝ),
      0 < schwRefractiveIndexSq 1 ℓ ω r) := by
  refine ⟨?_, ?_⟩
  · intro ℓ hℓ
    have hbound : (1 / 10 : ℝ) ^ 2 < ((ℓ : ℝ) * (ℓ + 1) - 1) / (27 * (1 : ℝ) ^ 2) := by
      rcases hℓ with rfl | rfl | rfl <;> norm_num
    refine ⟨?_, ?_⟩
    · simpa using exists_two_turningPoints (M := 1) (ω := 1 / 10) (ℓ := ℓ)
        zero_lt_one (by norm_num) hbound
    · rw [schwRefractiveIndexSq_apply, schwEffectivePotential_apply,
        TauCeti.schwarzschildMetricCoeff_apply]
      rcases hℓ with rfl | rfl | rfl <;> norm_num
  · intro ℓ hℓ ω hω r hr
    have hω_ne : ω ≠ 0 := by rcases hω with rfl | rfl <;> norm_num
    have hbound : ((ℓ : ℝ) * (ℓ + 1)) / (27 * (1 : ℝ) ^ 2) ≤ ω ^ 2 := by
      rcases hℓ with rfl | rfl | rfl <;> rcases hω with rfl | rfl <;> norm_num
    exact schwRefractiveIndexSq_pos_of_large_freq zero_lt_one hω_ne hbound r (by linarith)

/-- **Joint axial Schwarzschild Maxwell non-vacuity witness** on the genuine 4D Lorentzian
manifold `(schwSpacetimeDomain 1, schwMetric 1)`. -/
theorem joint_axial_schwarzschild_maxwell_nonvacuous :
    let f := TauCeti.schwarzschildMetricCoeff 1
    let ψ : ℝ → ℝ → ℂ := fun r _ ↦ (r : ℂ) ^ 2
    let Y := sphericalHarmonicPhys 1 1
    let A := axialPotential ψ Y
    let x₀ : Fin 4 → ℝ := ![0, 3, Real.pi / 4, 0]
    ∃ (hx_mem : x₀ ∈ schwSpacetimeDomain 1),
      TauCeti.Manifold.IsLorentzianMetric 3 (schwMetric 1) ∧
      A x₀ 2 ≠ 0 ∧ A x₀ 3 ≠ 0 ∧
      SatisfiesMaxwellEquations f A x₀ ∧
      (∀ b, covariantDivAntisymChart (schwMetric 1) ⟨x₀, hx_mem⟩
        (fun z ↦ contravariantFieldInFrame f A z.1) ⟨x₀, hx_mem⟩ b = 0) := by
  obtain ⟨hx_mem, h2, h3, hdiv, hmax, _, _⟩ := errata_D1_axial_theta_witness
  exact ⟨hx_mem, isLorentzianMetric_schwMetric 1, h2, h3, hmax, hdiv⟩

/-- **Joint polar Schwarzschild Maxwell non-vacuity witness** on the genuine 4D Lorentzian
manifold `(schwSpacetimeDomain 1, schwMetric 1)`. -/
theorem joint_polar_schwarzschild_maxwell_nonvacuous :
    let f := TauCeti.schwarzschildMetricCoeff 1
    let Q₁ : ℝ → ℝ → ℂ := fun r _ ↦ -2 * ((r : ℂ) - 2)
    let Q₂ : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let K : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let Y := sphericalHarmonicPhys 1 0
    let A := polarPotential Q₁ Q₂ K Y
    let x₀ : Fin 4 → ℝ := ![0, 3, Real.pi / 4, 0]
    ∃ (hx_mem : x₀ ∈ schwSpacetimeDomain 1),
      TauCeti.Manifold.IsLorentzianMetric 3 (schwMetric 1) ∧
      A x₀ 0 ≠ 0 ∧ polarMasterVar 1 Q₁ Q₂ 3 0 = 9 ∧
      polarMaxwellSystem f 1 Q₁ Q₂ K 3 0 ∧ SatisfiesMaxwellEquations f A x₀ ∧
      (∀ b, covariantDivAntisymChart (schwMetric 1) ⟨x₀, hx_mem⟩
        (fun z ↦ contravariantFieldInFrame f A z.1) ⟨x₀, hx_mem⟩ b = 0) := by
  obtain ⟨hx_mem, h0, hpmv, _, _, hpol, hmax, hdiv, _⟩ := errata_D3_polar_sign_witness
  refine ⟨hx_mem, isLorentzianMetric_schwMetric 1, h0, ?_, hpol, hmax, hdiv⟩
  rw [hpmv]; norm_num

private lemma j1_mul_r_ode {r : ℝ} (hr : r ≠ 0) :
    let u : ℝ → ℝ := fun ρ ↦ Real.sin ρ / ρ - Real.cos ρ
    deriv (deriv u) r + (1 - 2 / r ^ 2) * u r = 0 := by
  intro u
  let v : ℝ → ℝ := fun ρ ↦ Real.cos ρ * ρ⁻¹ - Real.sin ρ * (ρ ^ 2)⁻¹ + Real.sin ρ
  have hu_deriv : ∀ {ρ : ℝ}, ρ ≠ 0 → HasDerivAt u (v ρ) ρ := by
    intro ρ hρ
    have hsin_inv := (Real.hasDerivAt_sin ρ).mul (hasDerivAt_inv hρ)
    have htot := hsin_inv.sub (Real.hasDerivAt_cos ρ)
    refine (htot.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with s; simp [u, div_eq_mul_inv]
    · dsimp only [v]; ring
  have hev_deriv : deriv u =ᶠ[𝓝 r] v := by
    filter_upwards [isOpen_ne.mem_nhds hr] with ρ hρ
    exact (hu_deriv hρ).deriv
  have hv_deriv : HasDerivAt v (-(1 - 2 / r ^ 2) * u r) r := by
    have h1 := (Real.hasDerivAt_cos r).fun_mul (hasDerivAt_inv hr)
    have h2 := (Real.hasDerivAt_sin r).fun_mul ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr))
    refine ((h1.fun_sub h2).fun_add (Real.hasDerivAt_sin r)).congr_deriv ?_
    dsimp only [u]; simp only [Pi.inv_apply]; field_simp [hr]; ring
  rw [hev_deriv.deriv_eq, hv_deriv.deriv]
  ring

/-- **Joint harmonic Helmholtz Minkowski ($\omega = 1 \neq 0$, $M = 0$, $\ell = 1$) axial and
polar non-vacuity witness**: the smooth radial profile $\chi(r) = \frac{\sin r}{r} - \cos r$
satisfies $\chi(\pi) = 1 \neq 0$, solves the Helmholtz equation
$\chi''(r) + \omega^2 n_{\mathrm{Schw}}^2(r, \omega)\chi(r) = 0$ for every $r > 0$, and jointly
satisfies the intrinsic covariant divergence equations on `(schwSpacetimeDomain 0, schwMetric 0)`
for both the axial and polar sectors, witnessing every hypothesis of
`axialPotential_harmonic_covariantDiv_schw_iff` and
`polarPotential_covariantDiv_schw_decouples_to_helmholtzODE`. -/
theorem joint_harmonic_helmholtz_minkowski_nonvacuous :
    let χ : ℝ → ℂ := fun r ↦ ((Real.sin r / r - Real.cos r : ℝ) : ℂ)
    let ψ : ℝ → ℝ → ℂ := fun r t ↦ Complex.exp (-Complex.I * (t : ℂ)) * χ r
    let Q₁ : ℝ → ℝ → ℂ := fun r t ↦ -deriv (fun ρ ↦ ψ ρ t) r
    let Q₂ : ℝ → ℝ → ℂ := fun r t ↦ -deriv (fun s ↦ ψ r s) t
    let K : ℝ → ℝ → ℂ := fun _ _ ↦ 0
    let Y_ax := sphericalHarmonicPhys 1 1
    let Y_pol := sphericalHarmonicPhys 1 0
    let x₀ : Fin 4 → ℝ := ![0, Real.pi, Real.pi / 4, 0]
    ∃ (hx_mem : x₀ ∈ schwSpacetimeDomain 0),
      χ Real.pi = 1 ∧ χ Real.pi ≠ 0 ∧
      (∀ r > 0, deriv (deriv χ) r + ((1 ^ 2 * schwRefractiveIndexSq 0 1 1 r : ℝ) : ℂ) * χ r = 0) ∧
      (∀ b, covariantDivAntisymChart (schwMetric 0) ⟨x₀, hx_mem⟩
        (fun z ↦ contravariantFieldInFrame (TauCeti.schwarzschildMetricCoeff 0)
          (axialPotential ψ Y_ax) z.1) ⟨x₀, hx_mem⟩ b = 0) ∧
      (∀ b, covariantDivAntisymChart (schwMetric 0) ⟨x₀, hx_mem⟩
        (fun z ↦ contravariantFieldInFrame (TauCeti.schwarzschildMetricCoeff 0)
          (polarPotential Q₁ Q₂ K Y_pol) z.1) ⟨x₀, hx_mem⟩ b = 0) ∧
      polarMasterVar 1 Q₁ Q₂ Real.pi 0 = χ Real.pi := by
  let χ : ℝ → ℂ := fun r ↦ ((Real.sin r / r - Real.cos r : ℝ) : ℂ)
  let ψ : ℝ → ℝ → ℂ := fun r t ↦ Complex.exp (-Complex.I * (t : ℂ)) * χ r
  let Q₁ : ℝ → ℝ → ℂ := fun r t ↦ -deriv (fun ρ ↦ ψ ρ t) r
  let Q₂ : ℝ → ℝ → ℂ := fun r t ↦ -deriv (fun s ↦ ψ r s) t
  let K : ℝ → ℝ → ℂ := fun _ _ ↦ 0
  let Y_ax := sphericalHarmonicPhys 1 1
  let Y_pol := sphericalHarmonicPhys 1 0
  let x₀ : Fin 4 → ℝ := ![0, Real.pi, Real.pi / 4, 0]
  have hx_mem : x₀ ∈ schwSpacetimeDomain 0 :=
    (mem_schwSpacetimeDomain_iff_of_nonneg le_rfl).mpr
      ⟨by change 2 * 0 < Real.pi; linarith [Real.pi_pos],
       by change Real.pi / 4 ∈ Set.Ioo (0 : ℝ) Real.pi
          exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
  have hθ : Real.pi / 4 ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hχ_pi : χ Real.pi = 1 := by dsimp [χ]; simp [Real.sin_pi, Real.cos_pi]
  have hucd_real : ∀ {r : ℝ}, r ≠ 0 → ContDiffAt ℝ 3 (fun ρ : ℝ ↦ Real.sin ρ / ρ - Real.cos ρ) r :=
    fun {r} hr ↦
      ((Real.contDiff_sin.contDiffAt.mul (contDiffAt_inv ℝ hr)).sub
        Real.contDiff_cos.contDiffAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ρ ↦ by simp [div_eq_mul_inv])
  have hχ_cd : ∀ {r : ℝ}, r ≠ 0 → ContDiffAt ℝ 3 χ r := fun {r} hr ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (hucd_real hr)
  have hhelm : ∀ r > 0, deriv (deriv χ) r +
      ((1 ^ 2 * schwRefractiveIndexSq 0 1 1 r : ℝ) : ℂ) * χ r = 0 := by
    intro r hr
    let u : ℝ → ℝ := fun ρ ↦ Real.sin ρ / ρ - Real.cos ρ
    have huc : ContDiffAt ℝ 2 u r := (hucd_real hr.ne').of_le (by norm_num)
    have hev : deriv χ =ᶠ[𝓝 r] fun ρ ↦ ((deriv u ρ : ℝ) : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hr.ne'] with ρ hρ
      have hur : DifferentiableAt ℝ u ρ := (hucd_real hρ).differentiableAt (by norm_num)
      exact hur.hasDerivAt.ofReal_comp.deriv
    have hur2 : DifferentiableAt ℝ (deriv u) r :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp r
        (huc.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero
    rw [hev.deriv_eq, hur2.hasDerivAt.ofReal_comp.deriv]
    have hode := congrArg (fun x : ℝ ↦ (x : ℂ)) (j1_mul_r_ode hr.ne')
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_zero] at hode
    rw [schwRefractiveIndexSq_apply, schwEffectivePotential_apply,
      TauCeti.schwarzschildMetricCoeff_apply]
    have hcoeff : ((1 ^ 2 * (1 / (1 - 2 * 0 / r) ^ 2 -
        (((1 : ℕ) : ℝ) * ((1 : ℕ) + 1) / (r ^ 2 * (1 - 2 * 0 / r)) -
          0 ^ 2 / (r ^ 4 * (1 - 2 * 0 / r) ^ 2) -
          2 * 0 / (r ^ 3 * (1 - 2 * 0 / r))) / 1 ^ 2) : ℝ) : ℂ) =
        1 - 2 / (r : ℂ) ^ 2 := by
      push_cast; norm_num
    rw [hcoeff]
    simpa [u, χ] using hode
  have hY_ax : IsAngularHarmonicMode 1 Y_ax := isAngularHarmonicMode_sphericalHarmonicPhys 1 1
  have hY_pol : IsAngularHarmonicMode 1 Y_pol := isAngularHarmonicMode_sphericalHarmonicPhys 1 0
  have hgrad_ax : deriv (fun φ' ↦ Y_ax (Real.pi / 4) φ') 0 ≠ 0 ∨
      deriv (fun θ' ↦ Y_ax θ' 0) (Real.pi / 4) ≠ 0 := by
    left
    rw [deriv_y11_phi_at_zero hθ]
    have hs : 0 < Real.sin (Real.pi / 4) := Real.sin_pos_of_mem_Ioo hθ
    have hsq : 0 < Real.sqrt (3 / (8 * Real.pi)) := by positivity
    exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr hsq.ne') hs.ne'))
  have hdiv_ax : ∀ b, covariantDivAntisymChart (schwMetric 0) ⟨x₀, hx_mem⟩
      (fun z ↦ contravariantFieldInFrame (TauCeti.schwarzschildMetricCoeff 0)
        (axialPotential ψ Y_ax) z.1) ⟨x₀, hx_mem⟩ b = 0 := by
    have hbridge := axialPotential_harmonic_covariantDiv_schw_iff
      (M := 0) (ω := 1) (t := 0) (r := Real.pi) (θ := Real.pi / 4) (φ := 0)
      (ℓ := 1) (χ := χ) (Y := Y_ax) le_rfl (by simpa using Real.pi_pos) hθ one_ne_zero
      ((hχ_cd Real.pi_pos.ne').of_le (by norm_num)) hY_ax hgrad_ax ⟨x₀, hx_mem⟩
    have hf0 : ∀ ρ : ℝ, TauCeti.schwarzschildMetricCoeff 0 ρ = 1 := fun ρ ↦ by
      rw [TauCeti.schwarzschildMetricCoeff_apply]; simp
    simpa only [ψ, hf0, Real.sqrt_one, Complex.ofReal_one, div_one, mul_one] using
      hbridge.mpr (hhelm Real.pi Real.pi_pos)
  have hψ_cd : ∀ {r t : ℝ}, r > 0 → ContDiffAt ℝ 3 (Function.uncurry ψ) (r, t) := by
    intro r t hr
    have h1 : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (p.2 : ℂ))) (r, t) :=
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp).contDiffAt
    have h2 : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ χ p.1) (r, t) :=
      (hχ_cd hr.ne').comp (r, t) contDiffAt_fst
    exact h1.mul h2
  have hQ₁_cd : ContDiffAt ℝ 2 (Function.uncurry Q₁) (Real.pi, 0) := by
    have hd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun ρ ↦ ψ ρ p.2) p.1) (Real.pi, 0) :=
      ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (Real.pi, 0)
        ((hψ_cd Real.pi_pos).fderiv_right (m := (2 : WithTop ℕ∞)) le_rfl)).congr_of_eventuallyEq <|
        ((hψ_cd Real.pi_pos).eventually (by simp)).mono fun p hp ↦ by
          simpa [Function.comp_def] using
            ((hp.differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt p.1
              ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
    exact hd.neg
  have hQ₂_cd : ContDiffAt ℝ 2 (Function.uncurry Q₂) (Real.pi, 0) := by
    have hd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ψ p.1 s) p.2) (Real.pi, 0) :=
      ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (Real.pi, 0)
        ((hψ_cd Real.pi_pos).fderiv_right (m := (2 : WithTop ℕ∞)) le_rfl)).congr_of_eventuallyEq <|
        ((hψ_cd Real.pi_pos).eventually (by simp)).mono fun p hp ↦ by
          simpa [Function.comp_def] using
            ((hp.differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt p.2
              ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
    exact hd.neg
  have hpde_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (Real.pi, (0 : ℝ)),
      axialMasterPDE (TauCeti.schwarzschildMetricCoeff 0) 1 ψ p.1 p.2 := by
    filter_upwards [(continuousAt_fst.tendsto.eventually (isOpen_Ioi.eventually_mem Real.pi_pos))]
      with p hp
    have hR : ContDiffAt ℝ 2 χ p.1 := (hχ_cd hp.ne').of_le (by norm_num)
    have hf0 : ∀ ρ : ℝ, TauCeti.schwarzschildMetricCoeff 0 ρ = 1 := fun ρ ↦ by
      rw [TauCeti.schwarzschildMetricCoeff_apply]; simp
    have hf_eq : TauCeti.schwarzschildMetricCoeff 0 = fun _ ↦ (1 : ℝ) := funext hf0
    have hfd : DifferentiableAt ℝ (TauCeti.schwarzschildMetricCoeff 0) p.1 := by
      rw [hf_eq]; exact differentiableAt_const (1 : ℝ)
    have hfc : ContDiffAt ℝ 2 (TauCeti.schwarzschildMetricCoeff 0) p.1 := by
      rw [hf_eq]; exact contDiffAt_const
    have h1 := axialMasterPDE_harmonic_iff (f := TauCeti.schwarzschildMetricCoeff 0) (ℓ := 1)
      (ω := 1) (R := χ) (r := p.1) (t := p.2) (by rw [hf0]; exact one_ne_zero) hfd hR
    have h2 := axialRadialODE_liouville_iff (f := TauCeti.schwarzschildMetricCoeff 0)
      (χ := χ) (ℓ := 1) (ω := 1) (r := p.1) (by rw [hf0]; exact zero_lt_one) hfc hR
    have h3 : helmholtzODE (TauCeti.schwarzschildMetricCoeff 0) 1 1 χ p.1 := by
      rw [helmholtzODE_schwarzschild_iff 1 hp (by rw [hf0]; exact one_ne_zero) one_ne_zero χ]
      simpa using hhelm p.1 hp
    have hψ_p : (fun ρ (s : ℝ) ↦ Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (s : ℂ)) * χ ρ) =
        ψ := by
      ext ρ s; simp [ψ]
    have hR_p : (fun ρ ↦ χ ρ / (Real.sqrt (TauCeti.schwarzschildMetricCoeff 0 ρ) : ℂ)) = χ := by
      ext ρ; rw [hf0]; simp
    rw [hψ_p] at h1
    rw [hR_p] at h2
    exact h1.mpr (h2.mpr h3)
  have hpol_max : polarMaxwellSystem (TauCeti.schwarzschildMetricCoeff 0) 1 Q₁ Q₂ K Real.pi 0 := by
    have hf0 : ∀ ρ : ℝ, TauCeti.schwarzschildMetricCoeff 0 ρ = 1 := fun ρ ↦ by
      rw [TauCeti.schwarzschildMetricCoeff_apply]; simp
    have hcon : ContinuousAt (TauCeti.schwarzschildMetricCoeff 0) Real.pi := by
      have heq : TauCeti.schwarzschildMetricCoeff 0 = fun _ ↦ (1 : ℝ) := funext hf0
      rw [heq]; exact continuousAt_const
    have hsys := polarMaxwellSystem_of_K_zero_axialMasterPDE
      (f := TauCeti.schwarzschildMetricCoeff 0) (b := ψ) (ℓ := 1) (r := Real.pi) (t := 0) le_rfl
      Real.pi_pos.ne' (by rw [hf0]; exact one_ne_zero) hcon
      ((hψ_cd Real.pi_pos).of_le (by norm_num)) hpde_ev
    simpa only [Q₁, Q₂, K, hf0, Complex.ofReal_one, inv_one, neg_mul, one_mul] using hsys
  have hY_pol_ne : Y_pol (Real.pi / 4) 0 ≠ 0 := by
    dsimp [Y_pol]
    rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_zero_right]
    simp only [Nat.cast_one, Polynomial.legendre_one, Polynomial.eval_X, Real.cos_pi_div_four]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hgrad_pol : deriv (fun θ' ↦ Y_pol θ' 0) (Real.pi / 4) ≠ 0 ∨
      deriv (fun φ' ↦ Y_pol (Real.pi / 4) φ') 0 ≠ 0 := by
    left
    have heq : (fun θ' ↦ Y_pol θ' 0) =
        fun θ' ↦ ((Real.sqrt (3 / (4 * Real.pi)) : ℝ) : ℂ) * (Real.cos θ' : ℂ) := by
      ext θ'
      dsimp [Y_pol]
      rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_zero_right]
      simp [Complex.ofReal_mul]; norm_num
    rw [heq]
    have hd : HasDerivAt
        (fun θ' : ℝ ↦ ((Real.sqrt (3 / (4 * Real.pi)) : ℝ) : ℂ) * (Real.cos θ' : ℂ))
        (((Real.sqrt (3 / (4 * Real.pi)) : ℝ) : ℂ) * (-Real.sin (Real.pi / 4) : ℂ))
        (Real.pi / 4) := by
      simpa using (Real.hasDerivAt_cos (Real.pi / 4)).ofReal_comp.const_mul _
    rw [hd.deriv, ne_eq, mul_eq_zero]
    push Not
    exact ⟨Complex.ofReal_ne_zero.mpr (by positivity),
      neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hθ).ne')⟩
  have hdiv_pol : ∀ b, covariantDivAntisymChart (schwMetric 0) ⟨x₀, hx_mem⟩
      (fun z ↦ contravariantFieldInFrame (TauCeti.schwarzschildMetricCoeff 0)
        (polarPotential Q₁ Q₂ K Y_pol) z.1) ⟨x₀, hx_mem⟩ b = 0 :=
    (polarPotential_covariantDiv_schw_iff_polarMaxwellSystem le_rfl (by simpa using Real.pi_pos)
      hθ hQ₁_cd hQ₂_cd contDiffAt_const hY_pol hY_pol_ne hgrad_pol ⟨x₀, hx_mem⟩).mpr hpol_max
  have hpmv : polarMasterVar 1 Q₁ Q₂ Real.pi 0 = χ Real.pi := by
    have hf0 : ∀ ρ : ℝ, TauCeti.schwarzschildMetricCoeff 0 ρ = 1 := fun ρ ↦ by
      rw [TauCeti.schwarzschildMetricCoeff_apply]; simp
    have hm := polarMasterVar_of_K_zero (f := TauCeti.schwarzschildMetricCoeff 0) (b := ψ)
      (ℓ := 1) (r := Real.pi) (t := 0) le_rfl Real.pi_pos.ne'
      ((hψ_cd Real.pi_pos).of_le (by norm_num)) hpde_ev.self_of_nhds
    simp only [hf0, Complex.ofReal_one, inv_one, neg_mul, one_mul] at hm
    simpa only [Q₁, Q₂, ψ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using hm
  exact ⟨hx_mem, hχ_pi, by change χ Real.pi ≠ 0; rw [hχ_pi]; exact one_ne_zero,
    hhelm, hdiv_ax, hdiv_pol, hpmv⟩

end FigureOneAndNonVacuity

end Papers.arxiv_2604_07371
