module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhibo Cheng, Yuchao He, Sunan Wang, Yonghui Xia, "Finite inverse nodal problems for singular
weighted Sturm--Liouville equations: variational selection and spectral matching",
arXiv:2609.16481 (v2), https://arxiv.org/abs/2609.16481. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16481.NodalEigenOps
public import Papers.arxiv_2609_16481.RadialOperator
public import Papers.arxiv_2609_16481.RadialWeakCont

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Fréchet Differentiability of Nodal Maps and Nodal Kernel Formula (`arXiv:2609.16481`)

Smooth (`ContDiff ℝ ⊤`) continuation of canonical radial eigenpairs `(λ_m(q), E_m(·; q))` on
$L^p_w(0, R)$ ($p > n / 2$), Hellmann--Feynman eigenvalue differentiation, linearized
inhomogeneous eigenfunction equation, joint
$C^1$ pointwise regularity of $E_m(r; q)$, $C^1$ regularity of nodal maps, the combined spectral
package including the
KLMN unbounded self-adjoint operator `radialSLOp` (`IsSelfAdjoint`, `HasCompactResolvent`), the
nodal kernel $H_j(r; q)$, the exact Fréchet derivative formula for nodal
radii, and infinitesimal translation invariance under standard Lean axioms, from Zhibo Cheng,
Yuchao He, Sunan
Wang, and Yonghui Xia, *Finite inverse nodal problems for singular weighted Sturm--Liouville
equations: variational selection and spectral matching* (`arXiv:2609.16481v2`,
`radial_inverse_nodal260916.tex`).

## Main declarations

- **Smooth eigenpairs & Hellmann--Feynman**:
  `eventually_radialEigval_eq_lamLocal`, `eventually_radialEigFun_eq_eigUnitLocal`,
  `contDiffAt_radialEigval`, `contDiff_radialEigval`, `contDiffAt_radialEigFun`,
  `contDiff_radialEigFun`, `hasFDerivAt_radialEigval`, `fderiv_radialEigval_apply`,
  `hasDerivAt_radialEigval_line`, `isWeakRadialInhomSol_fderiv_radialEigFun`.
- **Joint `C¹` evaluation, `prop:nodal-C1`, and `thm:spectral`**: `continuous_radialEvalL`,
  `hasFDerivAt_radialRep_radialEigFun`, `contDiffAt_one_radialRep_radialEigFun`,
  `contDiffAt_nodalRadius`, `contDiff_one_nodalRadius`, `contDiffAt_nodalVec`,
  `contDiff_one_nodalVec`, `thm_spectral`.
- **Nodal kernel & Fréchet derivative**: `nodalLeftMass`, `nodalRightMass`,
  `nodalLeftMass_add_nodalRightMass`, `nodalLeftMass_pos`, `nodalRightMass_pos`, `nodalKernel`,
  `nodalKernel_eq_left`, `nodalKernel_eq_right`, `nodalKernel_jump`, `nodalGradLp`,
  `nodalGradLp_ae`, `nodalGradLp_ne_zero`, `nodalRadiusDerivL`, `hasFDerivAt_nodalRadius`,
  `fderiv_nodalRadius_apply`, `fderiv_nodalRadius_eq_integral_nodalGradLp`,
  `cor_translation_diff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16481

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Smooth Eigenpair Continuation and Hellmann--Feynman Derivative -/

section EigenpairSmooth

variable {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R)
  (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q₀ : Lp ℝ p (radialMeasure n R)) (m : ℕ)

omit [Fact (1 ≤ p)] in
private lemma radialEigFun_simple (u : RadialH10 n R)
    (hu : ∀ v : RadialH10 n R, radialForm hn hR hp hpn q₀ u v =
      radialEigval hn hR hp hpn q₀ m *
        ⟪radialValL n R (by omega) u, radialValL n R (by omega) v⟫_ℝ) :
    ∃ c : ℝ, u = c • radialEigFun hn hR hp hpn q₀ m :=
  radial_eigenvalue_simple (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m)
    (radialEigFun_ne_zero hn hR hp hpn q₀ m) (isWeakRadialEigenSol_iff.mpr hu)

private lemma eventually_radialEigpair_eq_local :
    let lam₀ := radialEigval hn hR hp hpn q₀ m
    let E₀ := radialEigFun hn hR hp hpn q₀ m
    ∀ᶠ q in 𝓝 q₀,
      radialEigval hn hR hp hpn q m =
        lamLocal hn hR hp hpn q₀ lam₀ E₀
          (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
          (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
          (fun _ hu ↦ radial_eigenvalue_simple
            (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m)
            (radialEigFun_ne_zero hn hR hp hpn q₀ m) (isWeakRadialEigenSol_iff.mpr hu)) q ∧
      radialEigFun hn hR hp hpn q m =
        eigUnitLocal hn hR hp hpn q₀ lam₀ E₀
          (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
          (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
          (fun _ hu ↦ radial_eigenvalue_simple
            (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m)
            (radialEigFun_ne_zero hn hR hp hpn q₀ m) (isWeakRadialEigenSol_iff.mpr hu)) q := by
  intro lam₀ E₀
  have hcont : Continuous fun q : Lp ℝ p (radialMeasure n R) ↦
      (q, (radialEigval hn hR hp hpn q m, radialEigFun hn hR hp hpn q m)) :=
    continuous_id.prodMk ((continuous_radialEigval hn hR hp hpn m).prodMk
      (continuous_radialEigFun hn hR hp hpn m))
  have hev := eventually_unit_eigenpair_eq_local hn hR hp hpn q₀ lam₀ E₀
    (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
    (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
    (radialEigFun_simple hn hR hp hpn q₀ m)
  filter_upwards [hcont.continuousAt.eventually hev] with q hq
  exact hq (norm_radialValL_radialEigFun hn hR hp hpn q m)
    (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m))

/-- Near any `q₀`, `radialEigval ... q m` agrees with the smooth continuation `lamLocal`. -/
theorem eventually_radialEigval_eq_lamLocal :
    let lam₀ := radialEigval hn hR hp hpn q₀ m
    let E₀ := radialEigFun hn hR hp hpn q₀ m
    ∀ᶠ q in 𝓝 q₀,
      radialEigval hn hR hp hpn q m =
        lamLocal hn hR hp hpn q₀ lam₀ E₀
          (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
          (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
          (fun _ hu ↦ radial_eigenvalue_simple
            (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m)
            (radialEigFun_ne_zero hn hR hp hpn q₀ m) (isWeakRadialEigenSol_iff.mpr hu)) q :=
  (eventually_radialEigpair_eq_local hn hR hp hpn q₀ m).mono fun _ h ↦ h.1

/-- Near any `q₀`, `radialEigFun ... q m` agrees with the smooth continuation `eigUnitLocal`. -/
theorem eventually_radialEigFun_eq_eigUnitLocal :
    let lam₀ := radialEigval hn hR hp hpn q₀ m
    let E₀ := radialEigFun hn hR hp hpn q₀ m
    ∀ᶠ q in 𝓝 q₀,
      radialEigFun hn hR hp hpn q m =
        eigUnitLocal hn hR hp hpn q₀ lam₀ E₀
          (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
          (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
          (fun _ hu ↦ radial_eigenvalue_simple
            (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m)
            (radialEigFun_ne_zero hn hR hp hpn q₀ m) (isWeakRadialEigenSol_iff.mpr hu)) q :=
  (eventually_radialEigpair_eq_local hn hR hp hpn q₀ m).mono fun _ h ↦ h.2

/-- Local smoothness `ContDiffAt ℝ ⊤` of `q ↦ radialEigval hn hR hp hpn q m` at `q₀`. -/
theorem contDiffAt_radialEigval :
    ContDiffAt ℝ ⊤ (fun q ↦ radialEigval hn hR hp hpn q m) q₀ :=
  (contDiffAt_lamLocal hn hR hp hpn q₀ _ _
    (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
    (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
    (radialEigFun_simple hn hR hp hpn q₀ m)).congr_of_eventuallyEq
      (eventually_radialEigval_eq_lamLocal hn hR hp hpn q₀ m)

/-- Global smoothness `ContDiff ℝ ⊤` of `q ↦ radialEigval hn hR hp hpn q m`. -/
theorem contDiff_radialEigval :
    ContDiff ℝ ⊤ (fun q ↦ radialEigval hn hR hp hpn q m) :=
  contDiff_iff_contDiffAt.mpr fun q ↦ contDiffAt_radialEigval hn hR hp hpn q m

/-- Local smoothness `ContDiffAt ℝ ⊤` of `q ↦ radialEigFun hn hR hp hpn q m` at `q₀`. -/
theorem contDiffAt_radialEigFun :
    ContDiffAt ℝ ⊤ (fun q ↦ radialEigFun hn hR hp hpn q m) q₀ :=
  (contDiffAt_eigUnitLocal hn hR hp hpn q₀ _ _
    (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
    (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
    (radialEigFun_simple hn hR hp hpn q₀ m)).congr_of_eventuallyEq
      (eventually_radialEigFun_eq_eigUnitLocal hn hR hp hpn q₀ m)

/-- Global smoothness `ContDiff ℝ ⊤` of `q ↦ radialEigFun hn hR hp hpn q m`. -/
theorem contDiff_radialEigFun :
    ContDiff ℝ ⊤ (fun q ↦ radialEigFun hn hR hp hpn q m) :=
  contDiff_iff_contDiffAt.mpr fun q ↦ contDiffAt_radialEigFun hn hR hp hpn q m

/-- **Hellmann--Feynman eigenvalue Fréchet derivative**:
`HasFDerivAt (fun q ↦ radialEigval ... q m) (radialEigenvalueDerivL (radialEigFun ... q₀ m)) q₀`.
-/
theorem hasFDerivAt_radialEigval :
    HasFDerivAt (fun q ↦ radialEigval hn hR hp hpn q m)
      (radialEigenvalueDerivL hn hR hp hpn (radialEigFun hn hR hp hpn q₀ m)) q₀ :=
  (hasFDerivAt_lamLocal hn hR hp hpn q₀ _ _
    (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
    (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
    (radialEigFun_simple hn hR hp hpn q₀ m)).congr_of_eventuallyEq
      (eventually_radialEigval_eq_lamLocal hn hR hp hpn q₀ m)

/-- **Hellmann--Feynman derivative formula**:
`D_q λ_m(q₀)[h] = ∫₀ᴿ h(r) E_m(r; q₀)² w(r) dr`. -/
theorem fderiv_radialEigval_apply (h : Lp ℝ p (radialMeasure n R)) :
    fderiv ℝ (fun q ↦ radialEigval hn hR hp hpn q m) q₀ h =
      ∫ r, h r * radialRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) r ^ 2
        ∂(radialMeasure n R) := by
  rw [(hasFDerivAt_radialEigval hn hR hp hpn q₀ m).fderiv, radialEigenvalueDerivL_apply]

/-- Directional derivative `d/ds λ_m(q₀ + s h)|_{s = 0} = ∫₀ᴿ h(r) E_m(r; q₀)² w(r) dr`. -/
theorem hasDerivAt_radialEigval_line (h : Lp ℝ p (radialMeasure n R)) :
    HasDerivAt (fun s : ℝ ↦ radialEigval hn hR hp hpn (q₀ + s • h) m)
      (∫ r, h r * radialRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) r ^ 2
        ∂(radialMeasure n R)) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ q₀ + s • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add q₀
  have hf : HasFDerivAt (fun q ↦ radialEigval hn hR hp hpn q m)
      (radialEigenvalueDerivL hn hR hp hpn (radialEigFun hn hR hp hpn q₀ m))
      (q₀ + (0 : ℝ) • h) := by
    simpa using hasFDerivAt_radialEigval hn hR hp hpn q₀ m
  exact (hf.comp_hasDerivAt 0 hline).congr_deriv
    (radialEigenvalueDerivL_apply hn hR hp hpn (radialEigFun hn hR hp hpn q₀ m) h)

include hR hp hpn in
private lemma integrable_mul_radialValL_pair (h : Lp ℝ p (radialMeasure n R))
    (u v : RadialH10 n R) :
    Integrable (fun r ↦ h r * (radialValL n R (by omega) u r * radialValL n R (by omega) v r))
      (radialMeasure n R) := by
  have hplus := (Lp.memLp h).integrable_mul
    (radialSqLp_memLp hn hR hp hpn (u + v))
  have hminus := (Lp.memLp h).integrable_mul
    (radialSqLp_memLp hn hR hp hpn (u - v))
  refine ((hplus.sub hminus).const_mul (1 / 4 : ℝ)).congr ?_
  filter_upwards [Lp.coeFn_add (radialValL n R (by omega) u) (radialValL n R (by omega) v),
    Lp.coeFn_sub (radialValL n R (by omega) u) (radialValL n R (by omega) v)] with r ha hs
  simp only [Pi.mul_apply, Pi.sub_apply, map_add, map_sub] at ha hs ⊢
  rw [ha, hs]
  simp only [Pi.add_apply]
  ring

/-- **Linearized weak ODE for `z := D_q E_m(q₀)[h]`**: `z` satisfies `IsWeakRadialInhomSol` at
`(q₀, λ_m(q₀))` with source `(D_q λ_m(q₀)[h] - h(r)) * E_m(r; q₀)`. -/
theorem isWeakRadialInhomSol_fderiv_radialEigFun (h : Lp ℝ p (radialMeasure n R)) :
    let E₀ := radialEigFun hn hR hp hpn q₀ m
    let lam₀ := radialEigval hn hR hp hpn q₀ m
    let z := fderiv ℝ (fun q ↦ radialEigFun hn hR hp hpn q m) q₀ h
    IsWeakRadialInhomSol hn hR hp hpn q₀
      (fun r ↦ (fderiv ℝ (fun q ↦ radialEigval hn hR hp hpn q m) q₀ h - h r) *
        radialRep n R (by omega) E₀ r) lam₀ z := by
  intro E₀ lam₀ z
  rw [isWeakRadialInhomSol_iff]
  intro v
  have hz_eq : z = fderiv ℝ (eigUnitLocal hn hR hp hpn q₀ lam₀ E₀
      (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
      (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
      (radialEigFun_simple hn hR hp hpn q₀ m)) q₀ h := by
    dsimp only [z]
    rw [Filter.EventuallyEq.fderiv_eq (eventually_radialEigFun_eq_eigUnitLocal hn hR hp hpn q₀ m)]
  have hl_eq : fderiv ℝ (fun q ↦ radialEigval hn hR hp hpn q m) q₀ h =
      fderiv ℝ (lamLocal hn hR hp hpn q₀ lam₀ E₀
        (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
        (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
        (radialEigFun_simple hn hR hp hpn q₀ m)) q₀ h := by
    rw [Filter.EventuallyEq.fderiv_eq (eventually_radialEigval_eq_lamLocal hn hR hp hpn q₀ m)]
  have hlin := radialForm_fderiv_eigUnitLocal hn hR hp hpn q₀ lam₀ E₀
    (norm_radialValL_radialEigFun hn hR hp hpn q₀ m)
    (isWeakRadialEigenSol_iff.mp (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m))
    (radialEigFun_simple hn hR hp hpn q₀ m) h v
  dsimp only at hlin
  rw [← hz_eq, ← hl_eq] at hlin
  set lam' := fderiv ℝ (fun q ↦ radialEigval hn hR hp hpn q m) q₀ h
  have h1 : Integrable (fun r ↦ lam' * (radialRep n R (by omega) E₀ r *
      radialValL n R (by omega) v r)) (radialMeasure n R) :=
    (((Lp.memLp (radialValL n R (by omega) E₀)).integrable_mul
      (Lp.memLp (radialValL n R (by omega) v))).const_mul lam').congr
      ((radialRep_ae_eq_radialValL (hn := by omega) E₀).symm.mono fun r hr ↦ by
        simp only [Pi.mul_apply, hr])
  have h2 : Integrable (fun r ↦ h r * (radialRep n R (by omega) E₀ r *
      radialValL n R (by omega) v r)) (radialMeasure n R) :=
    (integrable_mul_radialValL_pair hn hR hp hpn h E₀ v).congr
      ((radialRep_ae_eq_radialValL (hn := by omega) E₀).symm.mono fun r hr ↦ by
        dsimp only; rw [hr])
  have hint_split : ∫ r, (lam' - h r) * radialRep n R (by omega) E₀ r *
      radialValL n R (by omega) v r ∂(radialMeasure n R) =
      lam' * ⟪radialValL n R (by omega) E₀, radialValL n R (by omega) v⟫_ℝ -
        radialPotentialForm hn hR hp hpn h E₀ v := by
    have hsub : (fun r ↦ (lam' - h r) * radialRep n R (by omega) E₀ r *
        radialValL n R (by omega) v r) =
        fun r ↦ lam' * (radialRep n R (by omega) E₀ r * radialValL n R (by omega) v r) -
          h r * (radialRep n R (by omega) E₀ r * radialValL n R (by omega) v r) := by
      ext r; ring
    rw [hsub, MeasureTheory.integral_sub h1 h2]
    congr 1
    · rw [MeasureTheory.integral_const_mul, L2.inner_def]
      refine congrArg (lam' * ·) (MeasureTheory.integral_congr_ae ?_)
      filter_upwards [radialRep_ae_eq_radialValL (hn := by omega) E₀] with r hr
      simp [RCLike.inner_apply, conj_trivial, hr, mul_comm]
    · rw [radialPotentialForm_apply]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [radialRep_ae_eq_radialValL (hn := by omega) E₀] with r hr
      rw [hr]
  linarith

end EigenpairSmooth

/-! ### 2. Joint `C¹` Point Evaluation, `prop:nodal-C1`, and `thm:spectral` -/

private lemma norm_radialDerivL_le_inv_sqrt_sphereArea {n : ℕ} {R : ℝ} (hn : 1 ≤ n)
    (u : RadialH10 n R) :
    ‖radialDerivL n R hn u‖ ≤ (Real.sqrt (sphereArea n))⁻¹ * ‖u‖ := by
  have hsq : ‖radialDerivL n R hn u‖ ^ 2 ≤ ((Real.sqrt (sphereArea n))⁻¹ * ‖u‖) ^ 2 := by
    calc ‖radialDerivL n R hn u‖ ^ 2 ≤ radialDirichletForm n R u u :=
          norm_radialDerivL_sq_le_radialDirichletForm hn u
      _ ≤ (sphereArea n)⁻¹ * ‖u‖ ^ 2 :=
          radialDirichletForm_self_le_inv_sphereArea_mul_norm_sq (hn := hn) u
      _ = ((Real.sqrt (sphereArea n))⁻¹ * ‖u‖) ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt (sphereArea_nonneg n)]
  exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg u))

/-- Operator-norm continuity of the radial point-evaluation map `r ↦ radialEvalL n R hn r` on
`Ioc 0 R`. -/
theorem continuous_radialEvalL {n : ℕ} {R : ℝ} (hn : 1 ≤ n) :
    Continuous (fun r : Ioc 0 R ↦ radialEvalL n R hn r.1 r.2) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  let a : ℝ := r₀.1 / 2
  have ha : 0 < a := half_pos r₀.2.1
  have har₀ : a < r₀.1 := half_lt_self r₀.2.1
  have hbound : ∀ r : Ioc 0 R, a < r.1 →
      ‖radialEvalL n R hn r.1 r.2 - radialEvalL n R hn r₀.1 r₀.2‖ ≤
        Real.sqrt (|r.1 - r₀.1| * (a ^ (n - 1))⁻¹) * (Real.sqrt (sphereArea n))⁻¹ := by
    intro r hr
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    have hdiff : (radialEvalL n R hn r.1 r.2 - radialEvalL n R hn r₀.1 r₀.2) u =
        radialRep n R hn u r.1 - radialRep n R hn u r₀.1 := by
      rw [sub_apply, radialEvalL_apply n R hn r.1 r.2 u,
        radialEvalL_apply n R hn r₀.1 r₀.2 u]
    rw [Real.norm_eq_abs, hdiff]
    calc |radialRep n R hn u r.1 - radialRep n R hn u r₀.1|
        ≤ Real.sqrt (|r.1 - r₀.1| * (a ^ (n - 1))⁻¹) * ‖radialDerivL n R hn u‖ :=
          abs_radialRep_sub_le ha ⟨hr.le, r.2.2⟩ ⟨har₀.le, r₀.2.2⟩ u
      _ ≤ Real.sqrt (|r.1 - r₀.1| * (a ^ (n - 1))⁻¹) *
            ((Real.sqrt (sphereArea n))⁻¹ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_radialDerivL_le_inv_sqrt_sphereArea hn u)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (|r.1 - r₀.1| * (a ^ (n - 1))⁻¹) * (Real.sqrt (sphereArea n))⁻¹ * ‖u‖ := by
          ring
  have htend : Tendsto (fun r : Ioc 0 R ↦
      Real.sqrt (|r.1 - r₀.1| * (a ^ (n - 1))⁻¹) * (Real.sqrt (sphereArea n))⁻¹)
      (𝓝 r₀) (𝓝 0) := by
    have hc : Continuous fun r : Ioc 0 R ↦
        Real.sqrt (|r.1 - r₀.1| * (a ^ (n - 1))⁻¹) * (Real.sqrt (sphereArea n))⁻¹ := by
      fun_prop
    simpa using (hc.continuousAt (x := r₀)).tendsto
  have hnhds : {r : Ioc 0 R | a < r.1} ∈ 𝓝 r₀ :=
    (isOpen_Ioi.preimage continuous_subtype_val).mem_nhds har₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend
  filter_upwards [hnhds] with r hr
  exact hbound r hr

section JointEvalC1

variable {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R)
  (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (m : ℕ)

private lemma continuousOn_radialEigDerivRep_radialEigFun :
    ContinuousOn
      (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
        radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn x.1 m) x.2)
      (Set.univ ×ˢ Ioo 0 R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun x x₀ hx ↦ ?_
  let qseq : ℕ → Lp ℝ p (radialMeasure n R) := fun k ↦ (x k).1.1
  let rseq : ℕ → ℝ := fun k ↦ (x k).1.2
  let q₀ : Lp ℝ p (radialMeasure n R) := x₀.1.1
  let r₀ : ℝ := x₀.1.2
  have hr₀ : r₀ ∈ Ioo 0 R := x₀.2.2
  have hq : Tendsto qseq atTop (𝓝 q₀) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hx)
  have hr : Tendsto rseq atTop (𝓝 r₀) :=
    continuous_snd.continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp hx)
  obtain ⟨M, hM⟩ := abs_bdd_of_tendsto hq.norm
  have hqbd : ∀ k, ‖qseq k‖ ≤ M := fun k ↦ (le_abs_self _).trans (hM k)
  let a : ℝ := r₀ / 2
  have ha : 0 < a := half_pos hr₀.1
  have har₀ : a < r₀ := half_lt_self hr₀.1
  have hunif := tendstoUniformlyOn_radialEigDerivRep_of_tendsto hn hR hp hpn ha hqbd
    ((continuous_radialEigval hn hR hp hpn m).continuousAt.tendsto.comp hq)
    (fun k ↦ isWeakRadialEigenSol_radialEigFun hn hR hp hpn (qseq k) m)
    (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m)
    ((continuous_radialEigFun hn hR hp hpn m).continuousAt.tendsto.comp hq)
  have hr_cont : ContinuousAt
      (radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m)) r₀ :=
    ((isWeakRadialEigenSol_radialEigFun hn hR hp hpn
      q₀ m).continuousOn_derivRep.continuousWithinAt
      (Ioo_subset_Ioc_self hr₀)).continuousAt
      (mem_of_superset (Ioo_mem_nhds hr₀.1 hr₀.2) Ioo_subset_Ioc_self)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2)
    (half_pos hε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hr (Ioo_mem_nhds har₀ hr₀.2))
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hr_cont.tendsto.comp hr) (ε / 2) (half_pos hε)
  refine ⟨max N₁ (max N₂ N₃), fun k hk ↦ ?_⟩
  have h1 := hN₁ k ((le_max_left _ _).trans hk) (rseq k)
    (Ioo_subset_Icc_self (hN₂ k (((le_max_left _ _).trans (le_max_right _ _)).trans hk)))
  have h2 := hN₃ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
  rw [Real.dist_eq, abs_sub_comm] at h1
  rw [Real.dist_eq] at h2
  change |(radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn (qseq k) m) (rseq k)) -
      (radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) r₀)| < ε
  calc |radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn (qseq k) m) (rseq k) -
          radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) r₀|
      ≤ |radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn (qseq k) m) (rseq k) -
            radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) (rseq k)| +
          |radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) (rseq k) -
            radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) r₀| :=
        abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Joint Fréchet derivative of `(q, r) ↦ radialRep (radialEigFun q m) r` at `(q₀, r₀)` for
`r₀ ∈ (0, R)`. -/
theorem hasFDerivAt_radialRep_radialEigFun (q₀ : Lp ℝ p (radialMeasure n R)) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 R) :
    let E := fun q ↦ radialEigFun hn hR hp hpn q m
    let L : (Lp ℝ p (radialMeasure n R) × ℝ) →L[ℝ] ℝ :=
      ((radialEvalL n R (by omega) r₀ ⟨hr₀.1, hr₀.2.le⟩).comp
          (fderiv ℝ E q₀)).comp (ContinuousLinearMap.fst ℝ (Lp ℝ p (radialMeasure n R)) ℝ) +
        (radialEigDerivRep n R (by omega) (E q₀) r₀) •
          (ContinuousLinearMap.snd ℝ (Lp ℝ p (radialMeasure n R)) ℝ)
    HasFDerivAt (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
      radialRep n R (by omega) (E x.1) x.2) L (q₀, r₀) := by
  intro E L
  rw [hasFDerivAt_iff_isLittleO]
  let a : ℝ := r₀ / 2
  have ha : 0 < a := half_pos hr₀.1
  have har₀ : a < r₀ := half_lt_self hr₀.1
  have hDE : HasFDerivAt E (fderiv ℝ E q₀) q₀ :=
    ((contDiffAt_radialEigFun hn hR hp hpn q₀ m).differentiableAt (by simp)).hasFDerivAt
  have hr₀_mem : Ioo a R ∈ 𝓝 r₀ := Ioo_mem_nhds har₀ hr₀.2
  have hnhds : (Set.univ ×ˢ Ioo a R) ∈ 𝓝 (q₀, r₀) := prod_mem_nhds univ_mem hr₀_mem
  have hsplit : (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
      radialRep n R (by omega) (E x.1) x.2 - radialRep n R (by omega) (E q₀) r₀ -
        L (x - (q₀, r₀))) =ᶠ[𝓝 (q₀, r₀)]
      fun x ↦
        radialRep n R (by omega) (E x.1 - E q₀ - fderiv ℝ E q₀ (x.1 - q₀)) x.2 +
        (radialRep n R (by omega) (fderiv ℝ E q₀ (x.1 - q₀)) x.2 -
          radialRep n R (by omega) (fderiv ℝ E q₀ (x.1 - q₀)) r₀) +
        (radialRep n R (by omega) (E q₀) x.2 - radialRep n R (by omega) (E q₀) r₀ -
          (x.2 - r₀) * radialEigDerivRep n R (by omega) (E q₀) r₀) := by
    filter_upwards [hnhds] with x _
    simp only [L, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
      radialRep_sub]
    rw [radialEvalL_apply]
    ring
  let C₁ : ℝ := radialTraceConst n a R * (Real.sqrt (sphereArea n))⁻¹
  have ho₁ : (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
      radialRep n R (by omega) (E x.1 - E q₀ - fderiv ℝ E q₀ (x.1 - q₀)) x.2) =o[𝓝 (q₀, r₀)]
      fun x ↦ x - (q₀, r₀) := by
    have hE_o : (fun q ↦ E q - E q₀ - fderiv ℝ E q₀ (q - q₀)) =o[𝓝 q₀] fun q ↦ q - q₀ :=
      hasFDerivAt_iff_isLittleO.mp hDE
    have hcomp : (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
        E x.1 - E q₀ - fderiv ℝ E q₀ (x.1 - q₀)) =o[𝓝 (q₀, r₀)] fun x ↦ x - (q₀, r₀) :=
      (hE_o.comp_tendsto continuousAt_fst.tendsto).trans_isBigO
        (Asymptotics.isBigO_of_le' (c := 1) _ fun x ↦ by
          simpa using norm_fst_le (x - (q₀, r₀)))
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hcomp
    refine Asymptotics.isBigO_iff.mpr ⟨C₁, ?_⟩
    filter_upwards [hnhds] with x hx
    have hxIoc : x.2 ∈ Ioc 0 R := ⟨ha.trans hx.2.1, hx.2.2.le⟩
    have htr : radialTraceConst n x.2 R ≤ radialTraceConst n a R := by
      rw [radialTraceConst_def, radialTraceConst_def]
      exact Real.sqrt_le_sqrt (mul_le_mul (by linarith [hx.2.1])
        (inv_anti₀ (pow_pos ha _) (pow_le_pow_left₀ ha.le hx.2.1.le _))
        (inv_nonneg.mpr (pow_nonneg hxIoc.1.le _))
        (sub_nonneg.mpr (har₀.le.trans hr₀.2.le)))
    rw [Real.norm_eq_abs]
    calc |radialRep n R (by omega) (E x.1 - E q₀ - fderiv ℝ E q₀ (x.1 - q₀)) x.2|
        ≤ radialTraceConst n x.2 R * ‖radialDerivL n R (by omega) _‖ :=
          abs_radialRep_le hxIoc _
      _ ≤ radialTraceConst n a R * ((Real.sqrt (sphereArea n))⁻¹ *
            ‖E x.1 - E q₀ - fderiv ℝ E q₀ (x.1 - q₀)‖) :=
          mul_le_mul htr (norm_radialDerivL_le_inv_sqrt_sphereArea (by omega) _)
            (norm_nonneg _) (radialTraceConst_nonneg n a R)
      _ = C₁ * ‖E x.1 - E q₀ - fderiv ℝ E q₀ (x.1 - q₀)‖ := by ring
  have ho₂ : (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
      radialRep n R (by omega) (fderiv ℝ E q₀ (x.1 - q₀)) x.2 -
        radialRep n R (by omega) (fderiv ℝ E q₀ (x.1 - q₀)) r₀) =o[𝓝 (q₀, r₀)]
      fun x ↦ x - (q₀, r₀) := by
    let g : ℝ → ℝ := fun r ↦
      Real.sqrt (|r - r₀| * (a ^ (n - 1))⁻¹) * (Real.sqrt (sphereArea n))⁻¹ * ‖fderiv ℝ E q₀‖
    have hg_tend : Tendsto (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦ g x.2)
        (𝓝 (q₀, r₀)) (𝓝 0) := by
      have hc : Continuous g := by fun_prop
      have hcomp : Tendsto (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦ g x.2)
          (𝓝 (q₀, r₀)) (𝓝 (g r₀)) :=
        (hc.continuousAt (x := r₀)).tendsto.comp continuousAt_snd.tendsto
      have hg0 : g r₀ = 0 := by simp [g]
      rwa [hg0] at hcomp
    have hg_o : (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦ g x.2) =o[𝓝 (q₀, r₀)]
        fun _ ↦ (1 : ℝ) :=
      Asymptotics.isLittleO_iff_tendsto (fun _ h1 ↦ absurd h1 one_ne_zero) |>.mpr
        (by simpa using hg_tend)
    have hprod_o :
        (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦ g x.2 * ‖x - (q₀, r₀)‖) =o[𝓝 (q₀, r₀)]
          fun x ↦ x - (q₀, r₀) := by
      simpa using hg_o.smul_isBigO (Asymptotics.isBigO_refl (fun x ↦ x - (q₀, r₀)) _).norm_left
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hprod_o
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hnhds] with x hx
    have hx_mem : x.2 ∈ Icc a R := ⟨hx.2.1.le, hx.2.2.le⟩
    have hr₀_Icc : r₀ ∈ Icc a R := ⟨har₀.le, hr₀.2.le⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by
      dsimp only [g]; positivity) (norm_nonneg _))]
    calc |radialRep n R (by omega) (fderiv ℝ E q₀ (x.1 - q₀)) x.2 -
            radialRep n R (by omega) (fderiv ℝ E q₀ (x.1 - q₀)) r₀|
        ≤ Real.sqrt (|x.2 - r₀| * (a ^ (n - 1))⁻¹) *
            ‖radialDerivL n R (by omega) (fderiv ℝ E q₀ (x.1 - q₀))‖ :=
          abs_radialRep_sub_le ha hx_mem hr₀_Icc _
      _ ≤ Real.sqrt (|x.2 - r₀| * (a ^ (n - 1))⁻¹) *
            ((Real.sqrt (sphereArea n))⁻¹ * ‖fderiv ℝ E q₀ (x.1 - q₀)‖) :=
          mul_le_mul_of_nonneg_left (norm_radialDerivL_le_inv_sqrt_sphereArea (by omega) _)
            (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (|x.2 - r₀| * (a ^ (n - 1))⁻¹) *
            ((Real.sqrt (sphereArea n))⁻¹ * (‖fderiv ℝ E q₀‖ * ‖x.1 - q₀‖)) := by
          gcongr; exact (fderiv ℝ E q₀).le_opNorm _
      _ ≤ g x.2 * ‖x - (q₀, r₀)‖ := by
          rw [show Real.sqrt (|x.2 - r₀| * (a ^ (n - 1))⁻¹) *
              ((Real.sqrt (sphereArea n))⁻¹ * (‖fderiv ℝ E q₀‖ * ‖x.1 - q₀‖)) =
              g x.2 * ‖x.1 - q₀‖ by dsimp only [g]; ring]
          exact mul_le_mul_of_nonneg_left
            (by simpa using norm_fst_le (x - (q₀, r₀))) (by dsimp only [g]; positivity)
  have ho₃ : (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
      radialRep n R (by omega) (E q₀) x.2 - radialRep n R (by omega) (E q₀) r₀ -
        (x.2 - r₀) * radialEigDerivRep n R (by omega) (E q₀) r₀) =o[𝓝 (q₀, r₀)]
      fun x ↦ x - (q₀, r₀) := by
    have hder := (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m).hasDerivAt_radialRep hr₀
    have ho_r : (fun r ↦ radialRep n R (by omega) (E q₀) r - radialRep n R (by omega) (E q₀) r₀ -
        (r - r₀) * radialEigDerivRep n R (by omega) (E q₀) r₀) =o[𝓝 r₀] fun r ↦ r - r₀ := by
      simpa [smul_eq_mul] using hasFDerivAt_iff_isLittleO.mp hder.hasFDerivAt
    exact (ho_r.comp_tendsto continuousAt_snd.tendsto).trans_isBigO
      (Asymptotics.isBigO_of_le' (c := 1) _ fun x ↦ by simpa using norm_snd_le (x - (q₀, r₀)))
  exact ((ho₁.add ho₂).add ho₃).congr' hsplit.symm EventuallyEq.rfl

/-- Explicit Fréchet derivative evaluation for `(q, r) ↦ radialRep (radialEigFun q m) r` at
`(q₀, r₀)` with `r₀ ∈ (0, R)`. -/
theorem fderiv_radialRep_radialEigFun_apply (q₀ : Lp ℝ p (radialMeasure n R)) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 R) (h : Lp ℝ p (radialMeasure n R)) (δr : ℝ) :
    fderiv ℝ (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
        radialRep n R (by omega) (radialEigFun hn hR hp hpn x.1 m) x.2) (q₀, r₀) (h, δr) =
      radialRep n R (by omega)
          (fderiv ℝ (fun q ↦ radialEigFun hn hR hp hpn q m) q₀ h) r₀ +
        radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) r₀ * δr := by
  rw [(hasFDerivAt_radialRep_radialEigFun hn hR hp hpn m q₀ hr₀).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, radialEvalL_apply]

/-- Joint `C¹` regularity (`ContDiffAt ℝ 1`) of `(q, r) ↦ radialRep (radialEigFun q m) r` at
`(q₀, r₀)` for every `q₀ ∈ L^p_w(0, R)` and `r₀ ∈ (0, R)`. -/
theorem contDiffAt_one_radialRep_radialEigFun (q₀ : Lp ℝ p (radialMeasure n R)) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo 0 R) :
    ContDiffAt ℝ 1 (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
      radialRep n R (by omega) (radialEigFun hn hR hp hpn x.1 m) x.2) (q₀, r₀) := by
  let E := fun q ↦ radialEigFun hn hR hp hpn q m
  let evalL : ℝ → RadialH10 n R →L[ℝ] ℝ := fun r ↦
    if hr : 0 < r ∧ r ≤ R then radialEvalL n R (by omega) r hr else 0
  let f' : Lp ℝ p (radialMeasure n R) × ℝ → (Lp ℝ p (radialMeasure n R) × ℝ) →L[ℝ] ℝ :=
    fun x ↦ ((evalL x.2).comp (fderiv ℝ E x.1)).comp
        (ContinuousLinearMap.fst ℝ (Lp ℝ p (radialMeasure n R)) ℝ) +
      (radialEigDerivRep n R (by omega) (E x.1) x.2) •
        (ContinuousLinearMap.snd ℝ (Lp ℝ p (radialMeasure n R)) ℝ)
  have heval_cont : ContinuousOn evalL (Ioo 0 R) := by
    have hIoc : ContinuousOn evalL (Ioc 0 R) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Ioc 0 R).domRestrict evalL = fun r : Ioc 0 R ↦
          radialEvalL n R (by omega) r.1 r.2 := by
        ext r u
        dsimp [evalL]
        rw [dite_eq_left (⟨r.2.1, r.2.2⟩ : 0 < r.1 ∧ r.1 ≤ R)]
      rw [heq]; exact continuous_radialEvalL (by omega)
    exact hIoc.mono Ioo_subset_Ioc_self
  have hf'_cont : ContinuousOn f' (Set.univ ×ˢ Ioo 0 R) := by
    have h1 : ContinuousOn (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦ evalL x.2)
        (Set.univ ×ˢ Ioo 0 R) :=
      heval_cont.comp continuousOn_snd fun _ hx ↦ hx.2
    have h2 : ContinuousOn (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦ fderiv ℝ E x.1)
        (Set.univ ×ˢ Ioo 0 R) :=
      ((contDiff_radialEigFun hn hR hp hpn m).continuous_fderiv
        (by simp)).continuousOn.comp continuousOn_fst (mapsTo_univ _ _)
    have h3 : ContinuousOn (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
        ((evalL x.2).comp (fderiv ℝ E x.1)).comp
          (ContinuousLinearMap.fst ℝ (Lp ℝ p (radialMeasure n R)) ℝ))
        (Set.univ ×ˢ Ioo 0 R) :=
      (h1.clm_comp h2).clm_comp continuousOn_const
    have h4 : ContinuousOn (fun x : Lp ℝ p (radialMeasure n R) × ℝ ↦
        (radialEigDerivRep n R (by omega) (E x.1) x.2) •
          (ContinuousLinearMap.snd ℝ (Lp ℝ p (radialMeasure n R)) ℝ))
        (Set.univ ×ˢ Ioo 0 R) :=
      (continuousOn_radialEigDerivRep_radialEigFun hn hR hp hpn m).smul continuousOn_const
    exact h3.add h4
  refine contDiffAt_one_iff.mpr ⟨f', Set.univ ×ˢ Ioo 0 R,
    prod_mem_nhds univ_mem (Ioo_mem_nhds hr₀.1 hr₀.2), hf'_cont, fun x hx ↦ ?_⟩
  have hfd := hasFDerivAt_radialRep_radialEigFun hn hR hp hpn m x.1 hx.2
  have hevalx : evalL x.2 =
      radialEvalL n R (by omega) x.2 ⟨hx.2.1, hx.2.2.le⟩ := by
    dsimp [evalL]; rw [dite_eq_left (⟨hx.2.1, hx.2.2.le⟩ : 0 < x.2 ∧ x.2 ≤ R)]
  simpa only [f', hevalx] using hfd

/-- **Local `C¹` regularity of individual nodal maps**:
`q ↦ nodalRadius q m j` is `ContDiffAt ℝ 1` at every `q₀ ∈ L^p_w(0, R)`. -/
theorem contDiffAt_nodalRadius (q₀ : Lp ℝ p (radialMeasure n R)) (j : Fin (m - 1)) :
    ContDiffAt ℝ 1 (fun q ↦ nodalRadius hn hR hp hpn q m j) q₀ := by
  let T₀ : ℝ := nodalRadius hn hR hp hpn q₀ m j
  have hT₀ : T₀ ∈ Ioo 0 R := nodalRadius_mem_Ioo hn hR hp hpn q₀ m j
  have hm : 1 ≤ m := by have := j.isLt; omega
  let F : Lp ℝ p (radialMeasure n R) × ℝ → ℝ := fun x ↦
    radialRep n R (by omega) (radialEigFun hn hR hp hpn x.1 m) x.2
  have hF_cd : ContDiffAt ℝ 1 F (q₀, T₀) :=
    contDiffAt_one_radialRep_radialEigFun hn hR hp hpn m q₀ hT₀
  have hF_der := hasFDerivAt_radialRep_radialEigFun hn hR hp hpn m q₀ hT₀
  have hF0 : ∀ q : Lp ℝ p (radialMeasure n R), F (q, nodalRadius hn hR hp hpn q m j) = 0 :=
    fun q ↦ (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q hm
      (nodalRadius_mem_Ioo hn hR hp hpn q m j)).mpr ⟨j, rfl⟩
  let d₀ : ℝ := radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q₀ m) T₀
  have hd₀ : d₀ ≠ 0 := radialEigDerivRep_ne_zero_of_eq_zero
    (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q₀ m)
    (radialEigFun_ne_zero hn hR hp hpn q₀ m) (Ioo_subset_Ioc_self hT₀) (hF0 q₀)
  let mulD : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ d₀ * t
      invFun := fun t ↦ d₀⁻¹ * t
      map_add' := fun a b ↦ mul_add _ _ _
      map_smul' := fun a b ↦ by simp [mul_left_comm]
      left_inv := fun t ↦ by simp [← mul_assoc, inv_mul_cancel₀ hd₀]
      right_inv := fun t ↦ by simp [← mul_assoc, mul_inv_cancel₀ hd₀]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hi : (fderiv ℝ F (q₀, T₀) ∘L
      ContinuousLinearMap.inr ℝ (Lp ℝ p (radialMeasure n R)) ℝ).IsInvertible := by
    refine ⟨mulD, ContinuousLinearMap.ext fun t ↦ ?_⟩
    change d₀ * t = fderiv ℝ F (q₀, T₀) (0, t)
    rw [hF_der.fderiv]
    simp [d₀]
  let ψ := hF_cd.implicitFunction one_ne_zero hi
  have hψ_cd : ContDiffAt ℝ 1 ψ q₀ := hF_cd.contDiffAt_implicitFunction one_ne_zero hi
  have hcont : Continuous fun q : Lp ℝ p (radialMeasure n R) ↦
      (q, nodalRadius hn hR hp hpn q m j) :=
    continuous_id.prodMk (continuous_nodalRadius hn hR hp hpn m j)
  have hev : (fun q ↦ nodalRadius hn hR hp hpn q m j) =ᶠ[𝓝 q₀] ψ := by
    have hev_pair := hF_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hi
    filter_upwards [hcont.continuousAt.eventually hev_pair] with q hq
    exact (hq.mp ((hF0 q).trans (hF0 q₀).symm)).symm
  exact hψ_cd.congr_of_eventuallyEq hev

/-- **Global `C¹` regularity of individual nodal maps**:
`ContDiff ℝ 1 (fun q ↦ nodalRadius ... q m j)`. -/
theorem contDiff_one_nodalRadius (j : Fin (m - 1)) :
    ContDiff ℝ 1 (fun q ↦ nodalRadius hn hR hp hpn q m j) :=
  contDiff_iff_contDiffAt.mpr fun q ↦ contDiffAt_nodalRadius hn hR hp hpn m q j

/-- Local `C¹` regularity (`ContDiffAt ℝ 1`) of the nodal vector map `q ↦ nodalVec ... q m`. -/
theorem contDiffAt_nodalVec (q₀ : Lp ℝ p (radialMeasure n R)) :
    ContDiffAt ℝ 1 (fun q ↦ nodalVec hn hR hp hpn q m) q₀ := by
  have hfun : (fun q ↦ nodalVec hn hR hp hpn q m) =
      fun q j ↦ nodalRadius hn hR hp hpn q m j := by
    ext q j; simp
  rw [hfun]
  exact contDiffAt_pi.mpr fun j ↦ contDiffAt_nodalRadius hn hR hp hpn m q₀ j

/-- **Global `C¹` regularity of the nodal vector map**:
`ContDiff ℝ 1 (fun q ↦ nodalVec ... q m)`. -/
theorem contDiff_one_nodalVec :
    ContDiff ℝ 1 (fun q ↦ nodalVec hn hR hp hpn q m) := by
  have hfun : (fun q ↦ nodalVec hn hR hp hpn q m) =
      fun q j ↦ nodalRadius hn hR hp hpn q m j := by
    ext q j; simp
  rw [hfun]
  exact contDiff_pi.mpr fun j ↦ contDiff_one_nodalRadius hn hR hp hpn m j

end JointEvalC1

/-- **Main spectral & regularity theorem**: for `n ≥ 2`, `R > 0`,
`p ≠ ∞`, and `p > n / 2`, the radial Sturm--Liouville problem defines a closed lower-bounded form
`radialFormClosedForm` and an unbounded self-adjoint operator `radialSLOp` in `L²_w(0, R)` (`KLMN`)
with `IsSelfAdjoint`, `HasCompactResolvent`, explicit lower bound `radialSLOp_lower_bound`, exact
eigenvector action `radialSLOp_radialEigFun_eq`, and shifted resolvent agreement
`radialSLOp_resolvent_eq`, together with simple eigenvalues satisfying Sturm nodal oscillation
(`prop_radial_oscillation`), weak sequential continuity of eigenvalues, eigenfunctions, and nodal
maps on bounded subsets of `L^p_w(0, R)`, and global `C¹` regularity of `nodalVec` and
`nodalRadius`. -/
theorem thm_spectral {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) :
    (∀ q : Lp ℝ p (radialMeasure n R),
      (radialFormClosedForm hn hR hp hpn q).domain = radialFormDomain n R (by omega) ∧
      (radialFormClosedForm hn hR hp hpn q).lowerBound = -radialFormBoundConst n R p (1 / 2) ‖q‖ ∧
      IsSelfAdjoint (radialSLOp hn hR hp hpn q) ∧
      (radialSLOp hn hR hp hpn q).HasCompactResolvent ∧
      (∀ u : (radialSLOp hn hR hp hpn q).domain,
        -radialFormBoundConst n R p (1 / 2) ‖q‖ * ‖(u : Lp ℝ 2 (radialMeasure n R))‖ ^ 2 ≤
          ⟪radialSLOp hn hR hp hpn q u, (u : Lp ℝ 2 (radialMeasure n R))⟫_ℝ) ∧
      (∀ m : ℕ, radialSLOp hn hR hp hpn q
          ⟨radialValL n R (by omega) (radialEigFun hn hR hp hpn q m),
            radialValL_radialEigFun_mem_domain_radialSLOp hn hR hp hpn q m⟩ =
        radialEigval hn hR hp hpn q m •
          radialValL n R (by omega) (radialEigFun hn hR hp hpn q m)) ∧
      (∀ {M μ : ℝ} (hqM : ‖q‖ ≤ M) (hμ : radialFormBoundConst n R p (1 / 2) M + 1 / 2 ≤ μ),
        (-μ : ℝ) ∈ (radialSLOp hn hR hp hpn q).resolventSet ∧
        (radialSLOp hn hR hp hpn q).resolvent (-μ) = -radialResolventOp hn hR hp hpn hqM hμ ∧
        IsCompactOperator (radialResolventOp hn hR hp hpn hqM hμ) ∧
        LinearMap.IsSymmetric (radialResolventOp hn hR hp hpn hqM hμ :
          Lp ℝ 2 (radialMeasure n R) →ₗ[ℝ] Lp ℝ 2 (radialMeasure n R)))) ∧
    (∀ q : Lp ℝ p (radialMeasure n R),
      (∀ {m₁ m₂ : ℕ}, 1 ≤ m₁ → m₁ < m₂ →
        radialEigval hn hR hp hpn q m₁ < radialEigval hn hR hp hpn q m₂) ∧
      Tendsto (radialEigval hn hR hp hpn q) atTop atTop ∧
      (∀ (m : ℕ) {u : RadialH10 n R},
        IsWeakRadialEigenSol hn hR hp hpn q (radialEigval hn hR hp hpn q m) u →
        ∃ c : ℝ, u = c • radialEigFun hn hR hp hpn q m) ∧
      (∀ {m : ℕ}, 1 ≤ m →
        {r ∈ Ioo 0 R | radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r = 0}.ncard =
          m - 1) ∧
      (∀ {m : ℕ}, 1 ≤ m → ∀ {r : ℝ}, 0 < r →
        r < (if hm2 : 2 ≤ m then nodalRadius hn hR hp hpn q m ⟨0, by omega⟩ else R) →
        0 < radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r)) ∧
    (∀ (M : ℝ) (m : ℕ) (q_seq : ℕ → Lp ℝ p (radialMeasure n R)) (q : Lp ℝ p (radialMeasure n R)),
      (∀ k, ‖q_seq k‖ ≤ M) →
      (∀ g : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R),
        Tendsto (fun k ↦ ∫ r, q_seq k r * g r ∂(radialMeasure n R)) atTop
          (𝓝 (∫ r, q r * g r ∂(radialMeasure n R)))) →
      Tendsto (fun k ↦ radialEigval hn hR hp hpn (q_seq k) m) atTop
        (𝓝 (radialEigval hn hR hp hpn q m)) ∧
      Tendsto (fun k ↦ radialEigFun hn hR hp hpn (q_seq k) m) atTop
        (𝓝 (radialEigFun hn hR hp hpn q m)) ∧
      Tendsto (fun k ↦ nodalVec hn hR hp hpn (q_seq k) m) atTop
        (𝓝 (nodalVec hn hR hp hpn q m))) ∧
    (let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
      ∀ (m : ℕ), ContDiff ℝ 1 (fun q ↦ nodalVec hn hR hp hpn q m) ∧
        ∀ j : Fin (m - 1), ContDiff ℝ 1 (fun q ↦ nodalRadius hn hR hp hpn q m j)) := by
  refine ⟨fun q ↦ ?_,
    fun q ↦ prop_radial_oscillation hn hR hp hpn q,
    fun M m q_seq q hbd hweak ↦ ⟨tendsto_radialEigval_of_weak hn hR hp hpn m hbd hweak,
      tendsto_radialEigFun_of_weak hn hR hp hpn m hbd hweak,
      tendsto_nodalVec_of_weak hn hR hp hpn m hbd hweak⟩, ?_⟩
  · obtain ⟨hdom, hlb, hsa, hcr, hlow, hres⟩ := lem_form_bounded hn hR hp hpn q
    refine ⟨hdom, hlb, hsa, hcr, hlow, radialSLOp_radialEigFun_eq hn hR hp hpn q,
      fun hqM hμ ↦ ⟨(hres hqM hμ).1, (hres hqM hμ).2,
        isCompactOperator_radialResolventOp hn hR hp hpn hqM hμ,
        isSymmetric_radialResolventOp hn hR hp hpn hqM hμ⟩⟩
  · let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
    exact fun m ↦ ⟨contDiff_one_nodalVec hn hR hp hpn m,
      fun j ↦ contDiff_one_nodalRadius hn hR hp hpn m j⟩

/-! ### 3. Nodal Kernel `H_j`, `thm:derivative`, and `cor:translation-diff` -/

private lemma measure_singleton_radialMeasure (n : ℕ) (R x : ℝ) :
    radialMeasure n R {x} = 0 := by
  rw [radialMeasure_def, radialMeasureOn_def,
    MeasureTheory.withDensity_apply _ (measurableSet_singleton x)]
  refine setLIntegral_measure_zero {x} _ ?_
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (measure_singleton x)

private lemma restrict_Ioo_radialMeasure (n : ℕ) (R : ℝ) :
    (radialMeasure n R).restrict (Ioo 0 R) = radialMeasure n R :=
  Measure.restrict_eq_self_of_ae_mem (ae_radialMeasure_iff.mpr (ae_of_all _ fun _ hr ↦ hr))

private lemma setIntegral_radialMeasure_Ioo {n : ℕ} {R a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ R)
    (g : ℝ → ℝ) :
    ∫ r in Ioo a b, g r ∂(radialMeasure n R) = ∫ r in Ioo a b, g r * radialWeight n r := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo, integral_radialMeasure]
  calc ∫ r in Ioo 0 R, r ^ (n - 1) • (Ioo a b).indicator g r
      = ∫ r in Ioo 0 R, (Ioo a b).indicator (fun s ↦ g s * radialWeight n s) r :=
        setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
          by_cases hr : r ∈ Ioo a b <;> simp [hr, radialWeight_def, smul_eq_mul, mul_comm]
    _ = ∫ r in Ioo a b, g r * radialWeight n r := by
        rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr (Ioo_subset_Ioo ha hb)]

private lemma integral_split_at_node {n : ℕ} {R T : ℝ} (hT : T ∈ Ioo 0 R) {f : ℝ → ℝ}
    (hf : Integrable f (radialMeasure n R)) :
    ∫ r, f r ∂(radialMeasure n R) =
      (∫ r in Ioo 0 T, f r ∂(radialMeasure n R)) + ∫ r in Ioo T R, f r ∂(radialMeasure n R) := by
  have hIoo : ∫ r, f r ∂(radialMeasure n R) = ∫ r in Ioo 0 R, f r ∂(radialMeasure n R) := by
    conv_lhs => rw [← restrict_Ioo_radialMeasure n R]
  rw [hIoo, ← Ioo_union_Ico_eq_Ioo hT.1 hT.2.le,
    setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioo 0 T) (h2 : _ ∈ Ico T R) ↦
      h1.2.not_ge h2.1) measurableSet_Ico
      (hf.integrableOn) (hf.integrableOn),
    setIntegral_congr_set (Ioo_ae_eq_Ico' (measure_singleton_radialMeasure n R T)).symm]

/-- Left nodal mass `A_j(q) = ∫₀^{T_{j,m}(q)} E_m(r; q)² w(r) dr`. -/
def nodalLeftMass {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) : ℝ :=
  ∫ r in Ioo 0 (nodalRadius hn hR hp hpn q m j),
    radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 ∂(radialMeasure n R)

/-- Definitional formula for `nodalLeftMass`. -/
theorem nodalLeftMass_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    nodalLeftMass hn hR hp hpn q m j =
      ∫ r in Ioo 0 (nodalRadius hn hR hp hpn q m j),
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 ∂(radialMeasure n R) := by
  rw [nodalLeftMass]

/-- Right nodal mass `B_j(q) = ∫_{T_{j,m}(q)}^R E_m(r; q)² w(r) dr`. -/
def nodalRightMass {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) : ℝ :=
  ∫ r in Ioo (nodalRadius hn hR hp hpn q m j) R,
    radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 ∂(radialMeasure n R)

/-- Definitional formula for `nodalRightMass`. -/
theorem nodalRightMass_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    nodalRightMass hn hR hp hpn q m j =
      ∫ r in Ioo (nodalRadius hn hR hp hpn q m j) R,
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 ∂(radialMeasure n R) := by
  rw [nodalRightMass]

private lemma integrable_radialRep_sq {n : ℕ} {R : ℝ} (hn : 1 ≤ n) (u : RadialH10 n R) :
    Integrable (fun r ↦ radialRep n R hn u r ^ 2) (radialMeasure n R) :=
  ((Lp.memLp (radialValL n R hn u)).integrable_sq).congr
    ((radialRep_ae_eq_radialValL (hn := hn) u).symm.mono fun r hr ↦ by
      dsimp only [Pi.pow_apply]; rw [hr])

private lemma integral_radialRep_radialEigFun_sq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) :
    ∫ r, radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2
        ∂(radialMeasure n R) = 1 := by
  let E := radialEigFun hn hR hp hpn q m
  have hsq : ∫ r, radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R) =
      ‖radialValL n R (by omega) E‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [radialRep_ae_eq_radialValL (hn := by omega) E] with r hr
    simp only [hr, sq, RCLike.inner_apply, conj_trivial]
  change ∫ r, radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R) = 1
  rw [hsq, norm_radialValL_radialEigFun, one_pow]

/-- `A_j(q) + B_j(q) = 1` for the normalized radial eigenfunction `E_m(·; q)`. -/
theorem nodalLeftMass_add_nodalRightMass {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    nodalLeftMass hn hR hp hpn q m j + nodalRightMass hn hR hp hpn q m j = 1 := by
  rw [nodalLeftMass_def, nodalRightMass_def,
    ← integral_split_at_node (nodalRadius_mem_Ioo hn hR hp hpn q m j)
      (integrable_radialRep_sq (by omega) _),
    integral_radialRep_radialEigFun_sq]

private lemma setIntegral_radialRep_sq_pos_of_ne_zero {n : ℕ} {R a b c : ℝ} (hn : 1 ≤ n)
    (ha : 0 ≤ a) (hbR : b ≤ R) (hc : c ∈ Ioo a b) (u : RadialH10 n R)
    (huc : radialRep n R hn u c ≠ 0) :
    0 < ∫ r in Ioo a b, radialRep n R hn u r ^ 2 ∂(radialMeasure n R) := by
  have hint : IntegrableOn (fun r ↦ radialRep n R hn u r ^ 2) (Ioo a b) (radialMeasure n R) :=
    (integrable_radialRep_sq hn u).integrableOn
  have hnn : 0 ≤ ∫ r in Ioo a b, radialRep n R hn u r ^ 2 ∂(radialMeasure n R) :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp h0.symm
  have hae_vol : (fun r ↦ radialRep n R hn u r ^ 2) =ᵐ[volume.restrict (Ioo a b)] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hae' := ae_radialMeasure_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mp hae)
    filter_upwards [hae'] with r hr hrI
    exact hr ⟨ha.trans_lt hrI.1, hrI.2.trans_le hbR⟩ hrI
  have hcont : ContinuousOn (fun r ↦ radialRep n R hn u r ^ 2) (Ioo a b) :=
    ((continuousOn_radialRep u).mono fun _ (hr : _ ∈ Ioo a b) ↦
      ⟨ha.trans_lt hr.1, (hr.2.trans_le hbR).le⟩).pow 2
  have heq0 := Measure.eqOn_open_of_ae_eq hae_vol isOpen_Ioo hcont continuousOn_const hc
  exact huc (sq_eq_zero_iff.mp heq0)

/-- Strict positivity of the left nodal mass `A_j(q) > 0`. -/
theorem nodalLeftMass_pos {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    0 < nodalLeftMass hn hR hp hpn q m j := by
  rw [nodalLeftMass_def]
  have hm : 1 ≤ m := by have := j.isLt; omega
  have hm2 : 2 ≤ m := by have := j.isLt; omega
  let j₀ : Fin (m - 1) := ⟨0, by omega⟩
  have hj₀_pos : 0 < nodalRadius hn hR hp hpn q m j₀ :=
    (nodalRadius_mem_Ioo hn hR hp hpn q m j₀).1
  have hj₀_le : nodalRadius hn hR hp hpn q m j₀ ≤ nodalRadius hn hR hp hpn q m j := by
    rw [nodalRadius_apply, nodalRadius_apply]
    exact (strictMono_nodalVec hn hR hp hpn q m).monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.1))
  let c : ℝ := nodalRadius hn hR hp hpn q m j₀ / 2
  have hc_pos : 0 < c := half_pos hj₀_pos
  have hc_lt : c < nodalRadius hn hR hp hpn q m j₀ := half_lt_self hj₀_pos
  have hpos := radialRep_radialEigFun_pos_first hn hR hp hpn q hm hc_pos
    (by rw [dite_eq_left hm2]; exact hc_lt)
  exact setIntegral_radialRep_sq_pos_of_ne_zero (by omega) le_rfl
    (nodalRadius_mem_Ioo hn hR hp hpn q m j).2.le ⟨hc_pos, hc_lt.trans_le hj₀_le⟩ _ hpos.ne'

/-- Strict positivity of the right nodal mass `B_j(q) > 0`. -/
theorem nodalRightMass_pos {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    0 < nodalRightMass hn hR hp hpn q m j := by
  rw [nodalRightMass_def]
  have hm : 1 ≤ m := by have := j.isLt; omega
  let i : Fin m := ⟨j.1 + 1, by omega⟩
  let τ : Fin (m + 1) → ℝ := fun k ↦
    if hk0 : k.1 = 0 then 0 else if hkm : k.1 = m then R
    else nodalRadius hn hR hp hpn q m ⟨k.1 - 1, by omega⟩
  have hcast : τ i.castSucc = nodalRadius hn hR hp hpn q m j := by
    dsimp [τ, i]; split_ifs <;> first | omega | rfl
  have hsucc_lt : τ i.castSucc < τ i.succ := by
    rw [hcast]
    by_cases him : j.1 + 2 = m
    · have hsucc : τ i.succ = R := by dsimp [τ, i]; split_ifs <;> rfl
      rw [hsucc]; exact (nodalRadius_mem_Ioo hn hR hp hpn q m j).2
    · have hsucc : τ i.succ = nodalRadius hn hR hp hpn q m ⟨j.1 + 1, by omega⟩ := by
        dsimp [τ, i]; split_ifs <;> first | omega | rfl
      rw [hsucc, nodalRadius_apply, nodalRadius_apply]
      exact strictMono_nodalVec hn hR hp hpn q m (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
  have hsucc_le : τ i.succ ≤ R := by
    by_cases him : j.1 + 2 = m
    · have hsucc : τ i.succ = R := by dsimp [τ, i]; split_ifs <;> rfl
      exact hsucc.le
    · have hsucc : τ i.succ = nodalRadius hn hR hp hpn q m ⟨j.1 + 1, by omega⟩ := by
        dsimp [τ, i]; split_ifs <;> first | omega | rfl
      rw [hsucc]; exact (nodalRadius_mem_Ioo hn hR hp hpn q m _).2.le
  let c : ℝ := (τ i.castSucc + τ i.succ) / 2
  have hc_gt : τ i.castSucc < c := by dsimp [c]; linarith
  have hc_lt : c < τ i.succ := by dsimp [c]; linarith
  have hsgn := radialRep_radialEigFun_sign_on_subinterval hn hR hp hpn q hm i c
    ⟨by change τ i.castSucc < c; exact hc_gt, by change c < τ i.succ; exact hc_lt⟩
  have hne : radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) c ≠ 0 := fun h0 ↦ by
    simp [h0] at hsgn
  exact setIntegral_radialRep_sq_pos_of_ne_zero (by omega)
    (nodalRadius_mem_Ioo hn hR hp hpn q m j).1.le le_rfl
    ⟨hcast ▸ hc_gt, hc_lt.trans_le hsucc_le⟩ _ hne

/-- The piecewise-constant nodal sensitivity kernel `H_j(r; q)`:
`B_j / (w(T_j) E'(T_j)²)` for `r < T_j` and `-A_j / (w(T_j) E'(T_j)²)` for `T_j ≤ r`. -/
def nodalKernel {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) (r : ℝ) : ℝ :=
  let T_j := nodalRadius hn hR hp hpn q m j
  let denom := radialWeight n T_j *
    radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m) T_j ^ 2
  if r < T_j then nodalRightMass hn hR hp hpn q m j / denom
  else -(nodalLeftMass hn hR hp hpn q m j / denom)

/-- Definitional formula for `nodalKernel`. -/
theorem nodalKernel_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) (r : ℝ) :
    nodalKernel hn hR hp hpn q m j r =
      let T_j := nodalRadius hn hR hp hpn q m j
      let denom := radialWeight n T_j *
        radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m) T_j ^ 2
      if r < T_j then nodalRightMass hn hR hp hpn q m j / denom
      else -(nodalLeftMass hn hR hp hpn q m j / denom) := by
  rw [nodalKernel]

/-- Left branch of `nodalKernel` (`r < T_{j,m}(q)`). -/
theorem nodalKernel_eq_left {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) {r : ℝ} (hr : r < nodalRadius hn hR hp hpn q m j) :
    nodalKernel hn hR hp hpn q m j r =
      nodalRightMass hn hR hp hpn q m j /
        (radialWeight n (nodalRadius hn hR hp hpn q m j) *
          radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m)
            (nodalRadius hn hR hp hpn q m j) ^ 2) := by
  rw [nodalKernel_def]
  dsimp only
  split_ifs
  rfl

/-- Right branch of `nodalKernel` (`T_{j,m}(q) ≤ r`). -/
theorem nodalKernel_eq_right {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) {r : ℝ} (hr : nodalRadius hn hR hp hpn q m j ≤ r) :
    nodalKernel hn hR hp hpn q m j r =
      -(nodalLeftMass hn hR hp hpn q m j /
        (radialWeight n (nodalRadius hn hR hp hpn q m j) *
          radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m)
            (nodalRadius hn hR hp hpn q m j) ^ 2)) := by
  rw [nodalKernel_def]
  dsimp only
  split_ifs with h
  · exact absurd h hr.not_gt
  · rfl

/-- Exact positive jump across `T_{j,m}(q)`:
`H_j(r₁) - H_j(r₂) = (w(T_j) E'(T_j)²)⁻¹` whenever `r₁ < T_j ≤ r₂`. -/
theorem nodalKernel_jump {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) {r₁ r₂ : ℝ} (hr₁ : r₁ < nodalRadius hn hR hp hpn q m j)
    (hr₂ : nodalRadius hn hR hp hpn q m j ≤ r₂) :
    nodalKernel hn hR hp hpn q m j r₁ - nodalKernel hn hR hp hpn q m j r₂ =
      (radialWeight n (nodalRadius hn hR hp hpn q m j) *
        radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m)
          (nodalRadius hn hR hp hpn q m j) ^ 2)⁻¹ := by
  rw [nodalKernel_eq_left hn hR hp hpn q m j hr₁, nodalKernel_eq_right hn hR hp hpn q m j hr₂,
    sub_neg_eq_add, ← add_div, add_comm (nodalRightMass _ _ _ _ _ _ _),
    nodalLeftMass_add_nodalRightMass hn hR hp hpn q m j, one_div]

private lemma nodalDenom_pos {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    0 < radialWeight n (nodalRadius hn hR hp hpn q m j) *
      radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m)
        (nodalRadius hn hR hp hpn q m j) ^ 2 := by
  have hm : 1 ≤ m := by have := j.isLt; omega
  have hT := nodalRadius_mem_Ioo hn hR hp hpn q m j
  have hd : radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m)
      (nodalRadius hn hR hp hpn q m j) ≠ 0 :=
    radialEigDerivRep_ne_zero_of_eq_zero (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
      (radialEigFun_ne_zero hn hR hp hpn q m) (Ioo_subset_Ioc_self hT)
      ((radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q hm hT).mpr ⟨j, rfl⟩)
  exact mul_pos (radialWeight_pos hT.1) (sq_pos_of_ne_zero hd)

/-- Membership of `H_j(·; q) * E_m(·; q)²` in `L^{p†}_w(0, R)`. -/
theorem memLp_nodalGrad {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    MemLp (fun r ↦ nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2)
      (ENNReal.conjExponent p) (radialMeasure n R) := by
  let E := radialEigFun hn hR hp hpn q m
  let T_j := nodalRadius hn hR hp hpn q m j
  let denom := radialWeight n T_j * radialEigDerivRep n R (by omega) E T_j ^ 2
  have hdenom : 0 < denom := nodalDenom_pos hn hR hp hpn q m j
  have hsum := nodalLeftMass_add_nodalRightMass hn hR hp hpn q m j
  have hA_pos := nodalLeftMass_pos hn hR hp hpn q m j
  have hB_pos := nodalRightMass_pos hn hR hp hpn q m j
  have hH_bd : ∀ r, |nodalKernel hn hR hp hpn q m j r| ≤ denom⁻¹ := fun r ↦ by
    by_cases hr : r < T_j
    · rw [nodalKernel_eq_left hn hR hp hpn q m j hr, abs_of_pos (div_pos hB_pos hdenom),
        div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_pos.mpr hdenom).le (by linarith)
    · rw [nodalKernel_eq_right hn hR hp hpn q m j (not_lt.mp hr), abs_neg,
        abs_of_pos (div_pos hA_pos hdenom), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_pos.mpr hdenom).le (by linarith)
  have hsq : MemLp (fun r ↦ radialRep n R (by omega) E r ^ 2) (ENNReal.conjExponent p)
      (radialMeasure n R) :=
    (radialSqLp_memLp hn hR hp hpn E).ae_eq
      ((radialRep_ae_eq_radialValL (hn := by omega) E).symm.mono fun r hr ↦ by
        simp only [hr, sq])
  have hH_meas : Measurable (nodalKernel hn hR hp hpn q m j) := by
    change Measurable fun r ↦ nodalKernel hn hR hp hpn q m j r
    simp only [nodalKernel_def]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  exact (hsq.const_mul denom⁻¹).mono
    (hH_meas.aestronglyMeasurable.mul hsq.aestronglyMeasurable)
    (ae_of_all _ fun r ↦ by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hdenom)]
      exact mul_le_mul_of_nonneg_right (hH_bd r) (abs_nonneg _))

/-- Nodal gradient `H_j(·; q) * E_m(·; q)² ∈ L^{p†}_w(0, R)` representing the Fréchet derivative
`D_q T_{j,m}(q)`. -/
def nodalGradLp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) : Lp ℝ (ENNReal.conjExponent p) (radialMeasure n R) :=
  (memLp_nodalGrad hn hR hp hpn q m j).toLp _

/-- Definitional formula for `nodalGradLp`. -/
theorem nodalGradLp_def {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    nodalGradLp hn hR hp hpn q m j = (memLp_nodalGrad hn hR hp hpn q m j).toLp _ := by
  rw [nodalGradLp]

/-- Almost-everywhere evaluation of `nodalGradLp`:
`nodalGradLp q m j =ᵐ H_j(·; q) * E_m(·; q)²`. -/
theorem nodalGradLp_ae {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    (nodalGradLp hn hR hp hpn q m j : ℝ → ℝ) =ᵐ[radialMeasure n R]
      fun r ↦ nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 := by
  rw [nodalGradLp_def]
  exact (memLp_nodalGrad hn hR hp hpn q m j).coeFn_toLp

/-- Every nodal gradient `nodalGradLp q m j` is nonzero in `L^{p†}_w(0, R)`. -/
theorem nodalGradLp_ne_zero {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞)
    (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    nodalGradLp hn hR hp hpn q m j ≠ 0 := by
  intro h0
  have hae : (fun r ↦ nodalKernel hn hR hp hpn q m j r *
      radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2) =ᵐ[radialMeasure n R] 0 :=
    (nodalGradLp_ae hn hR hp hpn q m j).symm.trans (h0 ▸ Lp.coeFn_zero _ _ _)
  let T_j := nodalRadius hn hR hp hpn q m j
  let E := radialEigFun hn hR hp hpn q m
  let denom := radialWeight n T_j * radialEigDerivRep n R (by omega) E T_j ^ 2
  have hc_pos : 0 < nodalRightMass hn hR hp hpn q m j / denom :=
    div_pos (nodalRightMass_pos hn hR hp hpn q m j) (nodalDenom_pos hn hR hp hpn q m j)
  have hleft0 : nodalLeftMass hn hR hp hpn q m j = 0 := by
    rw [nodalLeftMass_def]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae] with r hr0 hrI
    rw [Pi.zero_apply] at hr0
    rw [nodalKernel_eq_left hn hR hp hpn q m j hrI.2] at hr0
    exact (mul_eq_zero.mp hr0).resolve_left hc_pos.ne'
  exact (nodalLeftMass_pos hn hR hp hpn q m j).ne' hleft0

/-- Continuous linear functional `h ↦ ∫₀ᴿ H_j(r; q) E_m(r; q)² h(r) w(r) dr` representing the
Fréchet derivative `D_q T_{j,m}(q)`. -/
def nodalRadiusDerivL {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) : Lp ℝ p (radialMeasure n R) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ r, nodalGradLp hn hR hp hpn q m j r * h r ∂(radialMeasure n R)
      map_add' := fun h₁ h₂ ↦ by
        have hi₁ : Integrable (fun r ↦ nodalGradLp hn hR hp hpn q m j r * h₁ r)
            (radialMeasure n R) :=
          (Lp.memLp (nodalGradLp hn hR hp hpn q m j)).integrable_mul (Lp.memLp h₁)
        have hi₂ : Integrable (fun r ↦ nodalGradLp hn hR hp hpn q m j r * h₂ r)
            (radialMeasure n R) :=
          (Lp.memLp (nodalGradLp hn hR hp hpn q m j)).integrable_mul (Lp.memLp h₂)
        rw [← MeasureTheory.integral_add hi₁ hi₂]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add h₁ h₂] with r hr
        simp only [Pi.add_apply] at hr ⊢; rw [hr]; ring
      map_smul' := fun c h ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c h] with r hr
        simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢; rw [hr]; ring }
    ‖nodalGradLp hn hR hp hpn q m j‖
    (fun h ↦ by
      have _ := fact_one_le_of_nat_div_two_lt hn hp hpn
      have _ : Fact (1 ≤ ENNReal.conjExponent p) :=
        ⟨ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p)⟩
      have h1 : eLpNorm (fun r ↦ nodalGradLp hn hR hp hpn q m j r * h r) 1
          (radialMeasure n R) ≤
          ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ *
            eLpNorm (nodalGradLp hn hR hp hpn q m j : ℝ → ℝ) (ENNReal.conjExponent p)
              (radialMeasure n R) *
            eLpNorm (h : ℝ → ℝ) p (radialMeasure n R) :=
        MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
          (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
      have h2 : ‖∫ r, nodalGradLp hn hR hp hpn q m j r * h r ∂(radialMeasure n R)‖ₑ ≤
          ‖nodalGradLp hn hR hp hpn q m j‖ₑ * ‖h‖ₑ := by
        calc ‖∫ r, nodalGradLp hn hR hp hpn q m j r * h r ∂(radialMeasure n R)‖ₑ
            ≤ ∫⁻ r, ‖nodalGradLp hn hR hp hpn q m j r * h r‖ₑ ∂(radialMeasure n R) :=
              eNorm_integral_le_lintegral_eNorm _
          _ ≤ eLpNorm (fun r ↦ nodalGradLp hn hR hp hpn q m j r * h r) 1
                (radialMeasure n R) := lintegral_eNorm_le_eLpNorm_one
          _ ≤ 1 * ‖nodalGradLp hn hR hp hpn q m j‖ₑ * ‖h‖ₑ := by
              refine h1.trans ?_
              rw [Lp.eNorm_def, Lp.eNorm_def]
              have hm : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by simp
              gcongr
          _ = ‖nodalGradLp hn hR hp hpn q m j‖ₑ * ‖h‖ₑ := by rw [one_mul]
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h2
      exact h2)

/-- Evaluation formula for `nodalRadiusDerivL`. -/
@[simp, grind =]
theorem nodalRadiusDerivL_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) (j : Fin (m - 1))
    (h : Lp ℝ p (radialMeasure n R)) :
    nodalRadiusDerivL hn hR hp hpn q m j h =
      ∫ r, nodalGradLp hn hR hp hpn q m j r * h r ∂(radialMeasure n R) := by
  rw [nodalRadiusDerivL, LinearMap.mkContinuous_apply]; rfl

/-- Integral equivalence between `nodalGradLp * h` and `nodalKernel * E² * h`. -/
theorem integral_nodalGradLp_mul_eq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) (h : Lp ℝ p (radialMeasure n R)) :
    ∫ r, nodalGradLp hn hR hp hpn q m j r * h r ∂(radialMeasure n R) =
      ∫ r, nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 * h r
          ∂(radialMeasure n R) :=
  MeasureTheory.integral_congr_ae ((nodalGradLp_ae hn hR hp hpn q m j).mono fun r hr ↦ by
    dsimp only; rw [hr])

/-- **Nodal Fréchet derivative formula**:
`D_q T_{j,m}(q)[h] = ∫₀ᴿ H_j(r; q) E_m(r; q)² h(r) w(r) dr`. -/
theorem fderiv_nodalRadius_apply {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) (j : Fin (m - 1))
    (h : Lp ℝ p (radialMeasure n R)) :
    fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q h =
      ∫ r, nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 * h r
          ∂(radialMeasure n R) := by
  let E := radialEigFun hn hR hp hpn q m
  let lam := radialEigval hn hR hp hpn q m
  let T_j := nodalRadius hn hR hp hpn q m j
  let z := fderiv ℝ (fun q' ↦ radialEigFun hn hR hp hpn q' m) q h
  let lam' := fderiv ℝ (fun q' ↦ radialEigval hn hR hp hpn q' m) q h
  let T' := fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q h
  have hT_mem : T_j ∈ Ioo 0 R := nodalRadius_mem_Ioo hn hR hp hpn q m j
  have hm : 1 ≤ m := by have := j.isLt; omega
  have hE_Tj : radialRep n R (by omega) E T_j = 0 :=
    (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q hm hT_mem).mpr ⟨j, rfl⟩
  -- Step 1: Differentiating `E_{q'}(T_j(q')) = 0` at `q`
  have hchain : radialRep n R (by omega) z T_j +
      radialEigDerivRep n R (by omega) E T_j * T' = 0 := by
    let F : Lp ℝ p (radialMeasure n R) × ℝ → ℝ := fun x ↦
      radialRep n R (by omega) (radialEigFun hn hR hp hpn x.1 m) x.2
    let γ : Lp ℝ p (radialMeasure n R) → Lp ℝ p (radialMeasure n R) × ℝ :=
      fun q' ↦ (q', nodalRadius hn hR hp hpn q' m j)
    have hγ : HasFDerivAt γ (ContinuousLinearMap.id ℝ (Lp ℝ p (radialMeasure n R)) |>.prod
        (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q)) q :=
      (hasFDerivAt_id q).prodMk
        (((contDiffAt_nodalRadius hn hR hp hpn m q j).differentiableAt one_ne_zero).hasFDerivAt)
    have hF := hasFDerivAt_radialRep_radialEigFun hn hR hp hpn m q hT_mem
    have hcomp := hF.comp q hγ
    have hzero : F ∘ γ = fun _ ↦ (0 : ℝ) := funext fun q' ↦
      (radialRep_radialEigFun_eq_zero_iff hn hR hp hpn q' hm
        (nodalRadius_mem_Ioo hn hR hp hpn q' m j)).mpr ⟨j, rfl⟩
    have h0 : fderiv ℝ (F ∘ γ) q = 0 := by rw [hzero]; simp
    have happly := ContinuousLinearMap.ext_iff.mp (hcomp.fderiv.symm.trans h0) h
    simpa [F, γ, radialEvalL_apply, z, T', E, T_j] using happly
  -- Step 2: Cutoff Wronskian identity on `(0, T_j)` between `E` and `z`
  have hu₁ : IsWeakRadialInhomSol hn hR hp hpn q 0 lam E :=
    (isWeakRadialEigenSol_def hn hR hp hpn q lam E).mp
      (isWeakRadialEigenSol_radialEigFun hn hR hp hpn q m)
  have hu₂ := isWeakRadialInhomSol_fderiv_radialEigFun hn hR hp hpn q m h
  let f₂ : ℝ → ℝ := fun r ↦ (lam' - h r) * radialRep n R (by omega) E r
  have hf₂_int : Integrable f₂ (radialMeasure n R) := by
    have ha : Integrable (fun r ↦ lam' * radialRep n R (by omega) E r) (radialMeasure n R) :=
      (((Lp.memLp (radialValL n R (by omega) E)).integrable one_le_two).const_mul lam').congr
        ((radialRep_ae_eq_radialValL (hn := by omega) E).symm.mono fun r hr ↦ by
          simp only [hr])
    have hb : Integrable (fun r ↦ h r * radialRep n R (by omega) E r) (radialMeasure n R) :=
      (integrable_mul_radialValL_of_lp hn hR hp hpn h E).congr
        ((radialRep_ae_eq_radialValL (hn := by omega) E).symm.mono fun r hr ↦ by
          dsimp only; rw [hr])
    exact (ha.sub hb).congr (ae_of_all _ fun r ↦ by simp only [Pi.sub_apply, f₂]; ring)
  have hf₁u₂ : Integrable (fun r ↦ (0 : ℝ → ℝ) r * radialValL n R (by omega) z r)
      (radialMeasure n R) :=
    (integrable_zero ℝ ℝ (radialMeasure n R)).congr (ae_of_all _ fun _ ↦ by simp)
  have hf₂u₁ : Integrable (fun r ↦ f₂ r * radialValL n R (by omega) E r)
      (radialMeasure n R) := by
    have ha : Integrable (fun r ↦ lam' * (radialRep n R (by omega) E r *
        radialValL n R (by omega) E r)) (radialMeasure n R) :=
      (((Lp.memLp (radialValL n R (by omega) E)).integrable_sq).const_mul lam').congr
        ((radialRep_ae_eq_radialValL (hn := by omega) E).symm.mono fun r hr ↦ by
          simp only [hr, sq])
    have hb : Integrable (fun r ↦ h r * (radialRep n R (by omega) E r *
        radialValL n R (by omega) E r)) (radialMeasure n R) :=
      (integrable_mul_radialValL_pair hn hR hp hpn h E E).congr
        ((radialRep_ae_eq_radialValL (hn := by omega) E).symm.mono fun r hr ↦ by
          dsimp only; rw [hr])
    exact (ha.sub hb).congr (ae_of_all _ fun r ↦ by simp only [Pi.sub_apply, f₂]; ring)
  have hwr := radial_wronskian_identity hu₁ hu₂ (integrable_zero ℝ ℝ _) hf₂_int hf₁u₂ hf₂u₁
    (Ioo_subset_Ioc_self hT_mem)
  rw [hE_Tj, zero_mul, zero_sub] at hwr
  have hwr_lhs : radialWeight n T_j *
      (-(radialInhomDerivRep n R (by omega) E T_j * radialRep n R (by omega) z T_j)) =
      radialWeight n T_j * radialEigDerivRep n R (by omega) E T_j ^ 2 * T' := by
    have hz_val : radialRep n R (by omega) z T_j =
        -(radialEigDerivRep n R (by omega) E T_j * T') := by linarith
    rw [hz_val, ← radialEigDerivRep_apply n R (by omega) E T_j]
    ring
  have hwr_rhs : ∫ r in Ioo 0 T_j,
      ((0 : ℝ → ℝ) r * radialRep n R (by omega) z r - f₂ r * radialRep n R (by omega) E r) *
        radialWeight n r =
      ∫ r in Ioo 0 T_j,
        (h r - lam') * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R) := by
    rw [setIntegral_radialMeasure_Ioo le_rfl hT_mem.2.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    dsimp only [f₂, Pi.zero_apply]; ring
  rw [hwr_lhs, hwr_rhs] at hwr
  -- Step 3: Combine with `λ' = ∫ h E² w` and `A_j + B_j = 1`
  have hhE_int : Integrable (fun r ↦ h r * radialRep n R (by omega) E r ^ 2)
      (radialMeasure n R) :=
    ((Lp.memLp h).integrable_mul (radialSqLp_memLp hn hR hp hpn E)).congr
      ((radialRep_ae_eq_radialValL (hn := by omega) E).symm.mono fun r hr ↦ by
        simp only [Pi.mul_apply, hr, sq])
  have hlam'_split : lam' =
      (∫ r in Ioo 0 T_j, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) +
        ∫ r in Ioo T_j R, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R) := by
    rw [show lam' = ∫ r, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R) from
      fderiv_radialEigval_apply hn hR hp hpn q m h]
    exact integral_split_at_node hT_mem hhE_int
  have hEsq_int : IntegrableOn (fun r ↦ radialRep n R (by omega) E r ^ 2) (Ioo 0 T_j)
      (radialMeasure n R) := (integrable_radialRep_sq (by omega) E).integrableOn
  have hsplit_left : ∫ r in Ioo 0 T_j,
      (h r - lam') * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R) =
      (∫ r in Ioo 0 T_j, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) -
        lam' * nodalLeftMass hn hR hp hpn q m j := by
    have heq : (fun r ↦ (h r - lam') * radialRep n R (by omega) E r ^ 2) =
        fun r ↦ h r * radialRep n R (by omega) E r ^ 2 -
          lam' * radialRep n R (by omega) E r ^ 2 := by ext r; ring
    rw [heq, MeasureTheory.integral_sub hhE_int.integrableOn (hEsq_int.const_mul lam'),
      MeasureTheory.integral_const_mul, nodalLeftMass_def]
  have hcomb : ∫ r in Ioo 0 T_j,
      (h r - lam') * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R) =
      nodalRightMass hn hR hp hpn q m j *
        (∫ r in Ioo 0 T_j, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) -
      nodalLeftMass hn hR hp hpn q m j *
        (∫ r in Ioo T_j R, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) := by
    have hAB := nodalLeftMass_add_nodalRightMass hn hR hp hpn q m j
    rw [hsplit_left, hlam'_split]
    linear_combination
      -((∫ r in Ioo 0 T_j, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) * hAB)
  let denom := radialWeight n T_j * radialEigDerivRep n R (by omega) E T_j ^ 2
  have hdenom : 0 < denom := nodalDenom_pos hn hR hp hpn q m j
  have hT'_eq : T' =
      (nodalRightMass hn hR hp hpn q m j / denom) *
        (∫ r in Ioo 0 T_j, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) -
      (nodalLeftMass hn hR hp hpn q m j / denom) *
        (∫ r in Ioo T_j R, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) := by
    have h1 : denom * T' = nodalRightMass hn hR hp hpn q m j *
        (∫ r in Ioo 0 T_j, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) -
      nodalLeftMass hn hR hp hpn q m j *
        (∫ r in Ioo T_j R, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) :=
      hwr.trans hcomb
    field_simp [hdenom.ne'] at h1 ⊢
    linarith
  have hker_int : Integrable (fun r ↦ nodalKernel hn hR hp hpn q m j r *
      radialRep n R (by omega) E r ^ 2 * h r) (radialMeasure n R) :=
    ((Lp.memLp (nodalGradLp hn hR hp hpn q m j)).integrable_mul (Lp.memLp h)).congr
      ((nodalGradLp_ae hn hR hp hpn q m j).mono fun r hr ↦ by
        simp only [Pi.mul_apply]; rw [hr])
  have hRHS_split := integral_split_at_node hT_mem hker_int
  have hleft_int : ∫ r in Ioo 0 T_j,
      nodalKernel hn hR hp hpn q m j r * radialRep n R (by omega) E r ^ 2 * h r
        ∂(radialMeasure n R) =
      (nodalRightMass hn hR hp hpn q m j / denom) *
        ∫ r in Ioo 0 T_j, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)
    rw [nodalKernel_eq_left hn hR hp hpn q m j hr.2]
    ring
  have hright_int : ∫ r in Ioo T_j R,
      nodalKernel hn hR hp hpn q m j r * radialRep n R (by omega) E r ^ 2 * h r
        ∂(radialMeasure n R) =
      -((nodalLeftMass hn hR hp hpn q m j / denom) *
        ∫ r in Ioo T_j R, h r * radialRep n R (by omega) E r ^ 2 ∂(radialMeasure n R)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
    refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)
    rw [nodalKernel_eq_right hn hR hp hpn q m j hr.1.le]
    ring
  change T' = _
  rw [hRHS_split, hleft_int, hright_int, ← sub_eq_add_neg]
  exact hT'_eq

/-- Fréchet derivative of `nodalRadius` expressed via the `L^{p†}_w` gradient `nodalGradLp`. -/
theorem fderiv_nodalRadius_eq_integral_nodalGradLp {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hn : 2 ≤ n) (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) (j : Fin (m - 1))
    (h : Lp ℝ p (radialMeasure n R)) :
    fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q h =
      ∫ r, nodalGradLp hn hR hp hpn q m j r * h r ∂(radialMeasure n R) := by
  rw [fderiv_nodalRadius_apply, integral_nodalGradLp_mul_eq]

/-- `HasFDerivAt` version of `thm:derivative` with explicit dual functional
`nodalRadiusDerivL`. -/
theorem hasFDerivAt_nodalRadius {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) (j : Fin (m - 1)) :
    HasFDerivAt (fun q' ↦ nodalRadius hn hR hp hpn q' m j)
      (nodalRadiusDerivL hn hR hp hpn q m j) q := by
  have hd : HasFDerivAt (fun q' ↦ nodalRadius hn hR hp hpn q' m j)
      (fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q) q :=
    ((contDiffAt_nodalRadius hn hR hp hpn m q j).differentiableAt one_ne_zero).hasFDerivAt
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  rw [nodalRadiusDerivL_apply, fderiv_nodalRadius_eq_integral_nodalGradLp]

/-- Orthogonality of `H_j(·; q) E_m(·; q)²` against constants:
`∫₀ᴿ H_j(r; q) E_m(r; q)² w(r) dr = 0`. -/
theorem integral_nodalKernel_mul_radialRep_sq {n : ℕ} {R : ℝ} {p : ℝ≥0∞} (hn : 2 ≤ n)
    (hR : 0 < R) (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal)
    (q : Lp ℝ p (radialMeasure n R)) (m : ℕ) (j : Fin (m - 1)) :
    ∫ r, nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2
        ∂(radialMeasure n R) = 0 := by
  let _ : Fact (1 ≤ p) := fact_one_le_of_nat_div_two_lt hn hp hpn
  have h1 : Integrable (fun r ↦ nodalKernel hn hR hp hpn q m j r *
      radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2)
      (radialMeasure n R) :=
    (memLp_nodalGrad hn hR hp hpn q m j).integrable
      (ENNReal.HolderConjugate.one_le (p := ENNReal.conjExponent p) (q := p))
  let T_j := nodalRadius hn hR hp hpn q m j
  let denom := radialWeight n T_j *
    radialEigDerivRep n R (by omega) (radialEigFun hn hR hp hpn q m) T_j ^ 2
  rw [integral_split_at_node (nodalRadius_mem_Ioo hn hR hp hpn q m j) h1]
  have hleft : ∫ r in Ioo 0 T_j,
      nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2
        ∂(radialMeasure n R) =
      (nodalRightMass hn hR hp hpn q m j / denom) * nodalLeftMass hn hR hp hpn q m j := by
    rw [nodalLeftMass_def, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)
    rw [nodalKernel_eq_left hn hR hp hpn q m j hr.2]
  have hright : ∫ r in Ioo T_j R,
      nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2
        ∂(radialMeasure n R) =
      -((nodalLeftMass hn hR hp hpn q m j / denom) * nodalRightMass hn hR hp hpn q m j) := by
    rw [nodalRightMass_def, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
    refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)
    rw [nodalKernel_eq_right hn hR hp hpn q m j hr.1.le]; ring
  rw [hleft, hright]
  ring

/-- **Infinitesimal translation invariance**:
`∫₀ᴿ H_j(r; q) E_m(r; q)² w(r) dr = 0` and `D_q T_{j,m}(q)[1] = 0`. -/
theorem cor_translation_diff {n : ℕ} {R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hn : 2 ≤ n) (hR : 0 < R)
    (hp : p ≠ ∞) (hpn : (n : ℝ) / 2 < p.toReal) (q : Lp ℝ p (radialMeasure n R)) (m : ℕ)
    (j : Fin (m - 1)) :
    ∫ r, nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2
        ∂(radialMeasure n R) = 0 ∧
      fderiv ℝ (fun q' ↦ nodalRadius hn hR hp hpn q' m j) q (Lp.const p (radialMeasure n R) 1) =
        0 := by
  refine ⟨integral_nodalKernel_mul_radialRep_sq hn hR hp hpn q m j, ?_⟩
  rw [fderiv_nodalRadius_apply]
  have hae : (fun r ↦ nodalKernel hn hR hp hpn q m j r *
      radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 *
        (Lp.const p (radialMeasure n R) (1 : ℝ) : ℝ → ℝ) r) =ᵐ[radialMeasure n R]
      fun r ↦ nodalKernel hn hR hp hpn q m j r *
        radialRep n R (by omega) (radialEigFun hn hR hp hpn q m) r ^ 2 := by
    filter_upwards [Lp.coeFn_const p (radialMeasure n R) (1 : ℝ)] with r hr
    rw [hr, Function.const_apply, mul_one]
  rw [MeasureTheory.integral_congr_ae hae]
  exact integral_nodalKernel_mul_radialRep_sq hn hR hp hpn q m j

end Papers.arxiv_2609_16481

end
