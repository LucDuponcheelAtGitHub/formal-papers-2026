module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adarsh Ganeshram, Valentin Duruisseaux, and
Anima Anandkumar, "Self-Similar Singularity of the Euler Equations on R^3",
arXiv:2609.10867 (v2), https://arxiv.org/abs/2609.10867v2. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_10867.AxisymmetricScaling
public import Papers.arxiv_2609_10867.WeightedEnergy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Perturbation Linearization, Scale-Consistent Operators, and Modulation Equations

Linearization of the dynamically rescaled axisymmetric Euler equations around an approximate steady
blowup profile, axial profile recentering to the meridional stagnation point, raw and recentered
PDE residuals, exact linear-nonlinear-residual perturbation evolution for swirl and vorticity,
spatial differentiation to the scale-consistent perturbation system
$(\delta\omega, \partial_r\delta u, \partial_z\delta u)$, origin modulation equations for
$\delta C$ and $\delta c_u$, and the closed linearized operator $\mathcal{L}_\nabla$ from
`arXiv:2609.10867v2`.

## Main declarations

* `refTransportR`, `refTransportZ`, `recenterProfile`, `refTransport_recenterProfile_zero_zero_iff`,
  `rawResidualU`, `rawResidualVort`, `residualAmpOffset`, `recenteredResidualU`,
  `recenteredResidualVort`, `residualR`, `residualZ`, `residualVec`,
  `recenteredResidualU_zero_zero`
* `linearizedUOp`, `nonlinearURem`, `linearizedVortOp`, `nonlinearVortRem`,
  `perturbation_u_evol_iff`, `perturbation_vort_evol_iff`, `perturbation_elliptic_iff`
* `linearizedROp`, `linearizedZOp`, `nonlinearRRem`, `nonlinearZRem`, `linearizedVec`,
  `nonlinearVec`, `partialRho_linearizedUOp_eq_linearizedROp`,
  `partialZ_linearizedUOp_eq_linearizedZOp`, `partialRho_nonlinearURem_eq_nonlinearRRem`,
  `partialZ_nonlinearURem_eq_nonlinearZRem`, `perturbation_partialRho_u_evol`,
  `perturbation_partialZ_u_evol`, `scaleConsistentVec_evol`
* `modulationDeltaC`, `modulationDeltaCu`, `eq_neg_two_mul_of_convectionVaried_stagnation`,
  `eq_modulationDeltaC_of_stagnation`, `eq_modulationDeltaCu_of_origin_normalization`,
  `closedLinearizedVec`, `exists_smooth_nonzero_linearization_modulation_witness`

## Source correspondence

* Source preprint: `arXiv:2609.10867v2` (`main_short_version.tex` Section 3.2;
  `main_supplemental.tex` Sections 3.1, 3.2, 3.6, 5.3, and Section 11).
* `\eqref{eq:numerical-transport-intro-add}`–`\eqref{eq:recentered-stagnation-intro-add}`,
  `\eqref{eq:shift-root-appx-add}`–`\eqref{eq:recentered-stagnation-appx-add}`,
  `\eqref{eq:steady_dynamic_u}`, `\eqref{eq:steady_dynamic_w}`,
  `\eqref{eq:residual_phase_offsets_intro}`, `\eqref{eq:ns-Ru-raw}`–`\eqref{eq:ns-Rrz}`,
  `\eqref{eq:euler-recentered-residual-origin-zero}` — `refTransportR`, `refTransportZ`,
  `recenterProfile`, `refTransport_recenterProfile_zero_zero_iff`, `rawResidualU`,
  `rawResidualVort`, `residualAmpOffset`, `recenteredResidualU`, `recenteredResidualVort`,
  `residualR`, `residualZ`, `residualVec`, `recenteredResidualU_zero_zero`.
* `\eqref{eq:linearized_system_intro}`, `\eqref{eq:Lu_Euler_definition}`,
  `\eqref{eq:Lw_Euler_definition}`, `\eqref{eq:Nu_Euler_definition}`,
  `\eqref{eq:Nw_Euler_definition}`, `\eqref{eq:elliptic_linearized_relation_appx}` —
  `linearizedUOp`, `nonlinearURem`, `linearizedVortOp`, `nonlinearVortRem`,
  `perturbation_u_evol_iff`, `perturbation_vort_evol_iff`, `perturbation_elliptic_iff`.
* `\eqref{eq: differentiated linearized}`, `\eqref{eq:Lr_Euler}`–`\eqref{eq:Nz_Euler}`,
  `\eqref{eq:ns-component-eqns}` — `linearizedROp`, `linearizedZOp`, `nonlinearRRem`,
  `nonlinearZRem`, `linearizedVec`, `nonlinearVec`, `partialRho_linearizedUOp_eq_linearizedROp`,
  `partialZ_linearizedUOp_eq_linearizedZOp`, `partialRho_nonlinearURem_eq_nonlinearRRem`,
  `partialZ_nonlinearURem_eq_nonlinearZRem`, `perturbation_partialRho_u_evol`,
  `perturbation_partialZ_u_evol`, `scaleConsistentVec_evol`.
* `\eqref{eq:ns_deltaC_deltacu}`, `\eqref{eq:closed-linearized-deltav}`,
  `\eqref{eq:convection-varied-perturbation-normalization}`,
  `\eqref{eq:euler_deltaC_explicit_formula_appx}`,
  `\eqref{eq:euler_deltacu_explicit_formula_appx}` — `modulationDeltaC`, `modulationDeltaCu`,
  `eq_neg_two_mul_of_convectionVaried_stagnation`, `eq_modulationDeltaC_of_stagnation`,
  `eq_modulationDeltaCu_of_origin_normalization`, `closedLinearizedVec`,
  `linearizedVec_eq_closedLinearizedVec_of_modulation`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_10867
open Filter Set TauCeti.PDE
open scoped ContDiff Topology

private lemma partialRho_smul (c : ℝ) (f : ℝ × ℝ → ℝ) : partialRho (c • f) = c • partialRho f :=
  funext fun _ ↦ deriv_const_mul_field c
private lemma partialZ_smul (c : ℝ) (f : ℝ × ℝ → ℝ) : partialZ (c • f) = c • partialZ f :=
  funext fun _ ↦ deriv_const_mul_field c

/-! ### 1. Reference transport, axial profile recentering, and raw / recentered PDE residuals -/

/-- Radial reference transport coefficient $G_r(r, z) = \lambda r + \bar u^r(r, z)$. -/
def refTransportR (lam : ℝ) (ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := lam * q.1 + meridianVelR ψBar q
/-- Axial reference transport coefficient $G_z(r, z) = \lambda z + \bar C + \bar u^z(r, z)$. -/
def refTransportZ (lam CBar : ℝ) (ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  lam * q.2 + CBar + meridianVelZ ψBar q
/-- Axial recentering $\bar f(r, z) = f(r, z + z_{\mathrm{shift}})$ of a meridional profile. -/
def recenterProfile (zShift : ℝ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := f (q.1, q.2 + zShift)

section RecenterAPI
variable (lam CBar zShift : ℝ) (ψBar f ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (z : ℝ)
theorem refTransportR_def : refTransportR lam ψBar = fun q ↦ lam * q.1 + meridianVelR ψBar q := rfl
theorem refTransportZ_def :
    refTransportZ lam CBar ψBar = fun q ↦ lam * q.2 + CBar + meridianVelZ ψBar q := rfl
@[simp, grind =] theorem refTransportR_apply :
    refTransportR lam ψBar q = lam * q.1 + meridianVelR ψBar q := rfl
@[simp, grind =] theorem refTransportZ_apply :
    refTransportZ lam CBar ψBar q = lam * q.2 + CBar + meridianVelZ ψBar q := rfl
/-- On the symmetry axis $r = 0$, the radial reference transport $G_r(0, z)$ vanishes. -/
theorem refTransportR_zero_left : refTransportR lam ψBar (0, z) = 0 := by simp
/-- At the origin $(0, 0)$, $G_z(0, 0) = \bar C + 2\bar\psi(0, 0)$. -/
theorem refTransportZ_zero_zero :
    refTransportZ lam CBar ψBar (0, 0) = CBar + 2 * ψBar (0, 0) := by simp
theorem recenterProfile_def : recenterProfile zShift f = fun q ↦ f (q.1, q.2 + zShift) := rfl
@[simp, grind =] theorem recenterProfile_apply :
    recenterProfile zShift f q = f (q.1, q.2 + zShift) := rfl
/-- Radial partial differentiation commutes with `recenterProfile`. -/
theorem partialRho_recenterProfile :
    partialRho (recenterProfile zShift f) q = partialRho f (q.1, q.2 + zShift) := by
  rw [partialRho_def, partialRho_def]; rfl
/-- Axial partial differentiation commutes with `recenterProfile`. -/
theorem partialZ_recenterProfile :
    partialZ (recenterProfile zShift f) q = partialZ f (q.1, q.2 + zShift) := by
  rw [partialZ_def, partialZ_def]
  simpa [sub_neg_eq_add] using deriv_comp_sub_const (fun z ↦ f (q.1, z)) (-zShift) q.2
/-- Iterated meridional derivatives `bivDeriv` commute with `recenterProfile`. -/
theorem bivDeriv_recenterProfile (qr qz : ℕ) :
    bivDeriv qr qz (recenterProfile zShift f) q = bivDeriv qr qz f (q.1, q.2 + zShift) := by
  have hz : ∀ n, bivDeriv 0 n (recenterProfile zShift f) =
      recenterProfile zShift (bivDeriv 0 n f) := fun n ↦ Nat.rec rfl (fun _ ih ↦ by
    rw [bivDeriv_zero_succ, ih, bivDeriv_zero_succ]; exact funext (partialZ_recenterProfile _ _)) n
  have hrz : ∀ m, bivDeriv m qz (recenterProfile zShift f) =
      recenterProfile zShift (bivDeriv m qz f) := fun m ↦ Nat.rec (hz qz) (fun _ ih ↦ by
    rw [bivDeriv_succ_left, ih, bivDeriv_succ_left]
    exact funext (partialRho_recenterProfile _ _)) m
  rw [hrz qr, recenterProfile_apply]
/-- Radial meridian velocity `meridianVelR` commutes with `recenterProfile`. -/
theorem meridianVelR_recenterProfile :
    meridianVelR (recenterProfile zShift ψ) q = meridianVelR ψ (q.1, q.2 + zShift) := by
  simp only [meridianVelR_apply, partialZ_recenterProfile]
/-- Axial meridian velocity `meridianVelZ` commutes with `recenterProfile`. -/
theorem meridianVelZ_recenterProfile :
    meridianVelZ (recenterProfile zShift ψ) q = meridianVelZ ψ (q.1, q.2 + zShift) := by
  simp only [meridianVelZ_apply, recenterProfile_apply, partialRho_recenterProfile]
/-- Axis-regular elliptic operator `axisymElliptic` commutes with `recenterProfile`. -/
theorem axisymElliptic_recenterProfile :
    axisymElliptic (recenterProfile zShift ψ) q = axisymElliptic ψ (q.1, q.2 + zShift) := by
  have hr : partialRho (recenterProfile zShift ψ) = recenterProfile zShift (partialRho ψ) :=
    funext (partialRho_recenterProfile zShift ψ)
  have hz : partialZ (recenterProfile zShift ψ) = recenterProfile zShift (partialZ ψ) :=
    funext (partialZ_recenterProfile zShift ψ)
  by_cases hq : q.1 = 0
  · simp only [axisymElliptic_def, hq, ↓reduceIte, hr, hz, partialRho_recenterProfile,
      partialZ_recenterProfile]
  · simp only [axisymElliptic_of_ne_zero hq,
      axisymElliptic_of_ne_zero (show (q.1, q.2 + zShift).1 ≠ 0 from hq),
      axisymEllipticOffAxis_apply, hr, hz, partialRho_recenterProfile,
      partialZ_recenterProfile]
end RecenterAPI

/-- **Stagnation root equivalence**: when $\bar C = C_{\mathrm{num}} + \lambda z_{\mathrm{shift}}$,
recentered transport vanishes at $(0, 0)$ iff
$C_{\mathrm{num}} + \lambda z_{\mathrm{shift}} + 2\psi_{\mathrm{num}}(0, z_{\mathrm{shift}}) =
0$. -/
theorem refTransport_recenterProfile_zero_zero_iff {lam C_num CBar zShift : ℝ}
    {ψ_num : ℝ × ℝ → ℝ} (hCBar : CBar = C_num + lam * zShift) :
    (refTransportR lam (recenterProfile zShift ψ_num) (0, 0) = 0 ∧
      refTransportZ lam CBar (recenterProfile zShift ψ_num) (0, 0) = 0) ↔
      C_num + lam * zShift + 2 * ψ_num (0, zShift) = 0 := by
  rw [refTransportR_zero_left, refTransportZ_zero_zero, recenterProfile_apply, zero_add, hCBar]
  exact ⟨fun ⟨_, hz⟩ ↦ by linarith, fun h ↦ ⟨rfl, by linarith⟩⟩
/-- **Recentered origin stagnation** from $C_{\mathrm{num}} + \lambda z_{\mathrm{shift}} +
2\psi_{\mathrm{num}}(0, z_{\mathrm{shift}}) = 0$ and
$\bar C = C_{\mathrm{num}} + \lambda z_{\mathrm{shift}}$. -/
theorem refTransport_recenterProfile_zero_zero {lam C_num CBar zShift : ℝ} {ψ_num : ℝ × ℝ → ℝ}
    (hroot : C_num + lam * zShift + 2 * ψ_num (0, zShift) = 0)
    (hCBar : CBar = C_num + lam * zShift) :
    refTransportR lam (recenterProfile zShift ψ_num) (0, 0) = 0 ∧
      refTransportZ lam CBar (recenterProfile zShift ψ_num) (0, 0) = 0 :=
  (refTransport_recenterProfile_zero_zero_iff hCBar).mpr hroot

/-- Raw steady swirl residual $\mathcal{R}_u^{\mathrm{raw}} = -G_r \partial_r \bar u
- G_z \partial_z \bar u + 2\bar u\,\partial_z\bar\psi + \bar c_u\,\bar u$. -/
def rawResidualU (lam CBar cuBar : ℝ) (uBar ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -refTransportR lam ψBar q * partialRho uBar q - refTransportZ lam CBar ψBar q * partialZ uBar q +
    2 * uBar q * partialZ ψBar q + cuBar * uBar q
/-- Raw steady vorticity residual $\mathcal{R}_\omega^{\mathrm{raw}} = -G_r \partial_r \bar\omega
- G_z \partial_z \bar\omega + 2\bar u\,\partial_z\bar u + (\bar c_u - \lambda)\,\bar\omega$. -/
def rawResidualVort (lam CBar cuBar : ℝ) (uBar ωBar ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -refTransportR lam ψBar q * partialRho ωBar q - refTransportZ lam CBar ψBar q * partialZ ωBar q +
    2 * uBar q * partialZ uBar q + (cuBar - lam) * ωBar q
/-- Residual amplitude offset $c_{u,\mathrm{res}} = -\mathcal{R}_u^{\mathrm{raw}}(0, 0) /
\bar u(0, 0)$. -/
def residualAmpOffset (lam CBar cuBar : ℝ) (uBar ψBar : ℝ × ℝ → ℝ) : ℝ :=
  -rawResidualU lam CBar cuBar uBar ψBar (0, 0) / uBar (0, 0)
/-- Recentered swirl PDE residual $\mathcal{R}_u = \mathcal{R}_u^{\mathrm{raw}} +
c_{u,\mathrm{res}}\,\bar u$. -/
def recenteredResidualU (lam CBar cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  rawResidualU lam CBar cuBar uBar ψBar q + cuRes * uBar q
/-- Recentered vorticity PDE residual $\mathcal{R}_\omega = \mathcal{R}_\omega^{\mathrm{raw}} +
c_{u,\mathrm{res}}\,\bar\omega$. -/
def recenteredResidualVort (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ := rawResidualVort lam CBar cuBar uBar ωBar ψBar q + cuRes * ωBar q
/-- Radial derivative $\mathcal{R}_r = \partial_r \mathcal{R}_u$ of `recenteredResidualU`. -/
def residualR (lam CBar cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialRho (recenteredResidualU lam CBar cuBar cuRes uBar ψBar) q
/-- Axial derivative $\mathcal{R}_z = \partial_z \mathcal{R}_u$ of `recenteredResidualU`. -/
def residualZ (lam CBar cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialZ (recenteredResidualU lam CBar cuBar cuRes uBar ψBar) q
/-- Three-component residual vector $(\mathcal{R}_\omega, \mathcal{R}_r, \mathcal{R}_z)$. -/
def residualVec (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar : ℝ × ℝ → ℝ) : Fin 3 → (ℝ × ℝ → ℝ) :=
  ![recenteredResidualVort lam CBar cuBar cuRes uBar ωBar ψBar,
    residualR lam CBar cuBar cuRes uBar ψBar, residualZ lam CBar cuBar cuRes uBar ψBar]

section ResidualAPI
variable (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar : ℝ × ℝ → ℝ) (q : ℝ × ℝ)
theorem rawResidualU_def : rawResidualU lam CBar cuBar uBar ψBar = fun q ↦
    -refTransportR lam ψBar q * partialRho uBar q -
      refTransportZ lam CBar ψBar q * partialZ uBar q +
      2 * uBar q * partialZ ψBar q + cuBar * uBar q := rfl
theorem rawResidualVort_def : rawResidualVort lam CBar cuBar uBar ωBar ψBar = fun q ↦
    -refTransportR lam ψBar q * partialRho ωBar q -
      refTransportZ lam CBar ψBar q * partialZ ωBar q +
      2 * uBar q * partialZ uBar q + (cuBar - lam) * ωBar q := rfl
@[simp, grind =] theorem rawResidualU_apply : rawResidualU lam CBar cuBar uBar ψBar q =
    -refTransportR lam ψBar q * partialRho uBar q -
      refTransportZ lam CBar ψBar q * partialZ uBar q +
      2 * uBar q * partialZ ψBar q + cuBar * uBar q := rfl
@[simp, grind =] theorem rawResidualVort_apply : rawResidualVort lam CBar cuBar uBar ωBar ψBar q =
    -refTransportR lam ψBar q * partialRho ωBar q -
      refTransportZ lam CBar ψBar q * partialZ ωBar q +
      2 * uBar q * partialZ uBar q + (cuBar - lam) * ωBar q := rfl
/-- `rawResidualU` vanishes at $q$ iff $(\bar u, \bar\psi)$ solves the steady $u$-equation at
$q$. -/
theorem rawResidualU_eq_zero_iff : rawResidualU lam CBar cuBar uBar ψBar q = 0 ↔
    refTransportR lam ψBar q * partialRho uBar q +
      refTransportZ lam CBar ψBar q * partialZ uBar q =
      2 * uBar q * partialZ ψBar q + cuBar * uBar q := by
  rw [rawResidualU_apply]; constructor <;> intro h <;> linarith
/-- `rawResidualVort` vanishes at $q$ iff $(\bar u, \bar\omega, \bar\psi)$ solves the steady
$\omega$-equation at $q$ with $\bar c_\omega = \bar c_u - \lambda$. -/
theorem rawResidualVort_eq_zero_iff : rawResidualVort lam CBar cuBar uBar ωBar ψBar q = 0 ↔
    refTransportR lam ψBar q * partialRho ωBar q + refTransportZ lam CBar ψBar q * partialZ ωBar q =
      2 * uBar q * partialZ uBar q + (cuBar - lam) * ωBar q := by
  rw [rawResidualVort_apply]; constructor <;> intro h <;> linarith
theorem residualAmpOffset_def : residualAmpOffset lam CBar cuBar uBar ψBar =
    -rawResidualU lam CBar cuBar uBar ψBar (0, 0) / uBar (0, 0) := rfl
theorem recenteredResidualU_def : recenteredResidualU lam CBar cuBar cuRes uBar ψBar =
    fun q ↦ rawResidualU lam CBar cuBar uBar ψBar q + cuRes * uBar q := rfl
theorem recenteredResidualVort_def : recenteredResidualVort lam CBar cuBar cuRes uBar ωBar ψBar =
    fun q ↦ rawResidualVort lam CBar cuBar uBar ωBar ψBar q + cuRes * ωBar q := rfl
theorem residualR_def : residualR lam CBar cuBar cuRes uBar ψBar =
    partialRho (recenteredResidualU lam CBar cuBar cuRes uBar ψBar) := rfl
theorem residualZ_def : residualZ lam CBar cuBar cuRes uBar ψBar =
    partialZ (recenteredResidualU lam CBar cuBar cuRes uBar ψBar) := rfl
theorem residualVec_def : residualVec lam CBar cuBar cuRes uBar ωBar ψBar =
    ![recenteredResidualVort lam CBar cuBar cuRes uBar ωBar ψBar,
      residualR lam CBar cuBar cuRes uBar ψBar, residualZ lam CBar cuBar cuRes uBar ψBar] := rfl
@[simp, grind =] theorem recenteredResidualU_apply :
    recenteredResidualU lam CBar cuBar cuRes uBar ψBar q =
      rawResidualU lam CBar cuBar uBar ψBar q + cuRes * uBar q := rfl
@[simp, grind =] theorem recenteredResidualVort_apply :
    recenteredResidualVort lam CBar cuBar cuRes uBar ωBar ψBar q =
      rawResidualVort lam CBar cuBar uBar ωBar ψBar q + cuRes * ωBar q := rfl
@[simp, grind =] theorem residualR_apply : residualR lam CBar cuBar cuRes uBar ψBar q =
    partialRho (recenteredResidualU lam CBar cuBar cuRes uBar ψBar) q := rfl
@[simp, grind =] theorem residualZ_apply : residualZ lam CBar cuBar cuRes uBar ψBar q =
    partialZ (recenteredResidualU lam CBar cuBar cuRes uBar ψBar) q := rfl
@[simp, grind =] theorem residualVec_zero : residualVec lam CBar cuBar cuRes uBar ωBar ψBar 0 =
    recenteredResidualVort lam CBar cuBar cuRes uBar ωBar ψBar := rfl
@[simp, grind =] theorem residualVec_one : residualVec lam CBar cuBar cuRes uBar ωBar ψBar 1 =
    residualR lam CBar cuBar cuRes uBar ψBar := rfl
@[simp, grind =] theorem residualVec_two : residualVec lam CBar cuBar cuRes uBar ωBar ψBar 2 =
    residualZ lam CBar cuBar cuRes uBar ψBar := rfl
end ResidualAPI

/-- **Origin vanishing of `recenteredResidualU`** for $\bar u(0, 0) \neq 0$ at
$c_{u,\mathrm{res}} = \mathrm{residualAmpOffset}\;\lambda\;\bar C\;\bar c_u\;\bar u\;\bar\psi$. -/
theorem recenteredResidualU_zero_zero {lam CBar cuBar : ℝ} {uBar ψBar : ℝ × ℝ → ℝ}
    (hu0 : uBar (0, 0) ≠ 0) :
    recenteredResidualU lam CBar cuBar (residualAmpOffset lam CBar cuBar uBar ψBar)
      uBar ψBar (0, 0) = 0 := by
  rw [recenteredResidualU_apply, residualAmpOffset_def]; field_simp [hu0]; ring

private lemma recenteredResidualU_zero_zero_of_stagnation {lam CBar cuBar cuRes : ℝ}
    {uBar ψBar : ℝ × ℝ → ℝ} (hstag : CBar + 2 * ψBar (0, 0) = 0) :
    recenteredResidualU lam CBar cuBar cuRes uBar ψBar (0, 0) =
      (2 * partialZ ψBar (0, 0) + cuBar + cuRes) * uBar (0, 0) := by
  rw [recenteredResidualU_apply, rawResidualU_apply, refTransportR_zero_left,
    refTransportZ_zero_zero, hstag]; ring

/-! ### 2. Linearized operators $\mathcal{L}_u, \mathcal{L}_\omega$, nonlinear remainders
$\mathcal{N}_u, \mathcal{N}_\omega$, and perturbation evolution -/

/-- Linearized swirl operator $\mathcal{L}_u(\delta)$ around $(\bar u, \bar\psi)$. -/
def linearizedUOp (lam CBar cuBar cuRes : ℝ) (uBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (q : ℝ × ℝ) : ℝ :=
  (2 * partialZ ψBar q + cuBar + cuRes) * δu q - refTransportR lam ψBar q * partialRho δu q -
    refTransportZ lam CBar ψBar q * partialZ δu q +
    (2 * uBar q + q.1 * partialRho uBar q) * partialZ δψ q -
    (q.1 * partialZ uBar q) * partialRho δψ q - (2 * partialZ uBar q) * δψ q -
    partialZ uBar q * δC + uBar q * δcu
/-- Quadratic nonlinear swirl remainder $\mathcal{N}_u(\delta)$. -/
def nonlinearURem (δu δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 * partialZ δψ q * partialRho δu q -
    (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialZ δu q +
    2 * δu q * partialZ δψ q + δcu * δu q
/-- Linearized vorticity operator $\mathcal{L}_\omega(\delta)$ around
$(\bar u, \bar\omega, \bar\psi)$. -/
def linearizedVortOp (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (q : ℝ × ℝ) : ℝ :=
  (cuBar + cuRes - lam) * δω q - refTransportR lam ψBar q * partialRho δω q -
    refTransportZ lam CBar ψBar q * partialZ δω q + 2 * partialZ uBar q * δu q +
    2 * uBar q * partialZ δu q - 2 * partialZ ωBar q * δψ q +
    q.1 * partialRho ωBar q * partialZ δψ q - q.1 * partialZ ωBar q * partialRho δψ q -
    partialZ ωBar q * δC + ωBar q * δcu
/-- Quadratic nonlinear vorticity remainder $\mathcal{N}_\omega(\delta)$. -/
def nonlinearVortRem (δu δω δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ) (q : ℝ × ℝ) : ℝ :=
  -meridianVelR δψ q * partialRho δω q - (δC + meridianVelZ δψ q) * partialZ δω q +
    2 * δu q * partialZ δu q + δcu * δω q

section LowOrderAPI
variable (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ)
  (q : ℝ × ℝ)
theorem linearizedUOp_def : linearizedUOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu = fun q ↦
    (2 * partialZ ψBar q + cuBar + cuRes) * δu q - refTransportR lam ψBar q * partialRho δu q -
      refTransportZ lam CBar ψBar q * partialZ δu q +
      (2 * uBar q + q.1 * partialRho uBar q) * partialZ δψ q -
      (q.1 * partialZ uBar q) * partialRho δψ q - (2 * partialZ uBar q) * δψ q -
      partialZ uBar q * δC + uBar q * δcu := rfl
theorem nonlinearURem_def : nonlinearURem δu δψ δC δcu = fun q ↦
    q.1 * partialZ δψ q * partialRho δu q -
      (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialZ δu q +
      2 * δu q * partialZ δψ q + δcu * δu q := rfl
theorem linearizedVortOp_def :
    linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu = fun q ↦
      (cuBar + cuRes - lam) * δω q - refTransportR lam ψBar q * partialRho δω q -
        refTransportZ lam CBar ψBar q * partialZ δω q + 2 * partialZ uBar q * δu q +
        2 * uBar q * partialZ δu q - 2 * partialZ ωBar q * δψ q +
        q.1 * partialRho ωBar q * partialZ δψ q - q.1 * partialZ ωBar q * partialRho δψ q -
        partialZ ωBar q * δC + ωBar q * δcu := rfl
theorem nonlinearVortRem_def : nonlinearVortRem δu δω δψ δC δcu = fun q ↦
    -meridianVelR δψ q * partialRho δω q - (δC + meridianVelZ δψ q) * partialZ δω q +
      2 * δu q * partialZ δu q + δcu * δω q := rfl
@[simp, grind =] theorem linearizedUOp_apply :
    linearizedUOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q =
      (2 * partialZ ψBar q + cuBar + cuRes) * δu q - refTransportR lam ψBar q * partialRho δu q -
        refTransportZ lam CBar ψBar q * partialZ δu q +
        (2 * uBar q + q.1 * partialRho uBar q) * partialZ δψ q -
        (q.1 * partialZ uBar q) * partialRho δψ q - (2 * partialZ uBar q) * δψ q -
        partialZ uBar q * δC + uBar q * δcu := rfl
@[simp, grind =] theorem nonlinearURem_apply : nonlinearURem δu δψ δC δcu q =
    q.1 * partialZ δψ q * partialRho δu q -
      (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialZ δu q +
      2 * δu q * partialZ δψ q + δcu * δu q := rfl
@[simp, grind =] theorem linearizedVortOp_apply :
    linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu q =
      (cuBar + cuRes - lam) * δω q - refTransportR lam ψBar q * partialRho δω q -
        refTransportZ lam CBar ψBar q * partialZ δω q + 2 * partialZ uBar q * δu q +
        2 * uBar q * partialZ δu q - 2 * partialZ ωBar q * δψ q +
        q.1 * partialRho ωBar q * partialZ δψ q - q.1 * partialZ ωBar q * partialRho δψ q -
        partialZ ωBar q * δC + ωBar q * δcu := rfl
@[simp, grind =] theorem nonlinearVortRem_apply : nonlinearVortRem δu δω δψ δC δcu q =
    -meridianVelR δψ q * partialRho δω q - (δC + meridianVelZ δψ q) * partialZ δω q +
      2 * δu q * partialZ δu q + δcu * δω q := rfl
/-- Vanishing of `linearizedUOp` at zero perturbation. -/
@[grind =] theorem linearizedUOp_zero :
    linearizedUOp lam CBar cuBar cuRes uBar ψBar 0 0 0 0 q = 0 := by
  simp [partialRho_def, partialZ_def]
/-- Vanishing of `linearizedVortOp` at zero perturbation. -/
@[grind =] theorem linearizedVortOp_zero :
    linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar 0 0 0 0 0 q = 0 := by
  simp [partialRho_def, partialZ_def]
/-- Vanishing of `nonlinearURem` at zero perturbation. -/
@[grind =] theorem nonlinearURem_zero : nonlinearURem 0 0 0 0 q = 0 := by
  simp [partialRho_def, partialZ_def]
/-- Vanishing of `nonlinearVortRem` at zero perturbation. -/
@[grind =] theorem nonlinearVortRem_zero : nonlinearVortRem 0 0 0 0 0 q = 0 := by
  simp [partialRho_def, partialZ_def]
/-- Scalar homogeneity of `linearizedUOp` in $(\delta u, \delta\psi, \delta C, \delta c_u)$. -/
theorem linearizedUOp_smul (c : ℝ) :
    linearizedUOp lam CBar cuBar cuRes uBar ψBar (c • δu) (c • δψ) (c * δC) (c * δcu) q =
      c * linearizedUOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q := by
  simp only [linearizedUOp_apply, partialRho_smul, partialZ_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Scalar homogeneity of `linearizedVortOp` in $(\delta u, \delta\omega, \delta\psi, \delta C,
\delta c_u)$. -/
theorem linearizedVortOp_smul (c : ℝ) :
    linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar
        (c • δu) (c • δω) (c • δψ) (c * δC) (c * δcu) q =
      c * linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu q := by
  simp only [linearizedVortOp_apply, partialRho_smul, partialZ_smul, Pi.smul_apply, smul_eq_mul]
  ring
/-- Quadratic homogeneity of `nonlinearURem` under scaling by $c \in \mathbb{R}$. -/
theorem nonlinearURem_smul (c : ℝ) : nonlinearURem (c • δu) (c • δψ) (c * δC) (c * δcu) q =
    c ^ 2 * nonlinearURem δu δψ δC δcu q := by
  simp only [nonlinearURem_apply, partialRho_smul, partialZ_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Quadratic homogeneity of `nonlinearVortRem` under scaling by $c \in \mathbb{R}$. -/
theorem nonlinearVortRem_smul (c : ℝ) :
    nonlinearVortRem (c • δu) (c • δω) (c • δψ) (c * δC) (c * δcu) q =
      c ^ 2 * nonlinearVortRem δu δω δψ δC δcu q := by
  simp only [nonlinearVortRem_apply, meridianVelR_smul, meridianVelZ_smul, partialRho_smul,
    partialZ_smul, Pi.smul_apply, smul_eq_mul]; ring
end LowOrderAPI

section PerturbationEvol
variable {lam CBar cuBar cuRes : ℝ} {uBar ωBar ψBar : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
/-- Additivity of `linearizedUOp` in differentiable perturbations. -/
theorem linearizedUOp_add {δu₁ δu₂ δψ₁ δψ₂ : ℝ × ℝ → ℝ} {δC₁ δC₂ δcu₁ δcu₂ : ℝ}
    (hδu₁ : DifferentiableAt ℝ δu₁ q) (hδu₂ : DifferentiableAt ℝ δu₂ q)
    (hδψ₁ : DifferentiableAt ℝ δψ₁ q) (hδψ₂ : DifferentiableAt ℝ δψ₂ q) :
    linearizedUOp lam CBar cuBar cuRes uBar ψBar (δu₁ + δu₂) (δψ₁ + δψ₂)
        (δC₁ + δC₂) (δcu₁ + δcu₂) q =
      linearizedUOp lam CBar cuBar cuRes uBar ψBar δu₁ δψ₁ δC₁ δcu₁ q +
        linearizedUOp lam CBar cuBar cuRes uBar ψBar δu₂ δψ₂ δC₂ δcu₂ q := by
  simp only [linearizedUOp_apply, Pi.add_apply, partialRho_add hδu₁ hδu₂, partialZ_add hδu₁ hδu₂,
    partialRho_add hδψ₁ hδψ₂, partialZ_add hδψ₁ hδψ₂]; ring
/-- Additivity of `linearizedVortOp` in differentiable perturbations. -/
theorem linearizedVortOp_add {δu₁ δu₂ δω₁ δω₂ δψ₁ δψ₂ : ℝ × ℝ → ℝ} {δC₁ δC₂ δcu₁ δcu₂ : ℝ}
    (hδu₁ : DifferentiableAt ℝ δu₁ q) (hδu₂ : DifferentiableAt ℝ δu₂ q)
    (hδω₁ : DifferentiableAt ℝ δω₁ q) (hδω₂ : DifferentiableAt ℝ δω₂ q)
    (hδψ₁ : DifferentiableAt ℝ δψ₁ q) (hδψ₂ : DifferentiableAt ℝ δψ₂ q) :
    linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar
        (δu₁ + δu₂) (δω₁ + δω₂) (δψ₁ + δψ₂) (δC₁ + δC₂) (δcu₁ + δcu₂) q =
      linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu₁ δω₁ δψ₁ δC₁ δcu₁ q +
        linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu₂ δω₂ δψ₂ δC₂ δcu₂ q := by
  simp only [linearizedVortOp_apply, Pi.add_apply, partialZ_add hδu₁ hδu₂,
    partialRho_add hδω₁ hδω₂, partialZ_add hδω₁ hδω₂, partialRho_add hδψ₁ hδψ₂,
    partialZ_add hδψ₁ hδψ₂]; ring

/-- **Exact swirl perturbation evolution equivalence**: for differentiable $\bar u, \bar\psi,
\delta u(t), \delta\psi(t)$ at $q$, the dynamically rescaled $u$-equation holds at $(t, q)$ iff
$\partial_t \delta u = \mathcal{L}_u(\delta) + \mathcal{N}_u(\delta) + \mathcal{R}_u$. -/
theorem perturbation_u_evol_iff {δu δψ : ℝ → ℝ × ℝ → ℝ} {δC δcu : ℝ → ℝ} {t : ℝ}
    (huBar : DifferentiableAt ℝ uBar q) (hψBar : DifferentiableAt ℝ ψBar q)
    (hδu : DifferentiableAt ℝ (δu t) q) (hδψ : DifferentiableAt ℝ (δψ t) q) :
    deriv (fun s ↦ (uBar + δu s) q) t +
        (lam * q.1 + meridianVelR (ψBar + δψ t) q) * partialRho (uBar + δu t) q +
        (lam * q.2 + (CBar + δC t) + meridianVelZ (ψBar + δψ t) q) * partialZ (uBar + δu t) q =
      2 * (uBar + δu t) q * partialZ (ψBar + δψ t) q +
        (cuBar + cuRes + δcu t) * (uBar + δu t) q ↔
    deriv (fun s ↦ δu s q) t =
      linearizedUOp lam CBar cuBar cuRes uBar ψBar (δu t) (δψ t) (δC t) (δcu t) q +
        nonlinearURem (δu t) (δψ t) (δC t) (δcu t) q +
        recenteredResidualU lam CBar cuBar cuRes uBar ψBar q := by
  rw [show deriv (fun s ↦ (uBar + δu s) q) t = deriv (fun s ↦ δu s q) t from
      deriv_const_add (uBar q), meridianVelR_add hψBar hδψ, meridianVelZ_add hψBar hδψ,
    partialRho_add huBar hδu, partialZ_add huBar hδu, partialZ_add hψBar hδψ]
  simp only [Pi.add_apply, linearizedUOp_apply, nonlinearURem_apply, recenteredResidualU_apply,
    rawResidualU_apply, refTransportR_apply, refTransportZ_apply, meridianVelR_apply,
    meridianVelZ_apply]; constructor <;> intro h <;> linarith

/-- **Exact vorticity perturbation evolution equivalence**: for differentiable $\bar u, \bar\omega,
\bar\psi, \delta u(t), \delta\omega(t), \delta\psi(t)$ at $q$ and $c_\omega = (\bar c_u - \lambda)
+ c_{u,\mathrm{res}} + \delta c_u$, the $\omega$-equation holds at $(t, q)$ iff
$\partial_t \delta\omega = \mathcal{L}_\omega(\delta) + \mathcal{N}_\omega(\delta) +
\mathcal{R}_\omega$. -/
theorem perturbation_vort_evol_iff {δu δω δψ : ℝ → ℝ × ℝ → ℝ} {δC δcu : ℝ → ℝ} {t : ℝ}
    (huBar : DifferentiableAt ℝ uBar q) (hωBar : DifferentiableAt ℝ ωBar q)
    (hψBar : DifferentiableAt ℝ ψBar q) (hδu : DifferentiableAt ℝ (δu t) q)
    (hδω : DifferentiableAt ℝ (δω t) q) (hδψ : DifferentiableAt ℝ (δψ t) q) :
    deriv (fun s ↦ (ωBar + δω s) q) t +
        (lam * q.1 + meridianVelR (ψBar + δψ t) q) * partialRho (ωBar + δω t) q +
        (lam * q.2 + (CBar + δC t) + meridianVelZ (ψBar + δψ t) q) * partialZ (ωBar + δω t) q =
      2 * (uBar + δu t) q * partialZ (uBar + δu t) q +
        ((cuBar - lam) + cuRes + δcu t) * (ωBar + δω t) q ↔
    deriv (fun s ↦ δω s q) t =
      linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t) (δC t) (δcu t) q +
        nonlinearVortRem (δu t) (δω t) (δψ t) (δC t) (δcu t) q +
        recenteredResidualVort lam CBar cuBar cuRes uBar ωBar ψBar q := by
  rw [show deriv (fun s ↦ (ωBar + δω s) q) t = deriv (fun s ↦ δω s q) t from
      deriv_const_add (ωBar q), meridianVelR_add hψBar hδψ, meridianVelZ_add hψBar hδψ,
    partialRho_add hωBar hδω, partialZ_add hωBar hδω, partialZ_add huBar hδu]
  simp only [Pi.add_apply, linearizedVortOp_apply, nonlinearVortRem_apply,
    recenteredResidualVort_apply, rawResidualVort_apply, refTransportR_apply, refTransportZ_apply,
    meridianVelR_apply, meridianVelZ_apply]; constructor <;> intro h <;> linarith

/-- **Exact linearized elliptic relation (zero elliptic residual)**: when $\bar\psi, \delta\psi$
are $C^2$ at $q$ and $-\mathcal{E}\bar\psi(q) = \bar\omega(q)$,
$-\mathcal{E}(\bar\psi + \delta\psi)(q) = (\bar\omega + \delta\omega)(q)$ iff
$-\mathcal{E}\delta\psi(q) = \delta\omega(q)$. -/
theorem perturbation_elliptic_iff {δω δψ : ℝ × ℝ → ℝ} (hψBar : ContDiffAt ℝ 2 ψBar q)
    (hδψ : ContDiffAt ℝ 2 δψ q) (hfit : -axisymElliptic ψBar q = ωBar q) :
    -axisymElliptic (ψBar + δψ) q = (ωBar + δω) q ↔ -axisymElliptic δψ q = δω q := by
  rw [axisymElliptic_add hψBar hδψ, Pi.add_apply]; constructor <;> intro h <;> linarith
end PerturbationEvol

/-! ### 3. Scale-consistent differentiated operators $\mathcal{L}_r, \mathcal{L}_z,
\mathcal{N}_r, \mathcal{N}_z$ and differentiated PDEs -/

/-- Radial derivative $\mathcal{L}_r(\delta) = \partial_r \mathcal{L}_u(\delta)$ written with
canonical mixed second derivatives `partialRho (partialZ _)`. -/
def linearizedROp (lam CBar cuBar cuRes : ℝ) (uBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (q : ℝ × ℝ) : ℝ :=
  -refTransportR lam ψBar q * partialRho (partialRho δu) q -
    refTransportZ lam CBar ψBar q * partialRho (partialZ δu) q +
    (2 * partialZ ψBar q + cuBar + cuRes - lam - partialRho (meridianVelR ψBar) q) *
      partialRho δu q - partialRho (meridianVelZ ψBar) q * partialZ δu q +
    2 * partialRho (partialZ ψBar) q * δu q +
    (2 * uBar q + q.1 * partialRho uBar q) * partialRho (partialZ δψ) q +
    (3 * partialRho uBar q + q.1 * partialRho (partialRho uBar) q) * partialZ δψ q -
    q.1 * partialZ uBar q * partialRho (partialRho δψ) q -
    (3 * partialZ uBar q + q.1 * partialRho (partialZ uBar) q) * partialRho δψ q -
    2 * partialRho (partialZ uBar) q * δψ q - partialRho (partialZ uBar) q * δC +
    partialRho uBar q * δcu
/-- Axial derivative $\mathcal{L}_z(\delta) = \partial_z \mathcal{L}_u(\delta)$ written with
canonical mixed second derivatives `partialRho (partialZ _)`. -/
def linearizedZOp (lam CBar cuBar cuRes : ℝ) (uBar ψBar δu δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) (q : ℝ × ℝ) : ℝ :=
  -refTransportR lam ψBar q * partialRho (partialZ δu) q -
    refTransportZ lam CBar ψBar q * partialZ (partialZ δu) q +
    (2 * partialZ ψBar q + cuBar + cuRes - lam - partialZ (meridianVelZ ψBar) q) *
      partialZ δu q - partialZ (meridianVelR ψBar) q * partialRho δu q +
    2 * partialZ (partialZ ψBar) q * δu q +
    (2 * uBar q + q.1 * partialRho uBar q) * partialZ (partialZ δψ) q +
    q.1 * partialRho (partialZ uBar) q * partialZ δψ q -
    q.1 * partialZ uBar q * partialRho (partialZ δψ) q -
    q.1 * partialZ (partialZ uBar) q * partialRho δψ q -
    2 * partialZ (partialZ uBar) q * δψ q - partialZ (partialZ uBar) q * δC +
    partialZ uBar q * δcu
/-- Radial derivative $\mathcal{N}_r(\delta) = \partial_r \mathcal{N}_u(\delta)$ written with
canonical mixed second derivatives `partialRho (partialZ _)`. -/
def nonlinearRRem (δu δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ) (q : ℝ × ℝ) : ℝ :=
  (partialZ δψ q + q.1 * partialRho (partialZ δψ) q) * partialRho δu q +
    q.1 * partialZ δψ q * partialRho (partialRho δu) q -
    (3 * partialRho δψ q + q.1 * partialRho (partialRho δψ) q) * partialZ δu q -
    (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialRho (partialZ δu) q +
    2 * partialRho δu q * partialZ δψ q + 2 * δu q * partialRho (partialZ δψ) q +
    δcu * partialRho δu q
/-- Axial derivative $\mathcal{N}_z(\delta) = \partial_z \mathcal{N}_u(\delta)$ written with
canonical mixed second derivatives `partialRho (partialZ _)`. -/
def nonlinearZRem (δu δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 * partialZ (partialZ δψ) q * partialRho δu q +
    q.1 * partialZ δψ q * partialRho (partialZ δu) q -
    (2 * partialZ δψ q + q.1 * partialRho (partialZ δψ) q) * partialZ δu q -
    (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialZ (partialZ δu) q +
    2 * partialZ δu q * partialZ δψ q + 2 * δu q * partialZ (partialZ δψ) q +
    δcu * partialZ δu q
/-- Three-component linearized operator $(\mathcal{L}_\omega, \mathcal{L}_r, \mathcal{L}_z)$. -/
def linearizedVec (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ)
    (δC δcu : ℝ) : Fin 3 → (ℝ × ℝ → ℝ) :=
  ![linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu,
    linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu,
    linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu]
/-- Three-component nonlinear remainder $(\mathcal{N}_\omega, \mathcal{N}_r, \mathcal{N}_z)$. -/
def nonlinearVec (δu δω δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ) : Fin 3 → (ℝ × ℝ → ℝ) :=
  ![nonlinearVortRem δu δω δψ δC δcu, nonlinearRRem δu δψ δC δcu, nonlinearZRem δu δψ δC δcu]

section DiffOpAPI
variable (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ) (δC δcu : ℝ)
  (q : ℝ × ℝ)
theorem linearizedROp_def : linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu = fun q ↦
    -refTransportR lam ψBar q * partialRho (partialRho δu) q -
      refTransportZ lam CBar ψBar q * partialRho (partialZ δu) q +
      (2 * partialZ ψBar q + cuBar + cuRes - lam - partialRho (meridianVelR ψBar) q) *
        partialRho δu q - partialRho (meridianVelZ ψBar) q * partialZ δu q +
      2 * partialRho (partialZ ψBar) q * δu q +
      (2 * uBar q + q.1 * partialRho uBar q) * partialRho (partialZ δψ) q +
      (3 * partialRho uBar q + q.1 * partialRho (partialRho uBar) q) * partialZ δψ q -
      q.1 * partialZ uBar q * partialRho (partialRho δψ) q -
      (3 * partialZ uBar q + q.1 * partialRho (partialZ uBar) q) * partialRho δψ q -
      2 * partialRho (partialZ uBar) q * δψ q - partialRho (partialZ uBar) q * δC +
      partialRho uBar q * δcu := rfl
theorem linearizedZOp_def : linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu = fun q ↦
    -refTransportR lam ψBar q * partialRho (partialZ δu) q -
      refTransportZ lam CBar ψBar q * partialZ (partialZ δu) q +
      (2 * partialZ ψBar q + cuBar + cuRes - lam - partialZ (meridianVelZ ψBar) q) *
        partialZ δu q - partialZ (meridianVelR ψBar) q * partialRho δu q +
      2 * partialZ (partialZ ψBar) q * δu q +
      (2 * uBar q + q.1 * partialRho uBar q) * partialZ (partialZ δψ) q +
      q.1 * partialRho (partialZ uBar) q * partialZ δψ q -
      q.1 * partialZ uBar q * partialRho (partialZ δψ) q -
      q.1 * partialZ (partialZ uBar) q * partialRho δψ q -
      2 * partialZ (partialZ uBar) q * δψ q - partialZ (partialZ uBar) q * δC +
      partialZ uBar q * δcu := rfl
theorem nonlinearRRem_def : nonlinearRRem δu δψ δC δcu = fun q ↦
    (partialZ δψ q + q.1 * partialRho (partialZ δψ) q) * partialRho δu q +
      q.1 * partialZ δψ q * partialRho (partialRho δu) q -
      (3 * partialRho δψ q + q.1 * partialRho (partialRho δψ) q) * partialZ δu q -
      (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialRho (partialZ δu) q +
      2 * partialRho δu q * partialZ δψ q + 2 * δu q * partialRho (partialZ δψ) q +
      δcu * partialRho δu q := rfl
theorem nonlinearZRem_def : nonlinearZRem δu δψ δC δcu = fun q ↦
    q.1 * partialZ (partialZ δψ) q * partialRho δu q +
      q.1 * partialZ δψ q * partialRho (partialZ δu) q -
      (2 * partialZ δψ q + q.1 * partialRho (partialZ δψ) q) * partialZ δu q -
      (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialZ (partialZ δu) q +
      2 * partialZ δu q * partialZ δψ q + 2 * δu q * partialZ (partialZ δψ) q +
      δcu * partialZ δu q := rfl
@[simp, grind =] theorem linearizedROp_apply :
    linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q =
      -refTransportR lam ψBar q * partialRho (partialRho δu) q -
        refTransportZ lam CBar ψBar q * partialRho (partialZ δu) q +
        (2 * partialZ ψBar q + cuBar + cuRes - lam - partialRho (meridianVelR ψBar) q) *
          partialRho δu q - partialRho (meridianVelZ ψBar) q * partialZ δu q +
        2 * partialRho (partialZ ψBar) q * δu q +
        (2 * uBar q + q.1 * partialRho uBar q) * partialRho (partialZ δψ) q +
        (3 * partialRho uBar q + q.1 * partialRho (partialRho uBar) q) * partialZ δψ q -
        q.1 * partialZ uBar q * partialRho (partialRho δψ) q -
        (3 * partialZ uBar q + q.1 * partialRho (partialZ uBar) q) * partialRho δψ q -
        2 * partialRho (partialZ uBar) q * δψ q - partialRho (partialZ uBar) q * δC +
        partialRho uBar q * δcu := rfl
@[simp, grind =] theorem linearizedZOp_apply :
    linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q =
      -refTransportR lam ψBar q * partialRho (partialZ δu) q -
        refTransportZ lam CBar ψBar q * partialZ (partialZ δu) q +
        (2 * partialZ ψBar q + cuBar + cuRes - lam - partialZ (meridianVelZ ψBar) q) *
          partialZ δu q - partialZ (meridianVelR ψBar) q * partialRho δu q +
        2 * partialZ (partialZ ψBar) q * δu q +
        (2 * uBar q + q.1 * partialRho uBar q) * partialZ (partialZ δψ) q +
        q.1 * partialRho (partialZ uBar) q * partialZ δψ q -
        q.1 * partialZ uBar q * partialRho (partialZ δψ) q -
        q.1 * partialZ (partialZ uBar) q * partialRho δψ q -
        2 * partialZ (partialZ uBar) q * δψ q - partialZ (partialZ uBar) q * δC +
        partialZ uBar q * δcu := rfl
@[simp, grind =] theorem nonlinearRRem_apply : nonlinearRRem δu δψ δC δcu q =
    (partialZ δψ q + q.1 * partialRho (partialZ δψ) q) * partialRho δu q +
      q.1 * partialZ δψ q * partialRho (partialRho δu) q -
      (3 * partialRho δψ q + q.1 * partialRho (partialRho δψ) q) * partialZ δu q -
      (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialRho (partialZ δu) q +
      2 * partialRho δu q * partialZ δψ q + 2 * δu q * partialRho (partialZ δψ) q +
      δcu * partialRho δu q := rfl
@[simp, grind =] theorem nonlinearZRem_apply : nonlinearZRem δu δψ δC δcu q =
    q.1 * partialZ (partialZ δψ) q * partialRho δu q +
      q.1 * partialZ δψ q * partialRho (partialZ δu) q -
      (2 * partialZ δψ q + q.1 * partialRho (partialZ δψ) q) * partialZ δu q -
      (δC + (2 * δψ q + q.1 * partialRho δψ q)) * partialZ (partialZ δu) q +
      2 * partialZ δu q * partialZ δψ q + 2 * δu q * partialZ (partialZ δψ) q +
      δcu * partialZ δu q := rfl
theorem linearizedVec_def : linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu =
    ![linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu,
      linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu,
      linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu] := rfl
theorem nonlinearVec_def : nonlinearVec δu δω δψ δC δcu =
    ![nonlinearVortRem δu δω δψ δC δcu, nonlinearRRem δu δψ δC δcu, nonlinearZRem δu δψ δC δcu] :=
  rfl
@[simp, grind =] theorem linearizedVec_zero :
    linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu 0 =
      linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu := rfl
@[simp, grind =] theorem linearizedVec_one :
    linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu 1 =
      linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu := rfl
@[simp, grind =] theorem linearizedVec_two :
    linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu 2 =
      linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu := rfl
@[simp, grind =] theorem nonlinearVec_zero :
    nonlinearVec δu δω δψ δC δcu 0 = nonlinearVortRem δu δω δψ δC δcu := rfl
@[simp, grind =] theorem nonlinearVec_one :
    nonlinearVec δu δω δψ δC δcu 1 = nonlinearRRem δu δψ δC δcu := rfl
@[simp, grind =] theorem nonlinearVec_two :
    nonlinearVec δu δω δψ δC δcu 2 = nonlinearZRem δu δψ δC δcu := rfl
/-- Scalar homogeneity of `linearizedROp` in $(\delta u, \delta\psi, \delta C, \delta c_u)$. -/
theorem linearizedROp_smul (c : ℝ) :
    linearizedROp lam CBar cuBar cuRes uBar ψBar (c • δu) (c • δψ) (c * δC) (c * δcu) q =
      c * linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q := by
  simp only [linearizedROp_apply, partialRho_smul, partialZ_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Scalar homogeneity of `linearizedZOp` in $(\delta u, \delta\psi, \delta C, \delta c_u)$. -/
theorem linearizedZOp_smul (c : ℝ) :
    linearizedZOp lam CBar cuBar cuRes uBar ψBar (c • δu) (c • δψ) (c * δC) (c * δcu) q =
      c * linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q := by
  simp only [linearizedZOp_apply, partialRho_smul, partialZ_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Quadratic homogeneity of `nonlinearRRem` under scaling by $c \in \mathbb{R}$. -/
theorem nonlinearRRem_smul (c : ℝ) : nonlinearRRem (c • δu) (c • δψ) (c * δC) (c * δcu) q =
    c ^ 2 * nonlinearRRem δu δψ δC δcu q := by
  simp only [nonlinearRRem_apply, partialRho_smul, partialZ_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Quadratic homogeneity of `nonlinearZRem` under scaling by $c \in \mathbb{R}$. -/
theorem nonlinearZRem_smul (c : ℝ) : nonlinearZRem (c • δu) (c • δψ) (c * δC) (c * δcu) q =
    c ^ 2 * nonlinearZRem δu δψ δC δcu q := by
  simp only [nonlinearZRem_apply, partialRho_smul, partialZ_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Scalar homogeneity of `linearizedVec`. -/
theorem linearizedVec_smul (c : ℝ) :
    linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar
        (c • δu) (c • δω) (c • δψ) (c * δC) (c * δcu) =
      c • linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu := by
  ext i p; fin_cases i
  · exact linearizedVortOp_smul lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ δC δcu p c
  · exact linearizedROp_smul lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu p c
  · exact linearizedZOp_smul lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu p c
/-- Quadratic homogeneity of `nonlinearVec` under scaling by $c \in \mathbb{R}$. -/
theorem nonlinearVec_smul (c : ℝ) : nonlinearVec (c • δu) (c • δω) (c • δψ) (c * δC) (c * δcu) =
    (c ^ 2) • nonlinearVec δu δω δψ δC δcu := by
  ext i p; fin_cases i
  · exact nonlinearVortRem_smul δu δω δψ δC δcu p c
  · exact nonlinearRRem_smul δu δψ δC δcu p c
  · exact nonlinearZRem_smul δu δψ δC δcu p c
end DiffOpAPI

private lemma diff0 {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    DifferentiableAt ℝ f q := hf.differentiableAt (by norm_num)
private lemma diffRho {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    DifferentiableAt ℝ (partialRho f) q :=
  (contDiffAt_partialRho hf (by norm_num)).differentiableAt one_ne_zero
private lemma diffZ {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    DifferentiableAt ℝ (partialZ f) q :=
  (contDiffAt_partialZ hf (by norm_num)).differentiableAt one_ne_zero
private lemma sliceR0 {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun r ↦ f (r, q.2)) (partialRho f q) q.1 := hasDerivAt_partialRho_slice (diff0 hf)
private lemma sliceRR {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun r ↦ partialRho f (r, q.2)) (partialRho (partialRho f) q) q.1 :=
  hasDerivAt_partialRho_slice (diffRho hf)
private lemma sliceRZ {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun r ↦ partialZ f (r, q.2)) (partialRho (partialZ f) q) q.1 :=
  hasDerivAt_partialRho_slice (diffZ hf)
private lemma sliceZ0 {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun z ↦ f (q.1, z)) (partialZ f q) q.2 := hasDerivAt_partialZ_slice (diff0 hf)
private lemma sliceZR {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun z ↦ partialRho f (q.1, z)) (partialZ (partialRho f) q) q.2 :=
  hasDerivAt_partialZ_slice (diffRho hf)
private lemma sliceZZ {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f q) :
    HasDerivAt (fun z ↦ partialZ f (q.1, z)) (partialZ (partialZ f) q) q.2 :=
  hasDerivAt_partialZ_slice (diffZ hf)
private lemma differentiableAt_meridianVelR {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : ContDiffAt ℝ 2 ψ q) : DifferentiableAt ℝ (meridianVelR ψ) q := by
  rw [meridianVelR_def]; exact differentiableAt_fst.neg.mul (diffZ hψ)
private lemma differentiableAt_meridianVelZ {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hψ : ContDiffAt ℝ 2 ψ q) : DifferentiableAt ℝ (meridianVelZ ψ) q := by
  rw [meridianVelZ_def]; exact ((diff0 hψ).const_mul 2).add (differentiableAt_fst.mul (diffRho hψ))

/-- Radial derivative $\partial_r u^r = -\partial_z\psi - r\,\partial_r(\partial_z\psi)$ for $C^2$
$\psi$. -/
theorem partialRho_meridianVelR {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : ContDiffAt ℝ 2 ψ q) :
    partialRho (meridianVelR ψ) q = -partialZ ψ q - q.1 * partialRho (partialZ ψ) q := by
  rw [partialRho_def, meridianVelR_def]
  exact (((hasDerivAt_id' q.1).fun_neg.fun_mul (sliceRZ hψ)).deriv).trans (by ring)
/-- Axial derivative $\partial_z u^r = -r\,\partial_{zz}\psi$. -/
theorem partialZ_meridianVelR (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    partialZ (meridianVelR ψ) q = -q.1 * partialZ (partialZ ψ) q := by
  simp [partialZ_def, meridianVelR_apply, deriv_const_mul_field]
/-- Radial derivative $\partial_r u^z = 3\,\partial_r\psi + r\,\partial_{rr}\psi$ for
$C^2$ $\psi$. -/
theorem partialRho_meridianVelZ {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : ContDiffAt ℝ 2 ψ q) :
    partialRho (meridianVelZ ψ) q = 3 * partialRho ψ q + q.1 * partialRho (partialRho ψ) q := by
  rw [partialRho_def, meridianVelZ_def]
  exact ((((sliceR0 hψ).const_mul 2).fun_add ((hasDerivAt_id' q.1).fun_mul (sliceRR hψ))).deriv
    ).trans (by ring)
/-- Axial derivative $\partial_z u^z = 2\,\partial_z\psi + r\,\partial_r(\partial_z\psi)$ for
$C^2$ $\psi$. -/
theorem partialZ_meridianVelZ {ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hψ : ContDiffAt ℝ 2 ψ q) :
    partialZ (meridianVelZ ψ) q = 2 * partialZ ψ q + q.1 * partialRho (partialZ ψ) q := by
  rw [partialZ_def, meridianVelZ_def]
  exact ((((sliceZ0 hψ).const_mul 2).fun_add ((sliceZR hψ).const_mul q.1)).deriv).trans
    (by rw [← partialRho_partialZ_comm hψ])

private lemma hasDerivAt_sliceRho_linearizedUOp (lam CBar cuBar cuRes : ℝ)
    {uBar ψBar δu δψ : ℝ × ℝ → ℝ} (δC δcu : ℝ) {q : ℝ × ℝ} (huBar : ContDiffAt ℝ 2 uBar q)
    (hψBar : ContDiffAt ℝ 2 ψBar q) (hδu : ContDiffAt ℝ 2 δu q) (hδψ : ContDiffAt ℝ 2 δψ q) :
    HasDerivAt (fun r ↦ linearizedUOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu (r, q.2))
      (linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q) q.1 := by
  have hGr := ((hasDerivAt_id' q.1).const_mul lam).fun_add
    (hasDerivAt_partialRho_slice (differentiableAt_meridianVelR hψBar))
  have hGz := (hasDerivAt_const q.1 (lam * q.2 + CBar)).fun_add
    (hasDerivAt_partialRho_slice (differentiableAt_meridianVelZ hψBar))
  convert (((((((((((sliceRZ hψBar).const_mul 2).add_const cuBar).add_const cuRes).fun_mul
    (sliceR0 hδu)).fun_sub (hGr.fun_mul (sliceRR hδu))).fun_sub
    (hGz.fun_mul (sliceRZ hδu))).fun_add
    ((((sliceR0 huBar).const_mul 2).fun_add ((hasDerivAt_id' q.1).fun_mul (sliceRR huBar))).fun_mul
      (sliceRZ hδψ))).fun_sub (((hasDerivAt_id' q.1).fun_mul (sliceRZ huBar)).fun_mul
      (sliceRR hδψ))).fun_sub (((sliceRZ huBar).const_mul 2).fun_mul (sliceR0 hδψ))).fun_sub
    ((sliceRZ huBar).mul_const δC) |>.fun_add ((sliceR0 huBar).mul_const δcu)) using 1
  · rfl
  · rw [linearizedROp_apply, refTransportR_apply, refTransportZ_apply]; ring

private lemma hasDerivAt_sliceZ_linearizedUOp (lam CBar cuBar cuRes : ℝ)
    {uBar ψBar δu δψ : ℝ × ℝ → ℝ} (δC δcu : ℝ) {q : ℝ × ℝ} (huBar : ContDiffAt ℝ 2 uBar q)
    (hψBar : ContDiffAt ℝ 2 ψBar q) (hδu : ContDiffAt ℝ 2 δu q) (hδψ : ContDiffAt ℝ 2 δψ q) :
    HasDerivAt (fun z ↦ linearizedUOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu (q.1, z))
      (linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q) q.2 := by
  have hGr := (hasDerivAt_const q.2 (lam * q.1)).fun_add
    (hasDerivAt_partialZ_slice (differentiableAt_meridianVelR hψBar))
  have hGz := (((hasDerivAt_id' q.2).const_mul lam).add_const CBar).fun_add
    (hasDerivAt_partialZ_slice (differentiableAt_meridianVelZ hψBar))
  convert (((((((((((sliceZZ hψBar).const_mul 2).add_const cuBar).add_const cuRes).fun_mul
    (sliceZ0 hδu)).fun_sub (hGr.fun_mul (sliceZR hδu))).fun_sub
    (hGz.fun_mul (sliceZZ hδu))).fun_add
    ((((sliceZ0 huBar).const_mul 2).fun_add ((sliceZR huBar).const_mul q.1)).fun_mul
      (sliceZZ hδψ))).fun_sub (((sliceZZ huBar).const_mul q.1).fun_mul
      (sliceZR hδψ))).fun_sub (((sliceZZ huBar).const_mul 2).fun_mul (sliceZ0 hδψ))).fun_sub
    ((sliceZZ huBar).mul_const δC) |>.fun_add ((sliceZ0 huBar).mul_const δcu)) using 1
  · rfl
  · rw [← partialRho_partialZ_comm huBar, ← partialRho_partialZ_comm hδu,
      ← partialRho_partialZ_comm hδψ, linearizedZOp_apply, refTransportR_apply, refTransportZ_apply]
    ring

private lemma hasDerivAt_sliceRho_nonlinearURem {δu δψ : ℝ × ℝ → ℝ} (δC δcu : ℝ) {q : ℝ × ℝ}
    (hδu : ContDiffAt ℝ 2 δu q) (hδψ : ContDiffAt ℝ 2 δψ q) :
    HasDerivAt (fun r ↦ nonlinearURem δu δψ δC δcu (r, q.2))
      (nonlinearRRem δu δψ δC δcu q) q.1 := by
  convert ((((((hasDerivAt_id' q.1).fun_mul (sliceRZ hδψ)).fun_mul (sliceRR hδu)).fun_sub
    (((hasDerivAt_const q.1 δC).fun_add (((sliceR0 hδψ).const_mul 2).fun_add
      ((hasDerivAt_id' q.1).fun_mul (sliceRR hδψ)))).fun_mul (sliceRZ hδu))).fun_add
    (((sliceR0 hδu).const_mul 2).fun_mul (sliceRZ hδψ))).fun_add ((sliceR0 hδu).const_mul δcu))
    using 1
  · rfl
  · rw [nonlinearRRem_apply]; ring

private lemma hasDerivAt_sliceZ_nonlinearURem {δu δψ : ℝ × ℝ → ℝ} (δC δcu : ℝ) {q : ℝ × ℝ}
    (hδu : ContDiffAt ℝ 2 δu q) (hδψ : ContDiffAt ℝ 2 δψ q) :
    HasDerivAt (fun z ↦ nonlinearURem δu δψ δC δcu (q.1, z))
      (nonlinearZRem δu δψ δC δcu q) q.2 := by
  convert ((((((sliceZZ hδψ).const_mul q.1).fun_mul (sliceZR hδu)).fun_sub
    (((hasDerivAt_const q.2 δC).fun_add (((sliceZ0 hδψ).const_mul 2).fun_add
      ((sliceZR hδψ).const_mul q.1))).fun_mul (sliceZZ hδu))).fun_add
    (((sliceZ0 hδu).const_mul 2).fun_mul (sliceZZ hδψ))).fun_add ((sliceZ0 hδu).const_mul δcu))
    using 1
  · rfl
  · rw [← partialRho_partialZ_comm hδu, ← partialRho_partialZ_comm hδψ, nonlinearZRem_apply]; ring

section DiffCalculus
variable {lam CBar cuBar cuRes : ℝ} {uBar ψBar δu δψ : ℝ × ℝ → ℝ} {δC δcu : ℝ} {q : ℝ × ℝ}
/-- **Radial derivative of $\mathcal{L}_u$** for $C^2$ fields at $q$. -/
theorem partialRho_linearizedUOp_eq_linearizedROp (huBar : ContDiffAt ℝ 2 uBar q)
    (hψBar : ContDiffAt ℝ 2 ψBar q) (hδu : ContDiffAt ℝ 2 δu q) (hδψ : ContDiffAt ℝ 2 δψ q) :
    partialRho (linearizedUOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu) q =
      linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q :=
  (hasDerivAt_sliceRho_linearizedUOp lam CBar cuBar cuRes δC δcu huBar hψBar hδu hδψ).deriv
/-- **Axial derivative of $\mathcal{L}_u$** for $C^2$ fields at $q$. -/
theorem partialZ_linearizedUOp_eq_linearizedZOp (huBar : ContDiffAt ℝ 2 uBar q)
    (hψBar : ContDiffAt ℝ 2 ψBar q) (hδu : ContDiffAt ℝ 2 δu q) (hδψ : ContDiffAt ℝ 2 δψ q) :
    partialZ (linearizedUOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu) q =
      linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ δC δcu q :=
  (hasDerivAt_sliceZ_linearizedUOp lam CBar cuBar cuRes δC δcu huBar hψBar hδu hδψ).deriv
/-- **Radial derivative of $\mathcal{N}_u$** for $C^2$ perturbations at $q$. -/
theorem partialRho_nonlinearURem_eq_nonlinearRRem (hδu : ContDiffAt ℝ 2 δu q)
    (hδψ : ContDiffAt ℝ 2 δψ q) :
    partialRho (nonlinearURem δu δψ δC δcu) q = nonlinearRRem δu δψ δC δcu q :=
  (hasDerivAt_sliceRho_nonlinearURem δC δcu hδu hδψ).deriv
/-- **Axial derivative of $\mathcal{N}_u$** for $C^2$ perturbations at $q$. -/
theorem partialZ_nonlinearURem_eq_nonlinearZRem (hδu : ContDiffAt ℝ 2 δu q)
    (hδψ : ContDiffAt ℝ 2 δψ q) :
    partialZ (nonlinearURem δu δψ δC δcu) q = nonlinearZRem δu δψ δC δcu q :=
  (hasDerivAt_sliceZ_nonlinearURem δC δcu hδu hδψ).deriv
end DiffCalculus

private lemma contDiffAt_slice_of_uncurry {δu : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ}
    (h : ContDiffAt ℝ 2 (Function.uncurry δu) (t, q)) : ContDiffAt ℝ 2 (δu t) q :=
  h.comp q (contDiff_const.prodMk contDiff_id).contDiffAt

private lemma spacetime_deriv_comm {δu : ℝ → ℝ × ℝ → ℝ} {t x₀ : ℝ} {q e : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry δu) (t, q))
    {γ : ℝ → ℝ × ℝ} (hγ0 : γ x₀ = q) (hγ : ∀ x, HasDerivAt γ e x) :
    deriv (fun s ↦ deriv (fun x ↦ δu s (γ x)) x₀) t =
      deriv (fun x ↦ deriv (fun s ↦ δu s (γ x)) t) x₀ := by
  let F : ℝ × (ℝ × ℝ) → ℝ := Function.uncurry δu
  have hF_nhds : ∀ᶠ w in 𝓝 (t, q), DifferentiableAt ℝ F w :=
    (hF.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun _ hw ↦ hw.differentiableAt (by norm_num)
  have hfd := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_path (s : ℝ) (p : ℝ × ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ, p)) ((1 : ℝ), (0 : ℝ × ℝ)) s :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) s p).hasDerivAt
  have hx_path (s x : ℝ) : HasDerivAt (fun y : ℝ ↦ (s, γ y)) ((0 : ℝ), e) x := by
    simpa [Function.comp_def] using
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) s (γ x)).comp_hasDerivAt x (hγ x)
  have hev_s : (fun s ↦ deriv (fun x ↦ δu s (γ x)) x₀) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ F (s, q) (0, e) := by
    filter_upwards [(continuous_id'.continuousAt.prodMk continuousAt_const).eventually hF_nhds]
      with s hs
    have hs' : DifferentiableAt ℝ F (s, γ x₀) := by rwa [hγ0]
    simpa [Function.comp_def, F, hγ0] using
      (hs'.hasFDerivAt.comp_hasDerivAt x₀ (hx_path s x₀)).deriv
  have hev_x : (fun x ↦ deriv (fun s ↦ δu s (γ x)) t) =ᶠ[𝓝 x₀]
      fun x ↦ fderiv ℝ F (t, γ x) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk (hγ x₀).continuousAt).eventually (hγ0 ▸ hF_nhds)]
      with x hx
    simpa [Function.comp_def, F] using (hx.hasFDerivAt.comp_hasDerivAt t (ht_path t (γ x))).deriv
  have hd_lhs : HasDerivAt (fun s ↦ fderiv ℝ F (s, q) (0, e))
      (fderiv ℝ (fderiv ℝ F) (t, q) (1, 0) (0, e)) t := by
    simpa [Function.comp_def] using (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), e)).hasFDerivAt.comp
      (t, q) hfd.hasFDerivAt).comp_hasDerivAt t (ht_path t q))
  have hd_rhs : HasDerivAt (fun x ↦ fderiv ℝ F (t, γ x) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (t, q) (0, e) (1, 0)) x₀ := by
    simpa [Function.comp_def, hγ0] using
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ × ℝ))).hasFDerivAt.comp
        (t, γ x₀) (hγ0 ▸ hfd.hasFDerivAt)).comp_hasDerivAt x₀ (hx_path t x₀))
  rw [hev_s.deriv_eq, hev_x.deriv_eq, hd_lhs.deriv, hd_rhs.deriv]
  exact hF.isSymmSndFDerivAt (by norm_num) (1, 0) (0, e)

/-- Spacetime Schwarz commutation $\partial_t (\partial_r \delta u) = \partial_r (\partial_t
\delta u)$ when $\mathrm{uncurry}\;\delta u$ is $C^2$ at $(t, q)$. -/
theorem deriv_partialRho_comm {δu : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ}
    (hδu : ContDiffAt ℝ 2 (Function.uncurry δu) (t, q)) :
    deriv (fun s ↦ partialRho (δu s) q) t = partialRho (fun p ↦ deriv (fun s ↦ δu s p) t) q :=
  spacetime_deriv_comm hδu rfl fun r ↦ (hasFDerivAt_prodMk_left (𝕜 := ℝ) r q.2).hasDerivAt
/-- Spacetime Schwarz commutation $\partial_t (\partial_z \delta u) = \partial_z (\partial_t
\delta u)$ when $\mathrm{uncurry}\;\delta u$ is $C^2$ at $(t, q)$. -/
theorem deriv_partialZ_comm {δu : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ}
    (hδu : ContDiffAt ℝ 2 (Function.uncurry δu) (t, q)) :
    deriv (fun s ↦ partialZ (δu s) q) t = partialZ (fun p ↦ deriv (fun s ↦ δu s p) t) q :=
  spacetime_deriv_comm hδu rfl fun z ↦ (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 z).hasDerivAt

private lemma differentiableAt_recenteredResidualU (lam CBar cuBar cuRes : ℝ)
    {uBar ψBar : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (huBar : ContDiffAt ℝ 2 uBar q)
    (hψBar : ContDiffAt ℝ 2 ψBar q) :
    DifferentiableAt ℝ (recenteredResidualU lam CBar cuBar cuRes uBar ψBar) q := by
  have hGr : DifferentiableAt ℝ (refTransportR lam ψBar) q := by
    rw [refTransportR_def]
    exact (differentiableAt_fst.const_mul lam).add (differentiableAt_meridianVelR hψBar)
  have hGz : DifferentiableAt ℝ (refTransportZ lam CBar ψBar) q := by
    rw [refTransportZ_def]
    exact ((differentiableAt_snd.const_mul lam).add_const CBar).add
      (differentiableAt_meridianVelZ hψBar)
  rw [recenteredResidualU_def]
  refine (?_ : DifferentiableAt ℝ (rawResidualU lam CBar cuBar uBar ψBar) q).add
    ((diff0 huBar).const_mul cuRes)
  rw [rawResidualU_def]
  exact (((hGr.neg.mul (diffRho huBar)).sub (hGz.mul (diffZ huBar))).add
    (((diff0 huBar).const_mul 2).mul (diffZ hψBar))).add ((diff0 huBar).const_mul cuBar)

section DiffPDE
variable {lam CBar cuBar cuRes : ℝ} {uBar ωBar ψBar : ℝ × ℝ → ℝ} {δu δω δψ : ℝ → ℝ × ℝ → ℝ}
  {δC δcu : ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ}
/-- **Radially differentiated perturbation PDE**: $\partial_t(\partial_r \delta u)(t, q) =
\mathcal{L}_r + \mathcal{N}_r + \mathcal{R}_r$ under $C^2$ regularity at $(t, q)$. -/
theorem perturbation_partialRho_u_evol (huBar : ContDiffAt ℝ 2 uBar q)
    (hψBar : ContDiffAt ℝ 2 ψBar q) (hδu : ContDiffAt ℝ 2 (Function.uncurry δu) (t, q))
    (hδψ : ContDiffAt ℝ 2 (δψ t) q)
    (hevol : ∀ᶠ p in 𝓝 q, deriv (fun s ↦ δu s p) t =
      linearizedUOp lam CBar cuBar cuRes uBar ψBar (δu t) (δψ t) (δC t) (δcu t) p +
        nonlinearURem (δu t) (δψ t) (δC t) (δcu t) p +
        recenteredResidualU lam CBar cuBar cuRes uBar ψBar p) :
    deriv (fun s ↦ partialRho (δu s) q) t =
      linearizedROp lam CBar cuBar cuRes uBar ψBar (δu t) (δψ t) (δC t) (δcu t) q +
        nonlinearRRem (δu t) (δψ t) (δC t) (δcu t) q +
        residualR lam CBar cuBar cuRes uBar ψBar q := by
  have hδu_q := contDiffAt_slice_of_uncurry hδu
  have hev : (fun r ↦ deriv (fun s ↦ δu s (r, q.2)) t) =ᶠ[𝓝 q.1] _ :=
    ((continuous_id'.continuousAt.prodMk continuousAt_const).tendsto.eventually hevol).mono
      fun _ h ↦ h
  have hd := ((hasDerivAt_sliceRho_linearizedUOp lam CBar cuBar cuRes (δC t) (δcu t)
    huBar hψBar hδu_q hδψ).fun_add
    (hasDerivAt_sliceRho_nonlinearURem (δC t) (δcu t) hδu_q hδψ)).fun_add
    (hasDerivAt_partialRho_slice
      (differentiableAt_recenteredResidualU lam CBar cuBar cuRes huBar hψBar))
  rw [deriv_partialRho_comm hδu, partialRho_def, hev.deriv_eq, hd.deriv, residualR_apply]

/-- **Axially differentiated perturbation PDE**: $\partial_t(\partial_z \delta u)(t, q) =
\mathcal{L}_z + \mathcal{N}_z + \mathcal{R}_z$ under $C^2$ regularity at $(t, q)$. -/
theorem perturbation_partialZ_u_evol (huBar : ContDiffAt ℝ 2 uBar q)
    (hψBar : ContDiffAt ℝ 2 ψBar q) (hδu : ContDiffAt ℝ 2 (Function.uncurry δu) (t, q))
    (hδψ : ContDiffAt ℝ 2 (δψ t) q)
    (hevol : ∀ᶠ p in 𝓝 q, deriv (fun s ↦ δu s p) t =
      linearizedUOp lam CBar cuBar cuRes uBar ψBar (δu t) (δψ t) (δC t) (δcu t) p +
        nonlinearURem (δu t) (δψ t) (δC t) (δcu t) p +
        recenteredResidualU lam CBar cuBar cuRes uBar ψBar p) :
    deriv (fun s ↦ partialZ (δu s) q) t =
      linearizedZOp lam CBar cuBar cuRes uBar ψBar (δu t) (δψ t) (δC t) (δcu t) q +
        nonlinearZRem (δu t) (δψ t) (δC t) (δcu t) q +
        residualZ lam CBar cuBar cuRes uBar ψBar q := by
  have hδu_q := contDiffAt_slice_of_uncurry hδu
  have hev : (fun z ↦ deriv (fun s ↦ δu s (q.1, z)) t) =ᶠ[𝓝 q.2] _ :=
    ((continuousAt_const.prodMk continuous_id'.continuousAt).tendsto.eventually hevol).mono
      fun _ h ↦ h
  have hd := ((hasDerivAt_sliceZ_linearizedUOp lam CBar cuBar cuRes (δC t) (δcu t)
    huBar hψBar hδu_q hδψ).fun_add
    (hasDerivAt_sliceZ_nonlinearURem (δC t) (δcu t) hδu_q hδψ)).fun_add
    (hasDerivAt_partialZ_slice
      (differentiableAt_recenteredResidualU lam CBar cuBar cuRes huBar hψBar))
  rw [deriv_partialZ_comm hδu, partialZ_def, hev.deriv_eq, hd.deriv, residualZ_apply]

/-- **Unified three-component scale-consistent perturbation PDE**: for all $i \in \{0, 1, 2\}$,
$\partial_t(\delta v_i)(t, q) = \mathcal{L}_i(\delta)(q) + \mathcal{N}_i(\delta)(q) +
\mathcal{R}_i(q)$. -/
theorem scaleConsistentVec_evol (huBar : ContDiffAt ℝ 2 uBar q) (hψBar : ContDiffAt ℝ 2 ψBar q)
    (hδu : ContDiffAt ℝ 2 (Function.uncurry δu) (t, q)) (hδψ : ContDiffAt ℝ 2 (δψ t) q)
    (hω_evol : deriv (fun s ↦ δω s q) t =
      linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t) (δC t) (δcu t) q +
        nonlinearVortRem (δu t) (δω t) (δψ t) (δC t) (δcu t) q +
        recenteredResidualVort lam CBar cuBar cuRes uBar ωBar ψBar q)
    (hu_evol : ∀ᶠ p in 𝓝 q, deriv (fun s ↦ δu s p) t =
      linearizedUOp lam CBar cuBar cuRes uBar ψBar (δu t) (δψ t) (δC t) (δcu t) p +
        nonlinearURem (δu t) (δψ t) (δC t) (δcu t) p +
        recenteredResidualU lam CBar cuBar cuRes uBar ψBar p) (i : Fin 3) :
    deriv (fun s ↦ scaleConsistentVec (δω s) (δu s) i q) t =
      linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t) (δC t) (δcu t) i q +
        nonlinearVec (δu t) (δω t) (δψ t) (δC t) (δcu t) i q +
        residualVec lam CBar cuBar cuRes uBar ωBar ψBar i q := by
  fin_cases i
  · exact hω_evol
  · exact perturbation_partialRho_u_evol huBar hψBar hδu hδψ hu_evol
  · exact perturbation_partialZ_u_evol huBar hψBar hδu hδψ hu_evol
end DiffPDE

/-! ### 4. Origin modulation equations, closed linearized operator, and smooth benchmark -/

/-- Modulation translation perturbation formula $\delta C = -2\,\delta\psi(0, 0)$. -/
def modulationDeltaC (δψ : ℝ × ℝ → ℝ) : ℝ := -2 * δψ (0, 0)
/-- Modulation amplitude-rate perturbation formula $\delta c_u = -2\,\partial_z\delta\psi(0, 0)$. -/
def modulationDeltaCu (δψ : ℝ × ℝ → ℝ) : ℝ := -2 * partialZ δψ (0, 0)
theorem modulationDeltaC_def (δψ : ℝ × ℝ → ℝ) : modulationDeltaC δψ = -2 * δψ (0, 0) := rfl
theorem modulationDeltaCu_def (δψ : ℝ × ℝ → ℝ) :
    modulationDeltaCu δψ = -2 * partialZ δψ (0, 0) := rfl
@[simp, grind =] theorem modulationDeltaC_zero : modulationDeltaC 0 = 0 := by
  simp [modulationDeltaC_def]
@[simp, grind =] theorem modulationDeltaCu_zero : modulationDeltaCu 0 = 0 := by
  simp [modulationDeltaCu_def, partialZ_def]
/-- Scalar homogeneity of `modulationDeltaC`. -/
theorem modulationDeltaC_smul (c : ℝ) (δψ : ℝ × ℝ → ℝ) :
    modulationDeltaC (c • δψ) = c * modulationDeltaC δψ := by
  simp only [modulationDeltaC_def, Pi.smul_apply, smul_eq_mul]; ring
/-- Additivity of `modulationDeltaC`. -/
theorem modulationDeltaC_add (δψ₁ δψ₂ : ℝ × ℝ → ℝ) :
    modulationDeltaC (δψ₁ + δψ₂) = modulationDeltaC δψ₁ + modulationDeltaC δψ₂ := by
  simp only [modulationDeltaC_def, Pi.add_apply]; ring
/-- Scalar homogeneity of `modulationDeltaCu`. -/
theorem modulationDeltaCu_smul (c : ℝ) (δψ : ℝ × ℝ → ℝ) :
    modulationDeltaCu (c • δψ) = c * modulationDeltaCu δψ := by
  simp only [modulationDeltaCu_def, partialZ_smul, Pi.smul_apply, smul_eq_mul]; ring
/-- Additivity of `modulationDeltaCu` for streamfunctions differentiable at $(0, 0)$. -/
theorem modulationDeltaCu_add {δψ₁ δψ₂ : ℝ × ℝ → ℝ}
    (h₁ : DifferentiableAt ℝ δψ₁ (0, 0)) (h₂ : DifferentiableAt ℝ δψ₂ (0, 0)) :
    modulationDeltaCu (δψ₁ + δψ₂) = modulationDeltaCu δψ₁ + modulationDeltaCu δψ₂ := by
  rw [modulationDeltaCu_def, partialZ_add h₁ h₂, modulationDeltaCu_def, modulationDeltaCu_def]; ring

/-- **First modulation equation (general convection strength $\varepsilon \in \mathbb{R}$)**:
if $\bar C + 2\varepsilon\bar\psi(0, 0) = 0$ and $(\bar C + \delta C) + \varepsilon u^z(0, 0) = 0$,
then $\delta C = -2\varepsilon\delta\psi(0, 0)$. -/
theorem eq_neg_two_mul_of_convectionVaried_stagnation {ε CBar δC : ℝ} {ψBar δψ : ℝ × ℝ → ℝ}
    (href : CBar + 2 * ε * ψBar (0, 0) = 0)
    (hpert : (CBar + δC) + ε * meridianVelZ (ψBar + δψ) (0, 0) = 0) :
    δC = -2 * ε * δψ (0, 0) := by rw [meridianVelZ_zero_left, Pi.add_apply] at hpert; linarith

/-- **First modulation equation ($\varepsilon = 1$)**: if $\bar C + 2\bar\psi(0, 0) = 0$ and
$(\bar C + \delta C) + u^z(0, 0) = 0$, then $\delta C = \mathrm{modulationDeltaC}\;\delta\psi$. -/
theorem eq_modulationDeltaC_of_stagnation {CBar δC : ℝ} {ψBar δψ : ℝ × ℝ → ℝ}
    (href : CBar + 2 * ψBar (0, 0) = 0)
    (hpert : (CBar + δC) + meridianVelZ (ψBar + δψ) (0, 0) = 0) : δC = modulationDeltaC δψ := by
  have h := eq_neg_two_mul_of_convectionVaried_stagnation (ε := 1)
    (by linarith : CBar + 2 * 1 * ψBar (0, 0) = 0) (by simpa using hpert)
  rw [modulationDeltaC_def]; linarith

/-- Closed three-component linearized operator $\mathcal{L}_\nabla$ obtained by substituting
$\delta C = \mathrm{modulationDeltaC}\;\delta\psi$ and
$\delta c_u = \mathrm{modulationDeltaCu}\;\delta\psi$ into `linearizedVec`. -/
def closedLinearizedVec (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ) :
    Fin 3 → (ℝ × ℝ → ℝ) :=
  linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ
    (modulationDeltaC δψ) (modulationDeltaCu δψ)

section ClosedAPI
variable (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar δu δω δψ : ℝ × ℝ → ℝ)
theorem closedLinearizedVec_def : closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ =
    linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ
      (modulationDeltaC δψ) (modulationDeltaCu δψ) := rfl
@[simp, grind =] theorem closedLinearizedVec_zero :
    closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ 0 =
      linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ
        (modulationDeltaC δψ) (modulationDeltaCu δψ) := rfl
@[simp, grind =] theorem closedLinearizedVec_one :
    closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ 1 =
      linearizedROp lam CBar cuBar cuRes uBar ψBar δu δψ
        (modulationDeltaC δψ) (modulationDeltaCu δψ) := rfl
@[simp, grind =] theorem closedLinearizedVec_two :
    closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ 2 =
      linearizedZOp lam CBar cuBar cuRes uBar ψBar δu δψ
        (modulationDeltaC δψ) (modulationDeltaCu δψ) := rfl
/-- Scalar homogeneity of `closedLinearizedVec` in $(\delta u, \delta\omega, \delta\psi)$. -/
theorem closedLinearizedVec_smul (c : ℝ) :
    closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (c • δu) (c • δω) (c • δψ) =
      c • closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar δu δω δψ := by
  rw [closedLinearizedVec_def, modulationDeltaC_smul, modulationDeltaCu_smul, linearizedVec_smul,
    closedLinearizedVec_def]
end ClosedAPI

section SecondModulation
variable {lam CBar cuBar cuRes : ℝ} {uBar ωBar ψBar : ℝ × ℝ → ℝ} {δu δω δψ : ℝ → ℝ × ℝ → ℝ}
  {δC δcu : ℝ → ℝ} {t : ℝ}
/-- **Second modulation equation**: under $\bar u(0, 0) \neq 0$, $\bar C + 2\bar\psi(0, 0) = 0$,
origin amplitude preservation, perturbed origin stagnation, $c_{u,\mathrm{res}} =
\mathrm{residualAmpOffset}$, and the $u$-equation at $(t, (0, 0))$ for differentiable
$\bar\psi, \delta\psi(t)$, $\delta c_u(t) = \mathrm{modulationDeltaCu}\;(\delta\psi\;t)$. -/
theorem eq_modulationDeltaCu_of_origin_normalization
    (hu0 : uBar (0, 0) ≠ 0) (href_stag : CBar + 2 * ψBar (0, 0) = 0)
    (hamp : ∀ s : ℝ, (uBar + δu s) (0, 0) = uBar (0, 0))
    (hstag : (CBar + δC t) + meridianVelZ (ψBar + δψ t) (0, 0) = 0)
    (hcuRes : cuRes = residualAmpOffset lam CBar cuBar uBar ψBar)
    (hψBar : DifferentiableAt ℝ ψBar (0, 0)) (hδψ : DifferentiableAt ℝ (δψ t) (0, 0))
    (hevol : deriv (fun s ↦ (uBar + δu s) (0, 0)) t +
        (lam * (0, 0).1 + meridianVelR (ψBar + δψ t) (0, 0)) * partialRho (uBar + δu t) (0, 0) +
        (lam * (0, 0).2 + (CBar + δC t) + meridianVelZ (ψBar + δψ t) (0, 0)) *
          partialZ (uBar + δu t) (0, 0) =
      2 * (uBar + δu t) (0, 0) * partialZ (ψBar + δψ t) (0, 0) +
        (cuBar + cuRes + δcu t) * (uBar + δu t) (0, 0)) :
    δcu t = modulationDeltaCu (δψ t) := by
  have hdt : deriv (fun s ↦ (uBar + δu s) (0, 0)) t = 0 := by
    rw [show (fun s ↦ (uBar + δu s) (0, 0)) = fun _ ↦ uBar (0, 0) from funext hamp]
    exact deriv_const t (uBar (0, 0))
  have hres0 : (2 * partialZ ψBar (0, 0) + cuBar + cuRes) * uBar (0, 0) = 0 := by
    rw [← recenteredResidualU_zero_zero_of_stagnation (lam := lam) href_stag, hcuRes]
    exact recenteredResidualU_zero_zero hu0
  rw [hdt, meridianVelR_zero_left, hamp t, partialZ_add hψBar hδψ] at hevol
  simp only [mul_zero, zero_add, hstag, zero_mul, add_zero] at hevol
  rcases mul_eq_zero.mp (show uBar (0, 0) * (δcu t + 2 * partialZ (δψ t) (0, 0)) = 0 by linarith)
    with h0 | hlin
  · exact absurd h0 hu0
  · rw [modulationDeltaCu_def]; linarith

/-- Under the origin stagnation and amplitude normalization conditions, `linearizedVec` reduces
identically to `closedLinearizedVec`. -/
theorem linearizedVec_eq_closedLinearizedVec_of_modulation
    (hu0 : uBar (0, 0) ≠ 0) (href_stag : CBar + 2 * ψBar (0, 0) = 0)
    (hamp : ∀ s : ℝ, (uBar + δu s) (0, 0) = uBar (0, 0))
    (hstag : (CBar + δC t) + meridianVelZ (ψBar + δψ t) (0, 0) = 0)
    (hcuRes : cuRes = residualAmpOffset lam CBar cuBar uBar ψBar)
    (hψBar : DifferentiableAt ℝ ψBar (0, 0)) (hδψ : DifferentiableAt ℝ (δψ t) (0, 0))
    (hevol : deriv (fun s ↦ (uBar + δu s) (0, 0)) t +
        (lam * (0, 0).1 + meridianVelR (ψBar + δψ t) (0, 0)) * partialRho (uBar + δu t) (0, 0) +
        (lam * (0, 0).2 + (CBar + δC t) + meridianVelZ (ψBar + δψ t) (0, 0)) *
          partialZ (uBar + δu t) (0, 0) =
      2 * (uBar + δu t) (0, 0) * partialZ (ψBar + δψ t) (0, 0) +
        (cuBar + cuRes + δcu t) * (uBar + δu t) (0, 0)) :
    linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t) (δC t) (δcu t) =
      closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t) := by
  rw [eq_modulationDeltaC_of_stagnation href_stag hstag,
    eq_modulationDeltaCu_of_origin_normalization hu0 href_stag hamp hstag hcuRes hψBar hδψ hevol,
    closedLinearizedVec_def]
end SecondModulation

private def quadProfile (a b c : ℝ) (q : ℝ × ℝ) : ℝ := a + b * q.2 + c * q.1 ^ 2
private lemma partialRho_quadProfile (a b c : ℝ) :
    partialRho (quadProfile a b c) = fun p ↦ 2 * c * p.1 := funext fun p ↦ by
  rw [partialRho_def]; dsimp only [quadProfile]
  exact (((hasDerivAt_const p.1 (a + b * p.2)).fun_add
    ((hasDerivAt_pow 2 p.1).const_mul c)).deriv).trans (by ring)
private lemma partialZ_quadProfile (a b c : ℝ) :
    partialZ (quadProfile a b c) = fun _ ↦ b := funext fun p ↦ by
  rw [partialZ_def]; dsimp only [quadProfile]
  exact ((((hasDerivAt_const p.2 a).fun_add ((hasDerivAt_id' p.2).const_mul b)).fun_add
    (hasDerivAt_const p.2 (c * p.1 ^ 2))).deriv).trans (by ring)
private lemma neg_axisymElliptic_quadProfile (a b c : ℝ) (q : ℝ × ℝ) :
    -axisymElliptic (quadProfile a b c) q = -8 * c := by
  have hrr : partialRho (partialRho (quadProfile a b c)) q = 2 * c := by
    rw [partialRho_quadProfile, partialRho_def]
    exact (((hasDerivAt_id' q.1).const_mul (2 * c)).deriv).trans (by ring)
  have hzz : partialZ (partialZ (quadProfile a b c)) q = 0 := by
    rw [partialZ_quadProfile, partialZ_def]; exact deriv_const q.2 b
  by_cases hq : q.1 = 0
  · simp [axisymElliptic_def, hq, hrr, hzz]; ring
  · rw [axisymElliptic_of_ne_zero hq, axisymEllipticOffAxis_apply, hrr, partialRho_quadProfile, hzz]
    field_simp [hq]; ring

/-- **Smooth non-zero joint benchmark**: smooth ($C^\infty$), radially even profiles and
time-dependent perturbations with $\bar u(0, 0) \neq 0$, non-zero raw residual, exact elliptic fit,
and non-zero $(\delta C, \delta c_u)$ simultaneously satisfying all perturbation, differentiated,
and modulation equations across $\mathbb{R} \times \mathbb{R}^2$. -/
theorem exists_smooth_nonzero_linearization_modulation_witness :
    ∃ (lam CBar cuBar cuRes : ℝ) (uBar ωBar ψBar : ℝ × ℝ → ℝ)
      (δu δω δψ : ℝ → ℝ × ℝ → ℝ) (δC δcu : ℝ → ℝ),
      ContDiff ℝ ∞ uBar ∧ ContDiff ℝ ∞ ωBar ∧ ContDiff ℝ ∞ ψBar ∧
      ContDiff ℝ ∞ (Function.uncurry δu) ∧ ContDiff ℝ ∞ (Function.uncurry δω) ∧
      ContDiff ℝ ∞ (Function.uncurry δψ) ∧
      IsRadiallyEven uBar ∧ IsRadiallyEven ωBar ∧ IsRadiallyEven ψBar ∧
      (∀ t, IsRadiallyEven (δu t) ∧ IsRadiallyEven (δω t) ∧ IsRadiallyEven (δψ t)) ∧
      uBar (0, 0) ≠ 0 ∧ rawResidualU lam CBar cuBar uBar ψBar (0, 0) ≠ 0 ∧
      cuRes = residualAmpOffset lam CBar cuBar uBar ψBar ∧ cuRes ≠ 0 ∧
      CBar + 2 * ψBar (0, 0) = 0 ∧
      (∀ t, δC t ≠ 0 ∧ δcu t ≠ 0 ∧ δC t = modulationDeltaC (δψ t) ∧
        δcu t = modulationDeltaCu (δψ t) ∧ (uBar + δu t) (0, 0) = uBar (0, 0) ∧
        (CBar + δC t) + meridianVelZ (ψBar + δψ t) (0, 0) = 0) ∧
      (∀ t q, -axisymElliptic ψBar q = ωBar q ∧ -axisymElliptic (δψ t) q = δω t q ∧
        (∀ i : Fin 3, deriv (fun s ↦ scaleConsistentVec (δω s) (δu s) i q) t =
          closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t) i q +
            nonlinearVec (δu t) (δω t) (δψ t) (δC t) (δcu t) i q +
            residualVec lam CBar cuBar cuRes uBar ωBar ψBar i q)) := by
  let lam : ℝ := 1 / 2; let CBar : ℝ := -2; let cuBar : ℝ := 1; let cuRes : ℝ := -1
  let uBar := quadProfile 1 0 1; let ωBar := quadProfile 8 0 0; let ψBar := quadProfile 1 0 (-1)
  let δu : ℝ → ℝ × ℝ → ℝ := fun t ↦ quadProfile 0 0 (Real.exp (-2 * t) - 1)
  let δω : ℝ → ℝ × ℝ → ℝ := fun t ↦ quadProfile (8 * (Real.exp (t / 2) - 1)) 0 0
  let δψ : ℝ → ℝ × ℝ → ℝ := fun t ↦ quadProfile (Real.exp (-t)) (-(1 / 2)) (1 - Real.exp (t / 2))
  let δC : ℝ → ℝ := fun t ↦ -2 * Real.exp (-t); let δcu : ℝ → ℝ := fun _ ↦ 1
  have hraw0 : rawResidualU lam CBar cuBar uBar ψBar (0, 0) = 1 := by
    simp [rawResidualU_apply, CBar, ψBar, partialZ_quadProfile, cuBar, uBar, quadProfile]
  have hcd_q (a b c : ℝ) : ContDiff ℝ ∞ (quadProfile a b c) :=
    (contDiff_const.add (contDiff_const.mul contDiff_snd)).add
      (contDiff_const.mul (contDiff_fst.pow 2))
  have hcd_δu : ContDiff ℝ ∞ (Function.uncurry δu) := by
    change ContDiff ℝ ∞ (fun w : ℝ × (ℝ × ℝ) ↦
      0 + 0 * w.2.2 + (Real.exp (-2 * w.1) - 1) * w.2.1 ^ 2); fun_prop
  have hcd_δω : ContDiff ℝ ∞ (Function.uncurry δω) := by
    change ContDiff ℝ ∞ (fun w : ℝ × (ℝ × ℝ) ↦
      8 * (Real.exp (w.1 / 2) - 1) + 0 * w.2.2 + 0 * w.2.1 ^ 2); fun_prop
  have hcd_δψ : ContDiff ℝ ∞ (Function.uncurry δψ) := by
    change ContDiff ℝ ∞ (fun w : ℝ × (ℝ × ℝ) ↦
      Real.exp (-w.1) + -(1 / 2 : ℝ) * w.2.2 + (1 - Real.exp (w.1 / 2)) * w.2.1 ^ 2); fun_prop
  have hmod (t : ℝ) : δC t ≠ 0 ∧ δcu t ≠ 0 ∧ δC t = modulationDeltaC (δψ t) ∧
      δcu t = modulationDeltaCu (δψ t) ∧ (uBar + δu t) (0, 0) = uBar (0, 0) ∧
      (CBar + δC t) + meridianVelZ (ψBar + δψ t) (0, 0) = 0 :=
    ⟨mul_ne_zero (by norm_num) (Real.exp_ne_zero _), one_ne_zero,
      by simp [δC, modulationDeltaC_def, δψ, quadProfile],
      by simp [δcu, modulationDeltaCu_def, δψ, partialZ_quadProfile],
      by simp [uBar, δu, quadProfile], by simp [CBar, δC, ψBar, δψ, quadProfile]; ring⟩
  have hu_evol (t : ℝ) (p : ℝ × ℝ) : deriv (fun s ↦ δu s p) t =
      linearizedUOp lam CBar cuBar cuRes uBar ψBar (δu t) (δψ t) (δC t) (δcu t) p +
        nonlinearURem (δu t) (δψ t) (δC t) (δcu t) p +
        recenteredResidualU lam CBar cuBar cuRes uBar ψBar p := by
    have hd := ((((hasDerivAt_id' t).const_mul (-2)).exp).sub_const 1).mul_const (p.1 ^ 2)
    rw [show (fun s ↦ δu s p) = fun s ↦ (Real.exp (-2 * s) - 1) * p.1 ^ 2 by
      ext s; simp [δu, quadProfile], hd.deriv]
    simp only [linearizedUOp_apply, nonlinearURem_apply, recenteredResidualU_apply,
      rawResidualU_apply, refTransportR_apply, refTransportZ_apply, meridianVelR_apply,
      meridianVelZ_apply, uBar, ψBar, δu, δψ, partialRho_quadProfile, partialZ_quadProfile,
      quadProfile, lam, CBar, cuBar, cuRes, δC, δcu]; ring
  have hω_evol (t : ℝ) (p : ℝ × ℝ) : deriv (fun s ↦ δω s p) t =
      linearizedVortOp lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t) (δC t) (δcu t) p +
        nonlinearVortRem (δu t) (δω t) (δψ t) (δC t) (δcu t) p +
        recenteredResidualVort lam CBar cuBar cuRes uBar ωBar ψBar p := by
    have hd := ((((hasDerivAt_id' t).div_const 2).exp).sub_const 1).const_mul 8
    rw [show (fun s ↦ δω s p) = fun s ↦ 8 * (Real.exp (s / 2) - 1) by
      ext s; simp [δω, quadProfile], hd.deriv]
    simp only [linearizedVortOp_apply, nonlinearVortRem_apply, recenteredResidualVort_apply,
      rawResidualVort_apply, refTransportR_apply, refTransportZ_apply, meridianVelR_apply,
      meridianVelZ_apply, uBar, ωBar, ψBar, δu, δω, δψ, partialRho_quadProfile,
      partialZ_quadProfile, quadProfile, lam, CBar, cuBar, cuRes, δC, δcu]; ring
  refine ⟨lam, CBar, cuBar, cuRes, uBar, ωBar, ψBar, δu, δω, δψ, δC, δcu,
    hcd_q 1 0 1, hcd_q 8 0 0, hcd_q 1 0 (-1), hcd_δu, hcd_δω, hcd_δψ,
    fun r z ↦ by simp [uBar, quadProfile], fun r z ↦ by simp [ωBar, quadProfile],
    fun r z ↦ by simp [ψBar, quadProfile],
    fun t ↦ ⟨fun r z ↦ by simp [δu, quadProfile], fun r z ↦ by simp [δω, quadProfile],
      fun r z ↦ by simp [δψ, quadProfile]⟩,
    by simp [uBar, quadProfile], by rw [hraw0]; exact one_ne_zero,
    by rw [residualAmpOffset_def, hraw0]; simp [cuRes, uBar, quadProfile], by norm_num [cuRes],
    by simp [CBar, ψBar, quadProfile], hmod,
    fun t q ↦ ⟨(neg_axisymElliptic_quadProfile _ _ _ q).trans (by simp [ωBar, quadProfile]),
      (neg_axisymElliptic_quadProfile _ _ _ q).trans (by simp [δω, quadProfile]; ring),
      fun i ↦ ?_⟩⟩
  rw [← show linearizedVec lam CBar cuBar cuRes uBar ωBar ψBar
      (δu t) (δω t) (δψ t) (δC t) (δcu t) =
      closedLinearizedVec lam CBar cuBar cuRes uBar ωBar ψBar (δu t) (δω t) (δψ t) by
    rw [(hmod t).2.2.1, (hmod t).2.2.2.1, closedLinearizedVec_def]]
  exact scaleConsistentVec_evol ((hcd_q 1 0 1).contDiffAt.of_le (by simp))
    ((hcd_q 1 0 (-1)).contDiffAt.of_le (by simp))
    ((hcd_δu.contDiffAt (x := (t, q))).of_le (by simp))
    (contDiffAt_slice_of_uncurry ((hcd_δψ.contDiffAt (x := (t, q))).of_le (by simp)))
    (hω_evol t q) (Eventually.of_forall (hu_evol t)) i

end Papers.arxiv_2609_10867
end
