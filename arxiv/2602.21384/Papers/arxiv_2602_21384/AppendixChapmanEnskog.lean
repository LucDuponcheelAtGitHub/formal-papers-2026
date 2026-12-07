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

public import Papers.arxiv_2602_21384.MaxwellianMoments
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# First-Order Chapman–Enskog Expansion and Gaussian Fourth/Sixth Moments

Formalizes Appendix A and Section 6.1 of
`arXiv:2602.21384v2`: streaming derivation of `firstOrderCorrection` along compressible Euler
flow, integrability and `HasZeroHydroMoments` solvability, fourth-order Isserlis contraction and
sixth-order thermal radial moments, quadratic entropy production, and Navier–Stokes closures.

## Main declarations

- `Papers.arxiv_2602_21384.kineticDerivScalar_eq_materialDerivScalar_add`,
  `Papers.arxiv_2602_21384.kineticDerivVec_eq_materialDerivVec_add`,
  `Papers.arxiv_2602_21384.kineticDerivScalar_localMaxwellian_eq_mul_log`,
  `Papers.arxiv_2602_21384.kineticDerivScalar_log_localMaxwellian_euler`,
  `Papers.arxiv_2602_21384.neg_tau_kineticDerivScalar_localMaxwellian_eq_firstOrderCorrection`.
- `Papers.arxiv_2602_21384.integrable_firstOrderCorrection`,
  `Papers.arxiv_2602_21384.integrable_smul_vel_firstOrderCorrection`,
  `Papers.arxiv_2602_21384.integrable_norm_sq_firstOrderCorrection`,
  `Papers.arxiv_2602_21384.hasZeroHydroMoments_firstOrderCorrection`,
  `Papers.arxiv_2602_21384.integral_firstOrderCorrection_mul_log_localMaxwellian`.
- `Papers.arxiv_2602_21384.integral_vecOuter_inner_mul_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_viscous_sq_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_viscous_sq_idealGas`,
  `Papers.arxiv_2602_21384.thermalAuxVec`,
  `Papers.arxiv_2602_21384.thermalAuxVec_def`, `Papers.arxiv_2602_21384.thermalAuxVec_apply`,
  `Papers.arxiv_2602_21384.integral_thermalAuxVec_inner_eq_zero`,
  `Papers.arxiv_2602_21384.integral_norm_sq_thermalAuxVec_localMaxwellian`,
  `Papers.arxiv_2602_21384.thermal_isotropy_lhs_erratum_ne`,
  `Papers.arxiv_2602_21384.integral_thermalAuxVec_inner_sq_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_thermal_sq_localMaxwellian`,
  `Papers.arxiv_2602_21384.integral_thermal_sq_idealGas`.
- `Papers.arxiv_2602_21384.integral_viscous_mul_thermal_localMaxwellian_eq_zero`,
  `Papers.arxiv_2602_21384.firstOrderEntropyProduction_quadratic`,
  `Papers.arxiv_2602_21384.cauchyStress_firstOrder_ce`,
  `Papers.arxiv_2602_21384.heatFlux_firstOrder_ce`.

## Source correspondence

- `paper.tex` (`arXiv:2602.21384v2`), Section 6.1
  (`\label{sec:FirstOrder}`, `paper.tex:840–900`) and Appendix A (`\label{appendix_CE}`,
  `paper.tex:1229–1322`).

## Formalization Notes

- Appendix A rotational-isotropy display (`paper.tex:1313`): the left-hand side writes
  $\mathbb{E}[g(\vec{w}) \cdot \vec{a}]$ without squaring the inner product, whereas the preceding
  line (`paper.tex:1309`) and substitution (`paper.tex:1317`) use $\mathbb{E}[(g(\vec{w}) \cdot
  \vec{a})^2]$. For $m, \rho, e > 0$ and $a \neq 0$, `thermal_isotropy_lhs_erratum_ne` proves the
  unsquared integral vanishes and differs from the right-hand side, while
  `integral_thermalAuxVec_inner_sq_localMaxwellian` proves the repaired squared identity.
-/

public section

namespace Papers.arxiv_2602_21384

open MeasureTheory Matrix Real Filter Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "ev" => Filter.Eventually.of_forall
local notation "f0" => localMaxwellian
local notation "f1" => firstOrderCorrection
local notation "dev" => Elasticity.deviatoric

private noncomputable def e3 (j : Fin 3) : V3 := EuclideanSpace.single j 1
private lemma frob_one_left (A : Mat3) : ⟪(1 : Mat3), A⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  simp only [Matrix.one_apply, Matrix.diag_apply, Fin.sum_univ_three, ite_true]; norm_num
private lemma frob_symm_strain {S : Mat3} (hS : S.IsSymm) (H : Mat3) :
    ⟪S, H⟫_ℝ = ⟪S, Matrix.infinitesimalStrain H⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.infinitesimalStrain_apply, Fin.sum_univ_three,
    hS.apply 0 1, hS.apply 0 2, hS.apply 1 2]; ring
private lemma frob_vecOuter_one (w : V3) : ⟪vecOuter w w, (1 : Mat3)⟫_ℝ = ‖w‖ ^ 2 := by
  rw [real_inner_comm, frob_one_left, trace_vecOuter_self]
private lemma inner_e3 (w : V3) (i : Fin 3) : ⟪w, e3 i⟫_ℝ = w i := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; fin_cases i <;> simp [e3, EuclideanSpace.single]
private lemma int_add {f g : V3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun v ↦ f v + g v) := hf.add hg
private lemma int_sub {f g : V3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun v ↦ f v - g v) := hf.sub hg
private lemma ig_add {f g : V3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ v, f v + g v) = (∫ v, f v) + ∫ v, g v := integral_add hf hg
private lemma ig_sub {f g : V3 → ℝ} (hf : Integrable f) (hg : Integrable g) :
    (∫ v, f v - g v) = (∫ v, f v) - ∫ v, g v := integral_sub hf hg

/-! ### Appendix A Streaming Operators and Compressible Euler Derivation -/

/-- Decomposition of the scalar kinetic streaming operator into material time derivative plus
peculiar-velocity advection (`paper.tex:1250`). -/
theorem kineticDerivScalar_eq_materialDerivScalar_add (v : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    kineticDerivScalar v φ x t =
      materialDerivScalar u φ x t + ⟪v - u x t, spatialGradScalar (fun y ↦ φ y t) x⟫_ℝ := by
  rw [kineticDerivScalar_apply, materialDerivScalar_apply, inner_sub_left]; ring

/-- Decomposition of the vector kinetic streaming operator into vector material derivative plus
peculiar-velocity directional derivative (`paper.tex:1250`). -/
theorem kineticDerivVec_eq_materialDerivVec_add (v : EuclideanSpace ℝ (Fin 3))
    (u F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    kineticDerivVec v F x t =
      materialDerivVec u F x t +
        (Matrix.deformationMatrix (fun y ↦ F y t) x).toEuclideanLin (v - u x t) := by
  rw [kineticDerivVec_apply, materialDerivVec_def, map_sub]; abel

private lemma log_f0_nhds {E : Type*} [TopologicalSpace E] {m : ℝ} {ρ es : E → ℝ} (us : E → V3)
    {z : E} (v : V3) (hm : 0 < m) (hρ0 : 0 < ρ z) (he0 : 0 < es z) (hρ : ContinuousAt ρ z)
    (he : ContinuousAt es z) :
    (fun s ↦ Real.log (f0 m (ρ s) (us s) (es s) v)) =ᶠ[𝓝 z] fun s ↦
      Real.log (ρ s / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * es s) -
        ‖v - us s‖ ^ 2 / ((4 / 3 : ℝ) * es s) := by
  filter_upwards [hρ.eventually (lt_mem_nhds hρ0), he.eventually (lt_mem_nhds he0)] with s hρs hes
  exact log_localMaxwellian hm hρs hes (us s) v

private lemma hasDerivAt_log_f0_curve {m : ℝ} {ρs es : ℝ → ℝ} {us : ℝ → V3} {t₀ : ℝ} (v : V3)
    (hm : 0 < m) (hρ0 : 0 < ρs t₀) (he0 : 0 < es t₀) (hρ : DifferentiableAt ℝ ρs t₀)
    (hu : DifferentiableAt ℝ us t₀) (he : DifferentiableAt ℝ es t₀) :
    HasDerivAt (fun s ↦ Real.log (f0 m (ρs s) (us s) (es s) v))
      (deriv ρs t₀ / ρs t₀ - (3 / 2 : ℝ) * (deriv es t₀ / es t₀) +
        (3 / (2 * es t₀)) * ⟪v - us t₀, deriv us t₀⟫_ℝ +
        (3 * ‖v - us t₀‖ ^ 2 / (4 * (es t₀) ^ 2)) * deriv es t₀) t₀ := by
  have hm0 := hm.ne'; have hρ' := hρ0.ne'; have he' := he0.ne'
  have hc : (4 / 3 : ℝ) * Real.pi ≠ 0 := by positivity
  have h1 : HasDerivAt (fun s ↦ Real.log (ρs s / m)) (deriv ρs t₀ / ρs t₀) t₀ := by
    convert (hρ.hasDerivAt.div_const m).log (div_pos hρ0 hm).ne' using 1; field_simp
  have h2 : HasDerivAt (fun s ↦ (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * es s))
      ((3 / 2 : ℝ) * (deriv es t₀ / es t₀)) t₀ := by
    convert ((he.hasDerivAt.const_mul ((4 / 3 : ℝ) * Real.pi)).log (by positivity)).const_mul
      (3 / 2 : ℝ) using 1; field_simp
  have hn : HasDerivAt (fun s ↦ ‖v - us s‖ ^ 2) (-2 * ⟪v - us t₀, deriv us t₀⟫_ℝ) t₀ := by
    convert (hu.hasDerivAt.const_sub v).norm_sq using 1; rw [inner_neg_right]; ring
  have h3 : HasDerivAt (fun s ↦ ‖v - us s‖ ^ 2 / ((4 / 3 : ℝ) * es s))
      (-(3 / (2 * es t₀)) * ⟪v - us t₀, deriv us t₀⟫_ℝ -
        (3 * ‖v - us t₀‖ ^ 2 / (4 * (es t₀) ^ 2)) * deriv es t₀) t₀ := by
    convert hn.div (he.hasDerivAt.const_mul (4 / 3 : ℝ)) (by positivity) using 1; field_simp; ring
  exact (((h1.sub h2).sub h3).congr_of_eventuallyEq
    (log_f0_nhds us v hm hρ0 he0 hρ.continuousAt he.continuousAt)).congr_deriv (by ring)

private lemma hasFDerivAt_log_f0_x {m : ℝ} {ρ e : V3 → ℝ → ℝ} {u : V3 → ℝ → V3} {x : V3} {t : ℝ}
    (v : V3) (hm : 0 < m) (hρ0 : 0 < ρ x t) (he0 : 0 < e x t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x) :
    HasFDerivAt (fun y ↦ Real.log (f0 m (ρ y t) (u y t) (e y t) v))
      ((ρ x t)⁻¹ • fderiv ℝ (fun y ↦ ρ y t) x - (3 / (2 * e x t)) • fderiv ℝ (fun y ↦ e y t) x +
        (3 / (2 * e x t)) • (innerSL ℝ (v - u x t)).comp (fderiv ℝ (fun y ↦ u y t) x) +
        (3 * ‖v - u x t‖ ^ 2 / (4 * (e x t) ^ 2)) • fderiv ℝ (fun y ↦ e y t) x) x := by
  have hm0 := hm.ne'; have hρ' := hρ0.ne'; have he' := he0.ne'
  have hc : (4 / 3 : ℝ) * Real.pi ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun y ↦ Real.log (ρ y t / m)) ((ρ x t)⁻¹ • fderiv ℝ (fun y ↦ ρ y t) x) x :=
    (((hρ_x.hasFDerivAt.mul_const m⁻¹).congr_of_eventuallyEq
      (ev fun _ ↦ div_eq_mul_inv _ _)).log (div_pos hρ0 hm).ne').congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul]; field_simp)
  have h2 : HasFDerivAt (fun y ↦ (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e y t))
      ((3 / (2 * e x t)) • fderiv ℝ (fun y ↦ e y t) x) x :=
    (((he_x.hasFDerivAt.const_mul ((4 / 3 : ℝ) * Real.pi)).log
      (by positivity)).const_mul (3 / 2 : ℝ)).congr_fderiv
        (by ext z; simp only [smul_apply, smul_eq_mul]; field_simp)
  have hnorm : HasFDerivAt (fun y ↦ ‖v - u y t‖ ^ 2)
      ((-2 : ℝ) • (innerSL ℝ (v - u x t)).comp (fderiv ℝ (fun y ↦ u y t) x)) x :=
    (hu_x.hasFDerivAt.const_sub v).norm_sq.congr_fderiv (by
      ext z; simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, map_neg]; ring)
  have hinv : HasFDerivAt (fun y ↦ ((4 / 3 : ℝ) * e y t)⁻¹)
      ((-((4 / 3 : ℝ) * e x t) ^ 2)⁻¹ • ((4 / 3 : ℝ) • fderiv ℝ (fun y ↦ e y t) x)) x :=
    ((hasFDerivAt_inv (x := (4 / 3 : ℝ) * e x t) (by positivity)).comp x
      (he_x.hasFDerivAt.const_mul (4 / 3 : ℝ))).congr_fderiv (by
        ext z; simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring)
  have h3 : HasFDerivAt (fun y ↦ ‖v - u y t‖ ^ 2 / ((4 / 3 : ℝ) * e y t))
      ((-(3 / (2 * e x t))) • (innerSL ℝ (v - u x t)).comp (fderiv ℝ (fun y ↦ u y t) x) -
        (3 * ‖v - u x t‖ ^ 2 / (4 * (e x t) ^ 2)) • fderiv ℝ (fun y ↦ e y t) x) x :=
    ((hnorm.mul hinv).congr_of_eventuallyEq (ev fun _ ↦ div_eq_mul_inv _ _)).congr_fderiv
      (by ext z; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp,
            Function.comp_apply, innerSL_apply_apply, smul_eq_mul]; field_simp; ring)
  exact (((h1.sub h2).sub h3).congr_of_eventuallyEq
    (log_f0_nhds (fun y ↦ u y t) v hm hρ0 he0 hρ_x.continuousAt he_x.continuousAt)).congr_fderiv
      (by ext z; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp,
            Function.comp_apply, innerSL_apply_apply, smul_eq_mul]; ring)

/-- Logarithmic streaming chain rule (`paper.tex:1252`):
$D_{\vec{v}} f^{(0)} = f^{(0)} D_{\vec{v}} \log f^{(0)}$. -/
theorem kineticDerivScalar_localMaxwellian_eq_mul_log {m : ℝ}
    {ρ e : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (v : EuclideanSpace ℝ (Fin 3))
    (hm : 0 < m) (hρ_pos : 0 < ρ x t) (he_pos : 0 < e x t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hρ_t : DifferentiableAt ℝ (ρ x) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x) (hu_t : DifferentiableAt ℝ (u x) t)
    (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x) (he_t : DifferentiableAt ℝ (e x) t) :
    kineticDerivScalar v (fun y s ↦ localMaxwellian m (ρ y s) (u y s) (e y s) v) x t =
      localMaxwellian m (ρ x t) (u x t) (e x t) v *
        kineticDerivScalar v
          (fun y s ↦ Real.log (localMaxwellian m (ρ y s) (u y s) (e y s) v)) x t := by
  set L : V3 → ℝ → ℝ := fun y s ↦ Real.log (f0 m (ρ y s) (u y s) (e y s) v)
  have hexp_t : (fun s ↦ f0 m (ρ x s) (u x s) (e x s) v) =ᶠ[𝓝 t] fun s ↦ Real.exp (L x s) := by
    filter_upwards [hρ_t.continuousAt.eventually (lt_mem_nhds hρ_pos),
      he_t.continuousAt.eventually (lt_mem_nhds he_pos)] with s hρs hes
    exact (Real.exp_log (localMaxwellian_pos hm hρs hes (u x s) v)).symm
  have hexp_x : (fun y ↦ f0 m (ρ y t) (u y t) (e y t) v) =ᶠ[𝓝 x] fun y ↦ Real.exp (L y t) := by
    filter_upwards [hρ_x.continuousAt.eventually (lt_mem_nhds hρ_pos),
      he_x.continuousAt.eventually (lt_mem_nhds he_pos)] with y hρy hey
    exact (Real.exp_log (localMaxwellian_pos hm hρy hey (u y t) v)).symm
  have hdt : deriv (fun s ↦ f0 m (ρ x s) (u x s) (e x s) v) t =
      f0 m (ρ x t) (u x t) (e x t) v * deriv (L x) t := by
    have hdL := hasDerivAt_log_f0_curve v hm hρ_pos he_pos hρ_t hu_t he_t
    rw [hexp_t.deriv_eq, (hdL.differentiableAt.hasDerivAt.exp).deriv,
      Real.exp_log (localMaxwellian_pos hm hρ_pos he_pos (u x t) v)]
  have hgx : spatialGradScalar (fun y ↦ f0 m (ρ y t) (u y t) (e y t) v) x =
      f0 m (ρ x t) (u x t) (e x t) v • spatialGradScalar (fun y ↦ L y t) x := by
    have hfL := hasFDerivAt_log_f0_x v hm hρ_pos he_pos hρ_x hu_x he_x
    ext j; simp only [spatialGradScalar_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hexp_x.fderiv_eq, (hfL.differentiableAt.hasFDerivAt.exp).fderiv,
      smul_apply, smul_eq_mul, Real.exp_log (localMaxwellian_pos hm hρ_pos he_pos (u x t) v)]
  rw [kineticDerivScalar_apply, kineticDerivScalar_apply, hdt, hgx, inner_smul_right]; ring

/-- Evaluation of $D_{\vec{v}} \log f^{(0)}$ along compressible Euler flow at $(x, t)$
(`paper.tex:1274–1276`). -/
theorem kineticDerivScalar_log_localMaxwellian_euler {m : ℝ}
    {ρ e : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (v : EuclideanSpace ℝ (Fin 3))
    (hm : 0 < m) (hρ_pos : 0 < ρ x t) (he_pos : 0 < e x t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hρ_t : DifferentiableAt ℝ (ρ x) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x) (hu_t : DifferentiableAt ℝ (u x) t)
    (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x) (he_t : DifferentiableAt ℝ (e x) t)
    (hEuler_mass : materialDerivScalar u ρ x t = -ρ x t * fderivDivergence (fun y ↦ u y t) x)
    (hEuler_mom : ρ x t • materialDerivVec u u x t =
      -spatialGradScalar (fun y ↦ (2 / 3 : ℝ) * ρ y t * e y t) x)
    (hEuler_energy : ρ x t * materialDerivScalar u e x t =
      -((2 / 3 : ℝ) * ρ x t * e x t) * fderivDivergence (fun y ↦ u y t) x) :
    kineticDerivScalar v
        (fun y s ↦ Real.log (localMaxwellian m (ρ y s) (u y s) (e y s) v)) x t =
      (3 / 2 : ℝ) *
          (⟪Elasticity.deviatoric (vecOuter (v - u x t) (v - u x t)),
              Elasticity.deviatoric
                (Matrix.infinitesimalStrain (Matrix.deformationMatrix (fun y ↦ u y t) x))⟫_ℝ /
            e x t) +
        ((3 / 4 : ℝ) * (‖v - u x t‖ ^ 2 / e x t) - (5 / 2 : ℝ)) *
          ⟪v - u x t, (e x t)⁻¹ • spatialGradScalar (fun y ↦ e y t) x⟫_ℝ := by
  set w := v - u x t; set H := Matrix.deformationMatrix (fun y ↦ u y t) x
  set D := Matrix.infinitesimalStrain H; set gRho := spatialGradScalar (fun y ↦ ρ y t) x
  set gE := spatialGradScalar (fun y ↦ e y t) x; set divU := fderivDivergence (fun y ↦ u y t) x
  have hρ0 := hρ_pos.ne'; have he0 := he_pos.ne'
  have hgx : spatialGradScalar (fun y ↦ Real.log (f0 m (ρ y t) (u y t) (e y t) v)) x =
      (ρ x t)⁻¹ • gRho - (3 / (2 * e x t)) • gE +
        (3 / (2 * e x t)) • (WithLp.toLp 2 fun j ↦ ⟪w, H.toEuclideanLin (e3 j)⟫_ℝ) +
        (3 * ‖w‖ ^ 2 / (4 * (e x t) ^ 2)) • gE := by
    ext j; simp only [spatialGradScalar_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]
    rw [(hasFDerivAt_log_f0_x v hm hρ_pos he_pos hρ_x hu_x he_x).fderiv]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, innerSL_apply_apply, smul_eq_mul]
    change _ * _ - _ * _ + _ * ⟪w, (fderiv ℝ (fun y ↦ u y t) x) (e3 j)⟫_ℝ + _ = _
    rw [← Matrix.deformationMatrix_mulVec (fun y ↦ u y t) x (e3 j)]
    simp only [w, H, gRho, gE, spatialGradScalar_apply]
  have hsum_v : ⟪v, WithLp.toLp 2 fun j ↦ ⟪w, H.toEuclideanLin (e3 j)⟫_ℝ⟫_ℝ =
      ⟪w, H.toEuclideanLin v⟫_ℝ := by
    have hvd : v = ∑ j : Fin 3, v j • e3 j := by
      ext i; fin_cases i <;> simp [Fin.sum_univ_three, e3, EuclideanSpace.single]
    conv_rhs => rw [hvd, map_sum, inner_sum]
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right]; simp [mul_comm]
  have hut : ⟪w, deriv (u x) t⟫_ℝ = -((2 * e x t) / (3 * ρ x t)) * ⟪w, gRho⟫_ℝ -
      (2 / 3 : ℝ) * ⟪w, gE⟫_ℝ + ⟪vecOuter w w, D⟫_ℝ - ⟪w, H.toEuclideanLin v⟫_ℝ := by
    have hkv := congrArg (fun z ↦ ⟪w, z⟫_ℝ) (kineticDerivVec_eq_materialDerivVec_add v u u x t)
    have hdu : deriv (u x) t = WithLp.toLp 2 fun i ↦ deriv (fun s ↦ u x s i) t := by
      ext i; exact (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        hu_t.hasDerivAt).deriv).symm
    simp only [kineticDerivVec_apply, inner_add_right] at hkv
    rw [← hdu, ← frobenius_inner_vecOuter w w H, frob_symm_strain (isSymm_vecOuter_self w) H] at hkv
    have hpgrad : spatialGradScalar (fun y ↦ (2 / 3 : ℝ) * ρ y t * e y t) x =
        ((2 / 3 : ℝ) * e x t) • gRho + ((2 / 3 : ℝ) * ρ x t) • gE := by
      have hm := (hρ_x.hasFDerivAt.const_mul (2 / 3 : ℝ)).mul he_x.hasFDerivAt
      ext j; simp only [spatialGradScalar_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change fderiv ℝ (fun y ↦ ((fun z ↦ (2 / 3 : ℝ) * ρ z t) * fun z ↦ e z t) y) x (e3 j) = _
      rw [hm.fderiv]; simp [gRho, gE, e3, smul_eq_mul]; ring
    have hmom := congrArg (fun z ↦ (ρ x t)⁻¹ * ⟪w, z⟫_ℝ) hEuler_mom
    rw [hpgrad] at hmom
    simp only [inner_smul_right, inner_neg_right, inner_add_right, inv_mul_cancel_left₀ hρ0] at hmom
    have hmom' : ⟪w, materialDerivVec u u x t⟫_ℝ =
        -((2 * e x t) / (3 * ρ x t)) * ⟪w, gRho⟫_ℝ - (2 / 3 : ℝ) * ⟪w, gE⟫_ℝ := by
      rw [hmom]; field_simp; ring
    linarith
  have hrho_kin : deriv (ρ x) t = -ρ x t * divU + ⟪w, gRho⟫_ℝ - ⟪v, gRho⟫_ℝ := by
    have h := kineticDerivScalar_eq_materialDerivScalar_add v u ρ x t
    rw [kineticDerivScalar_apply, hEuler_mass] at h; linarith
  have he_kin : deriv (e x) t = -(2 / 3 : ℝ) * e x t * divU + ⟪w, gE⟫_ℝ - ⟪v, gE⟫_ℝ := by
    have hm : materialDerivScalar u e x t = -(2 / 3 : ℝ) * e x t * divU :=
      mul_left_cancel₀ hρ0 (by linear_combination hEuler_energy)
    have h := kineticDerivScalar_eq_materialDerivScalar_add v u e x t
    rw [kineticDerivScalar_apply, hm] at h; linarith
  have htr : H.trace = divU := by
    rw [Matrix.trace]; dsimp only [divU]; rw [fderivDivergence_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrArg (fun L : V3 →L[ℝ] ℝ ↦ L (e3 i))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu_x.hasFDerivAt).fderiv
    have hv := congrFun (congrArg WithLp.ofLp
      (Matrix.deformationMatrix_mulVec (fun y ↦ u y t) x (e3 i))) i
    change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun y ↦ u y t) x (e3 i) =
      (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ (fun y ↦ u y t) x (e3 i)) at hi
    rw [show fderiv ℝ (fun y ↦ u y t i) x (EuclideanSpace.single i 1) =
      fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fun y ↦ u y t) x (e3 i) from rfl, hi]
    change _ = (fderiv ℝ (fun y ↦ u y t) x (e3 i)).ofLp i; rw [← hv]
    change H i i = (H.toEuclideanLin (e3 i)).ofLp i
    rw [Matrix.toLpLin_apply]; simp only [Matrix.mulVec_apply]
    fin_cases i <;> simp [e3, EuclideanSpace.single]
  have hdev : ⟪dev (vecOuter w w), dev D⟫_ℝ =
      ⟪vecOuter w w, D⟫_ℝ - (1 / 3 : ℝ) * divU * ‖w‖ ^ 2 := by
    rw [← Elasticity.frobenius_inner_deviatoric_right, Elasticity.deviatoric_def, inner_sub_right]
    conv_lhs => arg 2; rw [real_inner_comm]
    rw [Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, frob_one_left, trace_vecOuter_self, Matrix.trace_infinitesimalStrain H,
      htr]; simp only [Fintype.card_fin, Nat.cast_ofNat]; ring
  rw [kineticDerivScalar_apply, (hasDerivAt_log_f0_curve v hm hρ_pos he_pos hρ_t hu_t he_t).deriv,
    hgx]; simp only [inner_add_right, inner_sub_right, inner_smul_right, hsum_v]
  change _ = (3 / 2 : ℝ) * (⟪dev (vecOuter w w), dev D⟫_ℝ / e x t) +
    ((3 / 4 : ℝ) * (‖w‖ ^ 2 / e x t) - (5 / 2 : ℝ)) * ((e x t)⁻¹ * ⟪w, gE⟫_ℝ)
  rw [show v - u x t = w from rfl, hut, hrho_kin, he_kin, hdev]; field_simp; ring

/-- Recovery of the explicit first-order Chapman–Enskog perturbation
$f^{(1)} = -\tilde{\tau} D_{\vec{v}} f^{(0)}$ along compressible Euler flow
(`paper.tex:1237, 1279`). -/
theorem neg_tau_kineticDerivScalar_localMaxwellian_eq_firstOrderCorrection
    {m : ℝ} {ρ e : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (τTilde : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (hm : 0 < m) (hρ_pos : 0 < ρ x t) (he_pos : 0 < e x t)
    (hρ_x : DifferentiableAt ℝ (fun y ↦ ρ y t) x) (hρ_t : DifferentiableAt ℝ (ρ x) t)
    (hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x) (hu_t : DifferentiableAt ℝ (u x) t)
    (he_x : DifferentiableAt ℝ (fun y ↦ e y t) x) (he_t : DifferentiableAt ℝ (e x) t)
    (hEuler_mass : materialDerivScalar u ρ x t = -ρ x t * fderivDivergence (fun y ↦ u y t) x)
    (hEuler_mom : ρ x t • materialDerivVec u u x t =
      -spatialGradScalar (fun y ↦ (2 / 3 : ℝ) * ρ y t * e y t) x)
    (hEuler_energy : ρ x t * materialDerivScalar u e x t =
      -((2 / 3 : ℝ) * ρ x t * e x t) * fderivDivergence (fun y ↦ u y t) x) :
    -τTilde * kineticDerivScalar v (fun y s ↦ localMaxwellian m (ρ y s) (u y s) (e y s) v) x t =
      firstOrderCorrection τTilde m (ρ x t) (u x t) (e x t)
        (Matrix.infinitesimalStrain (Matrix.deformationMatrix (fun y ↦ u y t) x))
        (spatialGradScalar (fun y ↦ e y t) x) v := by
  rw [kineticDerivScalar_localMaxwellian_eq_mul_log v hm hρ_pos he_pos hρ_x hρ_t hu_x hu_t he_x
      he_t,
    kineticDerivScalar_log_localMaxwellian_euler v hm hρ_pos he_pos hρ_x hρ_t hu_x hu_t he_x he_t
      hEuler_mass hEuler_mom hEuler_energy, firstOrderCorrection_apply]
  ring

/-! ### Polynomial-Maxwellian Integrability, Symmetry, and Fourth/Sixth Moments -/

/-- Auxiliary peculiar-velocity vector field
$g(w) = \left(\frac{3}{4} \frac{\lVert w \rVert^2}{e} - \frac{5}{2}\right) w$ for the thermal
Chapman–Enskog perturbation (`paper.tex:1307`). -/
noncomputable def thermalAuxVec (e : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ((3 / 4 : ℝ) * (‖w‖ ^ 2 / e) - (5 / 2 : ℝ)) • w

theorem thermalAuxVec_def (e : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    thermalAuxVec e w = ((3 / 4 : ℝ) * (‖w‖ ^ 2 / e) - (5 / 2 : ℝ)) • w := by rfl

@[simp, grind =]
theorem thermalAuxVec_apply (e : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    thermalAuxVec e w = ((3 / 4 : ℝ) * (‖w‖ ^ 2 / e) - (5 / 2 : ℝ)) • w := by rfl

private def PolyInt (m ρ : ℝ) (u : V3) (e : ℝ) (P : V3 → ℝ) : Prop :=
  ∀ k : Fin 3 → ℕ, Integrable (fun v ↦ monomialEval k (v - u) * P v * f0 m ρ u e v)

private lemma PolyInt.int {m ρ e : ℝ} {u : V3} {P : V3 → ℝ} (hP : PolyInt m ρ u e P) :
    Integrable (fun v ↦ P v * f0 m ρ u e v) :=
  (hP 0).congr (ev fun v ↦ by
    change monomialEval 0 (v - u) * P v * f0 m ρ u e v = _; rw [monomialEval_zero_exp, one_mul])

private lemma PolyInt.congr {m ρ e : ℝ} {u : V3} {P Q : V3 → ℝ} (hP : PolyInt m ρ u e P)
    (h : ∀ v, P v = Q v) : PolyInt m ρ u e Q := fun k ↦ (hP k).congr (ev fun v ↦ by dsimp; rw [h v])

private lemma pi_const {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) (c : ℝ) :
    PolyInt m ρ u e (fun _ ↦ c) := fun k ↦
  ((integrable_monomial_peculiar_localMaxwellian he m ρ u k).const_mul c).congr
    (ev fun _ ↦ by dsimp; ring)

private lemma PolyInt.add {m ρ e : ℝ} {u : V3} {P Q : V3 → ℝ} (hP : PolyInt m ρ u e P)
    (hQ : PolyInt m ρ u e Q) : PolyInt m ρ u e (fun v ↦ P v + Q v) :=
  fun k ↦ ((hP k).add (hQ k)).congr (ev fun _ ↦ by dsimp; ring)

private lemma PolyInt.sub {m ρ e : ℝ} {u : V3} {P Q : V3 → ℝ} (hP : PolyInt m ρ u e P)
    (hQ : PolyInt m ρ u e Q) : PolyInt m ρ u e (fun v ↦ P v - Q v) :=
  fun k ↦ ((hP k).sub (hQ k)).congr (ev fun _ ↦ by dsimp; ring)

private lemma PolyInt.cmul {m ρ e : ℝ} {u : V3} (c : ℝ) {P : V3 → ℝ} (hP : PolyInt m ρ u e P) :
    PolyInt m ρ u e (fun v ↦ c * P v) :=
  fun k ↦ ((hP k).const_mul c).congr (ev fun _ ↦ by dsimp; ring)

private lemma PolyInt.coord {m ρ e : ℝ} {u : V3} (i : Fin 3) {P : V3 → ℝ}
    (hP : PolyInt m ρ u e P) : PolyInt m ρ u e (fun v ↦ (v i - u i) * P v) := fun k ↦
  (hP (k + Pi.single i 1)).congr (ev fun v ↦ by
    change monomialEval (k + Pi.single i 1) (v - u) * P v * f0 m ρ u e v = _
    simp only [monomialEval_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib, PiLp.sub_apply]
    have h1 : (∏ r : Fin 3, (v r - u r) ^ Pi.single (M := fun _ ↦ ℕ) i 1 r) = v i - u i := by
      rw [Fin.prod_univ_three]; fin_cases i <;> simp
    rw [h1]; ring)

private lemma PolyInt.sum3 {m ρ e : ℝ} {u : V3} {F : Fin 3 → V3 → ℝ}
    (hF : ∀ i, PolyInt m ρ u e (F i)) : PolyInt m ρ u e (fun v ↦ ∑ i : Fin 3, F i v) := fun k ↦
  (integrable_fin3_sum fun i ↦ hF i k).congr
    (ev fun _ ↦ by dsimp; rw [Finset.mul_sum, Finset.sum_mul])

private lemma PolyInt.norm2 {m ρ e : ℝ} {u : V3} {P : V3 → ℝ} (hP : PolyInt m ρ u e P) :
    PolyInt m ρ u e (fun v ↦ ‖v - u‖ ^ 2 * P v) :=
  (PolyInt.sum3 fun i ↦ (hP.coord i).coord i).congr fun _ ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply, Fin.sum_univ_three]; ring

private lemma PolyInt.dev {m ρ e : ℝ} {u : V3} (M : Mat3) {P : V3 → ℝ}
    (hP : PolyInt m ρ u e P) : PolyInt m ρ u e (fun v ↦ ⟪vecOuter (v - u) (v - u), M⟫_ℝ * P v) :=
  (PolyInt.sum3 fun i ↦ PolyInt.sum3 fun j ↦ ((hP.coord j).coord i).cmul (M i j)).congr fun _ ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [vecOuter_apply, PiLp.sub_apply, Fin.sum_univ_three]; ring

private lemma PolyInt.therm {m ρ e : ℝ} {u : V3} (a : V3) {P : V3 → ℝ} (hP : PolyInt m ρ u e P) :
    PolyInt m ρ u e (fun v ↦ P v * ⟪thermalAuxVec e (v - u), a⟫_ℝ) :=
  have hi : PolyInt m ρ u e (fun v ↦ ⟪v - u, a⟫_ℝ * P v) :=
    (PolyInt.sum3 fun i ↦ (hP.coord i).cmul (a i)).congr fun _ ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        Fin.sum_univ_three]; ring
  ((hi.norm2.cmul (3 / (4 * e))).sub (hi.cmul (5 / 2 : ℝ))).congr fun _ ↦ by
    rw [thermalAuxVec_apply, inner_smul_left, RCLike.conj_to_real]; ring

private lemma mul_f1_eq {τTilde m ρ e : ℝ} {u : V3} {D : Mat3} {gradE : V3} (P : V3 → ℝ)
    (v : V3) : P v * f1 τTilde m ρ u e D gradE v =
      (-τTilde * (3 / (2 * e))) *
        (⟪vecOuter (v - u) (v - u), dev D⟫_ℝ * P v * f0 m ρ u e v) +
      (-τTilde) * (P v * ⟪thermalAuxVec e (v - u), e⁻¹ • gradE⟫_ℝ * f0 m ρ u e v) := by
  rw [firstOrderCorrection_apply, thermalAuxVec_apply, inner_smul_left, RCLike.conj_to_real,
    ← Elasticity.frobenius_inner_deviatoric_right]; ring

private lemma PolyInt.mul_f1 {m ρ e : ℝ} {u : V3} {P : V3 → ℝ} (hP : PolyInt m ρ u e P)
    (τTilde : ℝ) (D : Mat3) (gradE : V3) :
    Integrable (fun v ↦ P v * f1 τTilde m ρ u e D gradE v) :=
  (int_add ((hP.dev (dev D)).int.const_mul (-τTilde * (3 / (2 * e))))
    ((hP.therm (e⁻¹ • gradE)).int.const_mul (-τTilde))).congr
    (ev fun v ↦ (mul_f1_eq P v).symm)

private lemma integral_mul_f1 {m ρ e : ℝ} {u : V3} {P : V3 → ℝ} (hP : PolyInt m ρ u e P)
    (τTilde : ℝ) (D : Mat3) (gradE : V3) :
    (∫ v, P v * f1 τTilde m ρ u e D gradE v) =
      (-τTilde * (3 / (2 * e))) * (∫ v, ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ *
          P v * f0 m ρ u e v) +
      (-τTilde) * (∫ v, P v * ⟪thermalAuxVec e (v - u), e⁻¹ • gradE⟫_ℝ * f0 m ρ u e v) := by
  rw [show (fun v ↦ P v * f1 τTilde m ρ u e D gradE v) = fun v ↦
        (-τTilde * (3 / (2 * e))) * (⟪vecOuter (v - u) (v - u), dev D⟫_ℝ * P v * f0 m ρ u e v) +
        (-τTilde) * (P v * ⟪thermalAuxVec e (v - u), e⁻¹ • gradE⟫_ℝ * f0 m ρ u e v) from
      funext (mul_f1_eq P),
    ig_add ((hP.dev _).int.const_mul _) ((hP.therm _).int.const_mul _),
    integral_const_mul, integral_const_mul]

private lemma integral_odd_peculiar (u : V3) {g : V3 → ℝ}
    (hodd : ∀ w, g (-w + u) = -g (w + u)) : (∫ v, g v) = 0 := by
  rw [← integral_add_right_eq_self g u]
  set L : V3 ≃ₗᵢ[ℝ] V3 := LinearIsometryEquiv.neg ℝ
  have hneg := L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding
    (fun w ↦ g (w + u))
  have hL : ∀ w : V3, g (L w + u) = -g (w + u) := hodd
  simp_rw [hL, integral_neg] at hneg; linarith

private lemma f0_neg_add (m ρ : ℝ) (u : V3) (e : ℝ) (w : V3) :
    f0 m ρ u e (-w + u) = f0 m ρ u e (w + u) := by
  rw [localMaxwellian_apply, localMaxwellian_apply, add_sub_cancel_right, add_sub_cancel_right,
    norm_neg]

private lemma vecOuter_neg_self (w : V3) : vecOuter (-w) (-w) = vecOuter w w := by
  ext r s; simp [vecOuter_apply]

private lemma integral_radial_inner {m ρ e : ℝ} (u : V3) (ψ₁ ψ₂ : ℝ → ℝ)
    (hψ : PolyInt m ρ u e (fun v ↦ ψ₁ ‖v - u‖ * ψ₂ ‖v - u‖)) (a b : V3) :
    (∫ v, ⟪ψ₁ ‖v - u‖ • (v - u), a⟫_ℝ * ⟪ψ₂ ‖v - u‖ • (v - u), b⟫_ℝ * f0 m ρ u e v) =
      (1 / 3 : ℝ) * (∫ v, ψ₁ ‖v - u‖ * ψ₂ ‖v - u‖ * ‖v - u‖ ^ 2 * f0 m ρ u e v) * ⟪a, b⟫_ℝ := by
  set ψ : ℝ → ℝ := fun r ↦ ψ₁ r * ψ₂ r
  have hne : ∀ {i j : Fin 3}, i ≠ j →
      (∫ w, ψ ‖w‖ * w i * w j * f0 m ρ u e (w + u)) = 0 := fun {i j} hij ↦ by
    set R := LinearIsometryEquiv.piLpCongrRight (ι := Fin 3) 2 fun l : Fin 3 ↦
      if l = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
    have href := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun w ↦ ψ ‖w‖ * w i * w j * f0 m ρ u e (w + u))
    have hR : ∀ w, ψ ‖R w‖ * (R w) i * (R w) j * f0 m ρ u e (R w + u) =
        -(ψ ‖w‖ * w i * w j * f0 m ρ u e (w + u)) := fun w ↦ by
      have hRi : (R w) i = -w i := by simp [R, LinearIsometryEquiv.piLpCongrRight_apply]
      have hRj : (R w) j = w j := by simp [R, LinearIsometryEquiv.piLpCongrRight_apply, hij.symm]
      rw [R.norm_map, hRi, hRj, localMaxwellian_apply, localMaxwellian_apply,
        add_sub_cancel_right, add_sub_cancel_right, R.norm_map]; ring
    simp_rw [hR, integral_neg] at href; linarith
  have hswap : ∀ i k : Fin 3, (∫ w, ψ ‖w‖ * (w k) ^ 2 * f0 m ρ u e (w + u)) =
      ∫ w, ψ ‖w‖ * (w i) ^ 2 * f0 m ρ u e (w + u) := fun i k ↦ by
    set S := LinearIsometryEquiv.piLpCongrLeft (E := ℝ) 2 ℝ (Equiv.swap i k)
    have hs := S.measurePreserving.integral_comp S.toHomeomorph.measurableEmbedding
      (fun w ↦ ψ ‖w‖ * (w k) ^ 2 * f0 m ρ u e (w + u))
    have hSk : ∀ w, ψ ‖S w‖ * (S w k) ^ 2 * f0 m ρ u e (S w + u) =
        ψ ‖w‖ * (w i) ^ 2 * f0 m ρ u e (w + u) := fun w ↦ by
      have hc : S w k = w i := by
        simp [S, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
      rw [S.norm_map, hc, localMaxwellian_apply, localMaxwellian_apply,
        add_sub_cancel_right, add_sub_cancel_right, S.norm_map]
    simp_rw [hSk] at hs; exact hs.symm
  have hterm : ∀ i j : Fin 3, Integrable (fun w ↦ (a i * b j) *
      (ψ ‖w‖ * w i * w j * f0 m ρ u e (w + u))) := fun i j ↦
    ((((hψ.coord j).coord i).cmul (a i * b j)).int.comp_add_right u).congr (ev fun w ↦ by
      dsimp [ψ]; simp_rw [add_sub_cancel_right]; ring)
  have hsq : ∀ k : Fin 3, Integrable (fun w ↦ ψ ‖w‖ * (w k) ^ 2 * f0 m ρ u e (w + u)) := fun k ↦
    (((hψ.coord k).coord k).int.comp_add_right u).congr (ev fun w ↦ by
      dsimp [ψ]; simp_rw [add_sub_cancel_right]; ring)
  have hdiag : ∀ i : Fin 3, (∫ w, ψ ‖w‖ * (w i) ^ 2 * f0 m ρ u e (w + u)) =
      (1 / 3 : ℝ) * ∫ v, ψ ‖v - u‖ * ‖v - u‖ ^ 2 * f0 m ρ u e v := fun i ↦ by
    rw [← integral_add_right_eq_self (fun v ↦ ψ ‖v - u‖ * ‖v - u‖ ^ 2 * f0 m ρ u e v) u,
      show (fun w ↦ ψ ‖w + u - u‖ * ‖w + u - u‖ ^ 2 * f0 m ρ u e (w + u)) =
          fun w ↦ ∑ k : Fin 3, ψ ‖w‖ * (w k) ^ 2 * f0 m ρ u e (w + u) by
        ext w; rw [add_sub_cancel_right, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
          Finset.sum_mul],
      integral_fin3_sum hsq, Fin.sum_univ_three, hswap i 0, hswap i 1, hswap i 2]; ring
  rw [← integral_add_right_eq_self _ u]; simp_rw [add_sub_cancel_right]
  rw [show (fun w ↦ ⟪ψ₁ ‖w‖ • w, a⟫_ℝ * ⟪ψ₂ ‖w‖ • w, b⟫_ℝ * f0 m ρ u e (w + u)) =
      fun w ↦ ∑ i : Fin 3, ∑ j : Fin 3, (a i * b j) *
        (ψ ‖w‖ * w i * w j * f0 m ρ u e (w + u)) by
      ext w; simp only [inner_smul_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, ψ]; ring,
    integral_fin3_sum fun i ↦ integrable_fin3_sum (hterm i)]
  have hrow : ∀ i : Fin 3, (∫ w, ∑ j : Fin 3, (a i * b j) *
        (ψ ‖w‖ * w i * w j * f0 m ρ u e (w + u))) =
      (a i * b i) * ((1 / 3 : ℝ) * ∫ v, ψ ‖v - u‖ * ‖v - u‖ ^ 2 * f0 m ρ u e v) :=
    fun i ↦ by
      rw [integral_fin3_sum (hterm i), Finset.sum_eq_single i]
      · rw [integral_const_mul, show (fun w ↦ ψ ‖w‖ * w i * w i * f0 m ρ u e (w + u)) =
          fun w ↦ ψ ‖w‖ * (w i) ^ 2 * f0 m ρ u e (w + u) by ext; ring, hdiag i]
      · intro j _ hji; rw [integral_const_mul, hne (Ne.symm hji), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow, ← Finset.sum_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, ψ]; ring

private noncomputable def gf : ℕ → ℝ | 0 => 1 | 2 => 1 / 2 | 4 => 3 / 4 | 6 => 15 / 8 | _ => 0

private lemma integral_mon_gf {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) {α : Fin 3 → ℕ} {d : ℕ}
    (hd : d ≤ 3) (hs : ∑ r : Fin 3, α r = 2 * d) :
    (∫ v, monomialEval α (v - u) * f0 m ρ u e v) =
      (ρ / m) * ((4 / 3 : ℝ) * e) ^ d * ∏ r : Fin 3, gf (α r) := by
  have hgf : ∀ {n : ℕ}, n ≤ 6 → gaussMoment1D n = gf n * √Real.pi := fun {n} hn ↦ by
    interval_cases n <;> simp [gf]; ring
  have hle : ∀ r : Fin 3, α r ≤ 6 := fun r ↦ by
    have h1 := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r); omega
  have hprod : (∏ r : Fin 3, gaussMoment1D (α r)) = (∏ r : Fin 3, gf (α r)) * (√Real.pi) ^ 3 := by
    rw [Fin.prod_univ_three, hgf (hle 0), hgf (hle 1), hgf (hle 2), Fin.prod_univ_three]; ring
  rw [integral_monomial_peculiar_localMaxwellian he, hs, pow_mul, Real.sq_sqrt (by positivity),
    hprod]
  linear_combination (ρ / m) * ((4 / 3 : ℝ) * e) ^ d * (∏ r : Fin 3, gf (α r)) *
    rpow_neg_three_halves_mul_sqrt_cube Real.pi_pos

private lemma integral_peculiar_four {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) (i j k l : Fin 3) :
    (∫ v, (v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) * f0 m ρ u e v) =
      (ρ / m) * ((2 / 3 : ℝ) * e) ^ 2 * ((1 : Mat3) i j * (1 : Mat3) k l +
        (1 : Mat3) i k * (1 : Mat3) j l + (1 : Mat3) i l * (1 : Mat3) j k) := by
  set α : Fin 3 → ℕ := Pi.single i 1 + Pi.single j 1 + Pi.single k 1 + Pi.single l 1
  have hgf4 : (∏ r : Fin 3, gf (α r)) = (1 / 4 : ℝ) * ((1 : Mat3) i j * (1 : Mat3) k l +
      (1 : Mat3) i k * (1 : Mat3) j l + (1 : Mat3) i l * (1 : Mat3) j k) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [α, Fin.prod_univ_three, gf, Pi.single_apply, Matrix.one_apply]
  have hmon : ∀ v : V3, (v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) =
      monomialEval α (v - u) := by
    intro v
    have hs : ∀ r : Fin 3, monomialEval (Pi.single r 1) (v - u) = v r - u r := fun r ↦ by
      rw [monomialEval_apply, Finset.prod_eq_single r]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hadd : ∀ β γ : Fin 3 → ℕ,
        monomialEval (β + γ) (v - u) = monomialEval β (v - u) * monomialEval γ (v - u) := by
      intro β γ
      simp only [monomialEval_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [show α = ((Pi.single i 1 + Pi.single j 1) + Pi.single k 1) + Pi.single l 1 from rfl,
      hadd, hadd, hadd, hs, hs, hs, hs]
  rw [show (fun v ↦ (v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) * f0 m ρ u e v) =
        fun v ↦ monomialEval α (v - u) * f0 m ρ u e v by
      ext v; rw [hmon v],
    integral_mon_gf he m ρ u (d := 2) (by decide) (by simp [α, Finset.sum_add_distrib]), hgf4]
  ring

private lemma integral_vecOuter_strain {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) (A B : Mat3) :
    (∫ v, ⟪vecOuter (v - u) (v - u), A⟫_ℝ * ⟪vecOuter (v - u) (v - u), B⟫_ℝ * f0 m ρ u e v) =
      (ρ / m) * ((2 / 3 : ℝ) * e) ^ 2 *
        (2 * ⟪Matrix.infinitesimalStrain A, Matrix.infinitesimalStrain B⟫_ℝ +
          A.trace * B.trace) := by
  set SA := Matrix.infinitesimalStrain A; set SB := Matrix.infinitesimalStrain B
  have hBsymm : SB.IsSymm := Matrix.isSymm_infinitesimalStrain B
  have hterm : ∀ i j k l : Fin 3, Integrable (fun v ↦ (SA i j * SB k l) *
      ((v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) * f0 m ρ u e v)) :=
    fun i j k l ↦ (((((pi_const he m ρ u (SA i j * SB k l)).coord l).coord k).coord
      j).coord i).int.congr (ev fun _ ↦ by dsimp; ring)
  have hexp : (fun v ↦ ⟪vecOuter (v - u) (v - u), A⟫_ℝ * ⟪vecOuter (v - u) (v - u), B⟫_ℝ *
        f0 m ρ u e v) = fun v ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      (SA i j * SB k l) * ((v i - u i) * (v j - u j) * (v k - u k) * (v l - u l) *
        f0 m ρ u e v) := by
    ext v; rw [frob_symm_strain (isSymm_vecOuter_self (v - u)) A,
      frob_symm_strain (isSymm_vecOuter_self (v - u)) B]
    change ⟪vecOuter (v - u) (v - u), SA⟫_ℝ * ⟪vecOuter (v - u) (v - u), SB⟫_ℝ *
      f0 m ρ u e v = _
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [vecOuter_apply, PiLp.sub_apply, Fin.sum_univ_three]; ring
  rw [hexp, integral_fin3_sum fun i ↦ integrable_fin3_sum fun j ↦
    integrable_fin3_sum fun k ↦ integrable_fin3_sum (hterm i j k)]
  simp_rw [fun i ↦ integral_fin3_sum fun j ↦
    integrable_fin3_sum fun k ↦ integrable_fin3_sum (hterm i j k),
    fun i j ↦ integral_fin3_sum fun k ↦ integrable_fin3_sum (hterm i j k),
    fun i j k ↦ integral_fin3_sum (hterm i j k), integral_const_mul, integral_peculiar_four he]
  have hfactor : ∀ i j : Fin 3, (∑ k : Fin 3, ∑ l : Fin 3, SA i j * SB k l *
      ((ρ / m) * ((2 / 3 : ℝ) * e) ^ 2 * ((1 : Mat3) i j * (1 : Mat3) k l +
        (1 : Mat3) i k * (1 : Mat3) j l + (1 : Mat3) i l * (1 : Mat3) j k))) =
      (ρ / m) * ((2 / 3 : ℝ) * e) ^ 2 * (SA i j *
        ((1 : Mat3) i j * SB.trace + SB i j + SB j i)) := fun i j ↦ by
    have hkl : ∑ k : Fin 3, ∑ l : Fin 3, SB k l * ((1 : Mat3) i j * (1 : Mat3) k l +
        (1 : Mat3) i k * (1 : Mat3) j l + (1 : Mat3) i l * (1 : Mat3) j k) =
        (1 : Mat3) i j * SB.trace + SB i j + SB j i := by
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_three, Matrix.trace, Matrix.one_apply] <;> ring
    rw [← hkl, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [← Matrix.trace_infinitesimalStrain A, ← Matrix.trace_infinitesimalStrain B]
  congr 1; rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, Matrix.trace, Matrix.diag_apply, Matrix.one_apply,
    hBsymm.apply 0 1, hBsymm.apply 0 2, hBsymm.apply 1 2]
  dsimp [SA, SB]; simp only [Matrix.infinitesimalStrain_apply]; norm_num; ring

private lemma integral_norm_pow4 {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) :
    (∫ v, ‖v - u‖ ^ 4 * f0 m ρ u e v) = (20 / 3 : ℝ) * (ρ * e ^ 2 / m) := by
  have h1 := integral_vecOuter_strain he m ρ u 1 1; simp_rw [frob_vecOuter_one] at h1
  rw [show (fun v ↦ ‖v - u‖ ^ 2 * ‖v - u‖ ^ 2 * f0 m ρ u e v) =
      fun v ↦ ‖v - u‖ ^ 4 * f0 m ρ u e v by ext; ring,
    Matrix.infinitesimalStrain_eq_self_of_isSymm Matrix.isSymm_one] at h1
  rw [h1, frob_one_left, Matrix.trace_one]; simp only [Fintype.card_fin, Nat.cast_ofNat]; ring

private lemma integral_norm_pow6 {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) :
    (∫ v, ‖v - u‖ ^ 6 * f0 m ρ u e v) = (280 / 9 : ℝ) * (ρ * e ^ 3 / m) := by
  have hterm : ∀ i j k : Fin 3, Integrable (fun v ↦
      monomialEval (Pi.single i 2 + Pi.single j 2 + Pi.single k 2) (v - u) * f0 m ρ u e v) :=
    fun _ _ _ ↦ integrable_monomial_peculiar_localMaxwellian he ..
  have hexp : (fun v ↦ ‖v - u‖ ^ 6 * f0 m ρ u e v) = fun v ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      ∑ k : Fin 3, monomialEval (Pi.single i 2 + Pi.single j 2 + Pi.single k 2) (v - u) *
        f0 m ρ u e v := by
    ext v; have hn2 : ‖v - u‖ ^ 2 = ∑ i : Fin 3, (v - u) i ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rw [show ‖v - u‖ ^ 6 = (‖v - u‖ ^ 2) ^ 3 by ring, hn2, pow_three]
    simp only [monomialEval_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib,
      Fin.sum_univ_three, Fin.prod_univ_three, Pi.single_apply]; simp; ring
  have hsum6 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∏ r : Fin 3, gf
      ((Pi.single i 2 + Pi.single j 2 + Pi.single k 2 : Fin 3 → ℕ) r)) = (105 / 8 : ℝ) := by
    norm_num [Fin.sum_univ_three, Fin.prod_univ_three, gf, Pi.single_apply]
  have hs6 : ∀ i j k : Fin 3,
      (∑ r : Fin 3, (Pi.single i 2 + Pi.single j 2 + Pi.single k 2 : Fin 3 → ℕ) r) = 2 * 3 := by
    intro i j k; simp [Finset.sum_add_distrib]
  rw [hexp, integral_fin3_sum fun i ↦ integrable_fin3_sum fun j ↦ integrable_fin3_sum (hterm i j)]
  simp_rw [fun i ↦ integral_fin3_sum fun j ↦ integrable_fin3_sum (hterm i j),
    fun i j ↦ integral_fin3_sum (hterm i j),
    fun i j k ↦ integral_mon_gf he m ρ u (d := 3) (by decide) (hs6 i j k),
    ← Finset.mul_sum, hsum6]; ring

private lemma integral_poly_norm {e : ℝ} (he : 0 < e) (m ρ : ℝ) (u : V3) (a b c : ℝ) :
    (∫ v, (a * ‖v - u‖ ^ 6 + b * ‖v - u‖ ^ 4 + c * ‖v - u‖ ^ 2) * f0 m ρ u e v) =
      a * ((280 / 9 : ℝ) * (ρ * e ^ 3 / m)) + b * ((20 / 3 : ℝ) * (ρ * e ^ 2 / m)) +
        c * (2 * ρ * e / m) := by
  have hb := pi_const he m ρ u 1
  have h6 : Integrable (fun v ↦ a * (‖v - u‖ ^ 6 * f0 m ρ u e v)) :=
    (hb.norm2.norm2.norm2.cmul a).int.congr (ev fun _ ↦ by dsimp; ring)
  have h4 : Integrable (fun v ↦ b * (‖v - u‖ ^ 4 * f0 m ρ u e v)) :=
    (hb.norm2.norm2.cmul b).int.congr (ev fun _ ↦ by dsimp; ring)
  have h2 := (integrable_norm_peculiar_sq_localMaxwellian he m ρ u).const_mul c
  rw [show (fun v ↦ (a * ‖v - u‖ ^ 6 + b * ‖v - u‖ ^ 4 + c * ‖v - u‖ ^ 2) * f0 m ρ u e v) =
        fun v ↦ (a * (‖v - u‖ ^ 6 * f0 m ρ u e v) + b * (‖v - u‖ ^ 4 * f0 m ρ u e v)) +
          c * (‖v - u‖ ^ 2 * f0 m ρ u e v) by ext; ring,
    ig_add (int_add h6 h4) h2, ig_add h6 h4, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_norm_pow6 he, integral_norm_pow4 he,
    integral_norm_peculiar_sq_localMaxwellian he]

/-! ### Integrability and Solvability Condition of `firstOrderCorrection` -/

/-- Integrability of `firstOrderCorrection` on $\mathbb{R}^3$ for $e > 0$. -/
theorem integrable_firstOrderCorrection {e : ℝ} (he : 0 < e) (τTilde m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (gradE : EuclideanSpace ℝ (Fin 3)) :
    Integrable (firstOrderCorrection τTilde m ρ u e D gradE) :=
  ((pi_const he m ρ u 1).mul_f1 τTilde D gradE).congr (ev fun _ ↦ by dsimp; rw [one_mul])

/-- Integrability of $v \mapsto f^{(1)}(v) v$ on $\mathbb{R}^3$ for $e > 0$. -/
theorem integrable_smul_vel_firstOrderCorrection {e : ℝ} (he : 0 < e) (τTilde m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (gradE : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v ↦ firstOrderCorrection τTilde m ρ u e D gradE v • v) := by
  rw [integrable_euclidean3_iff]; intro i
  exact ((((pi_const he m ρ u 1).coord i).add (pi_const he m ρ u (u i))).mul_f1
    τTilde D gradE).congr (ev fun v ↦ by
      change ((v i - u i) * 1 + u i) * f1 τTilde m ρ u e D gradE v =
        (f1 τTilde m ρ u e D gradE v • v) i; rw [PiLp.smul_apply, smul_eq_mul]; ring)

/-- Integrability of $v \mapsto \lVert v \rVert^2 f^{(1)}(v)$ on $\mathbb{R}^3$ for $e > 0$. -/
theorem integrable_norm_sq_firstOrderCorrection {e : ℝ} (he : 0 < e) (τTilde m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (gradE : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * firstOrderCorrection τTilde m ρ u e D gradE v) := by
  have hb := pi_const he m ρ u 1
  have hiu : PolyInt m ρ u e (fun v ↦ ⟪v - u, u⟫_ℝ * 1) :=
    (PolyInt.sum3 fun i ↦ (hb.coord i).cmul (u i)).congr fun _ ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        Fin.sum_univ_three]; ring
  exact (((hb.norm2.add (hiu.cmul 2)).add (pi_const he m ρ u (‖u‖ ^ 2))).mul_f1
    τTilde D gradE).congr (ev fun v ↦ by
      dsimp only; rw [show ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪v - u, u⟫_ℝ + ‖u‖ ^ 2 by
        conv_lhs => rw [(sub_add_cancel v u).symm]; rw [norm_add_sq_real]]; ring)

/-- The first-order Chapman–Enskog perturbation `firstOrderCorrection` satisfies the exact
solvability condition `HasZeroHydroMoments` (`\label{eq:solvability}`, `paper.tex:536, 860`). -/
theorem hasZeroHydroMoments_firstOrderCorrection {e : ℝ} (he : 0 < e) (τTilde m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (gradE : EuclideanSpace ℝ (Fin 3)) :
    HasZeroHydroMoments (firstOrderCorrection τTilde m ρ u e D gradE) := by
  set g := f1 τTilde m ρ u e D gradE; set a := e⁻¹ • gradE
  have hb := pi_const he m ρ u 1
  have hg_int := integrable_firstOrderCorrection he τTilde m ρ u D gradE
  have hgv_int := integrable_smul_vel_firstOrderCorrection he τTilde m ρ u D gradE
  have hdev0 : (∫ v, ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ * f0 m ρ u e v) = 0 := by
    have hij : ∀ i j : Fin 3, Integrable (fun v ↦ dev D i j *
        ((v i - u i) * (v j - u j) * f0 m ρ u e v)) := fun i j ↦
      (((pi_const he m ρ u (dev D i j)).coord j).coord i).int.congr (ev fun _ ↦ by dsimp; ring)
    rw [show (fun v ↦ ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ * f0 m ρ u e v) =
          fun v ↦ ∑ i : Fin 3, ∑ j : Fin 3, dev D i j *
            ((v i - u i) * (v j - u j) * f0 m ρ u e v) by
        ext v; rw [Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [vecOuter_apply, PiLp.sub_apply, Fin.sum_univ_three]; ring,
      integral_fin3_sum fun i ↦ integrable_fin3_sum (hij i)]
    have hrow : ∀ i : Fin 3, (∫ v, ∑ j : Fin 3, dev D i j *
          ((v i - u i) * (v j - u j) * f0 m ρ u e v)) =
        (2 / 3 : ℝ) * (ρ * e / m) * dev D i i := fun i ↦ by
      rw [integral_fin3_sum (hij i)]
      simp_rw [integral_const_mul, integral_peculiar_mul_peculiar_localMaxwellian he]
      rw [Fin.sum_univ_three]; fin_cases i <;> simp [Matrix.one_apply] <;> ring
    simp_rw [hrow, ← Finset.mul_sum]; change _ * (dev D).trace = 0
    rw [Elasticity.trace_deviatoric, mul_zero]
  have hg0 : (∫ v, g v) = 0 := by
    have ht0 : (∫ v, ⟪thermalAuxVec e (v - u), a⟫_ℝ * f0 m ρ u e v) = 0 :=
      integral_odd_peculiar u fun w ↦ by
        simp only [add_sub_cancel_right, thermalAuxVec_apply, norm_neg, inner_smul_left,
          inner_neg_left, f0_neg_add]; ring
    rw [show (∫ v, g v) = ∫ v, (1 : ℝ) * g v by simp only [one_mul],
      integral_mul_f1 hb τTilde D gradE]
    simp_rw [mul_one, one_mul, hdev0]
    rw [show (∫ v, ⟪thermalAuxVec e (v - u), a⟫_ℝ * f0 m ρ u e v) = 0 from ht0]; ring
  have hgw_int : Integrable (fun v ↦ g v • (v - u)) :=
    (hgv_int.sub (hg_int.smul_const u)).congr (ev fun _ ↦ by dsimp; rw [smul_sub])
  have hgw0 : (∫ v, g v • (v - u)) = 0 := by
    ext i; rw [integral_euclidean3_apply hgw_int i, PiLp.zero_apply]
    have hci : PolyInt m ρ u e (fun v ↦ v i - u i) := (hb.coord i).congr fun _ ↦ by ring
    have hψ : PolyInt m ρ u e (fun v ↦ 1 * ((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ))) :=
      ((hb.norm2.cmul (3 / (4 * e))).sub (pi_const he m ρ u (5 / 2 : ℝ))).congr fun _ ↦ by ring
    have hson : (∫ v, ((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) * ‖v - u‖ ^ 2 *
        f0 m ρ u e v) = 0 := by
      rw [show (fun v ↦ ((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) * ‖v - u‖ ^ 2 *
            f0 m ρ u e v) = fun v ↦ ((0 : ℝ) * ‖v - u‖ ^ 6 + (3 / (4 * e)) * ‖v - u‖ ^ 4 +
            (-(5 / 2 : ℝ)) * ‖v - u‖ ^ 2) * f0 m ρ u e v by ext; ring,
        integral_poly_norm he]; have he0 := he.ne'; field_simp; ring
    have hv_odd : (∫ v, ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ * (v i - u i) * f0 m ρ u e v) = 0 :=
      integral_odd_peculiar u fun w ↦ by
        simp only [add_sub_cancel_right, PiLp.add_apply, PiLp.neg_apply, vecOuter_neg_self,
          f0_neg_add]; ring
    have ht_eq : (∫ v, (v i - u i) * ⟪thermalAuxVec e (v - u), a⟫_ℝ * f0 m ρ u e v) = 0 := by
      rw [show (fun v ↦ (v i - u i) * ⟪thermalAuxVec e (v - u), a⟫_ℝ * f0 m ρ u e v) =
          fun v ↦ ⟪(1 : ℝ) • (v - u), e3 i⟫_ℝ *
            ⟪((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) • (v - u), a⟫_ℝ * f0 m ρ u e v by
          ext v; rw [one_smul, inner_e3, thermalAuxVec_apply]; rfl,
        integral_radial_inner u (fun _ ↦ 1) (fun r ↦ (3 / 4 : ℝ) * (r ^ 2 / e) - (5 / 2 : ℝ)) hψ]
      simp only [one_mul, hson, mul_zero, zero_mul]
    rw [show (fun v ↦ (g v • (v - u)) i) = fun v ↦ (v i - u i) * g v by
        ext v; rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; ring,
      integral_mul_f1 hci τTilde D gradE, hv_odd, ht_eq]; ring
  have hgv0 : (∫ v, g v • v) = 0 := by
    rw [show (fun v ↦ g v • v) = fun v ↦ g v • (v - u) + g v • u by ext v i; simp [smul_sub],
      integral_add hgw_int (hg_int.smul_const u), hgw0, zero_add, integral_smul_const, hg0,
      zero_smul]
  have hn2 : PolyInt m ρ u e (fun v ↦ ‖v - u‖ ^ 2) := hb.norm2.congr fun _ ↦ by ring
  have hgw2_int : Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) := hn2.mul_f1 τTilde D gradE
  have hgw2_0 : (∫ v, ‖v - u‖ ^ 2 * g v) = 0 := by
    have h2t_0 : (∫ v, ‖v - u‖ ^ 2 * ⟪thermalAuxVec e (v - u), a⟫_ℝ * f0 m ρ u e v) = 0 :=
      integral_odd_peculiar u fun w ↦ by
        simp only [add_sub_cancel_right, norm_neg, thermalAuxVec_apply, inner_smul_left,
          inner_neg_left, f0_neg_add]; ring
    rw [integral_mul_f1 hn2 τTilde D gradE, h2t_0, mul_zero, add_zero,
      show (fun v ↦ ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ * ‖v - u‖ ^ 2 * f0 m ρ u e v) =
        fun v ↦ ⟪vecOuter (v - u) (v - u), (1 : Mat3)⟫_ℝ *
          ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ * f0 m ρ u e v by
        ext v; rw [frob_vecOuter_one]; ring,
      integral_vecOuter_strain he, Matrix.infinitesimalStrain_eq_self_of_isSymm Matrix.isSymm_one,
      frob_one_left, Matrix.trace_infinitesimalStrain, Elasticity.trace_deviatoric]; ring
  have hgv2_0 : (∫ v, ‖v‖ ^ 2 * g v) = 0 := by
    have hi_int : Integrable (fun v ↦ 2 * ⟪u, g v • (v - u)⟫_ℝ) :=
      ((innerSL ℝ u).integrable_comp hgw_int).const_mul 2
    have hu2_int : Integrable (fun v ↦ ‖u‖ ^ 2 * g v) := hg_int.const_mul (‖u‖ ^ 2)
    have hi_0 : (∫ v, 2 * ⟪u, g v • (v - u)⟫_ℝ) = 0 := by
      have hc := (innerSL ℝ u).integral_comp_comm hgw_int; rw [hgw0, map_zero] at hc
      rw [integral_const_mul, show (∫ v, ⟪u, g v • (v - u)⟫_ℝ) = 0 from hc, mul_zero]
    rw [show (fun v ↦ ‖v‖ ^ 2 * g v) = fun v ↦ (‖v - u‖ ^ 2 * g v + 2 * ⟪u, g v • (v - u)⟫_ℝ) +
          ‖u‖ ^ 2 * g v by
        ext v; have hvu : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪v - u, u⟫_ℝ + ‖u‖ ^ 2 := by
          conv_lhs => rw [(sub_add_cancel v u).symm]; rw [norm_add_sq_real]
        rw [hvu, inner_smul_right, real_inner_comm u]; ring,
      ig_add (int_add hgw2_int hi_int) hu2_int, ig_add hgw2_int hi_int, hgw2_0, hi_0,
      integral_const_mul, hg0]; ring
  rw [hasZeroHydroMoments_iff]; exact ⟨hg0, hgv0, hgv2_0⟩

/-- Orthogonality of `firstOrderCorrection` against $\log f^{(0)}$ (`paper.tex:876`):
$\int_{\mathbb{R}^3} f^{(1)}(v) \log f^{(0)}(v)\,dv = 0$. -/
theorem integral_firstOrderCorrection_mul_log_localMaxwellian {m ρ e : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (τTilde : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (D : Matrix (Fin 3) (Fin 3) ℝ) (gradE : EuclideanSpace ℝ (Fin 3)) :
    (∫ v, firstOrderCorrection τTilde m ρ u e D gradE v *
        Real.log (localMaxwellian m ρ u e v)) = 0 := by
  set g := f1 τTilde m ρ u e D gradE
  rcases (hasZeroHydroMoments_iff.mp
    (hasZeroHydroMoments_firstOrderCorrection he τTilde m ρ u D gradE)) with ⟨hg0, hgv0, hgv2⟩
  have hg_int := integrable_firstOrderCorrection he τTilde m ρ u D gradE
  have hgv_int := integrable_smul_vel_firstOrderCorrection he τTilde m ρ u D gradE
  have hgn_int := integrable_norm_sq_firstOrderCorrection he τTilde m ρ u D gradE
  set C₀ := Real.log (ρ / m) - (3 / 2 : ℝ) * Real.log ((4 / 3 : ℝ) * Real.pi * e)
  set c₂ := ((4 / 3 : ℝ) * e)⁻¹
  have hc0_int := hg_int.const_mul (C₀ - c₂ * ‖u‖ ^ 2)
  have hi_int := ((innerSL ℝ u).integrable_comp hgv_int).const_mul (2 * c₂)
  have hi_0 : (∫ v, ((innerSL ℝ u) (g v • v))) = 0 := by
    have hc := (innerSL ℝ u).integral_comp_comm hgv_int; rw [hgv0, map_zero] at hc; exact hc
  rw [show (fun v ↦ g v * Real.log (f0 m ρ u e v)) =
        fun v ↦ ((C₀ - c₂ * ‖u‖ ^ 2) * g v + (2 * c₂) * ((innerSL ℝ u) (g v • v))) -
          c₂ * (‖v‖ ^ 2 * g v) by
      ext v; rw [log_localMaxwellian hm hρ he u v, norm_sub_sq_real, innerSL_apply_apply,
        inner_smul_right, real_inner_comm u]; dsimp [C₀, c₂]; ring,
    ig_sub (int_add hc0_int hi_int) (hgn_int.const_mul c₂), ig_add hc0_int hi_int,
    integral_const_mul, integral_const_mul, integral_const_mul, hi_0, hg0, hgv2]; ring

/-! ### Fourth-Order Isserlis Theorem, Sixth-Order Thermal Moment, and Errata #4 -/

/-- Fourth-order Gaussian Isserlis contraction identity against `localMaxwellian`
(`paper.tex:1295`). -/
theorem integral_vecOuter_inner_mul_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (∫ v, ⟪vecOuter (v - u) (v - u), A⟫_ℝ * ⟪vecOuter (v - u) (v - u), B⟫_ℝ *
        localMaxwellian m ρ u e v) =
      (ρ / m) * ((2 / 3 : ℝ) * e) ^ 2 * (2 * ⟪A, B⟫_ℝ + A.trace * B.trace) := by
  rw [integral_vecOuter_strain he m ρ u A B, Matrix.infinitesimalStrain_eq_self_of_isSymm hA,
    Matrix.infinitesimalStrain_eq_self_of_isSymm hB]

/-- Viscous square-moment evaluation against `localMaxwellian` (`paper.tex:1301`). -/
theorem integral_viscous_sq_localMaxwellian {m e : ℝ} (hm : m ≠ 0) (he : 0 < e)
    (τ kB ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm) :
    τ * (∫ v, kB * ((3 / 2 : ℝ) *
          (⟪Elasticity.deviatoric (vecOuter (v - u) (v - u)),
              Elasticity.deviatoric D⟫_ℝ / e)) ^ 2 *
          localMaxwellian m ρ u e v) =
      2 * specificGasConstant kB m * τ * ρ * ‖Elasticity.deviatoric D‖ ^ 2 := by
  have hDd := Elasticity.isSymm_deviatoric hD
  rw [show (fun v ↦ kB * ((3 / 2 : ℝ) *
        (⟪dev (vecOuter (v - u) (v - u)), dev D⟫_ℝ / e)) ^ 2 * f0 m ρ u e v) =
      fun v ↦ (kB * (9 / (4 * e ^ 2))) *
        (⟪vecOuter (v - u) (v - u), dev D⟫_ℝ *
          ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ * f0 m ρ u e v) by
      ext v; rw [← Elasticity.frobenius_inner_deviatoric_right]; ring,
    integral_const_mul, integral_vecOuter_inner_mul_localMaxwellian he m ρ u hDd hDd,
    Elasticity.trace_deviatoric, real_inner_self_eq_norm_sq, specificGasConstant_apply]
  have he0 := he.ne'; field_simp; ring

/-- Ideal-gas form of the viscous square-moment evaluation (`paper.tex:1305`). -/
theorem integral_viscous_sq_idealGas {m e θ : ℝ} (hm : m ≠ 0) (he : 0 < e) (hθ : θ ≠ 0)
    {τ kB Rs ρ p : ℝ} (u : EuclideanSpace ℝ (Fin 3)) {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : D.IsSymm) (hRs : Rs = specificGasConstant kB m) (hp : p = idealGasPressure Rs θ ρ) :
    τ * (∫ v, kB * ((3 / 2 : ℝ) *
          (⟪Elasticity.deviatoric (vecOuter (v - u) (v - u)),
              Elasticity.deviatoric D⟫_ℝ / e)) ^ 2 *
          localMaxwellian m ρ u e v) =
      2 * τ * (p / θ) * ‖Elasticity.deviatoric D‖ ^ 2 := by
  rw [integral_viscous_sq_localMaxwellian hm he τ kB ρ u hD, ← hRs, hp, idealGasPressure_apply]
  field_simp

/-- Vanishing of the unsquared first moment of $\langle g(v - u), a \rangle$ against
`localMaxwellian` by odd symmetry (`paper.tex:1313` left-hand side). -/
theorem integral_thermalAuxVec_inner_eq_zero (e m ρ : ℝ)
    (u a : EuclideanSpace ℝ (Fin 3)) :
    (∫ v, ⟪thermalAuxVec e (v - u), a⟫_ℝ * localMaxwellian m ρ u e v) = 0 :=
  integral_odd_peculiar u fun w ↦ by
    simp only [add_sub_cancel_right, thermalAuxVec_apply, norm_neg, inner_smul_left,
      inner_neg_left, f0_neg_add]; ring

/-- Closed-form sixth-order radial evaluation
$\int_{\mathbb{R}^3} \lVert g(v - u) \rVert^2 f^{(0)}(v)\,dv = 5 \frac{\rho e}{m}$
(`paper.tex:1313–1317`). -/
theorem integral_norm_sq_thermalAuxVec_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (∫ v, ‖thermalAuxVec e (v - u)‖ ^ 2 * localMaxwellian m ρ u e v) = 5 * (ρ * e / m) := by
  rw [show (fun v ↦ ‖thermalAuxVec e (v - u)‖ ^ 2 * f0 m ρ u e v) =
        fun v ↦ ((9 / (16 * e ^ 2)) * ‖v - u‖ ^ 6 + (-(15 / (4 * e))) * ‖v - u‖ ^ 4 +
          (25 / 4 : ℝ) * ‖v - u‖ ^ 2) * f0 m ρ u e v by
      ext v; rw [thermalAuxVec_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring,
    integral_poly_norm he]; have he0 := he.ne'; field_simp; ring

/-- Counterexample for the unsquared display in `paper.tex:1313`: for $m > 0$, $\rho > 0$,
$e > 0$, and $a \neq 0$, the unsquared integral vanishes while the right-hand side is positive. -/
theorem thermal_isotropy_lhs_erratum_ne {m ρ e : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (he : 0 < e) (u : EuclideanSpace ℝ (Fin 3)) {a : EuclideanSpace ℝ (Fin 3)} (ha : a ≠ 0) :
    (∫ v, ⟪thermalAuxVec e (v - u), a⟫_ℝ * localMaxwellian m ρ u e v) ≠
      (1 / 3 : ℝ) *
        (∫ v, ‖thermalAuxVec e (v - u)‖ ^ 2 * localMaxwellian m ρ u e v) * ‖a‖ ^ 2 := by
  rw [integral_thermalAuxVec_inner_eq_zero, integral_norm_sq_thermalAuxVec_localMaxwellian he]
  have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  exact ne_of_lt (by positivity)

/-- Repaired rotational-isotropy identity for `thermalAuxVec` (`paper.tex:1313` with squared
inner product). -/
theorem integral_thermalAuxVec_inner_sq_localMaxwellian {e : ℝ} (he : 0 < e) (m ρ : ℝ)
    (u a : EuclideanSpace ℝ (Fin 3)) :
    (∫ v, ⟪thermalAuxVec e (v - u), a⟫_ℝ ^ 2 * localMaxwellian m ρ u e v) =
      (1 / 3 : ℝ) *
        (∫ v, ‖thermalAuxVec e (v - u)‖ ^ 2 * localMaxwellian m ρ u e v) * ‖a‖ ^ 2 := by
  set ψ : ℝ → ℝ := fun r ↦ (3 / 4 : ℝ) * (r ^ 2 / e) - (5 / 2 : ℝ)
  have hb := pi_const he m ρ u 1
  have hψ : PolyInt m ρ u e (fun v ↦ ψ ‖v - u‖ * ψ ‖v - u‖) :=
    (((hb.norm2.norm2.cmul (9 / (16 * e ^ 2))).sub (hb.norm2.cmul (15 / (4 * e)))).add
      (pi_const he m ρ u (25 / 4 : ℝ))).congr fun _ ↦ by dsimp [ψ]; ring
  rw [show (fun v ↦ ⟪thermalAuxVec e (v - u), a⟫_ℝ ^ 2 * f0 m ρ u e v) =
      fun v ↦ ⟪ψ ‖v - u‖ • (v - u), a⟫_ℝ * ⟪ψ ‖v - u‖ • (v - u), a⟫_ℝ * f0 m ρ u e v by
      ext v; rw [thermalAuxVec_apply, sq],
    integral_radial_inner u ψ ψ hψ a a,
    show (fun v ↦ ψ ‖v - u‖ * ψ ‖v - u‖ * ‖v - u‖ ^ 2 * f0 m ρ u e v) =
      fun v ↦ ‖thermalAuxVec e (v - u)‖ ^ 2 * f0 m ρ u e v by
      ext v; rw [thermalAuxVec_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp [ψ]; ring,
    real_inner_self_eq_norm_sq]

/-- Thermal square-moment evaluation against `localMaxwellian` (`paper.tex:1317`). -/
theorem integral_thermal_sq_localMaxwellian {m e : ℝ} (hm : m ≠ 0) (he : 0 < e)
    (τ kB ρ : ℝ) (u a : EuclideanSpace ℝ (Fin 3)) :
    τ * (∫ v, kB * (((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) *
          ⟪v - u, a⟫_ℝ) ^ 2 * localMaxwellian m ρ u e v) =
      (5 / 3 : ℝ) * specificGasConstant kB m * τ * ρ * e * ‖a‖ ^ 2 := by
  rw [show (fun v ↦ kB * (((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) *
        ⟪v - u, a⟫_ℝ) ^ 2 * f0 m ρ u e v) =
      fun v ↦ kB * (⟪thermalAuxVec e (v - u), a⟫_ℝ ^ 2 * f0 m ρ u e v) by
      ext v; rw [thermalAuxVec_apply, inner_smul_left, RCLike.conj_to_real]; ring,
    integral_const_mul, integral_thermalAuxVec_inner_sq_localMaxwellian he,
    integral_norm_sq_thermalAuxVec_localMaxwellian he, specificGasConstant_apply]
  field_simp

/-- Ideal-gas form of the thermal square-moment evaluation (`paper.tex:1321`). -/
theorem integral_thermal_sq_idealGas {m e θ : ℝ} (hm : m ≠ 0) (he : 0 < e) (hθ : θ ≠ 0)
    {τ kB Rs ρ p : ℝ} (u : EuclideanSpace ℝ (Fin 3)) {gradE gradTheta : EuclideanSpace ℝ (Fin 3)}
    (hRs : Rs = specificGasConstant kB m) (he_eq : e = (3 / 2 : ℝ) * Rs * θ)
    (hgradE : gradE = ((3 / 2 : ℝ) * Rs) • gradTheta) (hp : p = idealGasPressure Rs θ ρ) :
    τ * (∫ v, kB * (((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) *
          ⟪v - u, e⁻¹ • gradE⟫_ℝ) ^ 2 * localMaxwellian m ρ u e v) =
      (5 / 2 : ℝ) * Rs * τ * p * (‖gradTheta‖ ^ 2 / θ ^ 2) := by
  rw [integral_thermal_sq_localMaxwellian hm he τ kB ρ u (e⁻¹ • gradE), ← hRs]
  have hRs0 : Rs ≠ 0 := fun h0 ↦ he.ne' (by rw [he_eq, h0]; ring)
  rw [show e⁻¹ • gradE = θ⁻¹ • gradTheta by rw [he_eq, hgradE, smul_smul]; congr 1; field_simp,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hp, idealGasPressure_apply, he_eq]
  field_simp

/-! ### Quadratic First-Order Entropy Production and Classical CE Flux Closures -/

/-- Vanishing of the odd viscous–thermal cross term in `\eqref{eq:entropyProductionFirstOrderCalc}`
(`paper.tex:1288–1291`). -/
theorem integral_viscous_mul_thermal_localMaxwellian_eq_zero (kB m ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) (e : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (gradE : EuclideanSpace ℝ (Fin 3)) :
    (∫ v, kB * ((3 / 2 : ℝ) *
          (⟪Elasticity.deviatoric (vecOuter (v - u) (v - u)), Elasticity.deviatoric D⟫_ℝ / e)) *
        (((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) * ⟪v - u, e⁻¹ • gradE⟫_ℝ) *
        localMaxwellian m ρ u e v) = 0 :=
  integral_odd_peculiar u fun w ↦ by
    simp only [add_sub_cancel_right, vecOuter_neg_self, norm_neg, inner_neg_left,
      f0_neg_add]; ring

/-- Closed-form quadratic first-order entropy production (`\label{eq:entropyProductionFirstOrder}`,
`paper.tex:871, 880, 1286`). -/
theorem firstOrderEntropyProduction_quadratic {m ρ e θ τ : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (he : 0 < e) (hθ : θ ≠ 0) (hτ : τ ≠ 0)
    {kB Kn τTilde Rs p : ℝ} (u : EuclideanSpace ℝ (Fin 3))
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm)
    {gradE gradTheta : EuclideanSpace ℝ (Fin 3)} (hRs : Rs = specificGasConstant kB m)
    (he_eq : e = (3 / 2 : ℝ) * Rs * θ) (hgradE : gradE = ((3 / 2 : ℝ) * Rs) • gradTheta)
    (hp : p = idealGasPressure Rs θ ρ) (hτ_eq : τ = Kn * τTilde) :
    θ * ((Kn ^ 2 / τ) * ∫ v,
        kB * (firstOrderCorrection τTilde m ρ u e D gradE v) ^ 2 /
          localMaxwellian m ρ u e v) =
      2 * bgkViscosity τ p * ‖Elasticity.deviatoric D‖ ^ 2 +
        bgkConductivity Rs τ p * (‖gradTheta‖ ^ 2 / θ) := by
  set fV : V3 → ℝ := fun v ↦ kB * ((3 / 2 : ℝ) *
    (⟪dev (vecOuter (v - u) (v - u)), dev D⟫_ℝ / e)) ^ 2 * f0 m ρ u e v
  set fC : V3 → ℝ := fun v ↦ kB * ((3 / 2 : ℝ) *
    (⟪dev (vecOuter (v - u) (v - u)), dev D⟫_ℝ / e)) *
    (((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) * ⟪v - u, e⁻¹ • gradE⟫_ℝ) * f0 m ρ u e v
  set fT : V3 → ℝ := fun v ↦
    kB * (((3 / 4 : ℝ) * (‖v - u‖ ^ 2 / e) - (5 / 2 : ℝ)) * ⟪v - u, e⁻¹ • gradE⟫_ℝ) ^ 2 *
      f0 m ρ u e v
  have hb := pi_const he m ρ u 1
  have hVi : Integrable fV :=
    (((hb.dev (dev D)).dev (dev D)).cmul (kB * (9 / (4 * e ^ 2)))).int.congr (ev fun _ ↦ by
      dsimp [fV]; rw [← Elasticity.frobenius_inner_deviatoric_right]; ring)
  have hCi : Integrable (fun v ↦ 2 * fC v) :=
    (((hb.dev (dev D)).therm (e⁻¹ • gradE)).cmul (2 * kB * (3 / (2 * e)))).int.congr (ev fun _ ↦ by
      dsimp [fC]; rw [thermalAuxVec_apply, inner_smul_left, RCLike.conj_to_real,
        ← Elasticity.frobenius_inner_deviatoric_right]; ring)
  have hTi : Integrable fT :=
    (((hb.therm (e⁻¹ • gradE)).therm (e⁻¹ • gradE)).cmul kB).int.congr (ev fun _ ↦ by
      dsimp [fT]; rw [thermalAuxVec_apply, inner_smul_left, RCLike.conj_to_real]; ring)
  have hC0 : (∫ v, 2 * fC v) = 0 := by
    rw [integral_const_mul, integral_viscous_mul_thermal_localMaxwellian_eq_zero, mul_zero]
  have hint_eq : (∫ v, kB * (f1 τTilde m ρ u e D gradE v) ^ 2 / f0 m ρ u e v) =
      τTilde ^ 2 * ((∫ v, fV v) + ∫ v, fT v) := by
    rw [show (fun v ↦ kB * (f1 τTilde m ρ u e D gradE v) ^ 2 / f0 m ρ u e v) =
          fun v ↦ τTilde ^ 2 * ((fV v + 2 * fC v) + fT v) by
        ext v; have hf0 := (localMaxwellian_pos hm hρ he u v).ne'
        dsimp [fV, fC, fT]; rw [firstOrderCorrection_apply]; field_simp; ring,
      integral_const_mul, ig_add (int_add hVi hCi) hTi, ig_add hVi hCi, hC0, add_zero]
  have hscale : (Kn ^ 2 / τ) * τTilde ^ 2 = τ := by rw [hτ_eq] at hτ ⊢; field_simp
  rw [hint_eq, show (Kn ^ 2 / τ) * (τTilde ^ 2 * ((∫ v, fV v) + ∫ v, fT v)) =
        τ * (∫ v, fV v) + τ * ∫ v, fT v by linear_combination ((∫ v, fV v) + ∫ v, fT v) * hscale,
    integral_viscous_sq_idealGas hm.ne' he hθ u hD hRs hp,
    integral_thermal_sq_idealGas hm.ne' he hθ u hRs he_eq hgradE hp,
    bgkViscosity_apply, bgkConductivity_apply]
  field_simp

/-- Classical first-order Chapman–Enskog Cauchy stress evaluation (`\label{eq:ns-closures}`,
`paper.tex:898`). -/
theorem cauchyStress_firstOrder_ce {m e : ℝ} (hm : m ≠ 0) (he : 0 < e) {ρ p τ Kn τTilde : ℝ}
    (u : EuclideanSpace ℝ (Fin 3)) {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsSymm)
    (gradE : EuclideanSpace ℝ (Fin 3)) (hp : p = (2 / 3 : ℝ) * ρ * e) (hτ : τ = Kn * τTilde) :
    cauchyStress m u
        (fun v ↦ localMaxwellian m ρ u e v +
          Kn * firstOrderCorrection τTilde m ρ u e D gradE v) =
      (-p) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 * bgkViscosity τ p) • Elasticity.deviatoric D := by
  ext i j
  have hP : PolyInt m ρ u e (fun v ↦ (v i - u i) * (v j - u j)) :=
    (((pi_const he m ρ u 1).coord j).coord i).congr fun _ ↦ by ring
  have hf0_ij : Integrable (fun v ↦ m * (v i - u i) * (v j - u j) * f0 m ρ u e v) :=
    (hP.cmul m).int.congr (ev fun _ ↦ by dsimp; ring)
  have hf1_ij : Integrable (fun v ↦ m * (v i - u i) * (v j - u j) *
      (Kn * f1 τTilde m ρ u e D gradE v)) :=
    ((hP.mul_f1 τTilde D gradE).const_mul (m * Kn)).congr (ev fun _ ↦ by dsimp; ring)
  have h0_eq : (-∫ v, m * (v i - u i) * (v j - u j) * f0 m ρ u e v) =
      (-((2 / 3 : ℝ) * ρ * e)) * (1 : Mat3) i j := by
    simpa [cauchyStress_apply] using
      congrFun (congrFun (cauchyStress_localMaxwellian hm he ρ u) i) j
  set Eij : Mat3 := Matrix.of fun r s ↦ if r = i ∧ s = j then (1 : ℝ) else 0
  have hEij : ∀ w : V3, ⟪vecOuter w w, Eij⟫_ℝ = w i * w j := fun w ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Eij, vecOuter_apply]
  have ht_0 : (∫ v, (v i - u i) * (v j - u j) *
      ⟪thermalAuxVec e (v - u), e⁻¹ • gradE⟫_ℝ * f0 m ρ u e v) = 0 :=
    integral_odd_peculiar u fun w ↦ by
      simp only [add_sub_cancel_right, PiLp.add_apply, PiLp.neg_apply, thermalAuxVec_apply,
        norm_neg, inner_smul_left, inner_neg_left, f0_neg_add]; ring
  have hDd := Elasticity.isSymm_deviatoric hD
  have hEij_Dd : ⟪Matrix.infinitesimalStrain Eij, dev D⟫_ℝ = dev D i j := by
    rw [real_inner_comm, ← frob_symm_strain hDd Eij, real_inner_comm,
      Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Eij]
  have h1_int : (∫ v, m * (v i - u i) * (v j - u j) * (Kn * f1 τTilde m ρ u e D gradE v)) =
      -((2 * bgkViscosity τ p) * dev D i j) := by
    rw [show (fun v ↦ m * (v i - u i) * (v j - u j) * (Kn * f1 τTilde m ρ u e D gradE v)) =
        fun v ↦ (m * Kn) * ((v i - u i) * (v j - u j) * f1 τTilde m ρ u e D gradE v) by ext; ring,
      integral_const_mul, integral_mul_f1 hP τTilde D gradE, ht_0, mul_zero, add_zero,
      show (fun v ↦ ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ *
          ((v i - u i) * (v j - u j)) * f0 m ρ u e v) = fun v ↦
        ⟪vecOuter (v - u) (v - u), Eij⟫_ℝ * ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ *
          f0 m ρ u e v by ext v; rw [hEij (v - u)]; simp only [PiLp.sub_apply]; ring,
      integral_vecOuter_strain he, Matrix.infinitesimalStrain_eq_self_of_isSymm hDd, hEij_Dd,
      Elasticity.trace_deviatoric, mul_zero, add_zero, bgkViscosity_apply, hp, hτ]
    have he0 := he.ne'; field_simp
  rw [cauchyStress_apply, show (fun v ↦ m * (v i - u i) * (v j - u j) *
        (f0 m ρ u e v + Kn * f1 τTilde m ρ u e D gradE v)) =
      fun v ↦ m * (v i - u i) * (v j - u j) * f0 m ρ u e v +
        m * (v i - u i) * (v j - u j) * (Kn * f1 τTilde m ρ u e D gradE v) by ext; ring,
    ig_add hf0_ij hf1_ij, neg_add, h0_eq, h1_int, hp, Matrix.add_apply, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-- Classical first-order Chapman–Enskog Fourier heat-flux evaluation (`\label{eq:ns-closures}`,
`paper.tex:898`). -/
theorem heatFlux_firstOrder_ce {m e : ℝ} (hm : m ≠ 0) (he : 0 < e) {Rs ρ p τ Kn τTilde : ℝ}
    (u : EuclideanSpace ℝ (Fin 3)) (D : Matrix (Fin 3) (Fin 3) ℝ)
    {gradE gradTheta : EuclideanSpace ℝ (Fin 3)}
    (hgradE : gradE = ((3 / 2 : ℝ) * Rs) • gradTheta)
    (hp : p = (2 / 3 : ℝ) * ρ * e) (hτ : τ = Kn * τTilde) :
    heatFlux m u
        (fun v ↦ localMaxwellian m ρ u e v +
          Kn * firstOrderCorrection τTilde m ρ u e D gradE v) =
      (-bgkConductivity Rs τ p) • gradTheta := by
  have hb := pi_const he m ρ u 1
  have hQ0_int : Integrable (fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 *
      f0 m ρ u e v) • (v - u)) := by
    rw [integrable_euclidean3_iff]; intro i
    exact (((hb.coord i).norm2).cmul ((1 / 2 : ℝ) * m)).int.congr (ev fun v ↦ by
      dsimp; change _ = ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * f0 m ρ u e v) * (v i - u i); ring)
  have hP : ∀ i : Fin 3, PolyInt m ρ u e (fun v ↦ ‖v - u‖ ^ 2 * (v i - u i)) := fun i ↦
    ((hb.coord i).norm2).congr fun v ↦ by dsimp only; ring
  have hQ1_int : Integrable (fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 *
      (Kn * f1 τTilde m ρ u e D gradE v)) • (v - u)) := by
    rw [integrable_euclidean3_iff]; intro i
    exact (((hP i).mul_f1 τTilde D gradE).const_mul ((1 / 2 : ℝ) * m * Kn)).congr (ev fun v ↦ by
      dsimp; change _ = ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 *
        (Kn * f1 τTilde m ρ u e D gradE v)) * (v i - u i); ring)
  have hQ0 := heatFlux_localMaxwellian he m ρ u; rw [heatFlux_apply] at hQ0
  rw [heatFlux_apply, show (fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 *
        (f0 m ρ u e v + Kn * f1 τTilde m ρ u e D gradE v)) • (v - u)) =
      fun v ↦ ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * f0 m ρ u e v) • (v - u) +
        ((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 * (Kn * f1 τTilde m ρ u e D gradE v)) • (v - u) by
      ext v i; simp [PiLp.smul_apply, smul_eq_mul]; ring,
    integral_add hQ0_int hQ1_int, hQ0, zero_add]
  ext i; rw [integral_euclidean3_apply hQ1_int i, PiLp.smul_apply, smul_eq_mul]
  set ψ₂ : ℝ → ℝ := fun r ↦ (3 / 4 : ℝ) * (r ^ 2 / e) - (5 / 2 : ℝ)
  have hψ_poly : PolyInt m ρ u e (fun v ↦ ‖v - u‖ ^ 2 * ψ₂ ‖v - u‖) :=
    ((hb.norm2.norm2.cmul (3 / (4 * e))).sub (hb.norm2.cmul (5 / 2 : ℝ))).congr fun _ ↦ by
      dsimp [ψ₂]; ring
  have hqv_0 : (∫ v, ⟪vecOuter (v - u) (v - u), dev D⟫_ℝ *
      (‖v - u‖ ^ 2 * (v i - u i)) * f0 m ρ u e v) = 0 :=
    integral_odd_peculiar u fun w ↦ by
      simp only [add_sub_cancel_right, norm_neg, PiLp.add_apply, PiLp.neg_apply,
        vecOuter_neg_self, f0_neg_add]; ring
  have hrad_val : (∫ v, ‖v - u‖ ^ 2 * ψ₂ ‖v - u‖ * ‖v - u‖ ^ 2 * f0 m ρ u e v) =
      (20 / 3 : ℝ) * (ρ * e ^ 2 / m) := by
    rw [show (fun v ↦ ‖v - u‖ ^ 2 * ψ₂ ‖v - u‖ * ‖v - u‖ ^ 2 * f0 m ρ u e v) =
          fun v ↦ ((3 / (4 * e)) * ‖v - u‖ ^ 6 + (-(5 / 2 : ℝ)) * ‖v - u‖ ^ 4 +
            (0 : ℝ) * ‖v - u‖ ^ 2) * f0 m ρ u e v by ext; dsimp [ψ₂]; ring,
      integral_poly_norm he]; have he0 := he.ne'; field_simp; ring
  rw [show (fun v ↦ (((1 / 2 : ℝ) * m * ‖v - u‖ ^ 2 *
          (Kn * f1 τTilde m ρ u e D gradE v)) • (v - u)) i) =
      fun v ↦ ((1 / 2 : ℝ) * m * Kn) * ((‖v - u‖ ^ 2 * (v i - u i)) *
        f1 τTilde m ρ u e D gradE v) by
      ext v; rw [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; ring,
    integral_const_mul, integral_mul_f1 (hP i) τTilde D gradE, hqv_0, mul_zero, zero_add,
    show (fun v ↦ (‖v - u‖ ^ 2 * (v i - u i)) *
        ⟪thermalAuxVec e (v - u), e⁻¹ • gradE⟫_ℝ * f0 m ρ u e v) =
      fun v ↦ ⟪(‖v - u‖ ^ 2) • (v - u), e3 i⟫_ℝ *
        ⟪ψ₂ ‖v - u‖ • (v - u), e⁻¹ • gradE⟫_ℝ * f0 m ρ u e v by
      ext v; rw [thermalAuxVec_apply, inner_smul_left, RCLike.conj_to_real, inner_e3]; rfl,
    integral_radial_inner u (fun r ↦ r ^ 2) ψ₂ hψ_poly, hrad_val,
    show ⟪e3 i, e⁻¹ • gradE⟫_ℝ = e⁻¹ * gradE i by
      rw [real_inner_comm, inner_e3, PiLp.smul_apply, smul_eq_mul],
    hgradE, PiLp.smul_apply, smul_eq_mul, bgkConductivity_apply, hp, hτ]
  have he0 := he.ne'; field_simp; ring

end Papers.arxiv_2602_21384
