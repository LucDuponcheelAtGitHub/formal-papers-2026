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
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Similar Traveling-Wave Profiles, Energy Scaling, Dynamic Rescaling, and Sinh Domain

Traveling-wave backward self-similar ansatz, steady-state profile equations, physical energy
scaling constraint $\lambda \ge 2/5$, dynamic rescaling modulation equations and steady-state
fixed-point correspondence, and the computational-domain $\sinh$ coordinate transformation for
the convection-varied and full 3D axisymmetric Euler equations from `arXiv:2609.10867v2`.

## Main declarations

* `travelingCoords`, `travelingAnsatz`, `hasDerivAt_travelingCoords_fst`,
  `hasDerivAt_travelingCoords_snd`, `hasDerivAt_travelingAnsatz_time`,
  `partialRho_travelingAnsatz`, `partialZ_travelingAnsatz`, `meridianVelR_travelingAnsatz`,
  `meridianVelZ_travelingAnsatz`, `axisymElliptic_travelingAnsatz`,
  `traveling_scaling_exponents_iff`, `IsConvectionVariedProfileAt`,
  `IsConvectionVariedProfileExpandedAt`, `isConvectionVariedProfileAt_iff_expanded`,
  `IsEulerProfileAt`, `isConvectionVariedAxisymEulerAt_travelingAnsatz_iff`,
  `isAxisymEulerAt_travelingAnsatz_half_iff`
* `convectionVariedEnergy`, `axisymEnergy`, `convectionVariedEnergy_travelingAnsatz`,
  `two_fifths_le_of_convectionVariedEnergy_bounded`, `axisymEnergy_travelingAnsatz`,
  `two_fifths_le_of_axisymEnergy_bounded`, `tendsto_axisymEnergy_travelingAnsatz_zero_of_gt`,
  `axisymEnergy_travelingAnsatz_two_fifths`, `exists_axisymEnergy_pos`
* `dynamicRescaledCoords`, `dynamicRescaledField`, `IsConvectionVariedDynamicRescaledAt`,
  `IsEulerDynamicRescaledAt`, `dynamic_rescaling_rate_relation`,
  `isConvectionVariedAxisymEulerAt_dynamicRescaledField_iff`,
  `isAxisymEulerAt_dynamicRescaledField_half_iff`,
  `isConvectionVariedDynamicRescaledAt_const_iff_profile`,
  `isEulerDynamicRescaledAt_half_const_iff_profile`
* `sinhCoords`, `compPullback`, `compEllipticOffAxis`, `compElliptic`,
  `partialRho_sinhCoords_eq_div_cosh`, `partialZ_sinhCoords_eq_div_cosh`,
  `partialRho_partialRho_sinhCoords`, `partialZ_partialZ_sinhCoords`,
  `tendsto_partialRho_div_sinh_mul_cosh`, `tendsto_compEllipticOffAxis_zero`,
  `compElliptic_compPullback`, `IsCompConvectionVariedProfileAt`, `IsCompEulerProfileAt`,
  `isCompConvectionVariedProfileAt_compPullback_iff`,
  `isEulerProfileAt_half_strainedSwirl`, `not_isEulerProfileAt_const_swirl`

## Source correspondence

* Source preprint: `arXiv:2609.10867v2` (`main_short_version.tex` Sections 1.2, 1.3, 3.1;
  `main_supplemental.tex` Sections 1.2, 1.3, 2.1.3, 3.1, and Sections 5–9).
* `\label{sec: Ansatz}`, `\eqref{ansantz1}`–`\eqref{ansantz3}`, `\eqref{eq:center_speed}`,
  `\eqref{eq:z_coordinate_speed_ansatz}`, `\eqref{eq:scaling_exponents}`,
  `\eqref{eq:ProfileEq1_appx}`–`\eqref{eq:ProfileEq3_expanded_appx}` — Section 1 declarations.
* `\label{thm:energy-scaling}`,
  `\eqref{eq:energy_functional_epsilon}`, `\eqref{eq:energy_functional_appx}`,
  `\eqref{eq:energy_scaling_relation_appx}`, `\eqref{eq:energy_scaling_lambda_bound}` — Section 2.
* `\label{sec: Dynamic Rescaling}`, `\eqref{eq:dynamic_rescaled_u}`–
  `\eqref{eq:limiting_amplitude_rates}` — Section 3.
* `\label{sec: sinhTransform}`, `\eqref{eq:firstDerivativesComp}`,
  `\eqref{eq:secondDerivativeZComp}`, `\eqref{eq:Ecomp}`, `\eqref{eq:NSCompU}` — Section 4.

## Formalization Notes
None. -/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_10867
open Filter MeasureTheory Set TauCeti.PDE
open scoped ENNReal Real Topology

/-! ### 1. Traveling-wave self-similar ansatz and steady-state profile equations -/

private lemma hasDerivAt_spacetime_comp (f : ℝ → ℝ × ℝ → ℝ) (c : ℝ → ℝ × ℝ) {t r' z' : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, c t))
    (hr : HasDerivAt (fun s ↦ (c s).1) r' t) (hz : HasDerivAt (fun s ↦ (c s).2) z' t) :
    HasDerivAt (fun s ↦ f s (c s)) (deriv (fun s ↦ f s (c t)) t +
      r' * partialRho (f t) (c t) + z' * partialZ (f t) (c t)) t := by
  let q : ℝ × ℝ := c t; let L := fderiv ℝ (Function.uncurry f) (t, q)
  have ht_slice : HasDerivAt (fun s ↦ f s q) (L (1, (0, 0))) t := by
    change HasDerivAt (Function.uncurry f ∘ fun e ↦ (e, q))
      ((L.comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × ℝ))) 1) t
    exact (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t q)).hasDerivAt
  have hq_slice := hf.hasFDerivAt.comp q (hasFDerivAt_prodMk_right (𝕜 := ℝ) t q)
  have hpR : partialRho (f t) q = L (0, (1, 0)) := partialRho_of_hasFDerivAt hq_slice
  have hpZ : partialZ (f t) q = L (0, (0, 1)) := partialZ_of_hasFDerivAt hq_slice
  refine (hf.hasFDerivAt.comp t ((hasDerivAt_id t).hasFDerivAt.prodMk
    (hr.hasFDerivAt.prodMk hz.hasFDerivAt))).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hsplit : ((1 : ℝ), (r', z')) = (1, (0, 0)) + r' • (0, (1, 0)) + z' • (0, (0, 1)) := by
    ext <;> simp
  change L ((1 : ℝ), (r', z')) = _; rw [hsplit, map_add, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ht_slice.deriv, hpR, hpZ]
private lemma partialRho_scale_shift (a s b : ℝ) (F : ℝ × ℝ → ℝ) (q₀ : ℝ × ℝ) :
    partialRho (fun p : ℝ × ℝ ↦ a * F (p.1 / s, (p.2 - b) / s)) q₀ =
      (a / s) * partialRho F (q₀.1 / s, (q₀.2 - b) / s) := by
  let g : ℝ → ℝ := fun r ↦ F (r, (q₀.2 - b) / s)
  rw [partialRho_def, show (fun r₀ ↦ a * F (r₀ / s, (q₀.2 - b) / s)) = fun r₀ ↦ a * g (s⁻¹ * r₀)
    from funext fun _ ↦ by simp [g, div_eq_inv_mul], deriv_const_mul_field, deriv_comp_mul_left,
    smul_eq_mul, ← div_eq_inv_mul q₀.1 s]; dsimp only [g]
  rw [partialRho_def F, div_eq_mul_inv a s]; ring
private lemma partialZ_scale_shift (a s b : ℝ) (F : ℝ × ℝ → ℝ) (q₀ : ℝ × ℝ) :
    partialZ (fun p : ℝ × ℝ ↦ a * F (p.1 / s, (p.2 - b) / s)) q₀ =
      (a / s) * partialZ F (q₀.1 / s, (q₀.2 - b) / s) := by
  let g : ℝ → ℝ := fun w ↦ F (q₀.1 / s, s⁻¹ * w)
  rw [partialZ_def, show (fun z₀ ↦ a * F (q₀.1 / s, (z₀ - b) / s)) = fun z₀ ↦ a * g (z₀ - b)
    from funext fun _ ↦ by simp [g, div_eq_inv_mul], deriv_const_mul_field, deriv_comp_sub_const,
    show g = fun w ↦ F (q₀.1 / s, s⁻¹ * w) from rfl,
    deriv_comp_mul_left (c := s⁻¹) (f := fun z ↦ F (q₀.1 / s, z)) (x := q₀.2 - b),
    smul_eq_mul, ← div_eq_inv_mul (q₀.2 - b) s, partialZ_def F, div_eq_mul_inv a s]; ring
private lemma axisymElliptic_scale_shift (a s b : ℝ) (hs : s ≠ 0) (Ψ : ℝ × ℝ → ℝ) (q₀ : ℝ × ℝ) :
    axisymElliptic (fun p : ℝ × ℝ ↦ a * Ψ (p.1 / s, (p.2 - b) / s)) q₀ =
      (a / s ^ 2) * axisymElliptic Ψ (q₀.1 / s, (q₀.2 - b) / s) := by
  let ψ_b : ℝ × ℝ → ℝ := fun p ↦ a * Ψ (p.1 / s, (p.2 - b) / s)
  have hr1 : partialRho ψ_b = fun p ↦ (a / s) * partialRho Ψ (p.1 / s, (p.2 - b) / s) :=
    funext fun p ↦ partialRho_scale_shift a s b Ψ p
  have hz1 : partialZ ψ_b = fun p ↦ (a / s) * partialZ Ψ (p.1 / s, (p.2 - b) / s) :=
    funext fun p ↦ partialZ_scale_shift a s b Ψ p
  have hr2 : partialRho (partialRho ψ_b) q₀ =
      (a / s ^ 2) * partialRho (partialRho Ψ) (q₀.1 / s, (q₀.2 - b) / s) := by
    rw [hr1, partialRho_scale_shift]; field_simp [hs]
  have hz2 : partialZ (partialZ ψ_b) q₀ =
      (a / s ^ 2) * partialZ (partialZ Ψ) (q₀.1 / s, (q₀.2 - b) / s) := by
    rw [hz1, partialZ_scale_shift]; field_simp [hs]
  change axisymElliptic ψ_b q₀ = _; by_cases hq : q₀.1 = 0
  · rw [show q₀ = (0, q₀.2) from Prod.ext hq rfl] at hr2 hz2 ⊢
    simp only [zero_div, axisymElliptic_zero_left] at hr2 hz2 ⊢; rw [hr2, hz2]; ring
  · rw [axisymElliptic_of_ne_zero hq, axisymElliptic_of_ne_zero (div_ne_zero hq hs),
      axisymEllipticOffAxis_apply, axisymEllipticOffAxis_apply, hr2, hz2, hr1]
    dsimp only; field_simp [hs, hq]

/-- Rescaled traveling-wave meridional coordinates
$(r, z) = (\mathring{r}/(T - t)^\lambda, (\mathring{z} - \mathring{z}_c(t))/(T - t)^\lambda)$. -/
def travelingCoords (T lam : ℝ) (z_c : ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) : ℝ × ℝ :=
  (q₀.1 / (T - t) ^ lam, (q₀.2 - z_c t) / (T - t) ^ lam)
theorem travelingCoords_def (T lam : ℝ) (z_c : ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) :
    travelingCoords T lam z_c t q₀ = (q₀.1 / (T - t) ^ lam, (q₀.2 - z_c t) / (T - t) ^ lam) := rfl
@[simp, grind =] theorem travelingCoords_fst (T lam : ℝ) (z_c : ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) :
    (travelingCoords T lam z_c t q₀).1 = q₀.1 / (T - t) ^ lam := rfl
@[simp, grind =] theorem travelingCoords_snd (T lam : ℝ) (z_c : ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) :
    (travelingCoords T lam z_c t q₀).2 = (q₀.2 - z_c t) / (T - t) ^ lam := rfl
/-- Backward self-similar traveling-wave ansatz $(T - t)^c F(r, z)$. -/
def travelingAnsatz (T lam c : ℝ) (z_c : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) : ℝ :=
  (T - t) ^ c * F (travelingCoords T lam z_c t q₀)
theorem travelingAnsatz_def (T lam c : ℝ) (z_c : ℝ → ℝ) (F : ℝ × ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) :
    travelingAnsatz T lam c z_c F t q₀ = (T - t) ^ c * F (travelingCoords T lam z_c t q₀) := rfl
@[simp, grind =] theorem travelingAnsatz_apply (T lam c : ℝ) (z_c : ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    (t : ℝ) (q₀ : ℝ × ℝ) :
    travelingAnsatz T lam c z_c F t q₀ = (T - t) ^ c * F (travelingCoords T lam z_c t q₀) := rfl
/-- On-axis preservation of `travelingCoords` for $t < T$: $r = 0 \iff \mathring{r} = 0$. -/
theorem travelingCoords_fst_eq_zero_iff {T lam t : ℝ} (z_c : ℝ → ℝ) (q₀ : ℝ × ℝ) (ht : t < T) :
    (travelingCoords T lam z_c t q₀).1 = 0 ↔ q₀.1 = 0 := by
  rw [travelingCoords_fst, div_eq_zero_iff]
  exact ⟨fun h ↦ h.resolve_right (Real.rpow_pos_of_pos (sub_pos.mpr ht) lam).ne', Or.inl⟩
private lemma hasDerivAt_sub_rpow {T p t : ℝ} (ht : t < T) :
    HasDerivAt (fun s ↦ (T - s) ^ p) (-p * (T - t) ^ (p - 1)) t := by
  have hsub : HasDerivAt (fun s ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_const t T).fun_sub (hasDerivAt_id t)
  exact (hsub.rpow_const (Or.inl (sub_pos.mpr ht).ne')).congr_deriv (by ring)
/-- Radial coordinate time derivative under `travelingCoords` ($t < T$). -/
theorem hasDerivAt_travelingCoords_fst {T lam t : ℝ} (z_c : ℝ → ℝ) (q₀ : ℝ × ℝ) (ht : t < T) :
    HasDerivAt (fun s ↦ (travelingCoords T lam z_c s q₀).1)
      (lam * (travelingCoords T lam z_c t q₀).1 / (T - t)) t := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hpow : 0 < (T - t) ^ lam := Real.rpow_pos_of_pos hτ lam
  refine ((hasDerivAt_const t q₀.1).div (hasDerivAt_sub_rpow ht) hpow.ne').congr_deriv ?_
  rw [travelingCoords_fst, zero_mul, zero_sub, Real.rpow_sub hτ, Real.rpow_one]
  field_simp [hτ.ne', hpow.ne']
/-- Axial coordinate time derivative under `travelingCoords` ($t < T$) when
$\dot{z}_c(t) = -C (T - t)^{\lambda - 1}$: $\partial_t z = (\lambda z + C)/(T - t)$. -/
theorem hasDerivAt_travelingCoords_snd {T lam C t : ℝ} {z_c : ℝ → ℝ} (q₀ : ℝ × ℝ) (ht : t < T)
    (hzc : HasDerivAt z_c (-C * (T - t) ^ (lam - 1)) t) :
    HasDerivAt (fun s ↦ (travelingCoords T lam z_c s q₀).2)
      ((lam * (travelingCoords T lam z_c t q₀).2 + C) / (T - t)) t := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hpow : 0 < (T - t) ^ lam := Real.rpow_pos_of_pos hτ lam
  have hnum : HasDerivAt (fun s ↦ q₀.2 - z_c s) (C * (T - t) ^ (lam - 1)) t := by
    simpa using (hasDerivAt_const t q₀.2).fun_sub hzc
  refine (hnum.div (hasDerivAt_sub_rpow ht) hpow.ne').congr_deriv ?_
  rw [travelingCoords_snd, Real.rpow_sub hτ, Real.rpow_one]; field_simp [hτ.ne', hpow.ne']; ring
/-- **Time-derivative chain rule for `travelingAnsatz`** ($t < T$) when
$\dot{z}_c(t) = -C (T - t)^{\lambda - 1}$ and $F$ is differentiable at
`travelingCoords T lam z_c t q₀`. -/
theorem hasDerivAt_travelingAnsatz_time {T lam c C t : ℝ} {z_c : ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {q₀ : ℝ × ℝ} (ht : t < T) (hzc : HasDerivAt z_c (-C * (T - t) ^ (lam - 1)) t)
    (hF : DifferentiableAt ℝ F (travelingCoords T lam z_c t q₀)) :
    HasDerivAt (fun s ↦ travelingAnsatz T lam c z_c F s q₀)
      ((T - t) ^ (c - 1) * (-c * F (travelingCoords T lam z_c t q₀) +
        lam * (travelingCoords T lam z_c t q₀).1 * partialRho F (travelingCoords T lam z_c t q₀) +
        (lam * (travelingCoords T lam z_c t q₀).2 + C) *
          partialZ F (travelingCoords T lam z_c t q₀))) t := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hcomp := hasDerivAt_spacetime_comp (fun _ ↦ F) (fun s ↦ travelingCoords T lam z_c s q₀)
    (hF.comp (t, travelingCoords T lam z_c t q₀) differentiableAt_snd)
    (hasDerivAt_travelingCoords_fst z_c q₀ ht) (hasDerivAt_travelingCoords_snd q₀ ht hzc)
  refine ((hasDerivAt_sub_rpow ht).fun_mul hcomp).congr_deriv ?_
  rw [deriv_const, zero_add, show (T - t) ^ c = (T - t) ^ (c - 1) * (T - t) by
    rw [← Real.rpow_add_one hτ.ne', sub_add_cancel]]; field_simp [hτ.ne']; ring
/-- Radial spatial derivative scaling of `travelingAnsatz` ($t < T$). -/
theorem partialRho_travelingAnsatz {T lam c t : ℝ} (z_c : ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    (q₀ : ℝ × ℝ) (ht : t < T) : partialRho (travelingAnsatz T lam c z_c F t) q₀ =
      (T - t) ^ (c - lam) * partialRho F (travelingCoords T lam z_c t q₀) := by
  rw [show travelingAnsatz T lam c z_c F t =
      fun p ↦ (T - t) ^ c * F (p.1 / (T - t) ^ lam, (p.2 - z_c t) / (T - t) ^ lam) from rfl,
    partialRho_scale_shift, Real.rpow_sub (sub_pos.mpr ht)]; rfl
/-- Axial spatial derivative scaling of `travelingAnsatz` ($t < T$). -/
theorem partialZ_travelingAnsatz {T lam c t : ℝ} (z_c : ℝ → ℝ) (F : ℝ × ℝ → ℝ)
    (q₀ : ℝ × ℝ) (ht : t < T) : partialZ (travelingAnsatz T lam c z_c F t) q₀ =
      (T - t) ^ (c - lam) * partialZ F (travelingCoords T lam z_c t q₀) := by
  rw [show travelingAnsatz T lam c z_c F t =
      fun p ↦ (T - t) ^ c * F (p.1 / (T - t) ^ lam, (p.2 - z_c t) / (T - t) ^ lam) from rfl,
    partialZ_scale_shift, Real.rpow_sub (sub_pos.mpr ht)]; rfl
/-- Physical radial meridian velocity scaling under `travelingAnsatz` ($t < T$). -/
theorem meridianVelR_travelingAnsatz {T lam c t : ℝ} (z_c : ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ)
    (q₀ : ℝ × ℝ) (ht : t < T) : meridianVelR (travelingAnsatz T lam c z_c Ψ t) q₀ =
      (T - t) ^ c * meridianVelR Ψ (travelingCoords T lam z_c t q₀) := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  rw [meridianVelR_apply, partialZ_travelingAnsatz z_c Ψ q₀ ht, meridianVelR_apply,
    travelingCoords_fst, Real.rpow_sub hτ]; field_simp [(Real.rpow_pos_of_pos hτ lam).ne']
/-- Physical axial meridian velocity scaling under `travelingAnsatz` ($t < T$). -/
theorem meridianVelZ_travelingAnsatz {T lam c t : ℝ} (z_c : ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ)
    (q₀ : ℝ × ℝ) (ht : t < T) : meridianVelZ (travelingAnsatz T lam c z_c Ψ t) q₀ =
      (T - t) ^ c * meridianVelZ Ψ (travelingCoords T lam z_c t q₀) := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  rw [meridianVelZ_apply, travelingAnsatz_apply, partialRho_travelingAnsatz z_c Ψ q₀ ht,
    meridianVelZ_apply, travelingCoords_fst, Real.rpow_sub hτ]
  field_simp [(Real.rpow_pos_of_pos hτ lam).ne']
/-- **Elliptic operator scaling under `travelingAnsatz`** ($t < T$) across all
$\mathring{q} \in \mathbb{R}^2$. -/
theorem axisymElliptic_travelingAnsatz {T lam c t : ℝ} (z_c : ℝ → ℝ) (Ψ : ℝ × ℝ → ℝ)
    (q₀ : ℝ × ℝ) (ht : t < T) : axisymElliptic (travelingAnsatz T lam c z_c Ψ t) q₀ =
      (T - t) ^ (c - 2 * lam) * axisymElliptic Ψ (travelingCoords T lam z_c t q₀) := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  rw [show travelingAnsatz T lam c z_c Ψ t = fun p ↦ (T - t) ^ c * Ψ
      (p.1 / (T - t) ^ lam, (p.2 - z_c t) / (T - t) ^ lam) from rfl,
    axisymElliptic_scale_shift _ _ _ (Real.rpow_pos_of_pos hτ lam).ne',
    ← Real.rpow_natCast ((T - t) ^ lam) 2, ← Real.rpow_mul hτ.le,
    show lam * (2 : ℕ) = 2 * lam by push_cast; ring, Real.rpow_sub hτ]; rfl
/-- **Scaling-exponent balance characterization** ($c_u = -1, c_\omega = -1 - \lambda$). -/
theorem traveling_scaling_exponents_iff (lam c_u c_ω c_psi : ℝ) :
    (c_u - 1 = c_u + c_psi - lam ∧ c_ω - 1 = 2 * c_u - lam ∧ c_ω = c_psi - 2 * lam) ↔
      (c_u = -1 ∧ c_ω = -1 - lam ∧ c_psi = -1 + lam) := by
  exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun h ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- Steady-state traveling-wave profile system for the convection-varied 3D axisymmetric Euler
equations with convection strength $\varepsilon$, blowup rate $\lambda$, and drift speed $C$. -/
def IsConvectionVariedProfileAt (ε lam C : ℝ) (U Ω Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  U q + (lam * q.1 + ε * meridianVelR Ψ q) * partialRho U q +
      (C + lam * q.2 + ε * meridianVelZ Ψ q) * partialZ U q = 2 * U q * partialZ Ψ q ∧
  (1 + lam) * Ω q + (lam * q.1 + ε * meridianVelR Ψ q) * partialRho Ω q +
      (C + lam * q.2 + ε * meridianVelZ Ψ q) * partialZ Ω q = 2 * U q * partialZ U q ∧
  -axisymElliptic Ψ q = Ω q
@[simp, grind =] theorem isConvectionVariedProfileAt_iff {ε lam C : ℝ} {U Ω Ψ : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} : IsConvectionVariedProfileAt ε lam C U Ω Ψ q ↔
      U q + (lam * q.1 + ε * meridianVelR Ψ q) * partialRho U q +
          (C + lam * q.2 + ε * meridianVelZ Ψ q) * partialZ U q = 2 * U q * partialZ Ψ q ∧
      (1 + lam) * Ω q + (lam * q.1 + ε * meridianVelR Ψ q) * partialRho Ω q +
          (C + lam * q.2 + ε * meridianVelZ Ψ q) * partialZ Ω q = 2 * U q * partialZ U q ∧
      -axisymElliptic Ψ q = Ω q := Iff.rfl
/-- Expanded velocity-eliminated steady-state profile system in terms of $(U, \Omega, \Psi)$. -/
def IsConvectionVariedProfileExpandedAt (ε lam C : ℝ) (U Ω Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  U q + q.1 * (lam - ε * partialZ Ψ q) * partialRho U q +
      (C + lam * q.2 + ε * (2 * Ψ q + q.1 * partialRho Ψ q)) * partialZ U q =
    2 * U q * partialZ Ψ q ∧
  (1 + lam) * Ω q + q.1 * (lam - ε * partialZ Ψ q) * partialRho Ω q +
      (C + lam * q.2 + ε * (2 * Ψ q + q.1 * partialRho Ψ q)) * partialZ Ω q =
    2 * U q * partialZ U q ∧ -axisymElliptic Ψ q = Ω q
@[simp, grind =] theorem isConvectionVariedProfileExpandedAt_iff
    {ε lam C : ℝ} {U Ω Ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} :
    IsConvectionVariedProfileExpandedAt ε lam C U Ω Ψ q ↔
      U q + q.1 * (lam - ε * partialZ Ψ q) * partialRho U q +
          (C + lam * q.2 + ε * (2 * Ψ q + q.1 * partialRho Ψ q)) * partialZ U q =
        2 * U q * partialZ Ψ q ∧
      (1 + lam) * Ω q + q.1 * (lam - ε * partialZ Ψ q) * partialRho Ω q +
          (C + lam * q.2 + ε * (2 * Ψ q + q.1 * partialRho Ψ q)) * partialZ Ω q =
        2 * U q * partialZ U q ∧ -axisymElliptic Ψ q = Ω q := Iff.rfl
/-- Equivalence of `IsConvectionVariedProfileAt` and `IsConvectionVariedProfileExpandedAt`. -/
theorem isConvectionVariedProfileAt_iff_expanded
    {ε lam C : ℝ} {U Ω Ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} :
    IsConvectionVariedProfileAt ε lam C U Ω Ψ q ↔
      IsConvectionVariedProfileExpandedAt ε lam C U Ω Ψ q := by
  simp only [isConvectionVariedProfileAt_iff, isConvectionVariedProfileExpandedAt_iff,
    meridianVelR_apply, meridianVelZ_apply]
  exact and_congr (by constructor <;> intro h <;> linarith)
    (and_congr_left fun _ ↦ by constructor <;> intro h <;> linarith)
/-- Steady-state traveling-wave profile system for 3D axisymmetric Euler ($\varepsilon = 1$). -/
def IsEulerProfileAt (lam C : ℝ) (U Ω Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Prop :=
  IsConvectionVariedProfileAt 1 lam C U Ω Ψ q
theorem isEulerProfileAt_iff_convectionVaried {lam C : ℝ} {U Ω Ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} :
    IsEulerProfileAt lam C U Ω Ψ q ↔ IsConvectionVariedProfileAt 1 lam C U Ω Ψ q := Iff.rfl
@[simp, grind =] theorem isEulerProfileAt_iff {lam C : ℝ} {U Ω Ψ : ℝ × ℝ → ℝ} {q : ℝ × ℝ} :
    IsEulerProfileAt lam C U Ω Ψ q ↔
      U q + (lam * q.1 + meridianVelR Ψ q) * partialRho U q +
          (C + lam * q.2 + meridianVelZ Ψ q) * partialZ U q = 2 * U q * partialZ Ψ q ∧
      (1 + lam) * Ω q + (lam * q.1 + meridianVelR Ψ q) * partialRho Ω q +
          (C + lam * q.2 + meridianVelZ Ψ q) * partialZ Ω q = 2 * U q * partialZ U q ∧
      -axisymElliptic Ψ q = Ω q := by simp [IsEulerProfileAt]

/-- **Traveling-wave profile reduction for the convection-varied axisymmetric Euler system**: for
$t < T$, $\dot{z}_c(t) = -C (T - t)^{\lambda - 1}$, and $(U, \Omega)$ differentiable at
`q = travelingCoords T lam z_c t q₀`, the ansatz with exponents $c_u = -1$,
$c_\omega = -1 - \lambda$, and $c_\psi = -1 + \lambda$ satisfies `IsConvectionVariedAxisymEulerAt`
at $(t, \mathring{q})$ iff $(U, \Omega, \Psi)$ satisfies `IsConvectionVariedProfileAt` at $q$. -/
theorem isConvectionVariedAxisymEulerAt_travelingAnsatz_iff
    {ε T lam C t : ℝ} {z_c : ℝ → ℝ} {U Ω Ψ : ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ}
    (ht : t < T) (hzc : HasDerivAt z_c (-C * (T - t) ^ (lam - 1)) t)
    (hU : DifferentiableAt ℝ U (travelingCoords T lam z_c t q₀))
    (hΩ : DifferentiableAt ℝ Ω (travelingCoords T lam z_c t q₀)) :
    IsConvectionVariedAxisymEulerAt ε
        (travelingAnsatz T lam (-1) z_c U) (travelingAnsatz T lam (-1 - lam) z_c Ω)
        (travelingAnsatz T lam (-1 + lam) z_c Ψ) t q₀ ↔
      IsConvectionVariedProfileAt ε lam C U Ω Ψ (travelingCoords T lam z_c t q₀) := by
  have hτ : 0 < T - t := sub_pos.mpr ht
  have hs : (T - t) ^ lam ≠ 0 := (Real.rpow_pos_of_pos hτ lam).ne'
  rw [isConvectionVariedAxisymEulerAt_iff, isConvectionVariedProfileAt_iff,
    (hasDerivAt_travelingAnsatz_time ht hzc hU).deriv,
    (hasDerivAt_travelingAnsatz_time ht hzc hΩ).deriv,
    meridianVelR_travelingAnsatz z_c Ψ q₀ ht, meridianVelZ_travelingAnsatz z_c Ψ q₀ ht,
    partialRho_travelingAnsatz z_c U q₀ ht, partialZ_travelingAnsatz z_c U q₀ ht,
    partialRho_travelingAnsatz z_c Ω q₀ ht, partialZ_travelingAnsatz z_c Ω q₀ ht,
    partialZ_travelingAnsatz z_c Ψ q₀ ht, axisymElliptic_travelingAnsatz z_c Ψ q₀ ht,
    travelingAnsatz_apply, travelingAnsatz_apply]
  have hp_add : (T - t) ^ (-1 + lam) = (T - t) ^ (-1 : ℝ) * (T - t) ^ lam := Real.rpow_add hτ _ _
  have hp_sub : (T - t) ^ (-1 - lam) = (T - t) ^ (-1 : ℝ) / (T - t) ^ lam := Real.rpow_sub hτ _ _
  have hp_sub2 : (T - t) ^ (-1 - lam - lam) = (T - t) ^ (-1 : ℝ) / ((T - t) ^ lam) ^ 2 := by
    rw [Real.rpow_sub hτ, hp_sub, div_div, sq]
  have hp_m2 : (T - t) ^ (-2 : ℝ) = ((T - t) ^ (-1 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← sub_eq_zero, ← sub_eq_zero (b := 2 * _ * _)]
    conv_rhs => rw [← mul_eq_zero_iff_left (Real.rpow_pos_of_pos hτ (-2 : ℝ)).ne']
    refine Eq.congr_left ?_; rw [show ((-1 : ℝ) - 1) = -2 by norm_num,
      show -1 + lam - lam = (-1 : ℝ) by ring, hp_m2, hp_add, hp_sub]; field_simp [hs]; ring
  · rw [← sub_eq_zero, ← sub_eq_zero (b := 2 * _ * _)]
    conv_rhs => rw [← mul_eq_zero_iff_left (Real.rpow_pos_of_pos hτ (-2 - lam)).ne']
    refine Eq.congr_left ?_; rw [show -1 - lam - 1 = -2 - lam by ring, Real.rpow_sub hτ (-2) lam,
      hp_m2, hp_add, hp_sub, hp_sub2]; field_simp [hs]; ring
  · rw [show -1 + lam - 2 * lam = -1 - lam by ring,
      show -((T - t) ^ (-1 - lam) * axisymElliptic Ψ _) =
        (T - t) ^ (-1 - lam) * (-axisymElliptic Ψ _) by ring,
      mul_right_inj' (Real.rpow_pos_of_pos hτ _).ne']
/-- **Traveling-wave profile reduction for 3D axisymmetric Euler at $\lambda = 1/2$**
($c_u = -1$, $c_\omega = -3/2$, $c_\psi = -1/2$). -/
theorem isAxisymEulerAt_travelingAnsatz_half_iff
    {T C t : ℝ} {z_c : ℝ → ℝ} {U Ω Ψ : ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ}
    (ht : t < T) (hzc : HasDerivAt z_c (-C * (T - t) ^ (-(1 / 2 : ℝ))) t)
    (hU : DifferentiableAt ℝ U (travelingCoords T (1 / 2) z_c t q₀))
    (hΩ : DifferentiableAt ℝ Ω (travelingCoords T (1 / 2) z_c t q₀)) :
    IsAxisymEulerAt (travelingAnsatz T (1 / 2) (-1) z_c U)
        (travelingAnsatz T (1 / 2) (-(3 / 2)) z_c Ω) (travelingAnsatz T (1 / 2) (-(1 / 2)) z_c Ψ)
        t q₀ ↔ IsEulerProfileAt (1 / 2) C U Ω Ψ (travelingCoords T (1 / 2) z_c t q₀) := by
  have hzc' : HasDerivAt z_c (-C * (T - t) ^ ((1 / 2 : ℝ) - 1)) t := by
    convert hzc using 3; norm_num
  rw [isAxisymEulerAt_iff_convectionVaried, isEulerProfileAt_iff_convectionVaried,
    show (-(3 / 2) : ℝ) = -1 - (1 / 2 : ℝ) by norm_num,
    show (-(1 / 2) : ℝ) = -1 + (1 / 2 : ℝ) by norm_num]
  exact isConvectionVariedAxisymEulerAt_travelingAnsatz_iff ht hzc' hU hΩ

/-! ### 2. Energy scaling under the self-similar ansatz -/

/-- Convection-varied meridional energy functional
$E_\varepsilon(u_\bullet, \psi_\bullet) = \int_{\mathbb{D}} \bigl(u_\bullet^2 +
(2 - \varepsilon)((\partial_r \psi_\bullet)^2 + (\partial_z \psi_\bullet)^2)\bigr) r^3\,dr\,dz$. -/
def convectionVariedEnergy (ε : ℝ) (u_b ψ_b : ℝ × ℝ → ℝ) : ℝ :=
  ∫ q, (u_b q ^ 2 + (2 - ε) * (partialRho ψ_b q ^ 2 + partialZ ψ_b q ^ 2)) * q.1 ^ 3
    ∂halfPlaneMeasure
theorem convectionVariedEnergy_def (ε : ℝ) (u_b ψ_b : ℝ × ℝ → ℝ) :
    convectionVariedEnergy ε u_b ψ_b =
      ∫ q, (u_b q ^ 2 + (2 - ε) * (partialRho ψ_b q ^ 2 + partialZ ψ_b q ^ 2)) * q.1 ^ 3
        ∂halfPlaneMeasure := rfl
/-- Axisymmetric Euler meridional energy functional $E = E_1$. -/
def axisymEnergy (u_b ψ_b : ℝ × ℝ → ℝ) : ℝ := convectionVariedEnergy 1 u_b ψ_b
theorem axisymEnergy_def (u_b ψ_b : ℝ × ℝ → ℝ) :
    axisymEnergy u_b ψ_b = convectionVariedEnergy 1 u_b ψ_b := rfl
/-- Explicit integral formula for `axisymEnergy`. -/
theorem axisymEnergy_eq_integral (u_b ψ_b : ℝ × ℝ → ℝ) : axisymEnergy u_b ψ_b =
    ∫ q, (u_b q ^ 2 + partialRho ψ_b q ^ 2 + partialZ ψ_b q ^ 2) * q.1 ^ 3 ∂halfPlaneMeasure := by
  rw [axisymEnergy_def, convectionVariedEnergy_def]; congr 1 with q; ring
private lemma integral_halfPlaneMeasure_scale_shift {s : ℝ} (hs : 0 < s) (b : ℝ) (g : ℝ × ℝ → ℝ) :
    ∫ q₀, g (q₀.1 / s, (q₀.2 - b) / s) ∂halfPlaneMeasure = s ^ 2 * ∫ q, g q ∂halfPlaneMeasure := by
  have hs_inv : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
  let f₁ : ℝ → ℝ := fun r₀ ↦ s⁻¹ * r₀; let f₂ : ℝ → ℝ := (fun w ↦ s⁻¹ * w) ∘ (fun z₀ ↦ z₀ - b)
  let e : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.mulLeft₀ s⁻¹ hs_inv).prodCongr
    ((Homeomorph.subRight b).trans (Homeomorph.mulLeft₀ s⁻¹ hs_inv))
  have he_apply : ∀ q₀ : ℝ × ℝ, e q₀ = (q₀.1 / s, (q₀.2 - b) / s) := fun _ ↦ by
    ext <;> simp [e, div_eq_inv_mul]
  have hm1 : Measure.map f₁ (volume : Measure ℝ) = ENNReal.ofReal s • (volume : Measure ℝ) := by
    dsimp only [f₁]; rw [Real.map_volume_mul_left hs_inv, inv_inv, abs_of_pos hs]
  have hm2 : Measure.map f₂ (volume : Measure ℝ) = ENNReal.ofReal s • (volume : Measure ℝ) := by
    dsimp only [f₂]; rw [← Measure.map_map (measurable_const_mul s⁻¹) (measurable_sub_const b),
      map_sub_right_eq_self, hm1]
  have hm_vol : Measure.map e (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (s ^ 2) • (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod, show (e : ℝ × ℝ → ℝ × ℝ) = Prod.map f₁ f₂ from rfl,
      ← Measure.map_prod_map volume volume (measurable_const_mul s⁻¹)
        ((measurable_const_mul s⁻¹).comp (measurable_sub_const b)),
      hm1, hm2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hs.le, ← sq]
  have hH_meas : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} :=
    measurableSet_le measurable_const measurable_fst
  have hH_pre : e ⁻¹' {q : ℝ × ℝ | 0 ≤ q.1} = {q : ℝ × ℝ | 0 ≤ q.1} := by
    ext p; simp only [mem_preimage, Set.mem_ofPred_eq, he_apply]
    exact ⟨fun h ↦ by have h1 := mul_nonneg hs.le h; rwa [mul_div_cancel₀ _ hs.ne'] at h1,
      fun h ↦ div_nonneg h hs.le⟩
  have hm_hp : Measure.map e halfPlaneMeasure = ENNReal.ofReal (s ^ 2) • halfPlaneMeasure := by
    refine Measure.ext fun A hA ↦ ?_
    rw [halfPlaneMeasure_def, Measure.map_apply e.measurable hA,
      Measure.restrict_apply (e.measurable hA),
      show e ⁻¹' A ∩ {q : ℝ × ℝ | 0 ≤ q.1} = e ⁻¹' (A ∩ {q : ℝ × ℝ | 0 ≤ q.1}) by
        rw [preimage_inter, hH_pre],
      ← Measure.map_apply e.measurable (hA.inter hH_meas), hm_vol, smul_apply, smul_apply,
      Measure.restrict_apply hA]
  simp_rw [← he_apply]; rw [← e.measurableEmbedding.integral_map, hm_hp, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg s), smul_eq_mul]

/-- **Exact self-similar energy scaling identity** for the convection-varied system ($t < T$):
$E_\varepsilon(u_\bullet(t), \psi_\bullet(t)) = (T - t)^{5\lambda - 2} E_\varepsilon(u, \psi)$. -/
theorem convectionVariedEnergy_travelingAnsatz {ε T lam t : ℝ} (z_c : ℝ → ℝ) (u ψ : ℝ × ℝ → ℝ)
    (ht : t < T) : convectionVariedEnergy ε
      (travelingAnsatz T lam (-1) z_c u t) (travelingAnsatz T lam (lam - 1) z_c ψ t) =
      (T - t) ^ (5 * lam - 2) * convectionVariedEnergy ε u ψ := by
  have hτ : 0 < T - t := sub_pos.mpr ht; set s := (T - t) ^ lam
  have hs : 0 < s := Real.rpow_pos_of_pos hτ lam
  let g : ℝ × ℝ → ℝ := fun q ↦
    (u q ^ 2 + (2 - ε) * (partialRho ψ q ^ 2 + partialZ ψ q ^ 2)) * q.1 ^ 3
  have hpoint : ∀ q₀ : ℝ × ℝ, (travelingAnsatz T lam (-1) z_c u t q₀ ^ 2 +
        (2 - ε) * (partialRho (travelingAnsatz T lam (lam - 1) z_c ψ t) q₀ ^ 2 +
          partialZ (travelingAnsatz T lam (lam - 1) z_c ψ t) q₀ ^ 2)) * q₀.1 ^ 3 =
      (T - t) ^ (3 * lam - 2) * g (q₀.1 / s, (q₀.2 - z_c t) / s) := fun q₀ ↦ by
    rw [travelingAnsatz_apply, partialRho_travelingAnsatz z_c ψ q₀ ht,
      partialZ_travelingAnsatz z_c ψ q₀ ht, show lam - 1 - lam = (-1 : ℝ) by ring]
    have hq1_3 : q₀.1 ^ 3 = s ^ 3 * (q₀.1 / s) ^ 3 := by rw [← mul_pow, mul_div_cancel₀ _ hs.ne']
    have hcomb : ((T - t) ^ (-1 : ℝ)) ^ 2 * s ^ 3 = (T - t) ^ (3 * lam - 2) := by
      rw [← Real.rpow_natCast ((T - t) ^ (-1 : ℝ)) 2, ← Real.rpow_mul hτ.le,
        ← Real.rpow_natCast s 3, ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ]
      congr 1; push_cast; ring
    change _ = (T - t) ^ (3 * lam - 2) * g (travelingCoords T lam z_c t q₀)
    rw [hq1_3, ← hcomb]; dsimp only [g, travelingCoords]; ring
  rw [convectionVariedEnergy_def, integral_congr_ae (Eventually.of_forall hpoint),
    integral_const_mul, integral_halfPlaneMeasure_scale_shift hs (z_c t), ← mul_assoc,
    ← Real.rpow_natCast s 2, ← Real.rpow_mul hτ.le, ← Real.rpow_add hτ,
    show 3 * lam - 2 + lam * (2 : ℕ) = 5 * lam - 2 by push_cast; ring]; rfl
/-- **Energy scaling exponent bound ($\lambda \ge 2/5$) for the convection-varied system**. -/
theorem two_fifths_le_of_convectionVariedEnergy_bounded
    {ε T lam : ℝ} {z_c : ℝ → ℝ} {u ψ : ℝ × ℝ → ℝ} (hE : convectionVariedEnergy ε u ψ ≠ 0)
    (hbound : ∃ M : ℝ, ∀ᶠ t in 𝓝[<] T, |convectionVariedEnergy ε
      (travelingAnsatz T lam (-1) z_c u t) (travelingAnsatz T lam (lam - 1) z_c ψ t)| ≤ M) :
    2 / 5 ≤ lam := by
  by_contra hlt; push Not at hlt; obtain ⟨M, hM⟩ := hbound
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hM)
  have hα_pos : 0 < 2 - 5 * lam := by linarith
  have hE_pos : 0 < |convectionVariedEnergy ε u ψ| := abs_pos.mpr hE
  let R : ℝ := max 0 M / |convectionVariedEnergy ε u ψ| + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  let η : ℝ := min (δ / 2) (R ^ (-(1 / (2 - 5 * lam))))
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (Real.rpow_pos_of_pos hR_pos _)
  have ht_lt : T - η < T := by linarith
  have hdist : dist (T - η) T < δ := by
    rw [Real.dist_eq, show T - η - T = -η by ring, abs_neg, abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hle_M := hδ hdist ht_lt
  rw [convectionVariedEnergy_travelingAnsatz z_c u ψ ht_lt, show T - (T - η) = η by ring,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hη_pos _)] at hle_M
  have hrpow_ge : R ≤ η ^ (5 * lam - 2) := by
    have h1 := Real.rpow_le_rpow hη_pos.le (min_le_right _ _) hα_pos.le
    rw [← Real.rpow_mul hR_pos.le,
      show -(1 / (2 - 5 * lam)) * (2 - 5 * lam) = (-1 : ℝ) by field_simp [hα_pos.ne'],
      Real.rpow_neg_one] at h1
    have h2 := inv_le_inv₀ (inv_pos.mpr hR_pos) (Real.rpow_pos_of_pos hη_pos _) |>.mpr h1
    rwa [inv_inv, ← Real.rpow_neg hη_pos.le, show -(2 - 5 * lam) = 5 * lam - 2 by ring] at h2
  have hcalc : R * |convectionVariedEnergy ε u ψ| = max 0 M + |convectionVariedEnergy ε u ψ| := by
    dsimp only [R]; field_simp [hE_pos.ne']
  linarith [mul_le_mul_of_nonneg_right hrpow_ge hE_pos.le, le_max_right 0 M]
/-- **Exact self-similar energy scaling identity for 3D axisymmetric Euler** ($\varepsilon = 1$). -/
theorem axisymEnergy_travelingAnsatz {T lam t : ℝ} (z_c : ℝ → ℝ) (u ψ : ℝ × ℝ → ℝ) (ht : t < T) :
    axisymEnergy (travelingAnsatz T lam (-1) z_c u t) (travelingAnsatz T lam (lam - 1) z_c ψ t) =
      (T - t) ^ (5 * lam - 2) * axisymEnergy u ψ :=
  convectionVariedEnergy_travelingAnsatz z_c u ψ ht
/-- **Energy scaling exponent bound ($\lambda \ge 2/5$) for 3D axisymmetric Euler**. -/
theorem two_fifths_le_of_axisymEnergy_bounded {T lam : ℝ} {z_c : ℝ → ℝ} {u ψ : ℝ × ℝ → ℝ}
    (hE : axisymEnergy u ψ ≠ 0) (hbound : ∃ M : ℝ, ∀ᶠ t in 𝓝[<] T,
      |axisymEnergy (travelingAnsatz T lam (-1) z_c u t)
        (travelingAnsatz T lam (lam - 1) z_c ψ t)| ≤ M) : 2 / 5 ≤ lam :=
  two_fifths_le_of_convectionVariedEnergy_bounded hE hbound
/-- For $\lambda > 2/5$, `axisymEnergy` under `travelingAnsatz` tends to $0$ as $t \to T^-$. -/
theorem tendsto_axisymEnergy_travelingAnsatz_zero_of_gt
    {T lam : ℝ} (z_c : ℝ → ℝ) (u ψ : ℝ × ℝ → ℝ) (hlam : 2 / 5 < lam) :
    Tendsto (fun t ↦ axisymEnergy
        (travelingAnsatz T lam (-1) z_c u t) (travelingAnsatz T lam (lam - 1) z_c ψ t))
      (𝓝[<] T) (𝓝 0) := by
  have hexp : 0 < 5 * lam - 2 := by linarith
  have hsub : Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ T - t) (𝓝 T) (𝓝 (T - T)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h1; exact h1.mono_left nhdsWithin_le_nhds
  have hrpow : Tendsto (fun t : ℝ ↦ (T - t) ^ (5 * lam - 2)) (𝓝[<] T) (𝓝 0) := by
    have hc := (Real.continuous_rpow_const hexp.le).tendsto 0
    rw [Real.zero_rpow hexp.ne'] at hc; exact hc.comp hsub
  simpa using (hrpow.mul_const (axisymEnergy u ψ)).congr'
    (eventually_nhdsWithin_of_forall fun _ ht ↦ (axisymEnergy_travelingAnsatz z_c u ψ ht).symm)
/-- At the critical exponent $\lambda = 2/5$, `axisymEnergy` is invariant for all $t < T$. -/
theorem axisymEnergy_travelingAnsatz_two_fifths {T t : ℝ} (z_c : ℝ → ℝ) (u ψ : ℝ × ℝ → ℝ)
    (ht : t < T) : axisymEnergy (travelingAnsatz T (2 / 5) (-1) z_c u t)
      (travelingAnsatz T (2 / 5) (2 / 5 - 1) z_c ψ t) = axisymEnergy u ψ := by
  rw [axisymEnergy_travelingAnsatz z_c u ψ ht,
    show (5 : ℝ) * (2 / 5) - 2 = 0 by norm_num, Real.rpow_zero, one_mul]
/-- Concrete finite-and-positive profile witness for `axisymEnergy`. -/
theorem exists_axisymEnergy_pos : ∃ u ψ : ℝ × ℝ → ℝ, 0 < axisymEnergy u ψ := by
  let S : Set (ℝ × ℝ) := Icc (1 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  refine ⟨S.indicator (fun _ ↦ 1), 0, ?_⟩; rw [axisymEnergy_eq_integral]
  have h0r : partialRho 0 = 0 := funext fun q ↦ deriv_const q.1 0
  have h0z : partialZ 0 = 0 := funext fun q ↦ deriv_const q.2 0
  have heq : (fun q : ℝ × ℝ ↦ (S.indicator (fun _ ↦ (1 : ℝ)) q ^ 2 +
      partialRho 0 q ^ 2 + partialZ 0 q ^ 2) * q.1 ^ 3) = S.indicator (fun q ↦ q.1 ^ 3) :=
    funext fun q ↦ by by_cases hq : q ∈ S <;> simp [hq, h0r, h0z]
  rw [heq, integral_indicator hS_meas, halfPlaneMeasure_def, Measure.restrict_restrict hS_meas,
    inter_eq_left.mpr fun q hq ↦ by change 0 ≤ q.1; linarith [hq.1.1]]
  have hint : IntegrableOn (fun q : ℝ × ℝ ↦ q.1 ^ 3) S volume :=
    (continuous_fst.pow 3).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hvol : volume S = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; norm_num
  have hle := setIntegral_mono_on (integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top))
    hint hS_meas fun q hq ↦ one_le_pow₀ hq.1.1
  rw [setIntegral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul] at hle; linarith

/-! ### 3. Dynamic rescaling equations and steady-state fixed-point correspondence -/

/-- Dynamically rescaled meridional coordinates
$(r, z) = (\mathring{r}/\mathrm{s}_r(t), (\mathring{z} - \mathring{z}_c(t))/\mathrm{s}_r(t))$. -/
def dynamicRescaledCoords (s_r z_c : ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) : ℝ × ℝ :=
  (q₀.1 / s_r t, (q₀.2 - z_c t) / s_r t)
theorem dynamicRescaledCoords_def (s_r z_c : ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) :
    dynamicRescaledCoords s_r z_c t q₀ = (q₀.1 / s_r t, (q₀.2 - z_c t) / s_r t) := rfl
@[simp, grind =] theorem dynamicRescaledCoords_fst (s_r z_c : ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) :
    (dynamicRescaledCoords s_r z_c t q₀).1 = q₀.1 / s_r t := rfl
@[simp, grind =] theorem dynamicRescaledCoords_snd (s_r z_c : ℝ → ℝ) (t : ℝ) (q₀ : ℝ × ℝ) :
    (dynamicRescaledCoords s_r z_c t q₀).2 = (q₀.2 - z_c t) / s_r t := rfl
/-- Reconstruction inverse identity when $\mathrm{s}_r(t) \neq 0$. -/
theorem dynamicRescaledCoords_of_phys {s_r z_c : ℝ → ℝ} {t : ℝ} (hs_r : s_r t ≠ 0) (q : ℝ × ℝ) :
    dynamicRescaledCoords s_r z_c t (s_r t * q.1, z_c t + s_r t * q.2) = q := by
  ext <;> dsimp [dynamicRescaledCoords] <;> field_simp [hs_r]; ring
/-- Physical spacetime field reconstructed from a dynamically rescaled field $f(t, r, z)$. -/
def dynamicRescaledField (s_a s_r z_c τ : ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) (t₀ : ℝ) (q₀ : ℝ × ℝ) : ℝ :=
  s_a (τ t₀) * f (τ t₀) (dynamicRescaledCoords s_r z_c (τ t₀) q₀)
theorem dynamicRescaledField_def (s_a s_r z_c τ : ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ) (t₀ : ℝ)
    (q₀ : ℝ × ℝ) : dynamicRescaledField s_a s_r z_c τ f t₀ q₀ =
      s_a (τ t₀) * f (τ t₀) (dynamicRescaledCoords s_r z_c (τ t₀) q₀) := rfl
@[simp, grind =] theorem dynamicRescaledField_apply (s_a s_r z_c τ : ℝ → ℝ) (f : ℝ → ℝ × ℝ → ℝ)
    (t₀ : ℝ) (q₀ : ℝ × ℝ) : dynamicRescaledField s_a s_r z_c τ f t₀ q₀ =
      s_a (τ t₀) * f (τ t₀) (dynamicRescaledCoords s_r z_c (τ t₀) q₀) := rfl

/-- Dynamically rescaled convection-varied 3D axisymmetric Euler equations at $(t, q)$ with
modulation parameters $\lambda(t), C(t), c_u(t), c_\omega(t)$. -/
def IsConvectionVariedDynamicRescaledAt (ε : ℝ) (lam C c_u c_ω : ℝ → ℝ)
    (u ω ψ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : Prop :=
  deriv (fun s ↦ u s q) t + (lam t * q.1 + ε * meridianVelR (ψ t) q) * partialRho (u t) q +
      (lam t * q.2 + C t + ε * meridianVelZ (ψ t) q) * partialZ (u t) q =
    2 * u t q * partialZ (ψ t) q + c_u t * u t q ∧
  deriv (fun s ↦ ω s q) t + (lam t * q.1 + ε * meridianVelR (ψ t) q) * partialRho (ω t) q +
      (lam t * q.2 + C t + ε * meridianVelZ (ψ t) q) * partialZ (ω t) q =
    2 * u t q * partialZ (u t) q + c_ω t * ω t q ∧ -axisymElliptic (ψ t) q = ω t q
@[simp, grind =] theorem isConvectionVariedDynamicRescaledAt_iff
    {ε : ℝ} {lam C c_u c_ω : ℝ → ℝ} {u ω ψ : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} :
    IsConvectionVariedDynamicRescaledAt ε lam C c_u c_ω u ω ψ t q ↔
      deriv (fun s ↦ u s q) t + (lam t * q.1 + ε * meridianVelR (ψ t) q) * partialRho (u t) q +
          (lam t * q.2 + C t + ε * meridianVelZ (ψ t) q) * partialZ (u t) q =
        2 * u t q * partialZ (ψ t) q + c_u t * u t q ∧
      deriv (fun s ↦ ω s q) t + (lam t * q.1 + ε * meridianVelR (ψ t) q) * partialRho (ω t) q +
          (lam t * q.2 + C t + ε * meridianVelZ (ψ t) q) * partialZ (ω t) q =
        2 * u t q * partialZ (u t) q + c_ω t * ω t q ∧ -axisymElliptic (ψ t) q = ω t q := Iff.rfl
/-- Dynamically rescaled 3D axisymmetric Euler system ($\varepsilon = 1$) with fixed $\lambda$. -/
def IsEulerDynamicRescaledAt (lam : ℝ) (C c_u c_ω : ℝ → ℝ)
    (u ω ψ : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (q : ℝ × ℝ) : Prop :=
  IsConvectionVariedDynamicRescaledAt 1 (fun _ ↦ lam) C c_u c_ω u ω ψ t q
theorem isEulerDynamicRescaledAt_iff_convectionVaried {lam : ℝ} {C c_u c_ω : ℝ → ℝ}
    {u ω ψ : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} :
    IsEulerDynamicRescaledAt lam C c_u c_ω u ω ψ t q ↔
      IsConvectionVariedDynamicRescaledAt 1 (fun _ ↦ lam) C c_u c_ω u ω ψ t q := Iff.rfl
@[simp, grind =] theorem isEulerDynamicRescaledAt_iff {lam : ℝ} {C c_u c_ω : ℝ → ℝ}
    {u ω ψ : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} :
    IsEulerDynamicRescaledAt lam C c_u c_ω u ω ψ t q ↔
      deriv (fun s ↦ u s q) t + (lam * q.1 + meridianVelR (ψ t) q) * partialRho (u t) q +
          (lam * q.2 + C t + meridianVelZ (ψ t) q) * partialZ (u t) q =
        2 * u t q * partialZ (ψ t) q + c_u t * u t q ∧
      deriv (fun s ↦ ω s q) t + (lam * q.1 + meridianVelR (ψ t) q) * partialRho (ω t) q +
          (lam * q.2 + C t + meridianVelZ (ψ t) q) * partialZ (ω t) q =
        2 * u t q * partialZ (u t) q + c_ω t * ω t q ∧ -axisymElliptic (ψ t) q = ω t q := by
  simp [IsEulerDynamicRescaledAt]

/-- **Dynamic rescaling logarithmic rate relation** ($c_\omega(t) = c_u(t) - \lambda(t)$) under
$\mathrm{s}_r(t) > 0$, $\mathrm{s}_\omega(t) > 0$, and
$\mathrm{s}_u = \mathrm{s}_\omega \mathrm{s}_r$. -/
theorem dynamic_rescaling_rate_relation {s_r s_u s_ω lam c_u c_ω : ℝ → ℝ} {t : ℝ}
    (hs_r : 0 < s_r t) (hs_ω : 0 < s_ω t) (hs_u : ∀ s, s_u s = s_ω s * s_r s)
    (hdr : HasDerivAt s_r (-lam t * s_r t) t) (hdu : HasDerivAt s_u (-c_u t * s_u t) t)
    (hdω : HasDerivAt s_ω (-c_ω t * s_ω t) t) : c_ω t = c_u t - lam t := by
  have hprod : HasDerivAt s_u ((-c_ω t * s_ω t) * s_r t + s_ω t * (-lam t * s_r t)) t := by
    rw [show s_u = fun s ↦ s_ω s * s_r s from funext hs_u]; exact hdω.mul hdr
  have heq := hdu.unique hprod; rw [hs_u t] at heq
  have hlin : (-c_u t) * (s_ω t * s_r t) = (-c_ω t - lam t) * (s_ω t * s_r t) := by linarith
  linarith [mul_right_cancel₀ (mul_ne_zero hs_ω.ne' hs_r.ne') hlin]
/-- Radial coordinate drift under `dynamicRescaledCoords`. -/
theorem hasDerivAt_dynamicRescaledCoords_fst {s_r lam : ℝ → ℝ} (z_c : ℝ → ℝ) {t : ℝ}
    (q₀ : ℝ × ℝ) (hs_r : s_r t ≠ 0) (hdr : HasDerivAt s_r (-lam t * s_r t) t) :
    HasDerivAt (fun s ↦ (dynamicRescaledCoords s_r z_c s q₀).1)
      (lam t * (dynamicRescaledCoords s_r z_c t q₀).1) t := by
  refine ((hasDerivAt_const t q₀.1).div hdr hs_r).congr_deriv ?_
  rw [dynamicRescaledCoords_fst]; field_simp [hs_r]; ring
/-- Axial coordinate drift under `dynamicRescaledCoords`. -/
theorem hasDerivAt_dynamicRescaledCoords_snd {s_r z_c lam C : ℝ → ℝ} {t : ℝ} (q₀ : ℝ × ℝ)
    (hs_r : s_r t ≠ 0) (hdr : HasDerivAt s_r (-lam t * s_r t) t)
    (hzc : HasDerivAt z_c (-C t * s_r t) t) :
    HasDerivAt (fun s ↦ (dynamicRescaledCoords s_r z_c s q₀).2)
      (lam t * (dynamicRescaledCoords s_r z_c t q₀).2 + C t) t := by
  have hnum : HasDerivAt (fun s ↦ q₀.2 - z_c s) (C t * s_r t) t := by
    simpa using (hasDerivAt_const t q₀.2).fun_sub hzc
  refine (hnum.div hdr hs_r).congr_deriv ?_; rw [dynamicRescaledCoords_snd]; field_simp [hs_r]; ring

/-- **Dynamic rescaling equivalence for the convection-varied 3D axisymmetric Euler system**. -/
theorem isConvectionVariedAxisymEulerAt_dynamicRescaledField_iff
    {ε : ℝ} {s_r s_u s_ω z_c t_phys t_resc lam C c_u c_ω : ℝ → ℝ}
    {u ω ψ : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ}
    (hs_r : 0 < s_r t) (hs_ω : 0 < s_ω t) (hs_u : s_u t = s_ω t * s_r t)
    (ht_inv : t_resc (t_phys t) = t) (ht_resc : HasDerivAt t_resc (s_ω t * s_r t) (t_phys t))
    (hdr : HasDerivAt s_r (-lam t * s_r t) t) (hzc : HasDerivAt z_c (-C t * s_r t) t)
    (hdu : HasDerivAt s_u (-c_u t * s_u t) t) (hdω : HasDerivAt s_ω (-c_ω t * s_ω t) t)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, q))
    (hω : DifferentiableAt ℝ (Function.uncurry ω) (t, q)) :
    IsConvectionVariedAxisymEulerAt ε
        (dynamicRescaledField s_u s_r z_c t_resc u) (dynamicRescaledField s_ω s_r z_c t_resc ω)
        (dynamicRescaledField (fun s ↦ s_ω s * s_r s ^ 2) s_r z_c t_resc ψ)
        (t_phys t) (s_r t * q.1, z_c t + s_r t * q.2) ↔
      IsConvectionVariedDynamicRescaledAt ε lam C c_u c_ω u ω ψ t q := by
  let q₀ : ℝ × ℝ := (s_r t * q.1, z_c t + s_r t * q.2)
  have hq_inv : dynamicRescaledCoords s_r z_c t q₀ = q := dynamicRescaledCoords_of_phys hs_r.ne' q
  have hdt : ∀ {s_a c_a : ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ},
      HasDerivAt s_a (-c_a t * s_a t) t → DifferentiableAt ℝ (Function.uncurry f) (t, q) →
      deriv (fun τ ↦ dynamicRescaledField s_a s_r z_c t_resc f τ q₀) (t_phys t) =
        s_a t * (s_ω t * s_r t) * (deriv (fun s ↦ f s q) t + lam t * q.1 * partialRho (f t) q +
          (lam t * q.2 + C t) * partialZ (f t) q - c_a t * f t q) := fun {s_a c_a} {f} hd_a hf ↦ by
    have hcs := hasDerivAt_spacetime_comp f (fun s ↦ dynamicRescaledCoords s_r z_c s q₀)
      (by rwa [hq_inv]) (hasDerivAt_dynamicRescaledCoords_fst z_c q₀ hs_r.ne' hdr)
      (hasDerivAt_dynamicRescaledCoords_snd q₀ hs_r.ne' hdr hzc)
    rw [hq_inv] at hcs
    have hms : HasDerivAt (fun s ↦ s_a s * f s (dynamicRescaledCoords s_r z_c s q₀))
        ((-c_a t * s_a t) * f t q + s_a t * (deriv (fun s ↦ f s q) t +
          lam t * q.1 * partialRho (f t) q + (lam t * q.2 + C t) * partialZ (f t) q))
        (t_resc (t_phys t)) := by rw [ht_inv]; exact (hd_a.fun_mul hcs).congr_deriv (by rw [hq_inv])
    exact (hms.comp (t_phys t) ht_resc).deriv.trans (by ring)
  let ψ_b := dynamicRescaledField (fun s ↦ s_ω s * s_r s ^ 2) s_r z_c t_resc ψ
  let u_b := dynamicRescaledField s_u s_r z_c t_resc u
  let ω_b := dynamicRescaledField s_ω s_r z_c t_resc ω
  have hψ_sl : ψ_b (t_phys t) =
      fun p ↦ (s_ω t * s_r t ^ 2) * ψ t (p.1 / s_r t, (p.2 - z_c t) / s_r t) :=
    funext fun p ↦ by simp [ψ_b, dynamicRescaledField_apply, ht_inv, dynamicRescaledCoords_def]
  have hu_sl : u_b (t_phys t) = fun p ↦ s_u t * u t (p.1 / s_r t, (p.2 - z_c t) / s_r t) :=
    funext fun p ↦ by simp [u_b, dynamicRescaledField_apply, ht_inv, dynamicRescaledCoords_def]
  have hω_sl : ω_b (t_phys t) = fun p ↦ s_ω t * ω t (p.1 / s_r t, (p.2 - z_c t) / s_r t) :=
    funext fun p ↦ by simp [ω_b, dynamicRescaledField_apply, ht_inv, dynamicRescaledCoords_def]
  have hq_pair : (q₀.1 / s_r t, (q₀.2 - z_c t) / s_r t) = q := hq_inv
  have hpR_ψ : partialRho (ψ_b (t_phys t)) q₀ = (s_ω t * s_r t) * partialRho (ψ t) q := by
    rw [hψ_sl, partialRho_scale_shift, hq_pair]; field_simp [hs_r.ne']
  have hpZ_ψ : partialZ (ψ_b (t_phys t)) q₀ = (s_ω t * s_r t) * partialZ (ψ t) q := by
    rw [hψ_sl, partialZ_scale_shift, hq_pair]; field_simp [hs_r.ne']
  have hvelR : meridianVelR (ψ_b (t_phys t)) q₀ = (s_ω t * s_r t ^ 2) * meridianVelR (ψ t) q := by
    rw [meridianVelR_apply, hpZ_ψ, meridianVelR_apply]; dsimp [q₀]; ring
  have hvelZ : meridianVelZ (ψ_b (t_phys t)) q₀ = (s_ω t * s_r t ^ 2) * meridianVelZ (ψ t) q := by
    rw [meridianVelZ_apply, hpR_ψ, hψ_sl, meridianVelZ_apply]; dsimp [q₀]; rw [hq_pair]; ring
  change IsConvectionVariedAxisymEulerAt ε u_b ω_b ψ_b (t_phys t) q₀ ↔ _
  rw [isConvectionVariedAxisymEulerAt_iff, isConvectionVariedDynamicRescaledAt_iff, hdt hdu hu,
    hdt hdω hω, hvelR, hvelZ,
    show partialRho (u_b (t_phys t)) q₀ = (s_u t / s_r t) * partialRho (u t) q by
      rw [hu_sl, partialRho_scale_shift, hq_pair],
    show partialZ (u_b (t_phys t)) q₀ = (s_u t / s_r t) * partialZ (u t) q by
      rw [hu_sl, partialZ_scale_shift, hq_pair],
    show partialRho (ω_b (t_phys t)) q₀ = (s_ω t / s_r t) * partialRho (ω t) q by
      rw [hω_sl, partialRho_scale_shift, hq_pair],
    show partialZ (ω_b (t_phys t)) q₀ = (s_ω t / s_r t) * partialZ (ω t) q by
      rw [hω_sl, partialZ_scale_shift, hq_pair],
    hpZ_ψ, show axisymElliptic (ψ_b (t_phys t)) q₀ = s_ω t * axisymElliptic (ψ t) q by
      rw [hψ_sl, axisymElliptic_scale_shift _ _ _ hs_r.ne', hq_pair]; field_simp [hs_r.ne'],
    show u_b (t_phys t) q₀ = s_u t * u t q by rw [hu_sl]; dsimp only; rw [hq_pair],
    show ω_b (t_phys t) q₀ = s_ω t * ω t q by rw [hω_sl]; dsimp only; rw [hq_pair]]
  have hs_u_pos : 0 < s_u t := by rw [hs_u]; positivity
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← sub_eq_zero, ← sub_eq_zero (b := 2 * _ * _ + _)]
    conv_rhs => rw [← mul_eq_zero_iff_left (by positivity : s_u t * (s_ω t * s_r t) ≠ 0)]
    exact Eq.congr_left (by field_simp [hs_r.ne']; ring)
  · rw [← sub_eq_zero, ← sub_eq_zero (b := 2 * _ * _ + _)]
    conv_rhs => rw [← mul_eq_zero_iff_left (by positivity : s_ω t * (s_ω t * s_r t) ≠ 0)]
    exact Eq.congr_left (by rw [hs_u]; field_simp [hs_r.ne']; ring)
  · rw [show -(s_ω t * axisymElliptic (ψ t) q) = s_ω t * (-axisymElliptic (ψ t) q) by ring,
      mul_right_inj' hs_ω.ne']
/-- **Dynamic rescaling equivalence for 3D axisymmetric Euler at $\lambda = 1/2$**. -/
theorem isAxisymEulerAt_dynamicRescaledField_half_iff
    {s_r s_u s_ω z_c t_phys t_resc C c_u c_ω : ℝ → ℝ} {u ω ψ : ℝ → ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ}
    (hs_r : 0 < s_r t) (hs_ω : 0 < s_ω t) (hs_u : s_u t = s_ω t * s_r t)
    (ht_inv : t_resc (t_phys t) = t) (ht_resc : HasDerivAt t_resc (s_ω t * s_r t) (t_phys t))
    (hdr : HasDerivAt s_r (-(1 / 2 : ℝ) * s_r t) t) (hzc : HasDerivAt z_c (-C t * s_r t) t)
    (hdu : HasDerivAt s_u (-c_u t * s_u t) t) (hdω : HasDerivAt s_ω (-c_ω t * s_ω t) t)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (t, q))
    (hω : DifferentiableAt ℝ (Function.uncurry ω) (t, q)) : IsAxisymEulerAt
      (dynamicRescaledField s_u s_r z_c t_resc u) (dynamicRescaledField s_ω s_r z_c t_resc ω)
      (dynamicRescaledField (fun s ↦ s_ω s * s_r s ^ 2) s_r z_c t_resc ψ)
      (t_phys t) (s_r t * q.1, z_c t + s_r t * q.2) ↔
      IsEulerDynamicRescaledAt (1 / 2) C c_u c_ω u ω ψ t q :=
  isConvectionVariedAxisymEulerAt_dynamicRescaledField_iff
    hs_r hs_ω hs_u ht_inv ht_resc hdr hzc hdu hdω hu hω
/-- **Steady-state fixed-point correspondence** for the convection-varied dynamically rescaled
system with constant modulation $(\lambda, C, c_u = -1, c_\omega = -(1 + \lambda))$. -/
theorem isConvectionVariedDynamicRescaledAt_const_iff_profile
    {ε lam C : ℝ} {U Ω Ψ : ℝ × ℝ → ℝ} {t : ℝ} {q : ℝ × ℝ} :
    IsConvectionVariedDynamicRescaledAt ε (fun _ ↦ lam) (fun _ ↦ C) (fun _ ↦ -1)
        (fun _ ↦ -(1 + lam)) (fun _ ↦ U) (fun _ ↦ Ω) (fun _ ↦ Ψ) t q ↔
      IsConvectionVariedProfileAt ε lam C U Ω Ψ q := by
  rw [isConvectionVariedDynamicRescaledAt_iff, isConvectionVariedProfileAt_iff, deriv_const,
    deriv_const]
  refine and_congr ?_ (and_congr_left fun _ ↦ ?_) <;> (constructor <;> intro h <;> linarith)
/-- **Steady-state fixed-point correspondence for 3D axisymmetric Euler at $\lambda = 1/2$**. -/
theorem isEulerDynamicRescaledAt_half_const_iff_profile {C : ℝ} {U Ω Ψ : ℝ × ℝ → ℝ}
    {t : ℝ} {q : ℝ × ℝ} : IsEulerDynamicRescaledAt (1 / 2) (fun _ ↦ C) (fun _ ↦ -1)
      (fun _ ↦ -(3 / 2)) (fun _ ↦ U) (fun _ ↦ Ω) (fun _ ↦ Ψ) t q ↔
      IsEulerProfileAt (1 / 2) C U Ω Ψ q := by
  rw [isEulerDynamicRescaledAt_iff_convectionVaried, isEulerProfileAt_iff_convectionVaried,
    show (-(3 / 2) : ℝ) = -(1 + (1 / 2 : ℝ)) by norm_num]
  exact isConvectionVariedDynamicRescaledAt_const_iff_profile

/-! ### 4. Computational-domain `sinh` coordinate transformation and witnesses -/

/-- Hyperbolic-sine coordinate map $(r_c, z_c) \mapsto (\sinh r_c, \sinh z_c)$. -/
def sinhCoords (qc : ℝ × ℝ) : ℝ × ℝ := (Real.sinh qc.1, Real.sinh qc.2)
theorem sinhCoords_def (qc : ℝ × ℝ) : sinhCoords qc = (Real.sinh qc.1, Real.sinh qc.2) := rfl
@[simp, grind =] theorem sinhCoords_fst (qc : ℝ × ℝ) : (sinhCoords qc).1 = Real.sinh qc.1 := rfl
@[simp, grind =] theorem sinhCoords_snd (qc : ℝ × ℝ) : (sinhCoords qc).2 = Real.sinh qc.2 := rfl
@[simp, grind =] theorem sinhCoords_zero : sinhCoords 0 = 0 := by ext <;> simp [sinhCoords]
/-- Pullback $(F \circ \mathrm{sinhCoords})(r_c, z_c) = F(\sinh r_c, \sinh z_c)$. -/
def compPullback (F : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) : ℝ := F (sinhCoords qc)
theorem compPullback_def (F : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) : compPullback F qc = F (sinhCoords qc) := rfl
@[simp, grind =] theorem compPullback_apply (F : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) :
    compPullback F qc = F (sinhCoords qc) := rfl
/-- `compPullback` preserves radial evenness (`IsRadiallyEven`) in both directions. -/
theorem isRadiallyEven_compPullback_iff {F : ℝ × ℝ → ℝ} :
    IsRadiallyEven (compPullback F) ↔ IsRadiallyEven F := by
  rw [isRadiallyEven_iff, isRadiallyEven_iff]; refine ⟨fun h r z ↦ ?_, fun h rc zc ↦ ?_⟩
  · simpa [compPullback_apply, sinhCoords_def, Real.sinh_neg, Real.sinh_arsinh] using
      h (Real.arsinh r) (Real.arsinh z)
  · simp only [compPullback_apply, sinhCoords_def, Real.sinh_neg]
    exact h (Real.sinh rc) (Real.sinh zc)
private lemma deriv_comp_sinh (g : ℝ → ℝ) (x : ℝ) :
    deriv (fun u ↦ g (Real.sinh u)) x = Real.cosh x * deriv g (Real.sinh x) := by
  by_cases hg : DifferentiableAt ℝ g (Real.sinh x)
  · exact ((hg.hasDerivAt.comp x (Real.hasDerivAt_sinh x)).deriv).trans (mul_comm _ _)
  · have hng : ¬ DifferentiableAt ℝ (fun u ↦ g (Real.sinh u)) x := fun hcomp ↦ hg <| by
      rw [show g = (fun u ↦ g (Real.sinh u)) ∘ Real.arsinh from
        funext fun y ↦ by simp [Real.sinh_arsinh]]
      exact DifferentiableAt.comp (Real.sinh x)
        (by simpa [Real.arsinh_sinh] using hcomp) (Real.differentiable_arsinh (Real.sinh x))
    rw [deriv_zero_of_not_differentiableAt hng, deriv_zero_of_not_differentiableAt hg, mul_zero]
private lemma deriv_deriv_comp_sinh {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ (deriv g) (Real.sinh x)) : deriv (deriv g) (Real.sinh x) =
      deriv (deriv (fun u ↦ g (Real.sinh u))) x / Real.cosh x ^ 2 -
        Real.sinh x / Real.cosh x ^ 3 * deriv (fun u ↦ g (Real.sinh u)) x := by
  have hprod : HasDerivAt (deriv (fun u ↦ g (Real.sinh u)))
      (Real.sinh x * deriv g (Real.sinh x) +
        Real.cosh x * (deriv (deriv g) (Real.sinh x) * Real.cosh x)) x := by
    rw [show deriv (fun u ↦ g (Real.sinh u)) = fun u ↦ Real.cosh u * deriv g (Real.sinh u) from
      funext (deriv_comp_sinh g)]
    exact (Real.hasDerivAt_cosh x).fun_mul (hg.hasDerivAt.comp x (Real.hasDerivAt_sinh x))
  rw [hprod.deriv, deriv_comp_sinh g x]; field_simp [(Real.cosh_pos x).ne']; ring

/-- Physical-from-computational radial first-derivative identity. -/
theorem partialRho_sinhCoords_eq_div_cosh (F : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) :
    partialRho F (sinhCoords qc) = partialRho (compPullback F) qc / Real.cosh qc.1 := by
  rw [partialRho_def (compPullback F), partialRho_def,
    show (fun r ↦ compPullback F (r, qc.2)) = fun r ↦ F (Real.sinh r, Real.sinh qc.2) from rfl,
    deriv_comp_sinh (fun r ↦ F (r, Real.sinh qc.2)) qc.1,
    mul_div_cancel_left₀ _ (Real.cosh_pos qc.1).ne']; rfl
/-- Physical-from-computational axial first-derivative identity. -/
theorem partialZ_sinhCoords_eq_div_cosh (F : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) :
    partialZ F (sinhCoords qc) = partialZ (compPullback F) qc / Real.cosh qc.2 := by
  rw [partialZ_def (compPullback F), partialZ_def,
    show (fun z ↦ compPullback F (qc.1, z)) = fun z ↦ F (Real.sinh qc.1, Real.sinh z) from rfl,
    deriv_comp_sinh (fun z ↦ F (Real.sinh qc.1, z)) qc.2,
    mul_div_cancel_left₀ _ (Real.cosh_pos qc.2).ne']; rfl
/-- Radial second-derivative chain rule in computational coordinates for $F$ $C^2$. -/
theorem partialRho_partialRho_sinhCoords {F : ℝ × ℝ → ℝ} {qc : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (sinhCoords qc)) : partialRho (partialRho F) (sinhCoords qc) =
      partialRho (partialRho (compPullback F)) qc / Real.cosh qc.1 ^ 2 -
        Real.sinh qc.1 / Real.cosh qc.1 ^ 3 * partialRho (compPullback F) qc := by
  have hpR := (contDiffAt_partialRho (m := 1) hF (by norm_num)).differentiableAt one_ne_zero
  exact deriv_deriv_comp_sinh (g := fun r ↦ F (r, Real.sinh qc.2)) (x := qc.1)
    (hasDerivAt_partialRho_slice hpR).differentiableAt
/-- Axial second-derivative chain rule in computational coordinates for $F$ $C^2$. -/
theorem partialZ_partialZ_sinhCoords {F : ℝ × ℝ → ℝ} {qc : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (sinhCoords qc)) : partialZ (partialZ F) (sinhCoords qc) =
      partialZ (partialZ (compPullback F)) qc / Real.cosh qc.2 ^ 2 -
        Real.sinh qc.2 / Real.cosh qc.2 ^ 3 * partialZ (compPullback F) qc := by
  have hpZ := (contDiffAt_partialZ (m := 1) hF (by norm_num)).differentiableAt one_ne_zero
  exact deriv_deriv_comp_sinh (g := fun z ↦ F (Real.sinh qc.1, z)) (x := qc.2)
    (hasDerivAt_partialZ_slice hpZ).differentiableAt
/-- Off-axis computational-domain elliptic operator $\mathcal{E}_{\mathfrak{comp}} f$. -/
def compEllipticOffAxis (f : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) : ℝ :=
  partialRho (partialRho f) qc / Real.cosh qc.1 ^ 2 -
    Real.sinh qc.1 / Real.cosh qc.1 ^ 3 * partialRho f qc +
    3 * partialRho f qc / (Real.sinh qc.1 * Real.cosh qc.1) +
    partialZ (partialZ f) qc / Real.cosh qc.2 ^ 2 -
    Real.sinh qc.2 / Real.cosh qc.2 ^ 3 * partialZ f qc
theorem compEllipticOffAxis_def (f : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) :
    compEllipticOffAxis f qc = partialRho (partialRho f) qc / Real.cosh qc.1 ^ 2 -
      Real.sinh qc.1 / Real.cosh qc.1 ^ 3 * partialRho f qc +
      3 * partialRho f qc / (Real.sinh qc.1 * Real.cosh qc.1) +
      partialZ (partialZ f) qc / Real.cosh qc.2 ^ 2 -
      Real.sinh qc.2 / Real.cosh qc.2 ^ 3 * partialZ f qc := rfl
@[simp, grind =] theorem compEllipticOffAxis_apply (f : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) :
    compEllipticOffAxis f qc = partialRho (partialRho f) qc / Real.cosh qc.1 ^ 2 -
      Real.sinh qc.1 / Real.cosh qc.1 ^ 3 * partialRho f qc +
      3 * partialRho f qc / (Real.sinh qc.1 * Real.cosh qc.1) +
      partialZ (partialZ f) qc / Real.cosh qc.2 ^ 2 -
      Real.sinh qc.2 / Real.cosh qc.2 ^ 3 * partialZ f qc := rfl
/-- Axis-regular computational-domain elliptic operator $\mathcal{E}_{\mathfrak{comp}} f$. -/
def compElliptic (f : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) : ℝ :=
  if qc.1 = 0 then 4 * partialRho (partialRho f) qc +
    partialZ (partialZ f) qc / Real.cosh qc.2 ^ 2 -
    Real.sinh qc.2 / Real.cosh qc.2 ^ 3 * partialZ f qc else compEllipticOffAxis f qc
theorem compElliptic_def (f : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) : compElliptic f qc =
    if qc.1 = 0 then 4 * partialRho (partialRho f) qc +
      partialZ (partialZ f) qc / Real.cosh qc.2 ^ 2 -
      Real.sinh qc.2 / Real.cosh qc.2 ^ 3 * partialZ f qc else compEllipticOffAxis f qc := rfl
/-- Off the computational axis ($r_c \neq 0$), `compElliptic` agrees with `compEllipticOffAxis`. -/
theorem compElliptic_of_ne_zero {f : ℝ × ℝ → ℝ} {qc : ℝ × ℝ} (hqc : qc.1 ≠ 0) :
    compElliptic f qc = compEllipticOffAxis f qc := by simp [compElliptic_def, hqc]
@[simp, grind =] theorem compElliptic_zero_left (f : ℝ × ℝ → ℝ) (zc : ℝ) :
    compElliptic f (0, zc) = 4 * partialRho (partialRho f) (0, zc) +
      partialZ (partialZ f) (0, zc) / Real.cosh zc ^ 2 -
      Real.sinh zc / Real.cosh zc ^ 3 * partialZ f (0, zc) := by simp [compElliptic_def]
/-- **Removable axis singularity in computational coordinates** as $r_c \to 0$ ($r_c \neq 0$). -/
theorem tendsto_partialRho_div_sinh_mul_cosh {f : ℝ × ℝ → ℝ} {zc : ℝ}
    (hf : ContDiffAt ℝ 2 f (0, zc)) (heven : ∀ rc, f (-rc, zc) = f (rc, zc)) :
    Tendsto (fun rc ↦ partialRho f (rc, zc) / (Real.sinh rc * Real.cosh rc)) (𝓝[≠] 0)
      (𝓝 (partialRho (partialRho f) (0, zc))) := by
  have hnum_hd := hasDerivAt_partialRho_slice
    ((contDiffAt_partialRho (m := 1) hf (by norm_num)).differentiableAt one_ne_zero)
  have hnum_lim : Tendsto (fun rc : ℝ ↦ partialRho f (rc, zc) / rc) (𝓝[≠] 0)
      (𝓝 (partialRho (partialRho f) (0, zc))) := hnum_hd.tendsto_slope_zero.congr fun rc ↦ by
    simp [partialRho_zero_of_even heven, div_eq_inv_mul]
  have hden_hd : HasDerivAt (fun rc : ℝ ↦ Real.sinh rc * Real.cosh rc) 1 0 := by
    simpa using (Real.hasDerivAt_sinh 0).fun_mul (Real.hasDerivAt_cosh 0)
  have hden_lim : Tendsto (fun rc : ℝ ↦ (Real.sinh rc * Real.cosh rc) / rc) (𝓝[≠] 0) (𝓝 1) :=
    hden_hd.tendsto_slope_zero.congr fun rc ↦ by simp [div_eq_inv_mul]
  have hquot := hnum_lim.div hden_lim one_ne_zero; rw [div_one] at hquot; refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with rc (hrc : rc ≠ 0)
  exact div_div_div_cancel_right₀ hrc (partialRho f (rc, zc)) (Real.sinh rc * Real.cosh rc)
/-- **Axis-regular continuation of `compEllipticOffAxis`** as $r_c \to 0$ ($r_c \neq 0$). -/
theorem tendsto_compEllipticOffAxis_zero {f : ℝ × ℝ → ℝ} {zc : ℝ}
    (hf : ContDiffAt ℝ 2 f (0, zc)) (heven : ∀ rc, f (-rc, zc) = f (rc, zc)) :
    Tendsto (fun rc ↦ compEllipticOffAxis f (rc, zc)) (𝓝[≠] 0) (𝓝 (compElliptic f (0, zc))) := by
  have hrr := (contDiffAt_partialRho (m := 0) (contDiffAt_partialRho (m := 1) hf (by norm_num))
    (by norm_num)).continuousAt
  have hr := (contDiffAt_partialRho (m := 0) hf (by norm_num)).continuousAt
  have hzz := (contDiffAt_partialZ (m := 0) (contDiffAt_partialZ (m := 1) hf (by norm_num))
    (by norm_num)).continuousAt
  have hz := (contDiffAt_partialZ (m := 0) hf (by norm_num)).continuousAt
  have hslice : Tendsto (fun rc : ℝ ↦ (rc, zc)) (𝓝[≠] 0) (𝓝 (0, zc)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  have hc2 : Tendsto (fun rc : ℝ ↦ Real.cosh rc ^ 2) (𝓝[≠] 0) (𝓝 (Real.cosh 0 ^ 2)) :=
    (Real.continuous_cosh.pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hc3 : Tendsto (fun rc : ℝ ↦ Real.cosh rc ^ 3) (𝓝[≠] 0) (𝓝 (Real.cosh 0 ^ 3)) :=
    (Real.continuous_cosh.pow 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs1 : Tendsto Real.sinh (𝓝[≠] 0) (𝓝 (Real.sinh 0)) :=
    Real.continuous_sinh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun rc ↦ partialRho (partialRho f) (rc, zc) / Real.cosh rc ^ 2)
      (𝓝[≠] 0) (𝓝 (partialRho (partialRho f) (0, zc))) := by
    have h := (hrr.tendsto.comp hslice).div hc2 (by simp)
    rw [Real.cosh_zero, one_pow, div_one] at h; exact h
  have ht2 : Tendsto (fun rc ↦ Real.sinh rc / Real.cosh rc ^ 3 * partialRho f (rc, zc))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa [partialRho_zero_of_even heven] using (hs1.div hc3 (by simp)).mul (hr.tendsto.comp hslice)
  have ht3 : Tendsto (fun rc ↦ 3 * partialRho f (rc, zc) / (Real.sinh rc * Real.cosh rc))
      (𝓝[≠] 0) (𝓝 (3 * partialRho (partialRho f) (0, zc))) := by
    simpa [mul_div_assoc] using (tendsto_partialRho_div_sinh_mul_cosh hf heven).const_mul 3
  rw [compElliptic_zero_left]
  convert (((ht1.sub ht2).add ht3).add ((hzz.tendsto.comp hslice).div_const (Real.cosh zc ^ 2))).sub
    ((hz.tendsto.comp hslice).const_mul (Real.sinh zc / Real.cosh zc ^ 3)) using 2
  exacts [by simp [compEllipticOffAxis_apply], by ring]
/-- **Exact intertwining of `compElliptic` and `axisymElliptic`** across all $q_c \in \mathbb{R}^2$
for any $F$ that is $C^2$ at `sinhCoords qc`. -/
theorem compElliptic_compPullback {F : ℝ × ℝ → ℝ} {qc : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F (sinhCoords qc)) :
    compElliptic (compPullback F) qc = axisymElliptic F (sinhCoords qc) := by
  by_cases hqc : qc.1 = 0
  · have hs0 : (sinhCoords qc).1 = 0 := by simp [hqc]
    have hrr := partialRho_partialRho_sinhCoords hF; have hzz := partialZ_partialZ_sinhCoords hF
    simp only [compElliptic_def, axisymElliptic_def, hqc, hs0, ↓reduceIte, hrr, hzz,
      Real.cosh_zero, Real.sinh_zero, one_pow, div_one, zero_mul, sub_zero]; ring
  · rw [compElliptic_of_ne_zero hqc, axisymElliptic_of_ne_zero (by simp [hqc]),
      compEllipticOffAxis_apply, axisymEllipticOffAxis_apply, partialRho_partialRho_sinhCoords hF,
      partialZ_partialZ_sinhCoords hF, partialRho_sinhCoords_eq_div_cosh, sinhCoords_fst]
    field_simp [(Real.cosh_pos qc.1).ne', (Real.cosh_pos qc.2).ne', Real.sinh_ne_zero.mpr hqc]; ring
/-- Convection-varied steady-state profile PDE in computational coordinates `qc = (r_c, z_c)`. -/
def IsCompConvectionVariedProfileAt (ε lam C : ℝ) (u ω ψ : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) : Prop :=
  u qc - 2 * u qc * partialZ ψ qc / Real.cosh qc.2 +
      (Real.sinh qc.1 / Real.cosh qc.1) * partialRho u qc *
        (lam - ε * (partialZ ψ qc / Real.cosh qc.2)) +
      (partialZ u qc / Real.cosh qc.2) * (C + lam * Real.sinh qc.2 +
        ε * (2 * ψ qc + (Real.sinh qc.1 / Real.cosh qc.1) * partialRho ψ qc)) = 0 ∧
  (1 + lam) * ω qc - 2 * u qc * partialZ u qc / Real.cosh qc.2 +
      (Real.sinh qc.1 / Real.cosh qc.1) * partialRho ω qc *
        (lam - ε * (partialZ ψ qc / Real.cosh qc.2)) +
      (partialZ ω qc / Real.cosh qc.2) * (C + lam * Real.sinh qc.2 +
        ε * (2 * ψ qc + (Real.sinh qc.1 / Real.cosh qc.1) * partialRho ψ qc)) = 0 ∧
  ω qc + compElliptic ψ qc = 0
@[simp, grind =] theorem isCompConvectionVariedProfileAt_iff
    {ε lam C : ℝ} {u ω ψ : ℝ × ℝ → ℝ} {qc : ℝ × ℝ} :
    IsCompConvectionVariedProfileAt ε lam C u ω ψ qc ↔
      u qc - 2 * u qc * partialZ ψ qc / Real.cosh qc.2 +
          (Real.sinh qc.1 / Real.cosh qc.1) * partialRho u qc *
            (lam - ε * (partialZ ψ qc / Real.cosh qc.2)) +
          (partialZ u qc / Real.cosh qc.2) * (C + lam * Real.sinh qc.2 +
            ε * (2 * ψ qc + (Real.sinh qc.1 / Real.cosh qc.1) * partialRho ψ qc)) = 0 ∧
      (1 + lam) * ω qc - 2 * u qc * partialZ u qc / Real.cosh qc.2 +
          (Real.sinh qc.1 / Real.cosh qc.1) * partialRho ω qc *
            (lam - ε * (partialZ ψ qc / Real.cosh qc.2)) +
          (partialZ ω qc / Real.cosh qc.2) * (C + lam * Real.sinh qc.2 +
            ε * (2 * ψ qc + (Real.sinh qc.1 / Real.cosh qc.1) * partialRho ψ qc)) = 0 ∧
      ω qc + compElliptic ψ qc = 0 := Iff.rfl
/-- Axisymmetric Euler ($\varepsilon = 1$) steady-state profile PDE in computational coordinates. -/
def IsCompEulerProfileAt (lam C : ℝ) (u ω ψ : ℝ × ℝ → ℝ) (qc : ℝ × ℝ) : Prop :=
  IsCompConvectionVariedProfileAt 1 lam C u ω ψ qc
@[simp, grind =] theorem isCompEulerProfileAt_iff_convectionVaried
    {lam C : ℝ} {u ω ψ : ℝ × ℝ → ℝ} {qc : ℝ × ℝ} :
    IsCompEulerProfileAt lam C u ω ψ qc ↔ IsCompConvectionVariedProfileAt 1 lam C u ω ψ qc :=
  Iff.rfl
/-- **Exact equivalence between the computational-domain profile PDE and the physical rescaled
profile PDE** across all $q_c \in \mathbb{R}^2$ when $\Psi$ is $C^2$ at `sinhCoords qc`. -/
theorem isCompConvectionVariedProfileAt_compPullback_iff
    {ε lam C : ℝ} {U Ω Ψ : ℝ × ℝ → ℝ} {qc : ℝ × ℝ} (hΨ : ContDiffAt ℝ 2 Ψ (sinhCoords qc)) :
    IsCompConvectionVariedProfileAt ε lam C (compPullback U) (compPullback Ω) (compPullback Ψ) qc ↔
      IsConvectionVariedProfileAt ε lam C U Ω Ψ (sinhCoords qc) := by
  rw [isCompConvectionVariedProfileAt_iff, isConvectionVariedProfileAt_iff_expanded,
    isConvectionVariedProfileExpandedAt_iff, compElliptic_compPullback hΨ]
  simp only [partialRho_sinhCoords_eq_div_cosh, partialZ_sinhCoords_eq_div_cosh,
    compPullback_apply, sinhCoords_fst, sinhCoords_snd]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← sub_eq_zero (a := U (sinhCoords qc) + _ + _)]; exact Eq.congr_left (by ring)
  · rw [← sub_eq_zero (a := (1 + lam) * Ω (sinhCoords qc) + _ + _)]; exact Eq.congr_left (by ring)
  · constructor <;> intro h <;> linarith
/-- **Positive witness**: smooth radially even strained-swirl profile $U(r, z) = r^2$, $\Omega = 0$,
$\Psi(r, z) = \frac{1}{2} z$ with $\omega^z(r, z) = 4 r^2$. -/
theorem isEulerProfileAt_half_strainedSwirl (C t : ℝ) (q : ℝ × ℝ) :
    IsEulerProfileAt (1 / 2) C (fun p ↦ p.1 ^ 2) (fun _ ↦ 0) (fun p ↦ (1 / 2 : ℝ) * p.2) q ∧
      IsCompEulerProfileAt (1 / 2) C (compPullback (fun p ↦ p.1 ^ 2)) (compPullback (fun _ ↦ 0))
        (compPullback (fun p ↦ (1 / 2 : ℝ) * p.2)) q ∧
      IsEulerDynamicRescaledAt (1 / 2) (fun _ ↦ C) (fun _ ↦ -1) (fun _ ↦ -(3 / 2))
        (fun _ p ↦ p.1 ^ 2) (fun _ _ ↦ 0) (fun _ p ↦ (1 / 2 : ℝ) * p.2) t q ∧
      axialVorticityFromSwirl (fun p ↦ p.1 ^ 2) q = 4 * q.1 ^ 2 := by
  let U : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2; let Ψ : ℝ × ℝ → ℝ := fun p ↦ (1 / 2 : ℝ) * p.2
  have hrU : partialRho U = fun p ↦ 2 * p.1 :=
    funext fun p ↦ (hasDerivAt_pow 2 p.1).deriv.trans (by ring)
  have hzU : partialZ U = fun _ ↦ 0 := funext fun p ↦ deriv_const p.2 (p.1 ^ 2)
  have hrΨ : partialRho Ψ = fun _ ↦ 0 := funext fun p ↦ deriv_const p.1 ((1 / 2 : ℝ) * p.2)
  have hzΨ : partialZ Ψ = fun _ ↦ (1 / 2 : ℝ) := funext fun p ↦
    ((hasDerivAt_id p.2).const_mul (1 / 2 : ℝ)).deriv.trans (mul_one _)
  have hrrΨ : ∀ p, partialRho (partialRho Ψ) p = 0 := fun p ↦ by
    rw [hrΨ, partialRho_def]; exact deriv_const p.1 0
  have hzzΨ : ∀ p, partialZ (partialZ Ψ) p = 0 := fun p ↦ by
    rw [hzΨ, partialZ_def]; exact deriv_const p.2 _
  have hell : ∀ p, axisymElliptic Ψ p = 0 := fun p ↦ by
    by_cases hp : p.1 = 0
    · rw [show p = (0, p.2) from Prod.ext hp rfl, axisymElliptic_zero_left, hrrΨ, hzzΨ]; ring
    · rw [axisymElliptic_of_ne_zero hp, axisymEllipticOffAxis_apply, hrrΨ, hzzΨ, hrΨ]; ring
  have hprof : ∀ p, IsEulerProfileAt (1 / 2) C U (fun _ ↦ 0) Ψ p := fun p ↦ by
    rw [isEulerProfileAt_iff_convectionVaried, isConvectionVariedProfileAt_iff_expanded,
      isConvectionVariedProfileExpandedAt_iff, hrU, hzU, hrΨ, hzΨ, hell p,
      show partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 from deriv_const p.1 0,
      show partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 from deriv_const p.2 0]
    dsimp only [U, Ψ]; exact ⟨by ring, by ring, by ring⟩
  have hΨ_cd : ContDiffAt ℝ 2 Ψ (sinhCoords q) := (contDiff_const.mul contDiff_snd).contDiffAt
  refine ⟨hprof q, (isCompConvectionVariedProfileAt_compPullback_iff hΨ_cd).mpr
    (hprof (sinhCoords q)), isEulerDynamicRescaledAt_half_const_iff_profile.mpr (hprof q), ?_⟩
  rw [axialVorticityFromSwirl_apply, hrU]; dsimp only [U]; ring
/-- **Negative witness**: constant $(U, \Omega, \Psi) = (1, 0, 0)$ fails `IsEulerProfileAt`. -/
theorem not_isEulerProfileAt_const_swirl (lam C : ℝ) (q : ℝ × ℝ) :
    ¬ IsEulerProfileAt lam C (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) q := by
  rw [isEulerProfileAt_iff_convectionVaried, isConvectionVariedProfileAt_iff_expanded,
    isConvectionVariedProfileExpandedAt_iff]; rintro ⟨h1, _, _⟩
  simp only [partialRho_def, partialZ_def, deriv_const] at h1; norm_num at h1
end Papers.arxiv_2609_10867
end
