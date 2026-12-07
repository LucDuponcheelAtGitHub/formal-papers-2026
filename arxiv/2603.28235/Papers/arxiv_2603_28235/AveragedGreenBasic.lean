module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_28235.AveragedGreenRep

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Quasi-Locally Averaged Fundamental Solution: Scaling and Theorem 2 Points 1–2

Formalizes scale-transformation laws for the regularized fundamental solution (Eq. (4)),
Points 1 and 2 of Theorem 2 (Eqs. (17) and (18)),
and the auxiliary radial decomposition (Eq. (5), Eq. (6)) from
`35-eng.tex` (`arXiv:2603.28235v1`). Re-exports
`Papers.«arxiv-2603.28235».AveragedGreenRep` (Eq. (2) and Eq. (16)).

All proofs in this module use only standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.28235».deformedGreenLambda_two_eq`,
  `Papers.«arxiv-2603.28235».deformedGreenLambda_of_ne_two_eq`:
  regularized scaling laws (Eq. (4)).
* `Papers.«arxiv-2603.28235».continuousOn_deformedGreenRadial`,
  `Papers.«arxiv-2603.28235».continuous_deformedGreen`,
  `Papers.«arxiv-2603.28235».antitoneOn_deformedGreenRadial`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_pos`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_le_zero`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_zero_eq_greenZeroVal1`,
  `Papers.«arxiv-2603.28235».tendsto_deformedGreenRadial_nu_zero`:
  Theorem 2, Point 1 (Eq. (17)).
* `Papers.«arxiv-2603.28235».deformedGreenRadial_eq_fundamentalSolution_of_one_le`,
  `Papers.«arxiv-2603.28235».deformedGreen_eq_radialDeformAux`,
  `Papers.«arxiv-2603.28235».continuousOn_radialDeformAux`,
  `Papers.«arxiv-2603.28235».radialDeformAux_eq_zero_of_one_lt`,
  `Papers.«arxiv-2603.28235».radialDeformAux_one`:
  Section 1 decomposition (Eq. (5), Eq. (6)).
* `Papers.«arxiv-2603.28235».greenZeroVal1_eq_greenZeroVal2`,
  `Papers.«arxiv-2603.28235».deformedGreenRadial_zero_eq_greenZeroVal2`,
  `Papers.«arxiv-2603.28235».fundamentalSolution_half_le_deformedGreenRadial_zero`:
  Theorem 2, Point 2 (Eq. (18)) and the `G_n(1/2)` lower bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### Section 3: Scaling of `deformedGreenLambda` (Eq. (4)) -/

private lemma ae_add_add_ne_zero {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
      x + p.1 + p.2 ≠ 0 := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      x + p.1 + p.2 ≠ 0} :=
    (measurableSet_eq_fun (f := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      x + p.1 + p.2) (g := fun _ ↦ 0) (by fun_prop) measurable_const).compl
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  refine Eventually.of_forall fun y ↦ ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (measure_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (-(x + y)))] with z hz
  exact fun h ↦ hz (mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_right h))

/-- Scaling law for `G_{2, ω}^Λ` (Eq. (4)): for `Λ > 0`, `ν > 0`, and a normalized radial
weight `w` in dimension `2`,
`G_{2, ω}^Λ(x) = G_{2, ω}(Λ • x) + log(Λ) / (2 π)`. -/
theorem deformedGreenLambda_two_eq {ν Λ : ℝ} (hΛ : 0 < Λ) (hν : 0 < ν) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight 2 ν w) (x : EuclideanSpace ℝ (Fin 2)) :
    deformedGreenLambda 2 (kernelOfWeight 2 ν w) Λ x =
      deformedGreen 2 (kernelOfWeight 2 ν w) (Λ • x) + Real.log Λ / (2 * Real.pi) := by
  set ω := kernelOfWeight 2 ν w
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  have h1 := integrable_kernelOfWeight_norm (n := 2) (by decide) hν.le hw_int hw_nn
  have hprod_G : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      fundamentalSolution 2 ‖Λ • x + p.1 + p.2‖ * ω ‖p.1‖ * ω ‖p.2‖) (volume.prod volume) :=
    integrable_deformedGreen_prod (n := 2) (by decide) (Or.inl hν) hw_int hw_nn (Λ • x)
  have hprod_const : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (Real.log Λ / (2 * Real.pi)) * ω ‖p.1‖ * ω ‖p.2‖) (volume.prod volume) :=
    ((h1.mul_prod h1).const_mul (Real.log Λ / (2 * Real.pi))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hae : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      fundamentalSolution 2 ‖x + Λ⁻¹ • p.1 + Λ⁻¹ • p.2‖ * ω ‖p.1‖ * ω ‖p.2‖) =ᵐ[volume.prod volume]
      fun p ↦ fundamentalSolution 2 ‖Λ • x + p.1 + p.2‖ * ω ‖p.1‖ * ω ‖p.2‖ +
        (Real.log Λ / (2 * Real.pi)) * ω ‖p.1‖ * ω ‖p.2‖ := by
    filter_upwards [ae_add_add_ne_zero (by decide) (Λ • x)] with p hp
    rw [show x + Λ⁻¹ • p.1 + Λ⁻¹ • p.2 = Λ⁻¹ • (Λ • x + p.1 + p.2) by
        rw [smul_add, smul_add, inv_smul_smul₀ hΛ.ne'],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le), inv_mul_eq_div,
      fundamentalSolution_two_div (norm_pos_iff.mpr hp) hΛ]; ring
  rw [deformedGreenLambda_def, ← integral_prod _ ((hprod_G.add hprod_const).congr hae.symm),
    integral_congr_ae hae, integral_add hprod_G hprod_const, integral_prod _ hprod_G,
    ← deformedGreen_def]
  congr 1
  rw [integral_prod_mul (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (ν := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (fun y ↦ (Real.log Λ / (2 * Real.pi)) * ω ‖y‖) (fun z ↦ ω ‖z‖),
    integral_const_mul, integral_kernelOfWeight_norm_eq_one (by decide) hν.le hw]; ring

/-- Scaling law for `G_{n, ω}^Λ` when `n ≠ 2` (Eq. (4) repaired): for `n ≥ 1`, `n ≠ 2`,
`Λ > 0`, `ν ≥ 0`, and a normalized radial weight `w`,
`G_{n, ω}^Λ(x) = Λ^(n - 2) * G_{n, ω}(Λ • x)`. -/
theorem deformedGreenLambda_of_ne_two_eq {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2) {ν Λ : ℝ}
    (hΛ : 0 < Λ) (hν : 0 ≤ ν) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (x : EuclideanSpace ℝ (Fin n)) :
    deformedGreenLambda n (kernelOfWeight n ν w) Λ x =
      Λ ^ ((n : ℝ) - 2) * deformedGreen n (kernelOfWeight n ν w) (Λ • x) := by
  set ω := kernelOfWeight n ν w
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  have hprod_G : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fundamentalSolution n ‖Λ • x + p.1 + p.2‖ * ω ‖p.1‖ * ω ‖p.2‖) (volume.prod volume) :=
    integrable_deformedGreen_prod hn
      (lt_or_eq_of_le hν |>.imp id (fun h ↦ ⟨hn2, h.symm⟩)) hw_int hw_nn (Λ • x)
  have hae : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fundamentalSolution n ‖x + Λ⁻¹ • p.1 + Λ⁻¹ • p.2‖ * ω ‖p.1‖ * ω ‖p.2‖) =ᵐ[volume.prod volume]
      fun p ↦ Λ ^ ((n : ℝ) - 2) *
        (fundamentalSolution n ‖Λ • x + p.1 + p.2‖ * ω ‖p.1‖ * ω ‖p.2‖) := by
    filter_upwards [ae_add_add_ne_zero hn (Λ • x)] with p hp
    rw [show x + Λ⁻¹ • p.1 + Λ⁻¹ • p.2 = Λ⁻¹ • (Λ • x + p.1 + p.2) by
        rw [smul_add, smul_add, inv_smul_smul₀ hΛ.ne'],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le), inv_mul_eq_div,
      fundamentalSolution_div hn2 (norm_pos_iff.mpr hp) hΛ]; ring
  rw [deformedGreenLambda_def,
    ← integral_prod _ ((hprod_G.const_mul (Λ ^ ((n : ℝ) - 2))).congr hae.symm),
    integral_congr_ae hae, integral_const_mul, integral_prod _ hprod_G, ← deformedGreen_def]

/-! ### Section 4: Theorem 2, Point 1 (Eq. (17)) -/

private lemma double_kernel_norm_bound {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} (hν0 : 0 ≤ ν) {w : ℝ → ℝ}
    {C B r : ℝ} (hr : 0 ≤ r) (hB_nn : 0 ≤ B) (hG_le : |fundamentalSolution n (r + 1)| ≤ B)
    {s t : ℝ} (hs : s ∈ radialDomain) (ht : t ∈ radialDomain) (hws : 0 ≤ w s) (hwt : 0 ≤ w t)
    (hC : s ^ (n - 1) * kernelOfWeight n ν w s * (t ^ (n - 1) * kernelOfWeight n ν w t) *
        |fundamentalSolution n (max s t)| ≤ C * (w s * w t)) :
    ‖s ^ (n - 1) * t ^ (n - 1) * kernelOfWeight n ν w s * kernelOfWeight n ν w t *
        sphereKernel n r s t‖ ≤ (C + B) * (w s * w t) := by
  have hb1 := pow_mul_kernelOfWeight_bound hn hν0 hs hws
  have hb2 := pow_mul_kernelOfWeight_bound hn hν0 ht hwt
  rw [show s ^ (n - 1) * t ^ (n - 1) * kernelOfWeight n ν w s * kernelOfWeight n ν w t *
      sphereKernel n r s t = ((s ^ (n - 1) * kernelOfWeight n ν w s) *
      (t ^ (n - 1) * kernelOfWeight n ν w t)) * sphereKernel n r s t by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hb1.1 hb2.1)]
  have h1 := mul_le_mul_of_nonneg_left (by linarith [sphereKernel_abs_bound hn hr hs ht] :
    |sphereKernel n r s t| ≤ |fundamentalSolution n (max s t)| + B) (mul_nonneg hb1.1 hb2.1)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hb1.2 hb2.2 hb2.1 hws) hB_nn
  linarith

private lemma integrable_double_kernel {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun p : ℝ × ℝ ↦
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
        sphereKernel n r p.1 p.2)
      ((volume.restrict radialDomain).prod (volume.restrict radialDomain)) := by
  have hν0 : 0 ≤ ν := hnu_nonneg hν
  obtain ⟨C, _, hC⟩ := prod_weight_mul_abs_G_max_le hn hν (w := w)
  have hpow_int := integrableOn_pow_mul_kernelOfWeight hn hν0 hw hw_nn
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (r, p.1, p.2)) (radialDomain ×ˢ radialDomain)
      nonnegTripleDomain := fun p hp ↦ mem_nonnegTripleDomain.mpr ⟨hr,
    (mem_radialDomain.mp hp.1).1.le, (mem_radialDomain.mp hp.2).1.le,
    Or.inr (Or.inl (mem_radialDomain.mp hp.1).1.ne')⟩
  have hmeas_k : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ sphereKernel n r p.1 p.2)
      ((volume.restrict radialDomain).prod (volume.restrict radialDomain)) := by
    rw [Measure.prod_restrict]
    exact ((continuousOn_sphereKernel hn).comp (by fun_prop : Continuous _).continuousOn hmaps
      ).aestronglyMeasurable (measurableSet_radialDomain.prod measurableSet_radialDomain)
  have hmeas_f : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
        sphereKernel n r p.1 p.2)
      ((volume.restrict radialDomain).prod (volume.restrict radialDomain)) := by
    rw [show (fun p : ℝ × ℝ ↦ p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 *
          kernelOfWeight n ν w p.2 * sphereKernel n r p.1 p.2) =
        fun p ↦ ((p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) *
          (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2)) * sphereKernel n r p.1 p.2 from
      funext fun _ ↦ by ring]
    exact ((hpow_int.aestronglyMeasurable.comp_fst).mul
      (hpow_int.aestronglyMeasurable.comp_snd)).mul hmeas_k
  refine ((hw.mul_prod hw).const_mul (C + |fundamentalSolution n (r + 1)|)).mono' hmeas_f ?_
  filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, hws, hwt⟩
  exact double_kernel_norm_bound hn hν0 hr (abs_nonneg _) le_rfl hs ht hws hwt
    (hC p.1 hs p.2 ht hws hwt)

private lemma deformedGreenRadial_eq_prod_integral {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) {r : ℝ} (hr : 0 ≤ r) :
    deformedGreenRadial n (kernelOfWeight n ν w) r =
      (sphereArea n) ^ 2 *
        ∫ p : ℝ × ℝ,
          p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
            sphereKernel n r p.1 p.2
          ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)) := by
  rw [deformedGreenRadial_eq_double_integral hn hν hw hw_nn hr,
    integral_prod _ (integrable_double_kernel hn hν hw hw_nn hr),
    intervalIntegral_half_eq_radialDomain]
  exact congrArg _ (setIntegral_congr_fun measurableSet_radialDomain fun s _ ↦
    intervalIntegral_half_eq_radialDomain _)

/-- **Theorem 2, Point 1 (continuity on `[0, ∞)`)**: `G_{n, ω}(r)` is continuous on `[0, ∞)`. -/
theorem continuousOn_deformedGreenRadial {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    ContinuousOn (deformedGreenRadial n (kernelOfWeight n ν w)) (Ici 0) := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  have hν0 : 0 ≤ ν := hnu_nonneg hν
  obtain ⟨C, _, hC⟩ := prod_weight_mul_abs_G_max_le hn hν (w := w)
  intro r₀ hr₀
  set B : ℝ := |fundamentalSolution n 1| + |fundamentalSolution n (r₀ + 2)|
  have htend : Tendsto
      (fun r : ℝ ↦ (sphereArea n) ^ 2 * ∫ p : ℝ × ℝ,
        p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
          sphereKernel n r p.1 p.2
        ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)))
      (𝓝[Ici 0] r₀)
      (𝓝 ((sphereArea n) ^ 2 * ∫ p : ℝ × ℝ,
        p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
          sphereKernel n r₀ p.1 p.2
        ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)))) := by
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ (C + B) * (w p.1 * w p.2))
      (by filter_upwards [self_mem_nhdsWithin] with r hr
          exact (integrable_double_kernel hn hν hw_int hw_nn hr).aestronglyMeasurable)
      ?_ ((hw_int.mul_prod hw_int).const_mul (C + B)) ?_)
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (lt_add_one r₀))] with r hr hr_hi
      have hr0 : 0 ≤ r := mem_Ici.mp hr; have hr_lt : r < r₀ + 1 := mem_Iio.mp hr_hi
      filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, hws, hwt⟩
      exact double_kernel_norm_bound hn hν0 hr0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (fundamentalSolution_abs_between hn zero_lt_one (by linarith) (by linarith))
        hs ht hws hwt (hC p.1 hs p.2 ht hws hwt)
    · filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, _, _⟩
      have hmaps : MapsTo (fun r : ℝ ↦ (r, p.1, p.2)) (Ici 0) nonnegTripleDomain := fun r hr ↦
        mem_nonnegTripleDomain.mpr ⟨hr, (mem_radialDomain.mp hs).1.le,
          (mem_radialDomain.mp ht).1.le, Or.inr (Or.inl (mem_radialDomain.mp hs).1.ne')⟩
      exact tendsto_const_nhds.mul (((continuousOn_sphereKernel hn) (r₀, p.1, p.2) (hmaps hr₀)).comp
        (f := fun r : ℝ ↦ (r, p.1, p.2)) (by fun_prop : Continuous _).continuousWithinAt hmaps)
  rw [ContinuousWithinAt, deformedGreenRadial_eq_prod_integral hn hν hw_int hw_nn hr₀]
  exact htend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (deformedGreenRadial_eq_prod_integral hn hν hw_int hw_nn hr).symm)

/-- **Theorem 2, Point 1 (continuity on `ℝⁿ`)**: `G_{n, ω}` is continuous on `ℝⁿ`. -/
theorem continuous_deformedGreen {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    Continuous (deformedGreen n (kernelOfWeight n ν w)) := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  rw [show deformedGreen n (kernelOfWeight n ν w) =
      fun x ↦ deformedGreenRadial n (kernelOfWeight n ν w) ‖x‖ from
    funext fun x ↦ deformedGreen_eq_radial hn hν hw_int hw_nn x]
  exact (continuousOn_deformedGreenRadial hn hν hw).comp_continuous continuous_norm norm_nonneg

/-- **Theorem 2, Point 1 (monotonicity)**: `G_{n, ω}` is decreasing on `[0, ∞)`. -/
theorem antitoneOn_deformedGreenRadial {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    AntitoneOn (deformedGreenRadial n (kernelOfWeight n ν w)) (Ici 0) := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  have hν0 : 0 ≤ ν := hnu_nonneg hν
  intro r₁ hr₁ r₂ hr₂ hle
  rw [deformedGreenRadial_eq_prod_integral hn hν hw_int hw_nn hr₁,
    deformedGreenRadial_eq_prod_integral hn hν hw_int hw_nn hr₂]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_double_kernel hn hν hw_int hw_nn hr₂)
    (integrable_double_kernel hn hν hw_int hw_nn hr₁) ?_) (sq_nonneg _)
  filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, hws, hwt⟩
  have hb1 := pow_mul_kernelOfWeight_bound hn hν0 hs hws
  have hb2 := pow_mul_kernelOfWeight_bound hn hν0 ht hwt
  rw [show p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 *
      kernelOfWeight n ν w p.2 * sphereKernel n r₂ p.1 p.2 =
      ((p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) *
        (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2)) * sphereKernel n r₂ p.1 p.2 by ring,
    show p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 *
      kernelOfWeight n ν w p.2 * sphereKernel n r₁ p.1 p.2 =
      ((p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) *
        (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2)) * sphereKernel n r₁ p.1 p.2 by ring]
  exact mul_le_mul_of_nonneg_left (sphereKernel_antitone_left hn (mem_nonnegTripleDomain.mpr
    ⟨hr₁, (mem_radialDomain.mp hs).1.le, (mem_radialDomain.mp ht).1.le,
      Or.inr (Or.inl (mem_radialDomain.mp hs).1.ne')⟩) hle) (mul_nonneg hb1.1 hb2.1)

/-- **Theorem 2, Point 1 (maximum at `r = 0`)**: for `r ≥ 0`, `G_{n, ω}(r) ≤ G_{n, ω}(0)`. -/
theorem deformedGreenRadial_le_zero {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) {r : ℝ} (hr : 0 ≤ r) :
    deformedGreenRadial n (kernelOfWeight n ν w) r ≤
      deformedGreenRadial n (kernelOfWeight n ν w) 0 :=
  antitoneOn_deformedGreenRadial hn hν hw self_mem_Ici hr hr

/-- **Theorem 2, Point 1 (strict positivity for `n ≥ 3`)**: for `n ≥ 3` and `r ≥ 0`,
`0 < G_{n, ω}(r)`. -/
theorem deformedGreenRadial_pos {n : ℕ} (hn : 3 ≤ n) {ν : ℝ} (hν : 0 ≤ ν) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) {r : ℝ} (hr : 0 ≤ r) :
    0 < deformedGreenRadial n (kernelOfWeight n ν w) r := by
  have hn1 : 1 ≤ n := by omega
  have hν_disj : 0 < ν ∨ (n ≠ 2 ∧ ν = 0) := lt_or_eq_of_le hν |>.imp id (fun h ↦ ⟨by omega, h.symm⟩)
  obtain ⟨hw_int, hw_nn, hnorm⟩ := isNormalizedRadialWeight_iff.mp hw
  have hpow_int := integrableOn_pow_mul_kernelOfWeight hn1 hν hw_int hw_nn
  refine lt_of_lt_of_le (fundamentalSolution_pos hn (by linarith : (0 : ℝ) < r + 1)) ?_
  rw [← sphereArea_sq_mul_prod_weight hnorm (fundamentalSolution n (r + 1)),
    deformedGreenRadial_eq_prod_integral hn1 hν_disj hw_int hw_nn hr]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae ((hpow_int.mul_prod hpow_int).mul_const _)
    (integrable_double_kernel hn1 hν_disj hw_int hw_nn hr) ?_) (sq_nonneg _)
  filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, hws, hwt⟩
  obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, _⟩ := mem_radialDomain.mp ht
  have hb1 := pow_mul_kernelOfWeight_bound hn1 hν hs hws
  have hb2 := pow_mul_kernelOfWeight_bound hn1 hν ht hwt
  rw [show p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
      sphereKernel n r p.1 p.2 = ((p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) *
      (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2)) * sphereKernel n r p.1 p.2 by ring]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hb1.1 hb2.1)
  have h1 := sphereKernel_antitone_left hn1
    (mem_nonnegTripleDomain.mpr ⟨hr, hs0.le, ht0.le, Or.inr (Or.inl hs0.ne')⟩)
    (by linarith : r ≤ r + 1)
  rwa [sphereKernel_eq_of_add_lt hn1 hs0.le ht0.le (by linarith)] at h1

/-- **Theorem 2, Point 1 (Eq. (17))**: explicit value at the origin
`G_{n, ω}(0) = I_1[ω] = 2 S_{n - 1}^2 ∫_0^{1/2} s^(n - 1) G_n(s) ω(s) (∫_0^s t^(n - 1) ω(t) dt) ds`.
-/
theorem deformedGreenRadial_zero_eq_greenZeroVal1 {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    deformedGreenRadial n (kernelOfWeight n ν w) 0 =
      greenZeroVal1 n (kernelOfWeight n ν w) := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  set ω := kernelOfWeight n ν w
  set μ := (volume.restrict radialDomain).prod (volume.restrict radialDomain)
  set F : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ (n - 1) * p.2 ^ (n - 1) * ω p.1 * ω p.2 * fundamentalSolution n (max p.1 p.2)
  have hF_ae : (fun p : ℝ × ℝ ↦
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * ω p.1 * ω p.2 * sphereKernel n 0 p.1 p.2) =ᵐ[μ] F := by
    filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, _, _⟩
    have h0 := (mem_radialDomain.mp hs).1
    dsimp only [F]
    rw [sphereKernel_zero_eq_max hn (mem_nonnegPairDomain.mpr
      ⟨h0.le, (mem_radialDomain.mp ht).1.le, Or.inl h0.ne'⟩), max_comm]
  have hF_int : Integrable F μ := (integrable_double_kernel hn hν hw_int hw_nn le_rfl).congr hF_ae
  set A : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}; set B : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hA_meas : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_fst measurable_snd
  have hsplit : ∫ p, F p ∂μ = (∫ p in A, F p ∂μ) + (∫ p in B, F p ∂μ) := by
    have hdisj : Disjoint A B := Set.disjoint_left.mpr fun p (hA : p.2 ≤ p.1) (hB : p.1 < p.2) ↦
      not_lt_of_ge hA hB
    have huniv : A ∪ B = Set.univ := Set.eq_univ_iff_forall.mpr fun p ↦ le_or_gt p.2 p.1
    rw [← setIntegral_union hdisj hB_meas hF_int.integrableOn hF_int.integrableOn,
      huniv, setIntegral_univ]
  have hswap_eq : ∫ p in B, F p ∂μ = ∫ p in A, F p ∂μ := by
    have hdiag_null : μ {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s ↦ ?_)
      change (volume.restrict radialDomain) (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
      rw [show Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {s} from by ext t; simp [eq_comm],
        Measure.restrict_apply (measurableSet_singleton s)]
      exact measure_mono_null inter_subset_left (measure_singleton s)
    rw [← integral_indicator hB_meas, ← (Measure.measurePreserving_swap
      (μ := volume.restrict radialDomain) (ν := volume.restrict radialDomain)).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (B.indicator F)]
    have hae_ind : (fun p : ℝ × ℝ ↦ B.indicator F (Prod.swap p)) =ᵐ[μ] A.indicator F := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hdiag_null] with p hne
      by_cases hlt : p.2 < p.1
      · rw [Set.indicator_of_mem (show Prod.swap p ∈ B from hlt),
          Set.indicator_of_mem (show p ∈ A from hlt.le)]
        dsimp only [F, Prod.swap]; rw [max_comm]; ring
      · have hgt : p.1 < p.2 := lt_of_le_of_ne (not_lt.mp hlt) hne
        rw [Set.indicator_of_notMem (show Prod.swap p ∉ B from hlt),
          Set.indicator_of_notMem (show p ∉ A from not_le_of_gt hgt)]
    rw [integral_congr_ae hae_ind, integral_indicator hA_meas]
  have hA_val : ∫ p in A, F p ∂μ =
      ∫ s in (0 : ℝ)..(1 / 2), s ^ (n - 1) * fundamentalSolution n s * ω s *
        ∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω t := by
    rw [← integral_indicator hA_meas, integral_prod _ (hF_int.indicator hA_meas),
      intervalIntegral_half_eq_radialDomain]
    refine setIntegral_congr_fun measurableSet_radialDomain fun s hs ↦ ?_
    obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs
    have hsec : ∀ t ∈ radialDomain, A.indicator F (s, t) =
        (Iic s).indicator (fun t ↦ (s ^ (n - 1) * fundamentalSolution n s * ω s) *
          (t ^ (n - 1) * ω t)) t := fun t _ ↦ by
      by_cases hle : t ≤ s
      · rw [Set.indicator_of_mem (show (s, t) ∈ A from hle), Set.indicator_of_mem hle]
        dsimp only [F]; rw [max_eq_left hle]; ring
      · rw [Set.indicator_of_notMem (show (s, t) ∉ A from hle), Set.indicator_of_notMem hle]
    rw [setIntegral_congr_fun measurableSet_radialDomain hsec,
      setIntegral_indicator measurableSet_Iic, integral_const_mul,
      show radialDomain ∩ Iic s = Ioc 0 s from by
        ext t; simp only [mem_inter_iff, mem_radialDomain, mem_Iic, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, lt_of_le_of_lt h.2 hs2⟩, h.2⟩⟩,
      intervalIntegral.integral_of_le hs0.le]
  rw [deformedGreenRadial_eq_prod_integral hn hν hw_int hw_nn le_rfl,
    integral_congr_ae hF_ae, hsplit, hswap_eq, hA_val, greenZeroVal1_def]; ring

/-- **Theorem 2, Point 1 (extreme limit `ν → 0⁺` for `n ≠ 2`)**: for `n ≥ 1`, `n ≠ 2`,
`w ∈ L_{1,+}(0, 1/2)`, and `r ≥ 0`,
`G_{n, ω_ν}(r) → G_{n, ω_0}(r)` as `ν → 0⁺`. -/
theorem tendsto_deformedGreenRadial_nu_zero {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≠ 2) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ν : ℝ ↦ deformedGreenRadial n (kernelOfWeight n ν w) r)
      (𝓝[>] 0) (𝓝 (deformedGreenRadial n (kernelOfWeight n 0 w) r)) := by
  obtain ⟨C, _, hC⟩ := prod_weight_mul_abs_G_max_le hn (Or.inr ⟨hn2, rfl⟩) (w := w)
  have htend : Tendsto
      (fun ν : ℝ ↦ (sphereArea n) ^ 2 * ∫ p : ℝ × ℝ,
        p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
          sphereKernel n r p.1 p.2
        ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)))
      (𝓝[>] 0)
      (𝓝 ((sphereArea n) ^ 2 * ∫ p : ℝ × ℝ,
        p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n 0 w p.1 * kernelOfWeight n 0 w p.2 *
          sphereKernel n r p.1 p.2
        ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)))) := by
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ (C + |fundamentalSolution n (r + 1)|) * (w p.1 * w p.2))
      (by filter_upwards [self_mem_nhdsWithin] with ν hν
          exact (integrable_double_kernel hn (Or.inl hν) hw hw_nn hr).aestronglyMeasurable)
      ?_ ((hw.mul_prod hw).const_mul (C + |fundamentalSolution n (r + 1)|)) ?_)
    · filter_upwards [self_mem_nhdsWithin] with ν hν
      have hν0 : 0 ≤ ν := (mem_Ioi.mp hν).le
      filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, hws, hwt⟩
      have hle_zero : ∀ u ∈ radialDomain, 0 ≤ w u →
          u ^ (n - 1) * kernelOfWeight n ν w u ≤ u ^ (n - 1) * kernelOfWeight n 0 w u :=
        fun u hu hwu ↦ by
          rw [pow_mul_kernelOfWeight_eq hn hu, pow_mul_kernelOfWeight_eq hn hu, add_zero]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_ge (mem_radialDomain.mp hu).1
              (by linarith [(mem_radialDomain.mp hu).2]) (by linarith)) hwu
      exact double_kernel_norm_bound hn hν0 hr (abs_nonneg _) le_rfl hs ht hws hwt
        ((mul_le_mul_of_nonneg_right (mul_le_mul (hle_zero p.1 hs hws) (hle_zero p.2 ht hwt)
          (pow_mul_kernelOfWeight_bound hn hν0 ht hwt).1
          (pow_mul_kernelOfWeight_bound hn le_rfl hs hws).1)
          (abs_nonneg _)).trans (hC p.1 hs p.2 ht hws hwt))
    · filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, _, _⟩
      obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, _⟩ := mem_radialDomain.mp ht
      have hc : Continuous (fun ν : ℝ ↦
          p.1 ^ (n - 1) * p.2 ^ (n - 1) *
            (p.1 ^ (-(((n : ℝ) - kroneckerOne n) / 2) + ν) * w p.1) *
            (p.2 ^ (-(((n : ℝ) - kroneckerOne n) / 2) + ν) * w p.2) *
            sphereKernel n r p.1 p.2) :=
        (((continuous_const.mul ((continuous_const.rpow (continuous_const.add continuous_id)
          (fun _ ↦ Or.inl hs0.ne')).mul continuous_const)).mul
          ((continuous_const.rpow (continuous_const.add continuous_id)
            (fun _ ↦ Or.inl ht0.ne')).mul continuous_const)).mul continuous_const)
      simp_rw [show ∀ ν : ℝ, p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 *
          kernelOfWeight n ν w p.2 * sphereKernel n r p.1 p.2 =
        p.1 ^ (n - 1) * p.2 ^ (n - 1) *
          (p.1 ^ (-(((n : ℝ) - kroneckerOne n) / 2) + ν) * w p.1) *
          (p.2 ^ (-(((n : ℝ) - kroneckerOne n) / 2) + ν) * w p.2) *
          sphereKernel n r p.1 p.2 from fun ν ↦ by
        rw [kernelOfWeight_of_mem hs, kernelOfWeight_of_mem ht]]
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [deformedGreenRadial_eq_prod_integral hn (Or.inr ⟨hn2, rfl⟩) hw hw_nn hr]
  exact htend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact (deformedGreenRadial_eq_prod_integral hn (Or.inl hν) hw hw_nn hr).symm)

/-! ### Section 5: Section 1 representation (Eq. (5), Eq. (6)) -/

/-- Outside the unit ball (`r ≥ 1`), the deformed fundamental solution coincides with the
unperturbed fundamental solution `G_n(r)`. -/
theorem deformedGreenRadial_eq_fundamentalSolution_of_one_le {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) {r : ℝ} (hr : 1 ≤ r) :
    deformedGreenRadial n (kernelOfWeight n ν w) r = fundamentalSolution n r := by
  obtain ⟨hw_int, hw_nn, hnorm⟩ := isNormalizedRadialWeight_iff.mp hw
  set μ := (volume.restrict radialDomain).prod (volume.restrict radialDomain)
  rw [deformedGreenRadial_eq_prod_integral hn hν hw_int hw_nn (by linarith)]
  have hcongr : (fun p : ℝ × ℝ ↦
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
        sphereKernel n r p.1 p.2) =ᵐ[μ]
      fun p : ℝ × ℝ ↦
        (p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) * (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2) *
          fundamentalSolution n r := by
    filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, _, _⟩
    obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, _⟩ := mem_radialDomain.mp ht
    rw [sphereKernel_eq_of_add_lt hn hs0.le ht0.le (by linarith)]; ring
  rw [integral_congr_ae hcongr, sphereArea_sq_mul_prod_weight hnorm]

/-- Auxiliary decomposition of `G_{n, ω}` (Eq. (5)):
`G_{n, ω}(x) = f_n(‖x‖²) + (if ‖x‖ ≤ 1 then G_n(1) else G_n(‖x‖))`. -/
theorem deformedGreen_eq_radialDeformAux {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (x : EuclideanSpace ℝ (Fin n)) :
    deformedGreen n (kernelOfWeight n ν w) x =
      radialDeformAux n (kernelOfWeight n ν w) (‖x‖ ^ 2) +
        if ‖x‖ ≤ 1 then fundamentalSolution n 1 else fundamentalSolution n ‖x‖ := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  rw [deformedGreen_eq_radial hn hν hw_int hw_nn x, radialDeformAux_def]
  by_cases hx : ‖x‖ ≤ 1
  · have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hsq).elim, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
      Real.sqrt_sq (norm_nonneg x)]; ring
  · have hgt : 1 < ‖x‖ := not_le.mp hx
    have hsq : ¬ ‖x‖ ^ 2 ≤ 1 := by nlinarith
    rw [ite_eq_right_iff.mpr fun h ↦ (hsq h).elim, ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
      zero_add, deformedGreenRadial_eq_fundamentalSolution_of_one_le hn hν hw hgt.le]

/-- Boundary vanishing (Eq. (6)): `f_n(1) = 0`. -/
theorem radialDeformAux_one {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    radialDeformAux n (kernelOfWeight n ν w) 1 = 0 := by
  rw [radialDeformAux_def, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, Real.sqrt_one,
    deformedGreenRadial_eq_fundamentalSolution_of_one_le hn hν hw le_rfl, sub_self]

/-- Support property (Eq. (6)): `f_n(u) = 0` for all `u > 1`. -/
theorem radialDeformAux_eq_zero_of_one_lt {n : ℕ} {ω : ℝ → ℝ} {u : ℝ} (hu : 1 < u) :
    radialDeformAux n ω u = 0 := by
  rw [radialDeformAux_def]; exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hu h).elim

/-- Continuity of the auxiliary function `f_n` on `[0, ∞)` (Eq. (6)). -/
theorem continuousOn_radialDeformAux {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    ContinuousOn (radialDeformAux n (kernelOfWeight n ν w)) (Ici 0) := by
  have heq : ∀ u ∈ Ici (0 : ℝ), radialDeformAux n (kernelOfWeight n ν w) u =
      deformedGreenRadial n (kernelOfWeight n ν w) (√(min u 1)) - fundamentalSolution n 1 := by
    intro u _; rw [radialDeformAux_def]
    by_cases hu : u ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim, min_eq_left hu]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim, min_eq_right (le_of_not_ge hu), Real.sqrt_one,
        deformedGreenRadial_eq_fundamentalSolution_of_one_le hn hν hw le_rfl, sub_self]
  have hmaps : MapsTo (fun u : ℝ ↦ √(min u 1)) (Ici 0) (Ici 0) := fun _ _ ↦ Real.sqrt_nonneg _
  exact (((continuousOn_deformedGreenRadial hn hν hw).comp
    (Real.continuous_sqrt.comp (continuous_id.min continuous_const)).continuousOn hmaps).sub
    continuousOn_const).congr heq

/-! ### Section 6: Theorem 2, Point 2 (Eq. (18)) -/

private lemma integrable_rpow_one_sub_Ioo {n : ℕ} {a : ℝ} (ha : 0 < a) (hab : a ≤ 1 / 2) :
    IntegrableOn (fun s : ℝ ↦ s ^ (1 - (n : ℝ))) (Ioo a (1 / 2)) volume :=
  (ContinuousOn.intervalIntegrable fun s hs ↦ by
    rw [uIcc_of_le hab] at hs
    exact (continuousAt_id.rpow_const
      (Or.inl (lt_of_lt_of_le ha hs.1).ne')).continuousWithinAt).1.mono_set Ioo_subset_Ioc_self

/-- **Theorem 2, Point 2 (Eq. (18))**: equivalence of the two zero-value functionals
`I_1[ω] = I_2[ω]` for all `n ≥ 1`, normalized `w ∈ L_{1,+}(0, 1/2)`, and `ν > 0`
(or `n ≠ 2` and `ν = 0`). -/
theorem greenZeroVal1_eq_greenZeroVal2 {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    greenZeroVal1 n (kernelOfWeight n ν w) = greenZeroVal2 n (kernelOfWeight n ν w) := by
  obtain ⟨hw_int, hw_nn, hnorm⟩ := isNormalizedRadialWeight_iff.mp hw
  have hν0 : 0 ≤ ν := hnu_nonneg hν
  set ω := kernelOfWeight n ν w
  set μ := (volume.restrict radialDomain).prod (volume.restrict radialDomain)
  set ρ : ℝ → ℝ := fun t ↦ t ^ (n - 1) * ω t
  have hρ_int : IntegrableOn ρ radialDomain volume :=
    integrableOn_pow_mul_kernelOfWeight hn hν0 hw_int hw_nn
  have hρ_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ ρ t := by
    filter_upwards [ae_restrict_mem measurableSet_radialDomain, hw_nn] with t ht hwt
    exact (pow_mul_kernelOfWeight_bound hn hν0 ht hwt).1
  have hF_ae : (fun p : ℝ × ℝ ↦
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * ω p.1 * ω p.2 * sphereKernel n 0 p.1 p.2) =ᵐ[μ]
      fun p : ℝ × ℝ ↦ ρ p.1 * ρ p.2 * fundamentalSolution n (max p.1 p.2) := by
    filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, _, _⟩
    have h0 := (mem_radialDomain.mp hs).1
    dsimp only [ρ]
    rw [sphereKernel_zero_eq_max hn (mem_nonnegPairDomain.mpr
      ⟨h0.le, (mem_radialDomain.mp ht).1.le, Or.inl h0.ne'⟩), max_comm]; ring
  have hGmax_int : Integrable (fun p : ℝ × ℝ ↦
      ρ p.1 * ρ p.2 * fundamentalSolution n (max p.1 p.2)) μ :=
    (integrable_double_kernel hn hν hw_int hw_nn le_rfl).congr hF_ae
  have hconst_int : Integrable (fun p : ℝ × ℝ ↦
      ρ p.1 * ρ p.2 * fundamentalSolution n (1 / 2)) μ := (hρ_int.mul_prod hρ_int).mul_const _
  have hsub_int : Integrable (fun p : ℝ × ℝ ↦
      ρ p.1 * ρ p.2 * (fundamentalSolution n (max p.1 p.2) - fundamentalSolution n (1 / 2))) μ :=
    (hGmax_int.sub hconst_int).congr (Eventually.of_forall fun p ↦ (mul_sub _ _ _).symm)
  have hlhs_sub : greenZeroVal1 n ω - fundamentalSolution n (1 / 2) =
      (sphereArea n) ^ 2 * ∫ p : ℝ × ℝ,
        ρ p.1 * ρ p.2 *
          (fundamentalSolution n (max p.1 p.2) - fundamentalSolution n (1 / 2)) ∂μ := by
    rw [← deformedGreenRadial_zero_eq_greenZeroVal1 hn hν hw,
      deformedGreenRadial_eq_prod_integral hn hν hw_int hw_nn le_rfl, integral_congr_ae hF_ae]
    conv_lhs => arg 2; rw [← sphereArea_sq_mul_prod_weight hnorm (fundamentalSolution n (1 / 2))]
    rw [← mul_sub, ← integral_sub hGmax_int hconst_int]
    exact congrArg _ (integral_congr_ae (Eventually.of_forall fun p : ℝ × ℝ ↦ (mul_sub _ _ _).symm))
  obtain ⟨ρ₀, hρ₀_meas, hρ₀_nn, hρ₀_ae, hρ₀_int⟩ := exists_measurable_nonneg_ae hρ_int hρ_nn
  set H : (ℝ × ℝ) → ℝ → ℝ≥0∞ := fun p s ↦
    if max p.1 p.2 < s then ENNReal.ofReal (ρ₀ p.1 * ρ₀ p.2 * s ^ (1 - (n : ℝ))) else 0
  have hH_meas : Measurable (Function.uncurry H) :=
    Measurable.ite (measurableSet_lt
      ((measurable_fst.comp measurable_fst).max (measurable_snd.comp measurable_fst))
      measurable_snd)
      (ENNReal.measurable_ofReal.comp (((hρ₀_meas.comp (measurable_fst.comp measurable_fst)).mul
        (hρ₀_meas.comp (measurable_snd.comp measurable_fst))).mul (measurable_snd.pow_const _)))
      measurable_const
  have q1 := Measure.quasiMeasurePreserving_fst
    (μ := volume.restrict radialDomain) (ν := volume.restrict radialDomain)
  have q2 := Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict radialDomain) (ν := volume.restrict radialDomain)
  have hsub_nn : ∀ᵐ p : ℝ × ℝ ∂μ,
      0 ≤ ρ p.1 * ρ p.2 *
        (fundamentalSolution n (max p.1 p.2) - fundamentalSolution n (1 / 2)) := by
    filter_upwards [ae_prod_radialDomain hw_nn, q1.ae hρ_nn, q2.ae hρ_nn]
      with p ⟨hu, hv, _, _⟩ hρu hρv
    exact mul_nonneg (mul_nonneg hρu hρv) (sub_nonneg.mpr
      ((strictAntiOn_fundamentalSolution hn).antitoneOn
        (lt_of_lt_of_le (mem_radialDomain.mp hu).1 (le_max_left _ _)) (by norm_num)
        (max_le (mem_radialDomain.mp hu).2.le (mem_radialDomain.mp hv).2.le)))
  have hpt_inner : ∀ᵐ p : ℝ × ℝ ∂μ,
      ENNReal.ofReal (ρ p.1 * ρ p.2 *
          (fundamentalSolution n (max p.1 p.2) - fundamentalSolution n (1 / 2))) =
        ENNReal.ofReal (sphereArea n)⁻¹ * ∫⁻ s in radialDomain, H p s := by
    filter_upwards [ae_prod_radialDomain hw_nn, q1.ae hρ₀_ae, q2.ae hρ₀_ae]
      with p ⟨hu, hv, _, _⟩ h1 h2
    have hm_pos : 0 < max p.1 p.2 := lt_of_lt_of_le (mem_radialDomain.mp hu).1 (le_max_left _ _)
    have hm_le : max p.1 p.2 ≤ 1 / 2 :=
      max_le (mem_radialDomain.mp hu).2.le (mem_radialDomain.mp hv).2.le
    rw [h1, h2, fundamentalSolution_sub_eq_integral hn hm_pos hm_le,
      intervalIntegral.integral_of_le hm_le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      show ρ₀ p.1 * ρ₀ p.2 * ((sphereArea n)⁻¹ *
          ∫ s in Ioo (max p.1 p.2) (1 / 2), s ^ (1 - (n : ℝ))) =
        (sphereArea n)⁻¹ * ((ρ₀ p.1 * ρ₀ p.2) *
          ∫ s in Ioo (max p.1 p.2) (1 / 2), s ^ (1 - (n : ℝ))) by ring,
      ENNReal.ofReal_mul (inv_nonneg.mpr (sphereArea_pos n).le),
      ENNReal.ofReal_mul (mul_nonneg (hρ₀_nn _) (hρ₀_nn _)),
      ofReal_integral_eq_lintegral_ofReal (integrable_rpow_one_sub_Ioo hm_pos hm_le)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact Real.rpow_nonneg (le_trans hm_pos.le hs.1.le) _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hset : Ioo (max p.1 p.2) (1 / 2) = Ioi (max p.1 p.2) ∩ radialDomain := by
      ext s; simp only [mem_Ioo, mem_inter_iff, mem_Ioi, mem_radialDomain]
      exact ⟨fun h ↦ ⟨h.1, lt_trans hm_pos h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [hset, ← Measure.restrict_restrict measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi]
    refine setLIntegral_congr_fun measurableSet_radialDomain fun s _ ↦ ?_
    dsimp only [H]
    by_cases hlt : max p.1 p.2 < s
    · rw [Set.indicator_of_mem (show s ∈ Ioi (max p.1 p.2) from hlt),
        ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
        ENNReal.ofReal_mul (mul_nonneg (hρ₀_nn _) (hρ₀_nn _))]
    · rw [Set.indicator_of_notMem (show s ∉ Ioi (max p.1 p.2) from hlt),
        ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
  set ψ : ℝ → ℝ := fun s ↦ s ^ (1 - (n : ℝ)) * (∫ t in (0 : ℝ)..s, ρ t) ^ 2
  have hswap_inner : ∀ s ∈ radialDomain,
      ∫⁻ p : ℝ × ℝ, H p s ∂μ = ENNReal.ofReal (ψ s) := fun s hs ↦ by
    obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs
    have hH_fac : ∀ p : ℝ × ℝ, H p s = ENNReal.ofReal (s ^ (1 - (n : ℝ))) *
        ((Iio s).indicator (fun u ↦ ENNReal.ofReal (ρ₀ u)) p.1 *
          (Iio s).indicator (fun v ↦ ENNReal.ofReal (ρ₀ v)) p.2) := fun p ↦ by
      dsimp only [H]
      by_cases hlt : max p.1 p.2 < s
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim,
          Set.indicator_of_mem (show p.1 ∈ Iio s from lt_of_le_of_lt (le_max_left _ _) hlt),
          Set.indicator_of_mem (show p.2 ∈ Iio s from lt_of_le_of_lt (le_max_right _ _) hlt),
          ← ENNReal.ofReal_mul (hρ₀_nn p.1), ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
        congr 1; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim]
        rcases not_and_or.mp (max_lt_iff.not.mp hlt) with h1 | h2
        · rw [Set.indicator_of_notMem (show p.1 ∉ Iio s from h1), zero_mul, mul_zero]
        · rw [Set.indicator_of_notMem (show p.2 ∉ Iio s from h2), mul_zero, mul_zero]
    simp_rw [hH_fac]
    have h1D_meas : Measurable ((Iio s).indicator fun u ↦ ENNReal.ofReal (ρ₀ u)) :=
      (ENNReal.measurable_ofReal.comp hρ₀_meas).indicator measurableSet_Iio
    have hsub : Ioo 0 s ⊆ radialDomain := fun _ ht ↦ mem_radialDomain.mpr ⟨ht.1, lt_trans ht.2 hs2⟩
    have hset : Iio s ∩ radialDomain = Ioo 0 s := by
      ext t; simp only [mem_inter_iff, mem_radialDomain, mem_Iio, mem_Ioo]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, lt_trans h.2 hs2⟩⟩
    have h1D : ∫⁻ t in radialDomain, (Iio s).indicator (fun t ↦ ENNReal.ofReal (ρ₀ t)) t =
        ENNReal.ofReal (∫ t in (0 : ℝ)..s, ρ t) := by
      rw [setLIntegral_indicator measurableSet_Iio, hset, intervalIntegral.integral_of_le hs0.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hρ₀_ae),
        ofReal_integral_eq_lintegral_ofReal (hρ₀_int.mono_set hsub) (Eventually.of_forall hρ₀_nn)]
    have hnn_int : 0 ≤ ∫ t in (0 : ℝ)..s, ρ t := by
      rw [intervalIntegral.integral_of_le hs0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hsub hρ_nn)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_mul h1D_meas.aemeasurable h1D_meas.aemeasurable, h1D,
      ← ENNReal.ofReal_mul hnn_int, ← sq,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs0.le _)]
  have hton :
      ENNReal.ofReal (∫ p : ℝ × ℝ,
          ρ p.1 * ρ p.2 * (fundamentalSolution n (max p.1 p.2) - fundamentalSolution n (1 / 2))
          ∂μ) =
        ENNReal.ofReal (sphereArea n)⁻¹ * ∫⁻ s in radialDomain, ENNReal.ofReal (ψ s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsub_int hsub_nn, lintegral_congr_ae hpt_inner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hH_meas.aemeasurable]
    congr 1; exact setLIntegral_congr_fun measurableSet_radialDomain hswap_inner
  have hψ_nn : ∀ s ∈ radialDomain, 0 ≤ ψ s := fun s hs ↦
    mul_nonneg (Real.rpow_nonneg (mem_radialDomain.mp hs).1.le _) (sq_nonneg _)
  have hψ_int : IntegrableOn ψ radialDomain volume := by
    have hint_Icc : IntervalIntegrable ρ volume 0 (1 / 2) := by
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num), ← radialDomain_eq_Ioo]
    have hcont_int : ContinuousOn (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, ρ t) radialDomain :=
      (intervalIntegral.continuousOn_primitive_interval' hint_Icc left_mem_uIcc).mono
        fun s hs ↦ (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm ▸
          ⟨(mem_radialDomain.mp hs).1.le, (mem_radialDomain.mp hs).2.le⟩
    have hcont_pow : ContinuousOn (fun s : ℝ ↦ s ^ (1 - (n : ℝ))) radialDomain := fun s hs ↦
      (continuousAt_id.rpow_const (Or.inl (mem_radialDomain.mp hs).1.ne')).continuousWithinAt
    refine ⟨(hcont_pow.mul (hcont_int.pow 2)).aestronglyMeasurable measurableSet_radialDomain, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_radialDomain] with s hs
      exact Real.eNorm_eq_ofReal (hψ_nn s hs))]
    have hlt : ENNReal.ofReal (sphereArea n)⁻¹ *
        ∫⁻ s in radialDomain, ENNReal.ofReal (ψ s) < ⊤ := hton ▸ ENNReal.ofReal_lt_top
    have hne0 : ENNReal.ofReal (sphereArea n)⁻¹ ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (sphereArea_pos n))
    exact (ENNReal.mul_lt_top_iff.mp hlt).elim (fun h ↦ h.2)
      (fun h ↦ h.elim (fun h0 ↦ (hne0 h0).elim) (fun h0 ↦ by simp [h0]))
  have hofReal :
      ENNReal.ofReal (∫ p : ℝ × ℝ,
          ρ p.1 * ρ p.2 * (fundamentalSolution n (max p.1 p.2) - fundamentalSolution n (1 / 2))
          ∂μ) =
        ENNReal.ofReal ((sphereArea n)⁻¹ * ∫ s in radialDomain, ψ s) := by
    rw [hton, ← ofReal_integral_eq_lintegral_ofReal hψ_int (by
      filter_upwards [ae_restrict_mem measurableSet_radialDomain] with s hs; exact hψ_nn s hs),
      ENNReal.ofReal_mul (inv_nonneg.mpr (sphereArea_pos n).le)]
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hsub_nn)
    (mul_nonneg (inv_nonneg.mpr (sphereArea_pos n).le)
      (setIntegral_nonneg measurableSet_radialDomain hψ_nn))).mp hofReal
  have hS : (sphereArea n) ^ 2 * ((sphereArea n)⁻¹ * ∫ s in radialDomain, ψ s) =
      sphereArea n * ∫ s in radialDomain, ψ s := by field_simp [sphereArea_ne_zero n]
  rw [greenZeroVal2_def, intervalIntegral_half_eq_radialDomain]
  have hres : greenZeroVal1 n ω - fundamentalSolution n (1 / 2) =
      sphereArea n * ∫ s in radialDomain, ψ s := by rw [hlhs_sub, hreal, hS]
  linarith

/-- **Theorem 2, Point 2 (Eq. (18))**: `G_{n, ω}(0) = I_2[ω]` for `n ≥ 1`, normalized
`w ∈ L_{1,+}(0, 1/2)`, and `ν > 0` (or `n ≠ 2` and `ν = 0`). -/
theorem deformedGreenRadial_zero_eq_greenZeroVal2 {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    deformedGreenRadial n (kernelOfWeight n ν w) 0 =
      greenZeroVal2 n (kernelOfWeight n ν w) := by
  rw [deformedGreenRadial_zero_eq_greenZeroVal1 hn hν hw,
    greenZeroVal1_eq_greenZeroVal2 hn hν hw]

/-- Universal lower bound at the origin: `G_n(1/2) ≤ G_{n, ω}(0)` for all normalized radial
kernels `ω` (`n ≥ 1`, `ν > 0` or `n ≠ 2 ∧ ν = 0`). -/
theorem fundamentalSolution_half_le_deformedGreenRadial_zero {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    fundamentalSolution n (1 / 2) ≤ deformedGreenRadial n (kernelOfWeight n ν w) 0 := by
  rw [deformedGreenRadial_zero_eq_greenZeroVal2 hn hν hw, greenZeroVal2_def,
    intervalIntegral_half_eq_radialDomain]
  have hnn : 0 ≤ sphereArea n * ∫ s in radialDomain,
      s ^ (1 - (n : ℝ)) * (∫ t in (0 : ℝ)..s, t ^ (n - 1) * kernelOfWeight n ν w t) ^ 2 :=
    mul_nonneg (sphereArea_pos n).le (setIntegral_nonneg measurableSet_radialDomain fun s hs ↦
      mul_nonneg (Real.rpow_nonneg (mem_radialDomain.mp hs).1.le _) (sq_nonneg _))
  linarith

end Papers.arxiv_2603_28235
