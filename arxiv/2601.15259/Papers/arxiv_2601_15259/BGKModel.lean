module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.PhaseSpace

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Density-Dependent BGK Equation, Plane-Wave Synthesis, and Chapman--Enskog Scaling

Macroscopic mass densities, the physical-space and spatial-frequency linear density-dependent BGK
equations, plane-wave synthesis from single-mode solutions, critical wave number, dissipation
rates, plane-wave initial data with phase-space $L^2$ and spatial gradient norms, and
first-order Chapman--Enskog diffusive decay for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.velMassDensity`, `Papers.arxiv_2601_15259.realVelMassDensity`,
  `Papers.arxiv_2601_15259.spatialMassDensity`: velocity and phase-space mass densities.
* `Papers.arxiv_2601_15259.IsLinearBGKSolution`,
  `Papers.arxiv_2601_15259.IsBGKModeSolution`,
  `Papers.arxiv_2601_15259.planeWaveSynthesis`: physical and frequency BGK equations, Euclidean
  transport chain rule `hasDerivAt_torusTranslate_lift`, real plane-wave synthesis, and
  unconditional mode recovery `spatialFourierCoeff_planeWaveSynthesis_self`.
* `Papers.arxiv_2601_15259.criticalWaveNumber`, `Papers.arxiv_2601_15259.dissipationRate`,
  `Papers.arxiv_2601_15259.realDissipationRate`: critical wave number
  $k_c = \tau^{-1}\sqrt{\pi/2}$ and macroscopic density dissipation rates.
* `Papers.arxiv_2601_15259.planeWaveInitial`, `Papers.arxiv_2601_15259.spatialGrad`,
  `Papers.arxiv_2601_15259.maxwellianWeightedPhaseMeasure`,
  `Papers.arxiv_2601_15259.chapmanEnskogHeatMode`: plane-wave initial data and $L^2$/gradient
  norms, Chapman--Enskog heat mode, and discrepancy counterexample `fourierHeatRate_ne_dissipation`.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 3.1, Section 3.2
  (`\label{CEseries}`, eq. 215--223), Section 3.3 (`\label{mainthm}`,
  Remark 3.6, eqs. 275--280), Section 4.1, and Section 4.2.

## Formalization Notes

* **Phase-space $L^2$ normalization (`arXiv:2601.15259v1`, Section 3.3, lines 273--281)**:
  Under the unweighted inner product $\int_{\mathbb{T}^d \times \mathbb{R}^d} f g^*\,dx\,dv$ of
  Section 2.1, $\|f_0\|_{x,v} = \sqrt{2}\,\pi^{d/4}\,A$ and $\|\nabla_x f_0\|_{x,v} =
  \sqrt{2}\,\pi^{d/4}\,A\,|k_0|$ for $k_0 \neq 0$, $A \ge 0$; the dimension-free values
  $\sqrt{2}\,A$ and $\sqrt{2}\,A\,|k_0|$ hold for $(2\pi)^{-d} \phi(v)^{-1}\,dx\,dv$ ($k_0 \neq 0$).
* **Fourier heat-equation exponent typo (`arXiv:2601.15259v1`, line 219)**: writes $-\tau |k|$ for
  $-\tau |k|^2$ (line 223 gives $\Delta[\hat{\rho}^{(1)}](k, \tau) = \tau |k|^2$).
-/

public section

noncomputable section

open Complex Filter Function InnerProductSpace MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2601_15259

local instance instFactTwoPiPosBGK : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

local notation:max "VelSpace " d:max => EuclideanSpace ℝ (Fin d)
local notation:max "PhaseSpace " d:max => PeriodicTorus d × EuclideanSpace ℝ (Fin d)

private lemma two_pi_rpow_neg_mul_pow_bgk (d : ℕ) :
    (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_add Real.two_pi_pos, neg_add_cancel, Real.rpow_zero]

/-! ### 1. Macroscopic Mass Densities and Linear BGK Equations -/

/-- Complex macroscopic velocity mass density $\rho[g] = \int_{\mathbb{R}^d} g(v)\,dv$. -/
def velMassDensity {d : ℕ} (g : VelSpace d → ℂ) : ℂ := ∫ v, g v
theorem velMassDensity_def {d : ℕ} (g : VelSpace d → ℂ) : velMassDensity g = ∫ v, g v := (rfl)
@[simp, grind =] theorem velMassDensity_zero {d : ℕ} :
    velMassDensity (0 : VelSpace d → ℂ) = 0 := by simp [velMassDensity_def]
/-- Scalar homogeneity of `velMassDensity`. -/
theorem velMassDensity_const_mul {d : ℕ} (c : ℂ) (g : VelSpace d → ℂ) :
    velMassDensity (fun v ↦ c * g v) = c * velMassDensity g := integral_const_mul c g
@[grind =] theorem velMassDensity_standardMaxwellian {d : ℕ} :
    velMassDensity (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ)) = 1 := by
  change (∫ v, Complex.ofRealCLM (standardMaxwellian d v)) = 1
  rw [Complex.ofRealCLM.integral_comp_comm (integrable_standardMaxwellian d),
    Complex.ofRealCLM_apply, integral_standardMaxwellian, Complex.ofReal_one]

/-- Real macroscopic velocity mass density $\rho[g] = \int_{\mathbb{R}^d} g(v)\,dv$. -/
def realVelMassDensity {d : ℕ} (g : VelSpace d → ℝ) : ℝ := ∫ v, g v
theorem realVelMassDensity_def {d : ℕ} (g : VelSpace d → ℝ) :
    realVelMassDensity g = ∫ v, g v := (rfl)
@[simp, grind =] theorem realVelMassDensity_standardMaxwellian {d : ℕ} :
    realVelMassDensity (standardMaxwellian d) = 1 := integral_standardMaxwellian d
/-- Complex coercion compatibility between `realVelMassDensity` and `velMassDensity`. -/
theorem ofReal_realVelMassDensity {d : ℕ} (g : VelSpace d → ℝ) :
    (realVelMassDensity g : ℂ) = velMassDensity (fun v ↦ (g v : ℂ)) := by
  rw [realVelMassDensity_def, velMassDensity_def]
  by_cases hg : Integrable g
  · exact (Complex.ofRealCLM.integral_comp_comm hg).symm
  · have hgc : ¬ Integrable (fun v ↦ (g v : ℂ)) := fun hc ↦
      hg ((Complex.reCLM.integrable_comp hc).congr (Eventually.of_forall fun _ ↦ rfl))
    rw [integral_undef hg, integral_undef hgc, Complex.ofReal_zero]

/-- Macroscopic spatial mass density $\rho[f](x) = \int_{\mathbb{R}^d} f(x, v)\,dv$. -/
def spatialMassDensity {d : ℕ} (f : PhaseSpace d → ℝ) (x : PeriodicTorus d) : ℝ := ∫ v, f (x, v)
theorem spatialMassDensity_def {d : ℕ} (f : PhaseSpace d → ℝ) :
    spatialMassDensity f = fun x ↦ ∫ v, f (x, v) := (rfl)
theorem spatialMassDensity_apply {d : ℕ} (f : PhaseSpace d → ℝ) (x : PeriodicTorus d) :
    spatialMassDensity f x = ∫ v, f (x, v) := (rfl)

/-- Physical-space linear density-dependent BGK equation on $[0, \infty) \times \mathbb{T}^d \times
\mathbb{R}^d$ along free-streaming characteristics $s \mapsto f(t + s, x + s v, v)$:
$\partial_t f + v \cdot \nabla_x f = -\tau^{-1}(f - \rho[f]\phi(v))$. -/
def IsLinearBGKSolution {d : ℕ} (τ : ℝ) (f : ℝ → PhaseSpace d → ℝ) : Prop :=
  0 < τ ∧ (∀ t ≥ 0, ∀ x, MeasureTheory.Integrable (fun v ↦ f t (x, v))) ∧
    (∀ t ≥ 0, ∀ x v,
      HasDerivWithinAt (fun s : ℝ ↦ f (t + s) (torusTranslate x (s • v), v))
        (-τ⁻¹ * (f t (x, v) - spatialMassDensity (f t) x * standardMaxwellian d v))
        (Set.Ici (-t)) 0)
theorem isLinearBGKSolution_def {d : ℕ} (τ : ℝ) (f : ℝ → PhaseSpace d → ℝ) :
    IsLinearBGKSolution τ f = (0 < τ ∧
      (∀ t ≥ 0, ∀ x, MeasureTheory.Integrable (fun v ↦ f t (x, v))) ∧
      (∀ t ≥ 0, ∀ x v, HasDerivWithinAt (fun s : ℝ ↦ f (t + s) (torusTranslate x (s • v), v))
        (-τ⁻¹ * (f t (x, v) - spatialMassDensity (f t) x * standardMaxwellian d v))
        (Set.Ici (-t)) 0)) :=
  (rfl)
@[simp, grind =] theorem isLinearBGKSolution_iff {d : ℕ} (τ : ℝ) (f : ℝ → PhaseSpace d → ℝ) :
    IsLinearBGKSolution τ f ↔ 0 < τ ∧
      (∀ t ≥ 0, ∀ x, MeasureTheory.Integrable (fun v ↦ f t (x, v))) ∧
      (∀ t ≥ 0, ∀ x v, HasDerivWithinAt (fun s : ℝ ↦ f (t + s) (torusTranslate x (s • v), v))
        (-τ⁻¹ * (f t (x, v) - spatialMassDensity (f t) x * standardMaxwellian d v))
        (Set.Ici (-t)) 0) :=
  (Iff.rfl)
/-- Positivity of $\tau$ for any `IsLinearBGKSolution`. -/
theorem IsLinearBGKSolution.tau_pos {d : ℕ} {τ : ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsLinearBGKSolution τ f) : 0 < τ := hf.1
/-- Velocity integrability at every time $t \ge 0$ and position $x$ for `IsLinearBGKSolution`. -/
theorem IsLinearBGKSolution.integrable {d : ℕ} {τ : ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsLinearBGKSolution τ f) {t : ℝ} (ht : 0 ≤ t) (x : PeriodicTorus d) :
    MeasureTheory.Integrable (fun v ↦ f t (x, v)) := hf.2.1 t ht x
/-- Directional characteristic derivative for `IsLinearBGKSolution`. -/
theorem IsLinearBGKSolution.hasDerivWithinAt {d : ℕ} {τ : ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsLinearBGKSolution τ f) {t : ℝ} (ht : 0 ≤ t) (x : PeriodicTorus d) (v : VelSpace d) :
    HasDerivWithinAt (fun s : ℝ ↦ f (t + s) (torusTranslate x (s • v), v))
      (-τ⁻¹ * (f t (x, v) - spatialMassDensity (f t) x * standardMaxwellian d v))
      (Set.Ici (-t)) 0 :=
  hf.2.2 t ht x v
/-- At strictly positive times $t > 0$, `IsLinearBGKSolution` yields a two-sided `HasDerivAt`. -/
theorem IsLinearBGKSolution.hasDerivAt_of_pos {d : ℕ} {τ : ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsLinearBGKSolution τ f) {t : ℝ} (ht : 0 < t) (x : PeriodicTorus d) (v : VelSpace d) :
    HasDerivAt (fun s : ℝ ↦ f (t + s) (torusTranslate x (s • v), v))
      (-τ⁻¹ * (f t (x, v) - spatialMassDensity (f t) x * standardMaxwellian d v)) 0 :=
  (hf.hasDerivWithinAt ht.le x v).hasDerivAt (Ici_mem_nhds (neg_lt_zero.mpr ht))

/-- **Euclidean coordinate chain-rule bridge**: when the spatial lift
$F(t, y) = f(t, y \bmod 2\pi, v)$ is Fréchet differentiable at $(t, y)$, the characteristic
transport derivative at $0$ is $\partial_t F(t, y) + \sum_{j=1}^d v_j \partial_{y_j} F(t, y)$. -/
theorem hasDerivAt_torusTranslate_lift {d : ℕ} (f : ℝ → PhaseSpace d → ℝ)
    (t : ℝ) (y : Fin d → ℝ) (v : VelSpace d)
    (hF : DifferentiableAt ℝ
      (fun q : ℝ × (Fin d → ℝ) ↦ f q.1 (fun j ↦ (q.2 j : AddCircle (2 * Real.pi)), v)) (t, y)) :
    HasDerivAt
      (fun s : ℝ ↦ f (t + s) (torusTranslate (fun j ↦ (y j : AddCircle (2 * Real.pi))) (s • v), v))
      (deriv (fun τ' : ℝ ↦ f τ' (fun j ↦ (y j : AddCircle (2 * Real.pi)), v)) t +
        ∑ j : Fin d, v.ofLp j *
          deriv (fun ξ : ℝ ↦
            f t (fun i ↦ (Function.update y j ξ i : AddCircle (2 * Real.pi)), v)) (y j))
      0 := by
  let F : ℝ × (Fin d → ℝ) → ℝ := fun q ↦ f q.1 (fun j ↦ (q.2 j : AddCircle (2 * Real.pi)), v)
  have h1 : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_add t
  have h2 : HasDerivAt (fun s : ℝ ↦ y + s • v.ofLp) v.ofLp 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v.ofLp).const_add y
  have hF0 : HasFDerivAt F (fderiv ℝ F (t, y)) (t + (0 : ℝ), y + (0 : ℝ) • v.ofLp) := by
    simpa using hF.hasFDerivAt
  have hcomp : HasDerivAt (F ∘ fun s : ℝ ↦ (t + s, y + s • v.ofLp))
      ((fderiv ℝ F (t, y)) (1, v.ofLp)) 0 := hF0.comp_hasDerivAt 0 (h1.prodMk h2)
  have hdt : deriv (fun τ' : ℝ ↦ F (τ', y)) t = (fderiv ℝ F (t, y)) (1, 0) := by
    have hFt : HasDerivAt (F ∘ fun τ' : ℝ ↦ (τ', y)) ((fderiv ℝ F (t, y)) (1, 0)) t :=
      hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
    exact hFt.deriv
  have hdy : ∀ j : Fin d, deriv (fun ξ : ℝ ↦ F (t, Function.update y j ξ)) (y j) =
        (fderiv ℝ F (t, y)) (0, Pi.single j 1) := fun j ↦ by
    have hy_eq : ∀ ξ : ℝ, Function.update y j ξ = y + (ξ - y j) • Pi.single j (1 : ℝ) := fun ξ ↦ by
      ext i; by_cases hij : i = j <;> simp [hij]
    have hsub : HasDerivAt (fun ξ : ℝ ↦ ξ - y j) 1 (y j) := by
      simpa using (hasDerivAt_id' (y j)).sub_const (y j)
    have hsmul : HasDerivAt (fun ξ : ℝ ↦ y + (ξ - y j) • Pi.single j (1 : ℝ))
        (Pi.single j 1) (y j) := by
      simpa using (hsub.smul_const (Pi.single j (1 : ℝ))).const_add y
    have hy_path : HasDerivAt (fun ξ : ℝ ↦ (t, Function.update y j ξ))
        (0, Pi.single j 1) (y j) := by
      simp_rw [hy_eq]; exact (hasDerivAt_const (y j) t).prodMk hsmul
    have hFy : HasFDerivAt F (fderiv ℝ F (t, y)) (t, Function.update y j (y j)) := by
      simpa using hF.hasFDerivAt
    exact (hFy.comp_hasDerivAt (y j) hy_path).deriv
  have hdecomp : ((1 : ℝ), v.ofLp) =
      ((1 : ℝ), (0 : Fin d → ℝ)) + ∑ j : Fin d, v.ofLp j • ((0 : ℝ), Pi.single j (1 : ℝ)) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j ↦ ?_)
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hval : (fderiv ℝ F (t, y)) (1, v.ofLp) = deriv (fun τ' : ℝ ↦ F (τ', y)) t +
        ∑ j : Fin d, v.ofLp j * deriv (fun ξ : ℝ ↦ F (t, Function.update y j ξ)) (y j) := by
    rw [hdecomp, map_add, map_sum, hdt]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, hdy j]
  rw [← hval]
  exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [F, torusTranslate_coe])

/-- Pointwise classical transport PDE satisfied by any differentiable lift of an
`IsLinearBGKSolution` on $t \ge 0$. -/
theorem IsLinearBGKSolution.transport_pde_coe {d : ℕ} {τ : ℝ} {f : ℝ → PhaseSpace d → ℝ}
    (hf : IsLinearBGKSolution τ f) {t : ℝ} (ht : 0 ≤ t) (y : Fin d → ℝ) (v : VelSpace d)
    (hF : DifferentiableAt ℝ
      (fun q : ℝ × (Fin d → ℝ) ↦ f q.1 (fun j ↦ (q.2 j : AddCircle (2 * Real.pi)), v)) (t, y)) :
    deriv (fun τ' : ℝ ↦ f τ' (fun j ↦ (y j : AddCircle (2 * Real.pi)), v)) t +
        ∑ j : Fin d, v.ofLp j *
          deriv (fun ξ : ℝ ↦
            f t (fun i ↦ (Function.update y j ξ i : AddCircle (2 * Real.pi)), v)) (y j) =
      -τ⁻¹ * (f t (fun j ↦ (y j : AddCircle (2 * Real.pi)), v) -
        spatialMassDensity (f t) (fun j ↦ (y j : AddCircle (2 * Real.pi))) *
          standardMaxwellian d v) := by
  have h1 := (hasDerivAt_torusTranslate_lift f t y v hF).hasDerivWithinAt (s := Set.Ici (-t))
  have h2 := hf.hasDerivWithinAt ht (fun j ↦ (y j : AddCircle (2 * Real.pi))) v
  exact (uniqueDiffOn_Ici (-t) 0 (Set.mem_Ici.mpr (neg_nonpos.mpr ht))).eq_deriv _ h1 h2

/-- Spatial-frequency linear BGK mode equation on $[0, \infty) \times \mathbb{R}^d$:
$\partial_t \hat{f}_k(t, v) = -\mathrm{i}\langle k, v\rangle \hat{f}_k(t, v) -
\tau^{-1}(\hat{f}_k(t, v) - \rho[\hat{f}_k(t)]\phi(v))$. -/
def IsBGKModeSolution {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) (fHat : ℝ → VelSpace d → ℂ) : Prop :=
  0 < τ ∧ (∀ t ≥ 0, MeasureTheory.Integrable (fHat t)) ∧
    (∀ t ≥ 0, ∀ v, HasDerivWithinAt (fun s : ℝ ↦ fHat s v)
      (-Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * fHat t v -
        (τ : ℂ)⁻¹ * (fHat t v - velMassDensity (fHat t) * (standardMaxwellian d v : ℂ)))
      (Set.Ici 0) t)
theorem isBGKModeSolution_def {d : ℕ} (τ : ℝ) (k : Fin d → ℤ) (fHat : ℝ → VelSpace d → ℂ) :
    IsBGKModeSolution τ k fHat = (0 < τ ∧ (∀ t ≥ 0, MeasureTheory.Integrable (fHat t)) ∧
      (∀ t ≥ 0, ∀ v, HasDerivWithinAt (fun s : ℝ ↦ fHat s v)
        (-Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * fHat t v -
          (τ : ℂ)⁻¹ * (fHat t v - velMassDensity (fHat t) * (standardMaxwellian d v : ℂ)))
        (Set.Ici 0) t)) := (rfl)
@[simp, grind =] theorem isBGKModeSolution_iff {d : ℕ} (τ : ℝ) (k : Fin d → ℤ)
    (fHat : ℝ → VelSpace d → ℂ) :
    IsBGKModeSolution τ k fHat ↔ 0 < τ ∧ (∀ t ≥ 0, MeasureTheory.Integrable (fHat t)) ∧
      (∀ t ≥ 0, ∀ v, HasDerivWithinAt (fun s : ℝ ↦ fHat s v)
        (-Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * fHat t v -
          (τ : ℂ)⁻¹ * (fHat t v - velMassDensity (fHat t) * (standardMaxwellian d v : ℂ)))
        (Set.Ici 0) t) := (Iff.rfl)
/-- Positivity of $\tau$ for any `IsBGKModeSolution`. -/
theorem IsBGKModeSolution.tau_pos {d : ℕ} {τ : ℝ} {k : Fin d → ℤ} {fHat : ℝ → VelSpace d → ℂ}
    (hf : IsBGKModeSolution τ k fHat) : 0 < τ := hf.1
/-- Velocity integrability at every time $t \ge 0$ for `IsBGKModeSolution`. -/
theorem IsBGKModeSolution.integrable {d : ℕ} {τ : ℝ} {k : Fin d → ℤ} {fHat : ℝ → VelSpace d → ℂ}
    (hf : IsBGKModeSolution τ k fHat) {t : ℝ} (ht : 0 ≤ t) : MeasureTheory.Integrable (fHat t) :=
  hf.2.1 t ht
/-- Forward-in-time derivative for `IsBGKModeSolution`. -/
theorem IsBGKModeSolution.hasDerivWithinAt {d : ℕ} {τ : ℝ} {k : Fin d → ℤ}
    {fHat : ℝ → VelSpace d → ℂ} (hf : IsBGKModeSolution τ k fHat) {t : ℝ} (ht : 0 ≤ t)
    (v : VelSpace d) :
    HasDerivWithinAt (fun s : ℝ ↦ fHat s v)
      (-Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * fHat t v -
        (τ : ℂ)⁻¹ * (fHat t v - velMassDensity (fHat t) * (standardMaxwellian d v : ℂ)))
      (Set.Ici 0) t :=
  hf.2.2 t ht v
/-- At strictly positive times $t > 0$, `IsBGKModeSolution` yields a two-sided `HasDerivAt`. -/
theorem IsBGKModeSolution.hasDerivAt_of_pos {d : ℕ} {τ : ℝ} {k : Fin d → ℤ}
    {fHat : ℝ → VelSpace d → ℂ} (hf : IsBGKModeSolution τ k fHat) {t : ℝ} (ht : 0 < t)
    (v : VelSpace d) :
    HasDerivAt (fun s : ℝ ↦ fHat s v)
      (-Complex.I * (⟪intModeToEuclid k, v⟫_ℝ : ℂ) * fHat t v -
        (τ : ℂ)⁻¹ * (fHat t v - velMassDensity (fHat t) * (standardMaxwellian d v : ℂ))) t :=
  (hf.hasDerivWithinAt ht.le v).hasDerivAt (Ici_mem_nhds ht)

/-- Real plane-wave physical-space field $f(t, x, v) = 2\,\mathrm{Re}(\hat{f}(t, v) e^{\mathrm{i}
k_0 \cdot x})$ synthesized from a single complex spatial-frequency mode $\hat{f}$. -/
def planeWaveSynthesis {d : ℕ} (k₀ : Fin d → ℤ) (fHat : ℝ → VelSpace d → ℂ) (t : ℝ)
    (p : PhaseSpace d) : ℝ := 2 * (fHat t p.2 * torusFourierChar k₀ p.1).re
theorem planeWaveSynthesis_def {d : ℕ} (k₀ : Fin d → ℤ) (fHat : ℝ → VelSpace d → ℂ) (t : ℝ) :
    planeWaveSynthesis k₀ fHat t = fun p ↦ 2 * (fHat t p.2 * torusFourierChar k₀ p.1).re := (rfl)
theorem planeWaveSynthesis_apply {d : ℕ} (k₀ : Fin d → ℤ) (fHat : ℝ → VelSpace d → ℂ) (t : ℝ)
    (p : PhaseSpace d) :
    planeWaveSynthesis k₀ fHat t p = 2 * (fHat t p.2 * torusFourierChar k₀ p.1).re := (rfl)

/-- Spatial mass density of a synthesized real plane wave. -/
theorem spatialMassDensity_planeWaveSynthesis {d : ℕ} (k₀ : Fin d → ℤ)
    {fHat : ℝ → VelSpace d → ℂ} {t : ℝ} (hf : Integrable (fHat t)) (x : PeriodicTorus d) :
    spatialMassDensity (planeWaveSynthesis k₀ fHat t) x =
      2 * (velMassDensity (fHat t) * torusFourierChar k₀ x).re := by
  rw [spatialMassDensity_apply]; simp_rw [planeWaveSynthesis_apply, integral_const_mul]; congr 1
  simpa [Complex.reCLM_apply, integral_mul_const, velMassDensity_def] using
    Complex.reCLM.integral_comp_comm (hf.mul_const (torusFourierChar k₀ x))

private lemma hasDerivAt_cexp_mul_ofReal_zero (ω : ℂ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ))) ω 0 := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * (s : ℂ)) ω 0 := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ω
  simpa [mul_zero, Complex.exp_zero, one_mul] using hlin.cexp

/-- **Mode-to-physical plane-wave synthesis**: every complex mode solution `IsBGKModeSolution τ k₀
fHat` synthesizes a genuine physical-space solution `IsLinearBGKSolution τ (planeWaveSynthesis k₀
fHat)` on $[0, \infty) \times \mathbb{T}^d \times \mathbb{R}^d$. -/
theorem IsBGKModeSolution.isLinearBGKSolution_planeWaveSynthesis {d : ℕ} {τ : ℝ}
    {k₀ : Fin d → ℤ} {fHat : ℝ → VelSpace d → ℂ} (hf : IsBGKModeSolution τ k₀ fHat) :
    IsLinearBGKSolution τ (planeWaveSynthesis k₀ fHat) := by
  refine ⟨hf.tau_pos, fun t ht x ↦ ?_, fun t ht x v ↦ ?_⟩
  · simp_rw [planeWaveSynthesis_apply]
    exact (Complex.reCLM.integrable_comp
      ((hf.integrable ht).mul_const (torusFourierChar k₀ x))).const_mul 2
  · have hshift_deriv : HasDerivWithinAt (fun s : ℝ ↦ t + s) 1 (Set.Ici (-t)) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add t).hasDerivWithinAt
    have hshift_maps : Set.MapsTo (fun s : ℝ ↦ t + s) (Set.Ici (-t)) (Set.Ici 0) :=
      fun s hs ↦ Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hs])
    let D : ℂ := -Complex.I * (⟪intModeToEuclid k₀, v⟫_ℝ : ℂ) * fHat t v -
      (τ : ℂ)⁻¹ * (fHat t v - velMassDensity (fHat t) * (standardMaxwellian d v : ℂ))
    have ht0 : HasDerivWithinAt (fun s : ℝ ↦ fHat s v) D (Set.Ici 0) ((fun s : ℝ ↦ t + s) 0) := by
      dsimp only; rw [add_zero]; exact hf.hasDerivWithinAt ht v
    have hf_s : HasDerivWithinAt (fun s : ℝ ↦ fHat (t + s) v) D (Set.Ici (-t)) 0 := by
      simpa [Function.comp_def] using ht0.scomp (0 : ℝ) hshift_deriv hshift_maps
    let ω : ℂ := Complex.I * (⟪intModeToEuclid k₀, v⟫_ℝ : ℂ)
    have hprod : HasDerivWithinAt
        (fun s : ℝ ↦ torusFourierChar k₀ x * (fHat (t + s) v * Complex.exp (ω * (s : ℂ))))
        (torusFourierChar k₀ x *
          (-(τ : ℂ)⁻¹ * (fHat t v - velMassDensity (fHat t) * (standardMaxwellian d v : ℂ))))
        (Set.Ici (-t)) 0 := by
      convert (hf_s.mul (hasDerivAt_cexp_mul_ofReal_zero ω).hasDerivWithinAt).const_mul
        (torusFourierChar k₀ x) using 1
      simp only [D, ω, add_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring
    have hre_deriv := ((2 : ℝ) • Complex.reCLM).hasFDerivAt.comp_hasDerivWithinAt 0 hprod
    have hfun_eq : (fun s : ℝ ↦ planeWaveSynthesis k₀ fHat (t + s) (torusTranslate x (s • v), v)) =
        fun s : ℝ ↦ 2 * (torusFourierChar k₀ x *
          (fHat (t + s) v * Complex.exp (ω * (s : ℂ)))).re := by
      ext s; simp only [planeWaveSynthesis_apply, torusFourierChar_torusTranslate,
        real_inner_smul_right, Complex.ofReal_mul, ω]; congr 2; ring_nf
    have hrhs_eq :
        ((2 : ℝ) • Complex.reCLM) (torusFourierChar k₀ x *
            (-(τ : ℂ)⁻¹ * (fHat t v - velMassDensity (fHat t) * (standardMaxwellian d v : ℂ)))) =
          -τ⁻¹ * (planeWaveSynthesis k₀ fHat t (x, v) -
            spatialMassDensity (planeWaveSynthesis k₀ fHat t) x * standardMaxwellian d v) := by
      rw [planeWaveSynthesis_apply, spatialMassDensity_planeWaveSynthesis k₀ (hf.integrable ht) x]
      set c : ℂ := torusFourierChar k₀ x; set a : ℂ := fHat t v
      set r : ℂ := velMassDensity (fHat t)
      have hrew : c * (-(τ : ℂ)⁻¹ * (a - r * (standardMaxwellian d v : ℂ))) =
          ((-τ⁻¹ : ℝ) : ℂ) * (a * c - ((standardMaxwellian d v : ℝ) : ℂ) * (r * c)) := by
        push_cast; ring
      simp only [smul_apply, Complex.reCLM_apply, smul_eq_mul, hrew,
        Complex.re_ofReal_mul, Complex.sub_re]; ring
    rw [hfun_eq, ← hrhs_eq]; exact hre_deriv

/-- Spatial Fourier coefficients of $2\,\mathrm{Re}(g(v) e^{\mathrm{i} k_0 \cdot x})$ at every mode
$m \in \mathbb{Z}^d$. -/
theorem spatialFourierCoeff_two_re_mul_torusFourierChar {d : ℕ} (k₀ m : Fin d → ℤ)
    (g : VelSpace d → ℂ) (v : VelSpace d) :
    spatialFourierCoeff (fun p ↦ ((2 * (g p.2 * torusFourierChar k₀ p.1).re : ℝ) : ℂ)) m v =
      (if m = k₀ then g v else 0) + (if m = -k₀ then star (g v) else 0) := by
  rw [spatialFourierCoeff_apply]
  have hpt : ∀ x : PeriodicTorus d,
      ((2 * (g v * torusFourierChar k₀ x).re : ℝ) : ℂ) * star (torusFourierChar m x) =
        g v * (torusFourierChar k₀ x * star (torusFourierChar m x)) +
          star (g v) * (torusFourierChar (-k₀) x * star (torusFourierChar m x)) := fun x ↦ by
    have h2re : ((2 * (g v * torusFourierChar k₀ x).re : ℝ) : ℂ) =
        g v * torusFourierChar k₀ x + star (g v * torusFourierChar k₀ x) := by
      simpa [Complex.star_def] using (Complex.add_conj (g v * torusFourierChar k₀ x)).symm
    rw [h2re, star_mul', ← torusFourierChar_neg]; ring
  simp_rw [hpt]
  have hi (q : Fin d → ℤ) (c : ℂ) : Integrable (fun x : PeriodicTorus d ↦
      c * (torusFourierChar q x * star (torusFourierChar m x))) :=
    (continuous_const.mul ((continuous_torusFourierChar q).mul
      (continuous_star.comp (continuous_torusFourierChar m)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set κ : ℂ := (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ)
  rw [integral_add (hi k₀ (g v)) (hi (-k₀) (star (g v))), integral_const_mul, integral_const_mul,
    mul_add, ← mul_assoc, mul_comm κ (g v), mul_assoc, integral_torusFourierChar_mul_star k₀ m,
    ← mul_assoc, mul_comm κ (star (g v)), mul_assoc, integral_torusFourierChar_mul_star (-k₀) m]
  congr 1
  · by_cases hm : m = k₀
    · subst hm; simp
    · simp [hm, Ne.symm hm]
  · by_cases hm : m = -k₀
    · subst hm; simp
    · simp [hm, Ne.symm hm]

/-- **Unconditional Fourier mode recovery**: for any nonzero wave vector $k_0 \neq 0$, the $k_0$-th
spatial Fourier coefficient of `planeWaveSynthesis k₀ fHat t` recovers `fHat t` identically. -/
theorem spatialFourierCoeff_planeWaveSynthesis_self {d : ℕ} {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0)
    (fHat : ℝ → VelSpace d → ℂ) (t : ℝ) :
    spatialFourierCoeff (fun p ↦ (planeWaveSynthesis k₀ fHat t p : ℂ)) k₀ = fHat t := by
  ext v; rw [planeWaveSynthesis_def, spatialFourierCoeff_two_re_mul_torusFourierChar]
  have hne : k₀ ≠ -k₀ := fun h ↦ hk₀ <| funext fun j ↦ by
    have hj := congr_fun h j; simp only [Pi.neg_apply, Pi.zero_apply] at hj ⊢; omega
  simp [hne]

/-! ### 2. Critical Wave Number and Macroscopic Density Dissipation Rate -/

/-- The critical wave number $k_c(\tau) = \tau^{-1}\sqrt{\pi/2}$. -/
def criticalWaveNumber (τ : ℝ) : ℝ := τ⁻¹ * Real.sqrt (Real.pi / 2)
theorem criticalWaveNumber_def (τ : ℝ) :
    criticalWaveNumber τ = τ⁻¹ * Real.sqrt (Real.pi / 2) := (rfl)
/-- Strict positivity $k_c(\tau) > 0$ for $\tau > 0$. -/
theorem criticalWaveNumber_pos {τ : ℝ} (hτ : 0 < τ) : 0 < criticalWaveNumber τ := by
  rw [criticalWaveNumber_def]; positivity
/-- Subcritical wave-number characterization $r < k_c(\tau) \iff \tau r < \sqrt{\pi/2}$. -/
theorem lt_criticalWaveNumber_iff {τ : ℝ} (hτ : 0 < τ) {r : ℝ} :
    r < criticalWaveNumber τ ↔ τ * r < Real.sqrt (Real.pi / 2) := by
  rw [criticalWaveNumber_def, inv_mul_eq_div, lt_div_iff₀' hτ]
/-- Supercritical wave-number characterization $k_c(\tau) \le r \iff \sqrt{\pi/2} \le \tau r$. -/
theorem criticalWaveNumber_le_iff {τ : ℝ} (hτ : 0 < τ) {r : ℝ} :
    criticalWaveNumber τ ≤ r ↔ Real.sqrt (Real.pi / 2) ≤ τ * r := by
  rw [criticalWaveNumber_def, inv_mul_eq_div, div_le_iff₀' hτ]

/-- Complex macroscopic density dissipation rate $\Delta[\rho](t) = -\rho'(t) / \rho(t)$. -/
def dissipationRate (ρ : ℝ → ℂ) (t : ℝ) : ℂ := -deriv ρ t / ρ t
theorem dissipationRate_def (ρ : ℝ → ℂ) : dissipationRate ρ = fun t ↦ -deriv ρ t / ρ t := (rfl)
theorem dissipationRate_apply (ρ : ℝ → ℂ) (t : ℝ) : dissipationRate ρ t = -deriv ρ t / ρ t := (rfl)
/-- Evaluation of `dissipationRate` from a witness `HasDerivAt ρ ρ' t`. -/
theorem dissipationRate_of_hasDerivAt {ρ : ℝ → ℂ} {ρ' : ℂ} {t : ℝ} (h : HasDerivAt ρ ρ' t) :
    dissipationRate ρ t = -ρ' / ρ t := by rw [dissipationRate_apply, h.deriv]

/-- Real macroscopic density dissipation rate $\Delta[\rho](t) = -\rho'(t) / \rho(t)$. -/
def realDissipationRate (ρ : ℝ → ℝ) (t : ℝ) : ℝ := -deriv ρ t / ρ t
theorem realDissipationRate_def (ρ : ℝ → ℝ) :
    realDissipationRate ρ = fun t ↦ -deriv ρ t / ρ t := (rfl)
theorem realDissipationRate_apply (ρ : ℝ → ℝ) (t : ℝ) :
    realDissipationRate ρ t = -deriv ρ t / ρ t := (rfl)
/-- Evaluation of `realDissipationRate` from a witness `HasDerivAt ρ ρ' t`. -/
theorem realDissipationRate_of_hasDerivAt {ρ : ℝ → ℝ} {ρ' : ℝ} {t : ℝ} (h : HasDerivAt ρ ρ' t) :
    realDissipationRate ρ t = -ρ' / ρ t := by rw [realDissipationRate_apply, h.deriv]

/-- Exact coercion compatibility between `realDissipationRate` and `dissipationRate`. -/
theorem ofReal_realDissipationRate (ρ : ℝ → ℝ) (t : ℝ) :
    (realDissipationRate ρ t : ℂ) = dissipationRate (fun s ↦ (ρ s : ℂ)) t := by
  rw [realDissipationRate_apply, dissipationRate_apply]
  have hderiv : deriv (fun s : ℝ ↦ (ρ s : ℂ)) t = ((deriv ρ t : ℝ) : ℂ) := by
    by_cases h : DifferentiableAt ℝ ρ t
    · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv
    · have hc : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (ρ s : ℂ)) t := fun h' ↦
        h (Complex.reCLM.differentiableAt.comp t h')
      rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hc,
        Complex.ofReal_zero]
  rw [hderiv]; push_cast; rfl

/-! ### 3. Plane-Wave Initial Condition, Phase-Space Norms, and Chapman--Enskog Heat Scaling -/

/-- Monochromatic plane-wave initial condition $f_0(x, v) = 2 A \cos(k_0 \cdot x)\phi(v)$ on
$\mathbb{T}^d \times \mathbb{R}^d$. -/
def planeWaveInitial {d : ℕ} (A : ℝ) (k₀ : Fin d → ℤ) (p : PhaseSpace d) : ℝ :=
  2 * A * (torusFourierChar k₀ p.1).re * standardMaxwellian d p.2
theorem planeWaveInitial_def {d : ℕ} (A : ℝ) (k₀ : Fin d → ℤ) :
    planeWaveInitial A k₀ = fun p ↦
      2 * A * (torusFourierChar k₀ p.1).re * standardMaxwellian d p.2 := (rfl)
theorem planeWaveInitial_apply {d : ℕ} (A : ℝ) (k₀ : Fin d → ℤ) (p : PhaseSpace d) :
    planeWaveInitial A k₀ p =
      2 * A * (torusFourierChar k₀ p.1).re * standardMaxwellian d p.2 := (rfl)

/-- When $\hat{f}(0, v) = A \phi(v)$, `planeWaveSynthesis k₀ fHat 0 = planeWaveInitial A k₀`. -/
theorem planeWaveSynthesis_zero_eq_planeWaveInitial {d : ℕ} (A : ℝ) (k₀ : Fin d → ℤ)
    {fHat : ℝ → VelSpace d → ℂ}
    (h0 : ∀ v, fHat 0 v = (A : ℂ) * (standardMaxwellian d v : ℂ)) :
    planeWaveSynthesis k₀ fHat 0 = planeWaveInitial A k₀ := by
  ext ⟨x, v⟩; rw [planeWaveSynthesis_apply, planeWaveInitial_apply, h0 v,
    show (A : ℂ) * (standardMaxwellian d v : ℂ) * torusFourierChar k₀ x =
      ((A * standardMaxwellian d v : ℝ) : ℂ) * torusFourierChar k₀ x by push_cast; ring,
    Complex.re_ofReal_mul]; ring

/-- Explicit cosine formula $f_0(y \bmod 2\pi, v) = 2 A \cos(k_0 \cdot y)\phi(v)$. -/
theorem planeWaveInitial_coe {d : ℕ} (A : ℝ) (k₀ : Fin d → ℤ) (y : Fin d → ℝ) (v : VelSpace d) :
    planeWaveInitial A k₀ (fun j ↦ (y j : AddCircle (2 * Real.pi)), v) =
      2 * A * Real.cos (∑ j : Fin d, (k₀ j : ℝ) * y j) * standardMaxwellian d v := by
  rw [planeWaveInitial_apply, torusFourierChar_coe]; congr 2
  rw [show Complex.I * ∑ j : Fin d, (k₀ j : ℂ) * (y j : ℂ) =
    ((∑ j : Fin d, (k₀ j : ℝ) * y j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Spatial Fourier transform $\hat{f}_{0,k}(v) = A(\delta_{k, k_0} + \delta_{k, -k_0})\phi(v)$. -/
theorem spatialFourierCoeff_planeWaveInitial {d : ℕ} (A : ℝ) (k₀ k : Fin d → ℤ) (v : VelSpace d) :
    spatialFourierCoeff (fun p ↦ (planeWaveInitial A k₀ p : ℂ)) k v =
      (A : ℂ) * ((if k = k₀ then 1 else 0) + (if k = -k₀ then 1 else 0)) *
        (standardMaxwellian d v : ℂ) := by
  let g : VelSpace d → ℂ := fun w ↦ ((A * standardMaxwellian d w : ℝ) : ℂ)
  have heq : (fun p : PhaseSpace d ↦ (planeWaveInitial A k₀ p : ℂ)) =
      fun p ↦ ((2 * (g p.2 * torusFourierChar k₀ p.1).re : ℝ) : ℂ) := by
    ext ⟨x, w⟩; simp only [g, planeWaveInitial_apply, Complex.re_ofReal_mul]; push_cast; ring
  rw [heq, spatialFourierCoeff_two_re_mul_torusFourierChar k₀ k g v]
  simp only [g, Complex.star_def, Complex.conj_ofReal]; split_ifs <;> push_cast <;> ring

/-- At a nonzero wave vector $k_0 \neq 0$, $\hat{f}_{0, k_0}(v) = A \phi(v)$. -/
theorem spatialFourierCoeff_planeWaveInitial_self {d : ℕ} (A : ℝ) {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0)
    (v : VelSpace d) :
    spatialFourierCoeff (fun p ↦ (planeWaveInitial A k₀ p : ℂ)) k₀ v =
      (A : ℂ) * (standardMaxwellian d v : ℂ) := by
  have hne : k₀ ≠ -k₀ := fun h ↦ hk₀ <| funext fun j ↦ by
    have hj := congr_fun h j; simp only [Pi.neg_apply, Pi.zero_apply] at hj ⊢; omega
  simp [spatialFourierCoeff_planeWaveInitial, hne]

/-- Initial mass density $\hat{\rho}_{0,k} = A(\delta_{k, k_0} + \delta_{k, -k_0})$. -/
theorem velMassDensity_spatialFourierCoeff_planeWaveInitial {d : ℕ} (A : ℝ) (k₀ k : Fin d → ℤ) :
    velMassDensity (spatialFourierCoeff (fun p ↦ (planeWaveInitial A k₀ p : ℂ)) k) =
      (A : ℂ) * ((if k = k₀ then 1 else 0) + (if k = -k₀ then 1 else 0)) := by
  rw [show spatialFourierCoeff (fun p ↦ (planeWaveInitial A k₀ p : ℂ)) k =
      fun v ↦ ((A : ℂ) * ((if k = k₀ then 1 else 0) + (if k = -k₀ then 1 else 0))) *
        (standardMaxwellian d v : ℂ) from funext (spatialFourierCoeff_planeWaveInitial A k₀ k),
    velMassDensity_const_mul, velMassDensity_standardMaxwellian, mul_one]

private lemma re_sq_add_im_sq_torusFourierChar {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) :
    (torusFourierChar k x).re ^ 2 + (torusFourierChar k x).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, sq] using
    (Complex.normSq_eq_norm_sq (torusFourierChar k x)).trans (by simp)

private lemma integral_re_torusFourierChar_sq {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ x : PeriodicTorus d, ((torusFourierChar k x).re) ^ 2) = (2 * Real.pi) ^ d / 2 := by
  have hpt : ∀ x : PeriodicTorus d,
      ((torusFourierChar k x).re) ^ 2 = (1 + (torusFourierChar (k + k) x).re) / 2 := fun x ↦ by
    have hsq := re_sq_add_im_sq_torusFourierChar k x
    rw [torusFourierChar_add, Complex.mul_re]; linarith
  simp_rw [hpt, div_eq_mul_inv]
  have hc2 : Integrable (fun x : PeriodicTorus d ↦ (torusFourierChar (k + k) x).re) :=
    (Complex.continuous_re.comp
      (continuous_torusFourierChar (k + k))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2k : k + k ≠ 0 := fun h ↦ hk <| funext fun j ↦ by
    have hj := congr_fun h j; simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢; omega
  have hci : Integrable (torusFourierChar (k + k)) :=
    (continuous_torusFourierChar (k + k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_re : (∫ x : PeriodicTorus d, (torusFourierChar (k + k) x).re) = 0 := by
    simpa [Complex.reCLM_apply, integral_torusFourierChar, h2k] using
      Complex.reCLM.integral_comp_comm hci
  rw [integral_mul_const, integral_add (integrable_const 1) hc2, hint_re, add_zero, integral_const,
    volume_real_univ_periodicTorus, smul_eq_mul, mul_one]

private lemma integral_im_torusFourierChar_sq {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    (∫ x : PeriodicTorus d, ((torusFourierChar k x).im) ^ 2) = (2 * Real.pi) ^ d / 2 := by
  simp_rw [show ∀ x : PeriodicTorus d, ((torusFourierChar k x).im) ^ 2 =
    1 - ((torusFourierChar k x).re) ^ 2 from fun x ↦ by
    linarith [re_sq_add_im_sq_torusFourierChar k x]]
  have hc2 : Integrable (fun x : PeriodicTorus d ↦ ((torusFourierChar k x).re) ^ 2) :=
    ((Complex.continuous_re.comp (continuous_torusFourierChar k)).pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (integrable_const 1) hc2, integral_const, volume_real_univ_periodicTorus,
    smul_eq_mul, mul_one, integral_re_torusFourierChar_sq hk]; ring

/-- Normalized torus and inverse-Maxwellian weighted phase-space measure
$(2\pi)^{-d} \phi(v)^{-1}\,dx\,dv$ on $\mathbb{T}^d \times \mathbb{R}^d$. -/
def maxwellianWeightedPhaseMeasure (d : ℕ) : MeasureTheory.Measure (PhaseSpace d) :=
  MeasureTheory.volume.withDensity (fun p : PhaseSpace d ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * (standardMaxwellian d p.2)⁻¹))
theorem maxwellianWeightedPhaseMeasure_def (d : ℕ) :
    maxwellianWeightedPhaseMeasure d = MeasureTheory.volume.withDensity (fun p : PhaseSpace d ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ)) * (standardMaxwellian d p.2)⁻¹)) := (rfl)
/-- Sigma-finiteness of `maxwellianWeightedPhaseMeasure d`. -/
instance instSigmaFiniteMaxwellianWeightedPhaseMeasure (d : ℕ) :
    SigmaFinite (maxwellianWeightedPhaseMeasure d) :=
  SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

private lemma toReal_eLpNorm_two_eq_sqrt {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {g : α → E} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ p, ‖g p‖ ^ 2 ∂μ) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]; simp [Real.sqrt_eq_rpow]

private lemma memLp_and_eLpNorm_sep_volume {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : PeriodicTorus d → ℝ} (hφ : Continuous φ) (u : E) :
    MemLp (fun p : PhaseSpace d ↦ (φ p.1 * standardMaxwellian d p.2) • u)
        2 MeasureTheory.volume ∧
      ((eLpNorm (fun p : PhaseSpace d ↦ (φ p.1 * standardMaxwellian d p.2) • u)
          2 MeasureTheory.volume).toReal =
        Real.sqrt ((∫ x, (φ x) ^ 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖u‖ ^ 2)) := by
  let G : PhaseSpace d → E := fun p ↦ (φ p.1 * standardMaxwellian d p.2) • u
  have hG_cont : Continuous G :=
    ((hφ.comp continuous_fst).mul
      ((contDiff_standardMaxwellian d).continuous.comp continuous_snd)).smul continuous_const
  have hnorm : (fun p ↦ ‖G p‖ ^ 2) =
      fun p : PhaseSpace d ↦ ((φ p.1) ^ 2 * ‖u‖ ^ 2) * (standardMaxwellian d p.2) ^ 2 := by
    ext p; simp only [G, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hmem : MemLp G 2 MeasureTheory.volume := by
    rw [memLp_two_iff_integrable_sq_norm hG_cont.aestronglyMeasurable, hnorm]
    exact (((hφ.pow 2).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_prod
        (memLp_standardMaxwellian_two d).integrable_sq
  refine ⟨hmem, ?_⟩
  rw [toReal_eLpNorm_two_eq_sqrt hmem, hnorm, Measure.volume_eq_prod,
    integral_prod_mul (fun x : PeriodicTorus d ↦ (φ x) ^ 2 * ‖u‖ ^ 2)
      (fun v : VelSpace d ↦ (standardMaxwellian d v) ^ 2),
    integral_mul_const, integral_standardMaxwellian_sq]; congr 1; ring

private lemma memLp_and_eLpNorm_sep_weighted {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : PeriodicTorus d → ℝ} (hφ : Continuous φ) (u : E) :
    MemLp (fun p : PhaseSpace d ↦ (φ p.1 * standardMaxwellian d p.2) • u)
        2 (maxwellianWeightedPhaseMeasure d) ∧
      ((eLpNorm (fun p : PhaseSpace d ↦ (φ p.1 * standardMaxwellian d p.2) • u)
          2 (maxwellianWeightedPhaseMeasure d)).toReal =
        Real.sqrt ((2 * Real.pi) ^ (-(d : ℝ)) * (∫ x, (φ x) ^ 2) * ‖u‖ ^ 2)) := by
  let G : PhaseSpace d → E := fun p ↦ (φ p.1 * standardMaxwellian d p.2) • u
  let w : PhaseSpace d → ℝ :=
    fun p ↦ (2 * Real.pi) ^ (-(d : ℝ)) * (standardMaxwellian d p.2)⁻¹
  have hw_cont : Continuous w :=
    continuous_const.mul (((contDiff_standardMaxwellian d).continuous.comp continuous_snd).inv₀
      fun p ↦ (globalMaxwellian_pos one_pos one_pos 0 p.2).ne')
  have hG_cont : Continuous G :=
    ((hφ.comp continuous_fst).mul
      ((contDiff_standardMaxwellian d).continuous.comp continuous_snd)).smul continuous_const
  have hpt : ∀ p : PhaseSpace d, (ENNReal.ofReal (w p)).toReal * ‖G p‖ ^ 2 =
        ((2 * Real.pi) ^ (-(d : ℝ)) * (φ p.1) ^ 2 * ‖u‖ ^ 2) *
          standardMaxwellian d p.2 := fun p ↦ by
    have hw_nn : 0 ≤ w p :=
      mul_nonneg (by positivity) (inv_nonneg.mpr (globalMaxwellian_pos one_pos one_pos 0 p.2).le)
    simp only [G, w, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ENNReal.toReal_ofReal hw_nn]
    field_simp [(globalMaxwellian_pos one_pos one_pos 0 p.2).ne']
  have hmem : MemLp G 2 (maxwellianWeightedPhaseMeasure d) := by
    rw [memLp_two_iff_integrable_sq_norm hG_cont.aestronglyMeasurable,
      maxwellianWeightedPhaseMeasure_def,
      integrable_withDensity_iff hw_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hx : Integrable (fun x : PeriodicTorus d ↦
        (2 * Real.pi) ^ (-(d : ℝ)) * (φ x) ^ 2 * ‖u‖ ^ 2) :=
      ((continuous_const.mul (hφ.pow 2)).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (hx.mul_prod (integrable_standardMaxwellian d)).congr
      (Eventually.of_forall fun p ↦ by dsimp only; rw [mul_comm (‖G p‖ ^ 2), hpt p])
  refine ⟨hmem, ?_⟩
  rw [toReal_eLpNorm_two_eq_sqrt hmem, maxwellianWeightedPhaseMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hw_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun p ↦ (ENNReal.ofReal (w p)).toReal • ‖G p‖ ^ 2) =
      fun p ↦ ((2 * Real.pi) ^ (-(d : ℝ)) * (φ p.1) ^ 2 * ‖u‖ ^ 2) *
        standardMaxwellian d p.2 from
      funext fun p ↦ by rw [smul_eq_mul, hpt p],
    Measure.volume_eq_prod,
    integral_prod_mul (fun x : PeriodicTorus d ↦ (2 * Real.pi) ^ (-(d : ℝ)) * (φ x) ^ 2 * ‖u‖ ^ 2)
      (standardMaxwellian d),
    integral_standardMaxwellian, mul_one, integral_mul_const, integral_const_mul]

private lemma eLpNorm_scaled_sep_volume {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℝ} (hA : 0 ≤ A) {ψ : PeriodicTorus d → ℝ} (hψ : Continuous ψ)
    (hψ_sq : (∫ x, (ψ x) ^ 2) = (2 * Real.pi) ^ d / 2) (u : E) :
    (eLpNorm (fun p : PhaseSpace d ↦ (2 * A * ψ p.1 * standardMaxwellian d p.2) • u)
        2 MeasureTheory.volume).toReal = Real.sqrt 2 * Real.pi ^ ((d : ℝ) / 4) * A * ‖u‖ := by
  rw [(memLp_and_eLpNorm_sep_volume (φ := fun x ↦ 2 * A * ψ x) (continuous_const.mul hψ) u).2,
    show (fun x : PeriodicTorus d ↦ (2 * A * ψ x) ^ 2) = fun x ↦ 4 * A ^ 2 * (ψ x) ^ 2 by
      ext x; ring, integral_const_mul, hψ_sq]
  have hp4 : (4 * Real.pi) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ)) * Real.pi ^ ((d : ℝ) / 2) := by
    rw [show (4 * Real.pi : ℝ) = (2 * Real.pi) ^ (2 : ℝ) * Real.pi⁻¹ by
        rw [Real.rpow_two]; field_simp [Real.pi_ne_zero]; ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul Real.two_pi_pos.le,
      Real.inv_rpow Real.pi_pos.le, ← Real.rpow_neg Real.pi_pos.le]
    congr 2 <;> ring
  have hq : (Real.pi ^ ((d : ℝ) / 4)) ^ 2 = Real.pi ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  have hsq2 : (Real.sqrt 2 * Real.pi ^ ((d : ℝ) / 4) * A * ‖u‖) ^ 2 =
      2 * Real.pi ^ ((d : ℝ) / 2) * A ^ 2 * ‖u‖ ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt two_pos.le, hq]
  have hpi : 4 * A ^ 2 * ((2 * Real.pi) ^ d / 2) * (4 * Real.pi) ^ (-(d : ℝ) / 2) * ‖u‖ ^ 2 =
      (Real.sqrt 2 * Real.pi ^ ((d : ℝ) / 4) * A * ‖u‖) ^ 2 := by
    rw [hp4, hsq2]
    calc 4 * A ^ 2 * ((2 * Real.pi) ^ d / 2) *
          ((2 * Real.pi) ^ (-(d : ℝ)) * Real.pi ^ ((d : ℝ) / 2)) * ‖u‖ ^ 2
        = 2 * ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d) * Real.pi ^ ((d : ℝ) / 2) *
          A ^ 2 * ‖u‖ ^ 2 := by ring
      _ = 2 * Real.pi ^ ((d : ℝ) / 2) * A ^ 2 * ‖u‖ ^ 2 := by
          rw [two_pi_rpow_neg_mul_pow_bgk, mul_one]
  rw [hpi, Real.sqrt_sq (by positivity)]

private lemma eLpNorm_scaled_sep_weighted {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℝ} (hA : 0 ≤ A) {ψ : PeriodicTorus d → ℝ} (hψ : Continuous ψ)
    (hψ_sq : (∫ x, (ψ x) ^ 2) = (2 * Real.pi) ^ d / 2) (u : E) :
    (eLpNorm (fun p : PhaseSpace d ↦ (2 * A * ψ p.1 * standardMaxwellian d p.2) • u)
        2 (maxwellianWeightedPhaseMeasure d)).toReal = Real.sqrt 2 * A * ‖u‖ := by
  rw [(memLp_and_eLpNorm_sep_weighted (φ := fun x ↦ 2 * A * ψ x) (continuous_const.mul hψ) u).2,
    show (fun x : PeriodicTorus d ↦ (2 * A * ψ x) ^ 2) = fun x ↦ 4 * A ^ 2 * (ψ x) ^ 2 by
      ext x; ring, integral_const_mul, hψ_sq]
  have hsq2 : (Real.sqrt 2 * A * ‖u‖) ^ 2 = 2 * A ^ 2 * ‖u‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt two_pos.le]
  have hval : (2 * Real.pi) ^ (-(d : ℝ)) * (4 * A ^ 2 * ((2 * Real.pi) ^ d / 2)) * ‖u‖ ^ 2 =
      (Real.sqrt 2 * A * ‖u‖) ^ 2 := by
    rw [hsq2]
    calc (2 * Real.pi) ^ (-(d : ℝ)) * (4 * A ^ 2 * ((2 * Real.pi) ^ d / 2)) * ‖u‖ ^ 2
        = 2 * A ^ 2 * ‖u‖ ^ 2 * ((2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d) := by ring
      _ = 2 * A ^ 2 * ‖u‖ ^ 2 := by rw [two_pi_rpow_neg_mul_pow_bgk, mul_one]
  rw [hval, Real.sqrt_sq (by positivity)]

/-- Square-integrability `MemLp (planeWaveInitial A k₀) 2 volume` on unweighted phase space. -/
theorem memLp_planeWaveInitial_two_volume {d : ℕ} (A : ℝ) (k₀ : Fin d → ℤ) :
    MeasureTheory.MemLp (planeWaveInitial A k₀) 2 MeasureTheory.volume := by
  simpa [planeWaveInitial_def] using (memLp_and_eLpNorm_sep_volume
    (continuous_const.mul (Complex.continuous_re.comp (continuous_torusFourierChar k₀))) (1 : ℝ)).1

/-- Unweighted phase-space $L^2$ norm $\|f_0\|_{L^2(dx\,dv)} = \sqrt{2}\,\pi^{d/4}\,A$. -/
theorem eLpNorm_planeWaveInitial_two_volume {d : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) :
    (MeasureTheory.eLpNorm (planeWaveInitial A k₀) 2 MeasureTheory.volume).toReal =
      Real.sqrt 2 * Real.pi ^ ((d : ℝ) / 4) * A := by
  simpa [planeWaveInitial_def] using eLpNorm_scaled_sep_volume hA
    (Complex.continuous_re.comp (continuous_torusFourierChar k₀))
    (integral_re_torusFourierChar_sq hk₀) (1 : ℝ)

/-- Square-integrability `MemLp (planeWaveInitial A k₀) 2 (maxwellianWeightedPhaseMeasure d)`. -/
theorem memLp_planeWaveInitial_two_weighted {d : ℕ} (A : ℝ) (k₀ : Fin d → ℤ) :
    MeasureTheory.MemLp (planeWaveInitial A k₀) 2 (maxwellianWeightedPhaseMeasure d) := by
  simpa [planeWaveInitial_def] using (memLp_and_eLpNorm_sep_weighted
    (φ := fun x : PeriodicTorus d ↦ 2 * A * (torusFourierChar k₀ x).re)
    (continuous_const.mul (Complex.continuous_re.comp (continuous_torusFourierChar k₀))) (1 : ℝ)).1

/-- Normalized inverse-Maxwellian weighted phase-space $L^2$ norm
$\|f_0\|_{L^2((2\pi)^{-d}\phi^{-1}\,dx\,dv)} = \sqrt{2}\,A$. -/
theorem eLpNorm_planeWaveInitial_two_weighted {d : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) :
    (MeasureTheory.eLpNorm (planeWaveInitial A k₀) 2 (maxwellianWeightedPhaseMeasure d)).toReal =
      Real.sqrt 2 * A := by
  simpa [planeWaveInitial_def] using eLpNorm_scaled_sep_weighted hA
    (Complex.continuous_re.comp (continuous_torusFourierChar k₀))
    (integral_re_torusFourierChar_sq hk₀) (1 : ℝ)

/-- Euclidean spatial gradient $\nabla_x f(x, v) \in \mathbb{R}^d$ on $\mathbb{T}^d \times
\mathbb{R}^d$, defined coordinatewise along $s \mapsto f(x + s e_j, v)$ at $s = 0$. -/
def spatialGrad {d : ℕ} (f : PhaseSpace d → ℝ) (p : PhaseSpace d) : VelSpace d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦
    deriv (fun s : ℝ ↦ f (torusTranslate p.1 (s • EuclideanSpace.single j (1 : ℝ)), p.2)) 0
theorem spatialGrad_def {d : ℕ} (f : PhaseSpace d → ℝ) (p : PhaseSpace d) :
    spatialGrad f p = (WithLp.equiv 2 (Fin d → ℝ)).symm fun j ↦
      deriv (fun s : ℝ ↦ f (torusTranslate p.1 (s • EuclideanSpace.single j (1 : ℝ)), p.2)) 0 :=
  (rfl)
@[simp] theorem spatialGrad_ofLp {d : ℕ} (f : PhaseSpace d → ℝ) (p : PhaseSpace d) (j : Fin d) :
    (spatialGrad f p).ofLp j =
      deriv (fun s : ℝ ↦ f (torusTranslate p.1 (s • EuclideanSpace.single j (1 : ℝ)), p.2)) 0 :=
  (rfl)

/-- Gradient $\nabla_x f_0(x, v) = (-2 A\,\mathrm{Im}(e^{\mathrm{i} k_0\cdot x})\phi(v)) k_0$. -/
theorem spatialGrad_planeWaveInitial {d : ℕ} (A : ℝ) (k₀ : Fin d → ℤ) (p : PhaseSpace d) :
    spatialGrad (planeWaveInitial A k₀) p =
      (-2 * A * (torusFourierChar k₀ p.1).im * standardMaxwellian d p.2) •
        intModeToEuclid k₀ := by
  ext j; rw [spatialGrad_ofLp]
  have hfun : (fun s : ℝ ↦
        planeWaveInitial A k₀ (torusTranslate p.1 (s • EuclideanSpace.single j (1 : ℝ)), p.2)) =
      fun s : ℝ ↦ 2 * A * standardMaxwellian d p.2 *
        (torusFourierChar k₀ p.1 * Complex.exp ((Complex.I * (k₀ j : ℂ)) * (s : ℂ))).re := by
    ext s; rw [planeWaveInitial_apply, torusFourierChar_torusTranslate]
    have hinner : ⟪intModeToEuclid k₀, s • EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
        s * (k₀ j : ℝ) := by
      rw [real_inner_smul_right, inner_intModeToEuclid]
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [hinner, show Complex.I * ((s * (k₀ j : ℝ) : ℝ) : ℂ) =
      (Complex.I * (k₀ j : ℂ)) * (s : ℂ) by push_cast; ring]; ring
  have hcexp := (hasDerivAt_cexp_mul_ofReal_zero (Complex.I * (k₀ j : ℂ))).const_mul
    (torusFourierChar k₀ p.1)
  have hre : HasDerivAt (fun s : ℝ ↦
      (torusFourierChar k₀ p.1 * Complex.exp ((Complex.I * (k₀ j : ℂ)) * (s : ℂ))).re)
      (Complex.reCLM (torusFourierChar k₀ p.1 * (Complex.I * (k₀ j : ℂ)))) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcexp
  rw [hfun, (hre.const_mul (2 * A * standardMaxwellian d p.2)).deriv]
  have hk : (intModeToEuclid k₀).ofLp j = (k₀ j : ℝ) := intModeToEuclid_apply k₀ j
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, PiLp.smul_apply, smul_eq_mul, hk]; ring

/-- Normalized inverse-Maxwellian weighted $L^2$ norm
$\|\nabla_x f_0\|_{L^2((2\pi)^{-d}\phi^{-1}\,dx\,dv)} = \sqrt{2}\,A\,\|k_0\|$. -/
theorem eLpNorm_spatialGrad_planeWaveInitial_two_weighted {d : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) :
    (MeasureTheory.eLpNorm (spatialGrad (planeWaveInitial A k₀)) 2
        (maxwellianWeightedPhaseMeasure d)).toReal = Real.sqrt 2 * A * ‖intModeToEuclid k₀‖ := by
  rw [show spatialGrad (planeWaveInitial A k₀) = fun p ↦
      (2 * A * (-(torusFourierChar k₀ p.1).im) * standardMaxwellian d p.2) •
        intModeToEuclid k₀ by
    ext p j; rw [spatialGrad_planeWaveInitial]; simp]
  exact eLpNorm_scaled_sep_weighted hA
    ((Complex.continuous_im.comp (continuous_torusFourierChar k₀)).neg)
    (by simpa using integral_im_torusFourierChar_sq hk₀) (intModeToEuclid k₀)

/-- Unweighted `volume` $L^2$ norm
$\|\nabla_x f_0\|_{L^2(dx\,dv)} = \sqrt{2}\,\pi^{d/4}\,A\,\|k_0\|$. -/
theorem eLpNorm_spatialGrad_planeWaveInitial_two_volume {d : ℕ} {A : ℝ} (hA : 0 ≤ A)
    {k₀ : Fin d → ℤ} (hk₀ : k₀ ≠ 0) :
    (MeasureTheory.eLpNorm (spatialGrad (planeWaveInitial A k₀)) 2 MeasureTheory.volume).toReal =
      Real.sqrt 2 * Real.pi ^ ((d : ℝ) / 4) * A * ‖intModeToEuclid k₀‖ := by
  rw [show spatialGrad (planeWaveInitial A k₀) = fun p ↦
      (2 * A * (-(torusFourierChar k₀ p.1).im) * standardMaxwellian d p.2) •
        intModeToEuclid k₀ by
    ext p j; rw [spatialGrad_planeWaveInitial]; simp]
  exact eLpNorm_scaled_sep_volume hA
    ((Complex.continuous_im.comp (continuous_torusFourierChar k₀)).neg)
    (by simpa using integral_im_torusFourierChar_sq hk₀) (intModeToEuclid k₀)

/-- First-order Chapman--Enskog spatial-frequency heat mode
$\hat{\rho}^{(1)}_k(t) = A e^{-\tau |k|^2 t}$. -/
def chapmanEnskogHeatMode (A τ : ℝ) {d : ℕ} (k : Fin d → ℤ) (t : ℝ) : ℝ :=
  A * Real.exp (-τ * ‖intModeToEuclid k‖ ^ 2 * t)
theorem chapmanEnskogHeatMode_def (A τ : ℝ) {d : ℕ} (k : Fin d → ℤ) :
    chapmanEnskogHeatMode A τ k = fun t ↦ A * Real.exp (-τ * ‖intModeToEuclid k‖ ^ 2 * t) := (rfl)
theorem chapmanEnskogHeatMode_apply (A τ : ℝ) {d : ℕ} (k : Fin d → ℤ) (t : ℝ) :
    chapmanEnskogHeatMode A τ k t = A * Real.exp (-τ * ‖intModeToEuclid k‖ ^ 2 * t) := (rfl)
@[simp, grind =] theorem chapmanEnskogHeatMode_zero (A τ : ℝ) {d : ℕ} (k : Fin d → ℤ) :
    chapmanEnskogHeatMode A τ k 0 = A := by simp [chapmanEnskogHeatMode_apply]

/-- Time derivative $\partial_t \hat{\rho}^{(1)}_k(t) = -\tau |k|^2 \hat{\rho}^{(1)}_k(t)$. -/
theorem hasDerivAt_chapmanEnskogHeatMode (A τ : ℝ) {d : ℕ} (k : Fin d → ℤ) (t : ℝ) :
    HasDerivAt (chapmanEnskogHeatMode A τ k)
      (-τ * ‖intModeToEuclid k‖ ^ 2 * chapmanEnskogHeatMode A τ k t) t := by
  rw [chapmanEnskogHeatMode_apply, chapmanEnskogHeatMode_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ (-τ * ‖intModeToEuclid k‖ ^ 2) * s)
      ((-τ * ‖intModeToEuclid k‖ ^ 2) * 1) t :=
    (hasDerivAt_id' t).const_mul (-τ * ‖intModeToEuclid k‖ ^ 2)
  convert (hlin.exp).const_mul A using 1; ring

/-- Chapman--Enskog dissipation rate $\Delta[\hat{\rho}^{(1)}_k](t) = \tau |k|^2$ ($A \neq 0$). -/
theorem realDissipationRate_chapmanEnskogHeatMode {A : ℝ} (hA : A ≠ 0) (τ : ℝ) {d : ℕ}
    (k : Fin d → ℤ) (t : ℝ) :
    realDissipationRate (chapmanEnskogHeatMode A τ k) t = τ * ‖intModeToEuclid k‖ ^ 2 := by
  rw [realDissipationRate_of_hasDerivAt (hasDerivAt_chapmanEnskogHeatMode A τ k t)]
  have hne : chapmanEnskogHeatMode A τ k t ≠ 0 := mul_ne_zero hA (Real.exp_ne_zero _)
  have hnum : -(-τ * ‖intModeToEuclid k‖ ^ 2 * chapmanEnskogHeatMode A τ k t) =
      (τ * ‖intModeToEuclid k‖ ^ 2) * chapmanEnskogHeatMode A τ k t := by ring
  rw [hnum, mul_div_cancel_right₀ _ hne]

/-- **Erratum witness (Fourier heat-equation exponent typo)**: for any $\tau > 0$ and $k$ with
$\|k\| = 2$, the first-order Chapman--Enskog heat-mode dissipation rate $\tau \|k\|^2 = 4\tau$
differs from the linear-in-$\|k\|$ value $\tau \|k\| = 2\tau$. -/
theorem fourierHeatRate_ne_dissipation {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    realDissipationRate (chapmanEnskogHeatMode 1 τ ![2]) t ≠
      τ * ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖ := by
  rw [realDissipationRate_chapmanEnskogHeatMode one_ne_zero]
  have hnorm : ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖ = 2 := by
    have hsq : ‖intModeToEuclid (![2] : Fin 1 → ℤ)‖ ^ 2 = 4 := by
      rw [norm_sq_intModeToEuclid]; norm_num
    nlinarith [norm_nonneg (intModeToEuclid (![2] : Fin 1 → ℤ))]
  rw [hnorm]; linarith

end Papers.arxiv_2601_15259
end
end
