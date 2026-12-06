module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Andrea Corli, Stefan
   Moreti, Massimiliano D. Rosini, "One-way pressure-independent valves with hysteresis and
   chattering", arXiv:2610.18242 (v1), https://arxiv.org/abs/2610.18242. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18242.LaxCurves

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lax Intersection States and Hyperbolic Structure

Hyperbolic eigenstructure and genuine nonlinearity of the isothermal Euler flux, boundary and
monotonicity corollaries for forward and backward Lax curves, and existence, uniqueness, explicit
formulas, and ordering characterizations of $\bar{u}(u_\ell)$, $\tilde{u}(u_\ell, u_r)$,
$\hat{u}(q_o, u_\ell)$, $\check{u}(q_o, u_r)$, and $u^a(u_r)$, under standard Lean axioms.

## Source correspondence

* `arXiv:2610.18242v1`, Section 2.1–2.2 (`\label{s:basic}`): L187–188, Lemma 2.3(b)
  (`\label{l:JSatriani}`), Definition 2.4 (`\label{d:notation}`), and L355 (`\cite[Lemma~2.6]{C2}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_18242

open Set Filter Topology

/-! ### Section 1: Eigenvalues and Genuine Nonlinearity of `eulerFlux` -/

private lemma hasFDerivAt_velocity {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    HasFDerivAt velocity ((-(velocity u / u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / u.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  have hu' := mem_stateDomain_iff.mp hu
  have hinv := (hasDerivAt_inv hu'.ne').comp_hasFDerivAt u
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u))
  rw [show velocity = fun v : ℝ × ℝ ↦ v.2 * v.1⁻¹ from
    funext fun v ↦ by rw [velocity_def, div_eq_mul_inv]]
  refine ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).mul hinv).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ ?_)
  simp; field_simp [hu'.ne']

/-- Exact Fréchet derivative of $f(\rho, q) = (q, q^2 / \rho + a^2 \rho)$ on $\Omega$. -/
theorem hasFDerivAt_eulerFlux (a : ℝ) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    HasFDerivAt (eulerFlux a)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (((a ^ 2 - velocity u ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((2 * velocity u) • ContinuousLinearMap.snd ℝ ℝ ℝ))) u := by
  have hu' := mem_stateDomain_iff.mp hu
  have hf2 : HasFDerivAt (fun v : ℝ × ℝ ↦ dynamicPressure a v)
      (((a ^ 2 - velocity u ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ((2 * velocity u) • ContinuousLinearMap.snd ℝ ℝ ℝ)) u := by
    rw [show (fun v : ℝ × ℝ ↦ dynamicPressure a v) = fun v ↦ velocity v * v.2 + a ^ 2 * v.1 from
      funext fun v ↦ by rw [dynamicPressure_apply, velocity_def]; ring]
    refine (((hasFDerivAt_velocity hu).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u))).add
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).const_mul (a ^ 2))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dρ, dq⟩ ↦ ?_)
    simp [velocity_def]; field_simp [hu'.ne']; ring
  rw [show eulerFlux a = fun v : ℝ × ℝ ↦ (v.2, dynamicPressure a v) from funext (eulerFlux_def a)]
  exact (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := u)).prodMk hf2

/-- Right eigenvector property $(1, \lambda_i(u))$ for $D_u f(u)$ at $u \in \Omega$. -/
theorem eulerFlux_eigenvector (a : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2) {u : ℝ × ℝ}
    (hu : u ∈ stateDomain) :
    fderiv ℝ (eulerFlux a) u (1, charSpeed a i u) = charSpeed a i u • (1, charSpeed a i u) := by
  rw [(hasFDerivAt_eulerFlux a hu).fderiv]
  rcases hi with rfl | rfl <;> apply Prod.ext <;> simp <;> ring

/-- Exact Fréchet derivative of the characteristic speed $\lambda_i$ on $\Omega$. -/
theorem hasFDerivAt_charSpeed (a : ℝ) (i : ℕ) {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    HasFDerivAt (charSpeed a i)
      ((-(velocity u / u.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 / u.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  rw [show charSpeed a i = fun v : ℝ × ℝ ↦ velocity v + (-1 : ℝ) ^ i * a from
    funext (charSpeed_def a i)]
  exact (hasFDerivAt_velocity hu).add_const _

/-- Genuine nonlinearity: $D_u \lambda_i(u)(1, \lambda_i(u)) = (-1)^i a / \rho \neq 0$. -/
theorem eulerFlux_charSpeed_genuinelyNonlinear {a : ℝ} (ha : a ≠ 0) {i : ℕ} (hi : i = 1 ∨ i = 2)
    {u : ℝ × ℝ} (hu : u ∈ stateDomain) :
    fderiv ℝ (charSpeed a i) u (1, charSpeed a i u) = (-1 : ℝ) ^ i * a / u.1 ∧
      fderiv ℝ (charSpeed a i) u (1, charSpeed a i u) ≠ 0 := by
  have hu' := mem_stateDomain_iff.mp hu
  rw [(hasFDerivAt_charSpeed a i hu).fderiv]
  have hval : ((-(velocity u / u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / u.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, charSpeed a i u)) =
      (-1 : ℝ) ^ i * a / u.1 := by rcases hi with rfl | rfl <;> simp <;> ring
  exact ⟨hval, hval ▸ div_ne_zero (mul_ne_zero (pow_ne_zero i (by norm_num)) ha) hu'.ne'⟩

/-! ### Section 2: Lax Curve Limits and Derivative Monotonicity -/

private lemma strictAntiOn_glue {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hL : StrictAntiOn f (Ioc 0 c)) (hR : StrictAntiOn f (Ici c)) : StrictAntiOn f (Ioi 0) := by
  intro x hx y hy hxy
  rcases le_or_gt y c with hy_le | hy_gt
  · exact hL ⟨hx, hxy.le.trans hy_le⟩ ⟨hy, hy_le⟩ hxy
  · rcases le_or_gt x c with hx_le | hx_gt
    · exact (hR le_rfl hy_gt.le hy_gt).trans_le (hL.antitoneOn ⟨hx, hx_le⟩ ⟨hc, le_rfl⟩ hx_le)
    · exact hR hx_gt.le (hx_gt.le.trans hxy.le) hxy

private lemma tendsto_sqrt_lin_atTop {a c k₁ k₂ d : ℝ} (ha : 0 < a) (hc : 0 < c) (hk₁ : 0 < k₁) :
    Tendsto (fun ρ ↦ d + a * (k₁ * Real.sqrt (ρ / c) - k₂ * Real.sqrt (c / ρ))) atTop atTop := by
  have hsq : Tendsto (fun ρ ↦ Real.sqrt (ρ / c)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    refine ⟨c * (max b 0) ^ 2, fun ρ hρ ↦ (le_max_left b 0).trans ?_⟩
    have h := Real.sqrt_le_sqrt ((div_le_div_iff_of_pos_right hc).mpr hρ)
    rwa [mul_div_cancel_left₀ _ hc.ne', Real.sqrt_sq (le_max_right b 0)] at h
  have hinv : Tendsto (fun ρ ↦ -(a * k₂) * Real.sqrt (c / ρ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop tendsto_id)).const_mul (-(a * k₂))
  exact ((tendsto_const_nhds (x := d)).add_atTop ((hsq.const_mul_atTop (mul_pos ha hk₁)).atTop_add
    hinv)).congr fun ρ ↦ by ring

private def fl1Deriv (a : ℝ) (u₀ : ℝ × ℝ) (ρ : ℝ) : ℝ :=
  if ρ ≤ u₀.1 then velocity u₀ - a * (Real.log (ρ / u₀.1) + 1)
  else velocity u₀ - a * (3 / 2 * Real.sqrt (ρ / u₀.1) - 1 / 2 * Real.sqrt (u₀.1 / ρ))

private lemma fl1Deriv_eq_of_lt (a : ℝ) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) {ρ : ℝ}
    (hρ : 0 < ρ) (hplt : ρ < u₀.1) : HasDerivAt (rarefactionCurve a 1 u₀) (fl1Deriv a u₀ ρ) ρ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  have hlog : HasDerivAt (fun r ↦ Real.log (r / u₀.1)) ρ⁻¹ ρ := by
    refine ((Real.hasDerivAt_log hρ.ne').sub_const (Real.log u₀.1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    exact Real.log_div (Set.mem_Ioi.mp hr).ne' hu₀'.ne'
  rw [show rarefactionCurve a 1 u₀ = fun r ↦ (velocity u₀ - a * Real.log (r / u₀.1)) * r from
    funext fun r ↦ by rw [rarefactionCurve_def, pow_one]; ring]
  refine (((hasDerivAt_const ρ (velocity u₀)).sub (hlog.const_mul a)).mul
    (hasDerivAt_id ρ)).congr_deriv ?_
  simp only [fl1Deriv, hplt.le, ↓reduceIte, Pi.sub_apply, id_eq]; field_simp [hρ.ne']; ring

private lemma fl1Deriv_eq_of_gt (a : ℝ) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) {ρ : ℝ}
    (hρ : 0 < ρ) (hpgt : u₀.1 < ρ) : HasDerivAt (shockCurve a 1 u₀) (fl1Deriv a u₀ ρ) ρ := by
  have hu₀' := mem_stateDomain_iff.mp hu₀; have hs := Real.hasDerivAt_sqrt hρ.ne'
  have h1 : HasDerivAt (fun r ↦ r * Real.sqrt r / Real.sqrt u₀.1)
      (3 / 2 * Real.sqrt (ρ / u₀.1)) ρ := by
    refine (((hasDerivAt_id ρ).mul hs).div_const (Real.sqrt u₀.1)).congr_deriv ?_
    rw [Real.sqrt_div hρ.le]
    field_simp [(Real.sqrt_pos.mpr hρ).ne', (Real.sqrt_pos.mpr hu₀').ne']
    rw [Real.sq_sqrt hρ.le, id_eq]; ring
  have h2 : HasDerivAt (fun r ↦ Real.sqrt u₀.1 * Real.sqrt r)
      (1 / 2 * Real.sqrt (u₀.1 / ρ)) ρ := by
    refine (hs.const_mul (Real.sqrt u₀.1)).congr_deriv ?_
    rw [Real.sqrt_div hu₀'.le]
    field_simp [(Real.sqrt_pos.mpr hρ).ne', (Real.sqrt_pos.mpr hu₀').ne']
  have hev : shockCurve a 1 u₀ =ᶠ[𝓝 ρ] fun r ↦ velocity u₀ * r - a *
      (r * Real.sqrt r / Real.sqrt u₀.1 - Real.sqrt u₀.1 * Real.sqrt r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    have hr' : 0 < r := hr
    rw [shockCurve_def, pow_one, Real.sqrt_div hr'.le, Real.sqrt_div hu₀'.le]
    field_simp [(Real.sqrt_pos.mpr hr').ne', (Real.sqrt_pos.mpr hu₀').ne']
    ring_nf; simp only [Real.sq_sqrt hr'.le, Real.sq_sqrt hu₀'.le]; ring
  refine ((((hasDerivAt_id ρ).const_mul (velocity u₀)).sub
    ((h1.sub h2).const_mul a)).congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [fl1Deriv, not_le.mpr hpgt, ↓reduceIte]; ring

private lemma deriv_forwardLaxCurve_one (a : ℝ) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) : deriv (forwardLaxCurve a 1 u₀) ρ = fl1Deriv a u₀ ρ := by
  rcases lt_trichotomy ρ u₀.1 with hlt | rfl | hgt
  · refine ((fl1Deriv_eq_of_lt a hu₀ hρ hlt).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds hlt] with r hr; simp [forwardLaxCurve_one, (Set.mem_Iio.mp hr).le]
  · rw [deriv_forwardLaxCurve_self (Or.inl rfl) hu₀, charSpeed_one]
    simp [fl1Deriv, div_self (mem_stateDomain_iff.mp hu₀).ne']
  · refine ((fl1Deriv_eq_of_gt a hu₀ hρ hgt).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hgt] with r hr
    simp [forwardLaxCurve_one, not_le.mpr (Set.mem_Ioi.mp hr)]

private lemma deriv_backwardLaxCurve_two (a : ℝ) {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) :
    deriv (backwardLaxCurve a 2 u₀) ρ = -deriv (forwardLaxCurve a 1 (u₀.1, -u₀.2)) ρ := by
  have hu₀' : (u₀.1, -u₀.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using hu₀
  have hdiff := ((contDiffOn_two_forwardLaxCurve a (Or.inl rfl) hu₀').differentiableOn
    (by norm_num) ρ hρ |>.differentiableAt (Ioi_mem_nhds hρ))
  rw [show backwardLaxCurve a 2 u₀ = fun r ↦ -forwardLaxCurve a 1 (u₀.1, -u₀.2) r from
    funext fun r ↦ by rw [forwardLaxCurve_one_neg_snd]; ring]
  exact hdiff.hasDerivAt.neg.deriv

private lemma diffAt_fl1 {a : ℝ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) {ρ : ℝ} (hρ : 0 < ρ) :
    DifferentiableAt ℝ (forwardLaxCurve a 1 u₀) ρ :=
  ((contDiffOn_two_forwardLaxCurve a (Or.inl rfl) hu₀).differentiableOn
    (by norm_num) ρ hρ).differentiableAt (Ioi_mem_nhds hρ)

private lemma diffAt_bl2 {a : ℝ} {u₀ : ℝ × ℝ} (hu₀ : u₀ ∈ stateDomain) {ρ : ℝ} (hρ : 0 < ρ) :
    DifferentiableAt ℝ (backwardLaxCurve a 2 u₀) ρ :=
  ((contDiffOn_two_backwardLaxCurve a (Or.inr rfl) hu₀).differentiableOn
    (by norm_num) ρ hρ).differentiableAt (Ioi_mem_nhds hρ)

/-- Boundary limit $\mathcal{FL}_i^{u_o}(0^+) = 0$ for $i \in \{1, 2\}$. -/
theorem tendsto_forwardLaxCurve_zero (a : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (forwardLaxCurve a i u₀) (𝓝[>] 0) (𝓝 0) := by
  have hm : Iio u₀.1 ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (mem_stateDomain_iff.mp hu₀))
  rcases hi with rfl | rfl
  · exact (tendsto_rarefactionCurve_zero a 1 hu₀).congr'
      (by filter_upwards [hm] with ρ hρ; simp [forwardLaxCurve_one, (Set.mem_Iio.mp hρ).le])
  · exact (tendsto_shockCurve_zero a 2 hu₀).congr'
      (by filter_upwards [hm] with ρ hρ; simp [forwardLaxCurve_two, Set.mem_Iio.mp hρ])

/-- Boundary limit $\mathcal{BL}_i^{u_o}(0^+) = 0$ for $i \in \{1, 2\}$. -/
theorem tendsto_backwardLaxCurve_zero (a : ℝ) {i : ℕ} (hi : i = 1 ∨ i = 2) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (backwardLaxCurve a i u₀) (𝓝[>] 0) (𝓝 0) := by
  have hm : Iio u₀.1 ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (mem_stateDomain_iff.mp hu₀))
  rcases hi with rfl | rfl
  · exact (tendsto_shockCurve_zero a 1 hu₀).congr'
      (by filter_upwards [hm] with ρ hρ; simp [backwardLaxCurve_one, Set.mem_Iio.mp hρ])
  · exact (tendsto_rarefactionCurve_zero a 2 hu₀).congr'
      (by filter_upwards [hm] with ρ hρ; simp [backwardLaxCurve_two, (Set.mem_Iio.mp hρ).le])

/-- Derivative boundary limit $(\mathcal{FL}_1^{u_o})'(0^+) = +\infty$. -/
theorem tendsto_deriv_forwardLaxCurve_zero_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (deriv (forwardLaxCurve a 1 u₀)) (𝓝[>] 0) atTop := by
  refine (tendsto_deriv_rarefactionCurve_zero_one ha hu₀).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (mem_stateDomain_iff.mp hu₀)),
    self_mem_nhdsWithin] with ρ hρ hpos
  rw [deriv_forwardLaxCurve_one a hu₀ hpos, (fl1Deriv_eq_of_lt a hu₀ hpos hρ).deriv]

/-- Derivative boundary limit $(\mathcal{BL}_2^{u_o})'(0^+) = -\infty$. -/
theorem tendsto_deriv_backwardLaxCurve_zero_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (deriv (backwardLaxCurve a 2 u₀)) (𝓝[>] 0) atBot := by
  have hu₀' : (u₀.1, -u₀.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using hu₀
  refine (tendsto_neg_atTop_atBot.comp (tendsto_deriv_forwardLaxCurve_zero_one ha hu₀')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ; exact (deriv_backwardLaxCurve_two a hu₀ hρ).symm

/-- Asymptotic limit $\mathcal{FL}_1^{u_o}(\infty) = -\infty$. -/
theorem tendsto_forwardLaxCurve_atTop_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (forwardLaxCurve a 1 u₀) atTop atBot :=
  (tendsto_shockCurve_atTop_one ha hu₀).congr' (by
    filter_upwards [eventually_gt_atTop u₀.1] with ρ hρ
    simp [forwardLaxCurve_one, not_le.mpr hρ])

/-- Asymptotic limit $\mathcal{BL}_1^{u_o}(\infty) = -\infty$. -/
theorem tendsto_backwardLaxCurve_atTop_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (backwardLaxCurve a 1 u₀) atTop atBot :=
  (tendsto_rarefactionCurve_atTop_one ha hu₀).congr' (by
    filter_upwards [eventually_gt_atTop u₀.1] with ρ hρ
    simp [backwardLaxCurve_one, not_lt.mpr hρ.le])

/-- Asymptotic limit $\mathcal{FL}_2^{u_o}(\infty) = +\infty$. -/
theorem tendsto_forwardLaxCurve_atTop_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (forwardLaxCurve a 2 u₀) atTop atTop :=
  (tendsto_rarefactionCurve_atTop_two ha hu₀).congr' (by
    filter_upwards [eventually_gt_atTop u₀.1] with ρ hρ
    simp [forwardLaxCurve_two, not_lt.mpr hρ.le])

/-- Asymptotic limit $\mathcal{BL}_2^{u_o}(\infty) = +\infty$. -/
theorem tendsto_backwardLaxCurve_atTop_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (backwardLaxCurve a 2 u₀) atTop atTop :=
  (tendsto_shockCurve_atTop_two ha hu₀).congr' (by
    filter_upwards [eventually_gt_atTop u₀.1] with ρ hρ
    simp [backwardLaxCurve_two, not_le.mpr hρ])

/-- Strict monotonicity (decreasing) of $(\mathcal{FL}_1^{u_o})'$ on $(0, +\infty)$. -/
theorem strictAntiOn_deriv_forwardLaxCurve_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : StrictAntiOn (deriv (forwardLaxCurve a 1 u₀)) (Ioi 0) := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  refine strictAntiOn_glue hu₀' (fun x hx y hy hxy ↦ ?_) (fun x hx y hy hxy ↦ ?_)
  · rw [deriv_forwardLaxCurve_one a hu₀ hx.1, deriv_forwardLaxCurve_one a hu₀ hy.1]
    simp only [fl1Deriv, hx.2, hy.2, ↓reduceIte]
    have := Real.log_lt_log (div_pos hx.1 hu₀') (div_lt_div_of_pos_right hxy hu₀'); nlinarith
  · rw [deriv_forwardLaxCurve_one a hu₀ (hu₀'.trans_le hx),
      deriv_forwardLaxCurve_one a hu₀ (hu₀'.trans_le hy)]
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx'
    · have hs1 := Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hu₀').mpr (hx.trans_lt hxy))
      have hs2 := Real.sqrt_lt_sqrt (div_pos hu₀' (hu₀'.trans_le hy)).le
        ((div_lt_one (hu₀'.trans_le hy)).mpr (hx.trans_lt hxy))
      simp only [fl1Deriv, le_refl, not_le.mpr (hx.trans_lt hxy), ↓reduceIte, div_self hu₀'.ne',
        Real.log_one, Real.sqrt_one] at hs1 hs2 ⊢; nlinarith
    · simp only [fl1Deriv, not_le.mpr hx', not_le.mpr (hx'.trans hxy), ↓reduceIte]
      have := Real.sqrt_lt_sqrt (div_pos (hu₀'.trans hx') hu₀').le
        (div_lt_div_of_pos_right hxy hu₀')
      have := Real.sqrt_lt_sqrt (div_pos hu₀' (hu₀'.trans_le hy)).le
        (div_lt_div_of_pos_left hu₀' (hu₀'.trans hx') hxy)
      nlinarith

/-- Strict monotonicity (increasing) of $(\mathcal{BL}_2^{u_o})'$ on $(0, +\infty)$. -/
theorem strictMonoOn_deriv_backwardLaxCurve_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : StrictMonoOn (deriv (backwardLaxCurve a 2 u₀)) (Ioi 0) := by
  have hu₀' : (u₀.1, -u₀.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using hu₀
  intro x hx y hy hxy
  rw [deriv_backwardLaxCurve_two a hu₀ hx, deriv_backwardLaxCurve_two a hu₀ hy]
  exact neg_lt_neg (strictAntiOn_deriv_forwardLaxCurve_one ha hu₀' hx hy hxy)

/-- Asymptotic derivative limit $(\mathcal{FL}_1^{u_o})'(\infty) = -\infty$. -/
theorem tendsto_deriv_forwardLaxCurve_atTop_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (deriv (forwardLaxCurve a 1 u₀)) atTop atBot := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  refine (tendsto_neg_atTop_atBot.comp (tendsto_sqrt_lin_atTop ha hu₀'
    (by norm_num : (0 : ℝ) < 3 / 2) (k₂ := 1 / 2) (d := -velocity u₀))).congr' ?_
  filter_upwards [eventually_gt_atTop u₀.1] with ρ hρ
  rw [deriv_forwardLaxCurve_one a hu₀ (hu₀'.trans hρ)]
  simp only [Function.comp_apply, fl1Deriv, not_le.mpr hρ, ↓reduceIte]; ring

/-- Asymptotic derivative limit $(\mathcal{BL}_2^{u_o})'(\infty) = +\infty$. -/
theorem tendsto_deriv_backwardLaxCurve_atTop_two {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : Tendsto (deriv (backwardLaxCurve a 2 u₀)) atTop atTop := by
  have hu₀' : (u₀.1, -u₀.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using hu₀
  refine (tendsto_neg_atBot_atTop.comp (tendsto_deriv_forwardLaxCurve_atTop_one ha hu₀')).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  exact (deriv_backwardLaxCurve_two a hu₀ hρ).symm

/-! ### Section 3: Maximum-Flow State `maxFlowState` (`d:notation` item 1 and Lemma 2.6) -/

private lemma maxFlowRho_spec {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    0 < maxFlowRho a uL ∧ deriv (forwardLaxCurve a 1 uL) (maxFlowRho a uL) = 0 ∧
      StrictMonoOn (forwardLaxCurve a 1 uL) (Ioc 0 (maxFlowRho a uL)) ∧
      StrictAntiOn (forwardLaxCurve a 1 uL) (Ici (maxFlowRho a uL)) ∧
      (velocity uL ≤ a → maxFlowRho a uL = uL.1 * Real.exp (velocity uL / a - 1)) ∧
      (a < velocity uL → let s := (velocity uL / a + Real.sqrt ((velocity uL / a) ^ 2 + 3)) / 3
        maxFlowRho a uL = uL.1 * s ^ 2 ∧ uL.1 < maxFlowRho a uL ∧ 1 < s ∧
          velocity uL / a = 3 / 2 * s - 1 / 2 * s⁻¹) := by
  have huL' := mem_stateDomain_iff.mp huL
  have hroot : ∃ ρ₀ > 0, deriv (forwardLaxCurve a 1 uL) ρ₀ = 0 ∧
      (velocity uL ≤ a → ρ₀ = uL.1 * Real.exp (velocity uL / a - 1)) ∧
      (a < velocity uL → let s := (velocity uL / a + Real.sqrt ((velocity uL / a) ^ 2 + 3)) / 3
        ρ₀ = uL.1 * s ^ 2 ∧ uL.1 < ρ₀ ∧ 1 < s ∧ velocity uL / a = 3 / 2 * s - 1 / 2 * s⁻¹) := by
    by_cases hvel : velocity uL ≤ a
    · refine ⟨uL.1 * Real.exp (velocity uL / a - 1), by positivity, ?_, fun _ ↦ rfl,
        fun hgt ↦ absurd hvel hgt.not_ge⟩
      have hle : uL.1 * Real.exp (velocity uL / a - 1) ≤ uL.1 := mul_le_of_le_one_right huL'.le
        (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ((div_le_one ha).mpr hvel)))
      rw [deriv_forwardLaxCurve_one a huL (by positivity)]
      simp only [fl1Deriv, hle, ↓reduceIte, mul_div_cancel_left₀ _ huL'.ne', Real.log_exp]
      field_simp [ha.ne']; ring
    · have hgt : a < velocity uL := lt_of_not_ge hvel
      set m := velocity uL / a; have hm : 1 < m := (one_lt_div ha).mpr hgt
      set s := (m + Real.sqrt (m ^ 2 + 3)) / 3
      have hrt2 : 2 < Real.sqrt (m ^ 2 + 3) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
      have hs1 : 1 < s := by dsimp [s]; linarith
      have hs0 : 0 < s := zero_lt_one.trans hs1
      have hlt : uL.1 < uL.1 * s ^ 2 := lt_mul_of_one_lt_right huL' (by nlinarith)
      have hquad : (3 * s - m) ^ 2 = m ^ 2 + 3 := by
        rw [show 3 * s - m = Real.sqrt (m ^ 2 + 3) by dsimp [s]; ring]
        exact Real.sq_sqrt (by positivity)
      ring_nf at hquad
      have hm_eq : m = 3 / 2 * s - 1 / 2 * s⁻¹ := by
        have h0 : 3 * s ^ 2 - 2 * s * m - 1 = 0 := by linarith
        field_simp [hs0.ne']; linarith
      refine ⟨uL.1 * s ^ 2, by positivity, ?_, fun hle ↦ absurd hgt hle.not_gt,
        fun _ ↦ ⟨rfl, hlt, hs1, hm_eq⟩⟩
      rw [deriv_forwardLaxCurve_one a huL (by positivity)]
      simp only [fl1Deriv, not_le.mpr hlt, ↓reduceIte, mul_div_cancel_left₀ _ huL'.ne',
        Real.sqrt_sq hs0.le, show uL.1 / (uL.1 * s ^ 2) = (s⁻¹) ^ 2 by field_simp [huL'.ne'],
        Real.sqrt_sq (inv_pos.mpr hs0).le, ← hm_eq]
      dsimp [m]; field_simp [ha.ne']; ring
  obtain ⟨ρ₀, hρ₀, hd₀, hsub, hsup⟩ := hroot
  let f := forwardLaxCurve a 1 uL
  have hcont := (contDiffOn_two_forwardLaxCurve a (Or.inl rfl) huL).continuousOn
  have hd_anti := strictAntiOn_deriv_forwardLaxCurve_one ha huL
  have hmono : StrictMonoOn f (Ioc 0 ρ₀) := strictMonoOn_of_deriv_pos (convex_Ioc 0 ρ₀)
    (hcont.mono Ioc_subset_Ioi_self) fun x hx ↦
      by rw [interior_Ioc] at hx; rw [← hd₀]; exact hd_anti hx.1 hρ₀ hx.2
  have hanti : StrictAntiOn f (Ici ρ₀) := strictAntiOn_of_deriv_neg (convex_Ici ρ₀)
    (hcont.mono (Set.Ici_subset_Ioi.mpr hρ₀)) fun x hx ↦
      by rw [interior_Ici] at hx; rw [← hd₀]; exact hd_anti hρ₀ (hρ₀.trans hx) hx
  have hmax : {ρ : ℝ | 0 < ρ ∧ ∀ ρ' > 0, f ρ' ≤ f ρ} = {ρ₀} := by
    ext ρ; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hρ, hge⟩ ↦ ?_, fun h ↦ h ▸ ⟨hρ₀, fun ρ' hρ' ↦ ?_⟩⟩
    · rcases lt_trichotomy ρ ρ₀ with hlt | rfl | hgt
      · exact absurd (hge ρ₀ hρ₀) (not_le.mpr (hmono ⟨hρ, hlt.le⟩ ⟨hρ₀, le_rfl⟩ hlt))
      · rfl
      · exact absurd (hge ρ₀ hρ₀) (not_le.mpr (hanti le_rfl hgt.le hgt))
    · rcases le_or_gt ρ' ρ₀ with hle | hgt
      · exact hmono.monotoneOn ⟨hρ', hle⟩ ⟨hρ₀, le_rfl⟩ hle
      · exact (hanti le_rfl hgt.le hgt).le
  rw [show maxFlowRho a uL = ρ₀ by rw [maxFlowRho_def, hmax, csSup_singleton]]
  exact ⟨hρ₀, hd₀, hmono, hanti, hsub, hsup⟩

/-- Subsonic and sonic closed-form formula for $\bar{\rho}(u_\ell)$ when $v(u_\ell) \le a$. -/
theorem maxFlowRho_subsonic {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hvel : velocity uL ≤ a) : maxFlowRho a uL = uL.1 * Real.exp (velocity uL / a - 1) :=
  (maxFlowRho_spec ha huL).2.2.2.2.1 hvel

/-- Subsonic and sonic equality $\bar{q}(u_\ell) = \overline{q}(u_\ell)$ when $v(u_\ell) \le a$. -/
theorem maxFlowQ_subsonic {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hvel : velocity uL ≤ a) : maxFlowQ a uL = subsonicDemand a uL := by
  have huL' := mem_stateDomain_iff.mp huL
  have hle : uL.1 * Real.exp (velocity uL / a - 1) ≤ uL.1 := mul_le_of_le_one_right huL'.le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ((div_le_one ha).mpr hvel)))
  rw [maxFlowQ_def, maxFlowRho_subsonic ha huL hvel, forwardLaxCurve_one]
  simp only [hle, ↓reduceIte, rarefactionCurve_def, pow_one, mul_div_cancel_left₀ _ huL'.ne',
    Real.log_exp, subsonicDemand_def]
  rw [Real.exp_sub]; field_simp [ha.ne', (Real.exp_pos 1).ne']; ring

/-- Sonic outflow speed $v(\bar{u}(u_\ell)) = a$ when $v(u_\ell) \le a$. -/
theorem velocity_maxFlowState_of_le {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hvel : velocity uL ≤ a) : velocity (maxFlowState a uL) = a := by
  have huL' := mem_stateDomain_iff.mp huL
  rw [velocity_def, maxFlowState_fst, maxFlowState_snd, maxFlowQ_subsonic ha huL hvel,
    maxFlowRho_subsonic ha huL hvel, subsonicDemand_def, Real.exp_sub]
  field_simp [huL'.ne', (Real.exp_pos 1).ne', (Real.exp_pos (velocity uL / a)).ne']

/-- Supersonic closed-form formula for $\bar{\rho}(u_\ell)$ when $v(u_\ell) > a$. -/
theorem maxFlowRho_supersonic {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hvel : a < velocity uL) :
    maxFlowRho a uL =
      uL.1 * ((velocity uL / a + Real.sqrt ((velocity uL / a) ^ 2 + 3)) / 3) ^ 2 :=
  ((maxFlowRho_spec ha huL).2.2.2.2.2 hvel).1

/-- Strict density increase $\rho_\ell < \bar{\rho}(u_\ell)$ for supersonic $u_\ell$. -/
theorem fst_lt_maxFlowRho_of_gt {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hvel : a < velocity uL) : uL.1 < maxFlowRho a uL :=
  ((maxFlowRho_spec ha huL).2.2.2.2.2 hvel).2.1

/-- Strict supersonic outflow $v(\bar{u}(u_\ell)) > a$ when $v(u_\ell) > a$. -/
theorem velocity_maxFlowState_of_gt {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hvel : a < velocity uL) : a < velocity (maxFlowState a uL) := by
  have huL' := mem_stateDomain_iff.mp huL
  obtain ⟨hρ_val, hlt, hs1, hm_eq⟩ := (maxFlowRho_spec ha huL).2.2.2.2.2 hvel
  set s := (velocity uL / a + Real.sqrt ((velocity uL / a) ^ 2 + 3)) / 3
  have hs0 : 0 < s := zero_lt_one.trans hs1
  rw [velocity_def, maxFlowState_fst, maxFlowState_snd, maxFlowQ_def, forwardLaxCurve_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge, shockCurve_def, pow_one,
    mul_div_cancel_right₀ _ (huL'.trans hlt).ne', hρ_val, mul_div_cancel_left₀ _ huL'.ne',
    Real.sqrt_sq hs0.le, show uL.1 / (uL.1 * s ^ 2) = (s⁻¹) ^ 2 by field_simp [huL'.ne'],
    Real.sqrt_sq (inv_pos.mpr hs0).le,
    show velocity uL = a * (3 / 2 * s - 1 / 2 * s⁻¹) by rw [← hm_eq, mul_div_cancel₀ _ ha.ne']]
  have hs_gt : 2 < s + s⁻¹ := by
    have hsq : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs1.ne')
    rw [show s + s⁻¹ = (s ^ 2 + 1) / s by field_simp [hs0.ne'], lt_div_iff₀ hs0]; nlinarith
  nlinarith

/-- Positivity $\bar{\rho}(u_\ell) > 0$. -/
theorem maxFlowRho_pos {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    0 < maxFlowRho a uL := (maxFlowRho_spec ha huL).1

/-- $\bar{u}(u_\ell) \in \Omega$. -/
theorem maxFlowState_mem_stateDomain {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    maxFlowState a uL ∈ stateDomain := by
  rw [mem_stateDomain_iff, maxFlowState_fst]; exact maxFlowRho_pos ha huL

/-- $\bar{u}(u_\ell) \in \mathsf{FL}_1^{u_\ell}$. -/
theorem maxFlowState_mem_forwardLaxGraph {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) : maxFlowState a uL ∈ forwardLaxGraph a 1 uL := by
  rw [mem_forwardLaxGraph_iff, maxFlowState_fst, maxFlowState_snd]
  exact ⟨maxFlowRho_pos ha huL, maxFlowQ_def a uL⟩

/-- Vanishing of the derivative $(\mathcal{FL}_1^{u_\ell})'(\bar{\rho}(u_\ell)) = 0$. -/
theorem deriv_forwardLaxCurve_one_maxFlowRho {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) : deriv (forwardLaxCurve a 1 uL) (maxFlowRho a uL) = 0 :=
  (maxFlowRho_spec ha huL).2.1

/-- $\mathcal{FL}_1^{u_\ell}$ is strictly increasing on $(0, \bar{\rho}(u_\ell)]$. -/
theorem strictMonoOn_forwardLaxCurve_one_Ioc {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) : StrictMonoOn (forwardLaxCurve a 1 uL) (Ioc 0 (maxFlowRho a uL)) :=
  (maxFlowRho_spec ha huL).2.2.1

/-- $\mathcal{FL}_1^{u_\ell}$ is strictly decreasing on $[\bar{\rho}(u_\ell), +\infty)$. -/
theorem strictAntiOn_forwardLaxCurve_one_Ici {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) : StrictAntiOn (forwardLaxCurve a 1 uL) (Ici (maxFlowRho a uL)) :=
  (maxFlowRho_spec ha huL).2.2.2.1

/-- Global upper bound $\mathcal{FL}_1^{u_\ell}(\rho) \le \bar{q}(u_\ell)$ for $\rho > 0$. -/
theorem forwardLaxCurve_one_le_maxFlowQ {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) : forwardLaxCurve a 1 uL ρ ≤ maxFlowQ a uL := by
  rw [maxFlowQ_def]
  rcases le_or_gt ρ (maxFlowRho a uL) with hle | hgt
  · exact (strictMonoOn_forwardLaxCurve_one_Ioc ha huL).monotoneOn ⟨hρ, hle⟩
      ⟨maxFlowRho_pos ha huL, le_rfl⟩ hle
  · exact (strictAntiOn_forwardLaxCurve_one_Ici ha huL le_rfl hgt.le hgt).le

/-- Strict upper bound $\mathcal{FL}_1^{u_\ell}(\rho) < \bar{q}(u_\ell)$ for
$\rho \neq \bar{\rho}(u_\ell)$. -/
theorem forwardLaxCurve_one_lt_maxFlowQ {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    {ρ : ℝ} (hρ : 0 < ρ) (hne : ρ ≠ maxFlowRho a uL) :
    forwardLaxCurve a 1 uL ρ < maxFlowQ a uL := by
  rw [maxFlowQ_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_forwardLaxCurve_one_Ioc ha huL ⟨hρ, hlt.le⟩
      ⟨maxFlowRho_pos ha huL, le_rfl⟩ hlt
  · exact strictAntiOn_forwardLaxCurve_one_Ici ha huL le_rfl hgt.le hgt

/-- Base momentum bound $q_\ell \le \bar{q}(u_\ell)$. -/
theorem snd_le_maxFlowQ {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    uL.2 ≤ maxFlowQ a uL :=
  forwardLaxCurve_eq_self (a := a) (i := 1) huL ▸
    forwardLaxCurve_one_le_maxFlowQ ha huL (mem_stateDomain_iff.mp huL)

/-- Strict positivity $\bar{q}(u_\ell) > 0$. -/
theorem maxFlowQ_pos {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    0 < maxFlowQ a uL := by
  have huL' := mem_stateDomain_iff.mp huL
  by_cases hvel : velocity uL ≤ a
  · rw [maxFlowQ_subsonic ha huL hvel, subsonicDemand_def]; positivity
  · have h := lt_of_not_ge hvel; rw [velocity_def, lt_div_iff₀ huL'] at h
    exact (show 0 < uL.2 by nlinarith).trans_le (snd_le_maxFlowQ ha huL)

/-- Characterization $v(\bar{u}(u_\ell)) > a \iff v(u_\ell) > a$. -/
theorem velocity_maxFlowState_gt_iff {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    a < velocity (maxFlowState a uL) ↔ a < velocity uL :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ by linarith [velocity_maxFlowState_of_le ha huL hle],
    velocity_maxFlowState_of_gt ha huL⟩

/-- Characterization $v(\bar{u}(u_\ell)) = a \iff v(u_\ell) \le a$. -/
theorem velocity_maxFlowState_eq_iff {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    velocity (maxFlowState a uL) = a ↔ velocity uL ≤ a :=
  ⟨fun h ↦ le_of_not_gt fun hgt ↦ by linarith [velocity_maxFlowState_of_gt ha huL hgt],
    velocity_maxFlowState_of_le ha huL⟩

/-- Fixed-point characterization $\bar{u}(u_\ell) = u_\ell \iff v(u_\ell) = a$. -/
theorem maxFlowState_eq_self_iff {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    maxFlowState a uL = uL ↔ velocity uL = a := by
  refine ⟨fun heq ↦ ?_, fun hvel ↦ ?_⟩
  · have hρ : maxFlowRho a uL = uL.1 := by simpa [maxFlowState_fst] using congrArg Prod.fst heq
    have hd := deriv_forwardLaxCurve_one_maxFlowRho ha huL
    rw [hρ, deriv_forwardLaxCurve_self (Or.inl rfl) huL, charSpeed_one] at hd; linarith
  · have hρ : maxFlowRho a uL = uL.1 := by
      rw [maxFlowRho_subsonic ha huL hvel.le, hvel, div_self ha.ne', sub_self, Real.exp_zero,
        mul_one]
    exact Prod.ext (by simp [maxFlowState_fst, hρ])
      (by simp [maxFlowState_snd, maxFlowQ_def, hρ, forwardLaxCurve_eq_self huL])

/-! ### Section 4: Lax Intersection State `laxIntersectionState` (`d:notation` item 2) -/

private lemma exists_root_of_tendsto_zero_of_deriv_atBot {g : ℝ → ℝ}
    (hcont : ContinuousOn g (Ioi 0)) (hdiff : ∀ x > 0, HasDerivAt g (deriv g x) x)
    (hlim0 : Tendsto g (𝓝[>] 0) (𝓝 0)) (hdlim : Tendsto (deriv g) (𝓝[>] 0) atBot)
    (hg_top : Tendsto g atTop atTop) : ∃ ρ₀ > 0, g ρ₀ = 0 := by
  obtain ⟨δ, hδ_pos, hδ_neg⟩ : ∃ δ > 0, ∀ x ∈ Ioo 0 δ, deriv g x < -1 := by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hdlim (Iio_mem_atBot (-1)))
    exact ⟨δ, hδ_pos, fun x hx ↦ hball ⟨by simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2,
      hx.1⟩⟩
  set y := δ / 2; have hy_pos : 0 < y := half_pos hδ_pos
  have hev : ∀ᶠ ε in 𝓝[>] 0, g y + y / 2 ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hy_pos))]
      with ε hε0 hεy
    have hlt : ε < y := (Set.mem_Iio.mp hεy).trans (half_lt_self hy_pos)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (deriv g) hlt
      (hcont.mono fun _ h ↦ hε0.trans_le h.1) fun z hz ↦ hdiff z (hε0.trans hz.1)
    have hd : (g y - g ε) / (y - ε) < -1 :=
      hslope ▸ hδ_neg c ⟨hε0.trans hc.1, hc.2.trans (half_lt_self hδ_pos)⟩
    rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hd; linarith [Set.mem_Iio.mp hεy]
  obtain ⟨M, hMy, hM⟩ := ((eventually_ge_atTop y).and (hg_top.eventually_ge_atTop (1 : ℝ))).exists
  obtain ⟨ρ₀, hρ₀, heq⟩ := intermediate_value_Icc hMy (hcont.mono fun _ h ↦ hy_pos.trans_le h.1)
    ⟨(by linarith [ge_of_tendsto hlim0 hev] : g y ≤ 0), by linarith⟩
  exact ⟨ρ₀, hy_pos.trans_le hρ₀.1, heq⟩

private lemma strictConvexOn_pos_comb {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ioi 0) f)
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y) (hxz : x < z) (hzy : z < y) :
    f z < (1 - (z - x) / (y - x)) * f x + ((z - x) / (y - x)) * f y := by
  set t := (z - x) / (y - x)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hxz) (sub_pos.mpr hxy)
  have ht1 : 0 < 1 - t := by rw [sub_pos, div_lt_one (sub_pos.mpr hxy)]; linarith
  have hsc := hf.2 hx hy hxy.ne ht1 ht0 (by ring)
  rwa [show (1 - t) • x + t • y = z by
      dsimp [t, smul_eq_mul]; field_simp [(sub_pos.mpr hxy).ne']; ring,
    smul_eq_mul, smul_eq_mul] at hsc

private lemma strictConvexOn_lt_gt_of_tendsto_zero {f : ℝ → ℝ}
    (hf_conv : StrictConvexOn ℝ (Ioi 0) f) (hf_lim0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    {q₀ ρ₀ : ℝ} (hq₀ : 0 ≤ q₀) (hρ₀ : 0 < ρ₀) (hfρ₀ : f ρ₀ = q₀) :
    (∀ ρ, 0 < ρ → ρ < ρ₀ → f ρ < q₀) ∧ (∀ ρ, ρ₀ < ρ → q₀ < f ρ) := by
  have hle : ∀ r, 0 < r → r < ρ₀ → f r ≤ q₀ := fun r hr0 hrρ ↦ by
    have hdiv : Tendsto (fun ε ↦ (r - ε) / (ρ₀ - ε)) (𝓝[>] 0) (𝓝 (r / ρ₀)) := by
      simpa [Pi.div_def] using (tendsto_const_nhds.sub continuousWithinAt_id.tendsto).div
        (tendsto_const_nhds.sub continuousWithinAt_id.tendsto) (sub_ne_zero.mpr hρ₀.ne')
    have htend : Tendsto (fun ε ↦ (1 - (r - ε) / (ρ₀ - ε)) * f ε + ((r - ε) / (ρ₀ - ε)) * q₀)
        (𝓝[>] 0) (𝓝 ((r / ρ₀) * q₀)) := by
      simpa using ((tendsto_const_nhds.sub hdiv).mul hf_lim0).add (hdiv.mul_const q₀)
    have hev : ∀ᶠ ε in 𝓝[>] 0, f r ≤
        (1 - (r - ε) / (ρ₀ - ε)) * f ε + ((r - ε) / (ρ₀ - ε)) * q₀ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with ε hε0 hεr
      have hsc := strictConvexOn_pos_comb hf_conv hε0 hρ₀ (hrρ.trans' hεr) hεr hrρ
      rw [hfρ₀] at hsc; exact hsc.le
    exact (ge_of_tendsto htend hev).trans (mul_le_of_le_one_left hq₀ ((div_le_one hρ₀).mpr hrρ.le))
  have hlt : ∀ ρ, 0 < ρ → ρ < ρ₀ → f ρ < q₀ := fun ρ hρ0 hρlt ↦ by
    have hfr := hle (ρ / 2) (half_pos hρ0) ((half_lt_self hρ0).trans hρlt)
    have hsc := strictConvexOn_pos_comb hf_conv (half_pos hρ0) hρ₀
      ((half_lt_self hρ0).trans hρlt) (half_lt_self hρ0) hρlt
    have hs1 : 0 ≤ 1 - (ρ - ρ / 2) / (ρ₀ - ρ / 2) := by
      rw [sub_nonneg, div_le_one (sub_pos.mpr ((half_lt_self hρ0).trans hρlt))]; linarith
    have hm := mul_le_mul_of_nonneg_left hfr hs1; rw [hfρ₀] at hsc; linarith
  refine ⟨hlt, fun ρ hρgt ↦ ?_⟩
  have hfr := hlt (ρ₀ / 2) (half_pos hρ₀) (half_lt_self hρ₀)
  have hsc := strictConvexOn_pos_comb hf_conv (half_pos hρ₀) (hρ₀.trans hρgt)
    ((half_lt_self hρ₀).trans hρgt) (half_lt_self hρ₀) hρgt
  have hs0 : 0 < (ρ₀ - ρ₀ / 2) / (ρ - ρ₀ / 2) :=
    div_pos (sub_pos.mpr (half_lt_self hρ₀)) (sub_pos.mpr ((half_lt_self hρ₀).trans hρgt))
  have hs1 : 0 < 1 - (ρ₀ - ρ₀ / 2) / (ρ - ρ₀ / 2) := by
    rw [sub_pos, div_lt_one (sub_pos.mpr ((half_lt_self hρ₀).trans hρgt))]; linarith
  have hm := mul_lt_mul_of_pos_left hfr hs1; rw [hfρ₀] at hsc; nlinarith

private lemma laxIntersectionRho_spec {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    0 < laxIntersectionRho a uL uR ∧
      forwardLaxCurve a 1 uL (laxIntersectionRho a uL uR) =
        backwardLaxCurve a 2 uR (laxIntersectionRho a uL uR) ∧
      (∀ ρ, 0 < ρ → ρ < laxIntersectionRho a uL uR →
        backwardLaxCurve a 2 uR ρ < forwardLaxCurve a 1 uL ρ) ∧
      (∀ ρ, laxIntersectionRho a uL uR < ρ →
        forwardLaxCurve a 1 uL ρ < backwardLaxCurve a 2 uR ρ) := by
  let g := fun ρ ↦ backwardLaxCurve a 2 uR ρ - forwardLaxCurve a 1 uL ρ
  have hg_lim0 : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [g] using (tendsto_backwardLaxCurve_zero a (Or.inr rfl) huR).sub
      (tendsto_forwardLaxCurve_zero a (Or.inl rfl) huL)
  have hg_dlim : Tendsto (deriv g) (𝓝[>] 0) atBot := by
    refine ((tendsto_deriv_backwardLaxCurve_zero_two ha huR).atBot_add_atBot
      (tendsto_neg_atTop_atBot.comp (tendsto_deriv_forwardLaxCurve_zero_one ha huL))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [show deriv g ρ = deriv (backwardLaxCurve a 2 uR) ρ - deriv (forwardLaxCurve a 1 uL) ρ from
      deriv_sub (diffAt_bl2 huR hρ) (diffAt_fl1 huL hρ), sub_eq_add_neg]; rfl
  have hg_top : Tendsto g atTop atTop := by
    simpa [g, sub_eq_add_neg] using (tendsto_backwardLaxCurve_atTop_two ha huR).atTop_add_atTop
      (tendsto_neg_atBot_atTop.comp (tendsto_forwardLaxCurve_atTop_one ha huL))
  obtain ⟨ρ₀, hρ₀, hρ₀_eq⟩ := exists_root_of_tendsto_zero_of_deriv_atBot
    ((contDiffOn_two_backwardLaxCurve a (Or.inr rfl) huR).continuousOn.sub
      (contDiffOn_two_forwardLaxCurve a (Or.inl rfl) huL).continuousOn)
    (fun ρ hρ ↦ ((diffAt_bl2 huR hρ).sub (diffAt_fl1 huL hρ)).hasDerivAt) hg_lim0 hg_dlim hg_top
  obtain ⟨hlt, hgt⟩ := strictConvexOn_lt_gt_of_tendsto_zero ((strictConvexOn_backwardLaxCurve_two
    ha huR).sub (strictConcaveOn_forwardLaxCurve_one ha huL)) hg_lim0 le_rfl hρ₀ hρ₀_eq
  have heq : forwardLaxCurve a 1 uL ρ₀ = backwardLaxCurve a 2 uR ρ₀ := (sub_eq_zero.mp hρ₀_eq).symm
  have hset : {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = backwardLaxCurve a 2 uR ρ} = {ρ₀} := by
    ext ρ; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hρ, hρ_eq⟩ ↦ ?_, fun h ↦ h ▸ ⟨hρ₀, heq⟩⟩
    rcases lt_trichotomy ρ ρ₀ with h1 | rfl | h2
    · exact absurd hρ_eq (sub_neg.mp (hlt ρ hρ h1)).ne'
    · rfl
    · exact absurd hρ_eq (sub_pos.mp (hgt ρ h2)).ne
  rw [show laxIntersectionRho a uL uR = ρ₀ by rw [laxIntersectionRho_def, hset, csSup_singleton]]
  exact ⟨hρ₀, heq, fun ρ h0 h1 ↦ sub_neg.mp (hlt ρ h0 h1), fun ρ h1 ↦ sub_pos.mp (hgt ρ h1)⟩

/-- Uniqueness of $\tilde{\rho}(u_\ell, u_r)$. -/
theorem laxIntersectionRho_unique {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {ρ : ℝ} (hρ : 0 < ρ)
    (heq : forwardLaxCurve a 1 uL ρ = backwardLaxCurve a 2 uR ρ) :
    ρ = laxIntersectionRho a uL uR := by
  obtain ⟨_, _, hlt, hgt⟩ := laxIntersectionRho_spec ha huL huR
  rcases lt_trichotomy ρ (laxIntersectionRho a uL uR) with h1 | rfl | h2
  · exact absurd heq (hlt ρ hρ h1).ne'
  · rfl
  · exact absurd heq (hgt ρ h2).ne

/-- Existence and uniqueness of $\tilde{\rho}(u_\ell, u_r) \in (0, +\infty)$. -/
theorem existsUnique_laxIntersection {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    ∃! ρ : ℝ, 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = backwardLaxCurve a 2 uR ρ :=
  let ⟨hpos, heq, _⟩ := laxIntersectionRho_spec ha huL huR
  ⟨laxIntersectionRho a uL uR, ⟨hpos, heq⟩, fun _ h ↦ laxIntersectionRho_unique ha huL huR h.1 h.2⟩

/-- Positivity $\tilde{\rho}(u_\ell, u_r) > 0$. -/
theorem laxIntersectionRho_pos {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) : 0 < laxIntersectionRho a uL uR :=
  (laxIntersectionRho_spec ha huL huR).1

/-- $\tilde{q}(u_\ell, u_r) = \mathcal{BL}_2^{u_r}(\tilde{\rho}(u_\ell, u_r))$. -/
theorem laxIntersectionQ_eq_backward {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    laxIntersectionQ a uL uR = backwardLaxCurve a 2 uR (laxIntersectionRho a uL uR) := by
  rw [laxIntersectionQ_def]; exact (laxIntersectionRho_spec ha huL huR).2.1

/-- $\tilde{u}(u_\ell, u_r) \in \Omega$. -/
theorem laxIntersectionState_mem_stateDomain {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    laxIntersectionState a uL uR ∈ stateDomain := by
  rw [mem_stateDomain_iff, laxIntersectionState_fst]; exact laxIntersectionRho_pos ha huL huR

/-- $\tilde{u}(u_\ell, u_r) \in \mathsf{FL}_1^{u_\ell}$. -/
theorem laxIntersectionState_mem_forwardLaxGraph {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    laxIntersectionState a uL uR ∈ forwardLaxGraph a 1 uL := by
  rw [mem_forwardLaxGraph_iff, laxIntersectionState_fst, laxIntersectionState_snd]
  exact ⟨laxIntersectionRho_pos ha huL huR, laxIntersectionQ_def a uL uR⟩

/-- $\tilde{u}(u_\ell, u_r) \in \mathsf{BL}_2^{u_r}$. -/
theorem laxIntersectionState_mem_backwardLaxGraph {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) :
    laxIntersectionState a uL uR ∈ backwardLaxGraph a 2 uR := by
  rw [mem_backwardLaxGraph_iff, laxIntersectionState_fst, laxIntersectionState_snd]
  exact ⟨laxIntersectionRho_pos ha huL huR, laxIntersectionQ_eq_backward ha huL huR⟩

/-- Uniqueness of $\tilde{u}(u_\ell, u_r)$ in $\mathsf{FL}_1^{u_\ell} \cap \mathsf{BL}_2^{u_r}$. -/
theorem laxIntersectionState_unique {a : ℝ} (ha : 0 < a) {uL uR u : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain)
    (h1 : u ∈ forwardLaxGraph a 1 uL) (h2 : u ∈ backwardLaxGraph a 2 uR) :
    u = laxIntersectionState a uL uR := by
  rw [mem_forwardLaxGraph_iff] at h1; rw [mem_backwardLaxGraph_iff] at h2
  have hρ := laxIntersectionRho_unique ha huL huR h1.1 (h1.2.symm.trans h2.2)
  exact Prod.ext (by simp [laxIntersectionState_fst, hρ])
    (by simp [laxIntersectionState_snd, laxIntersectionQ_def, h1.2, hρ])

/-- Ordering $\rho < \tilde{\rho}(u_\ell, u_r) \iff
\mathcal{BL}_2^{u_r}(\rho) < \mathcal{FL}_1^{u_\ell}(\rho)$. -/
theorem lt_laxIntersectionRho_iff {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ < laxIntersectionRho a uL uR ↔ backwardLaxCurve a 2 uR ρ < forwardLaxCurve a 1 uL ρ := by
  obtain ⟨_, heq, hlt, hgt⟩ := laxIntersectionRho_spec ha huL huR
  refine ⟨hlt ρ hρ, fun h ↦ ?_⟩
  rcases lt_trichotomy ρ (laxIntersectionRho a uL uR) with h1 | h1 | h1
  · exact h1
  · rw [h1, heq] at h; exact absurd h (lt_irrefl _)
  · exact absurd (hgt ρ h1) h.not_gt

/-- Ordering $\tilde{\rho}(u_\ell, u_r) < \rho \iff
\mathcal{FL}_1^{u_\ell}(\rho) < \mathcal{BL}_2^{u_r}(\rho)$. -/
theorem laxIntersectionRho_lt_iff {a : ℝ} (ha : 0 < a) {uL uR : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (huR : uR ∈ stateDomain) {ρ : ℝ} (hρ : 0 < ρ) :
    laxIntersectionRho a uL uR < ρ ↔ forwardLaxCurve a 1 uL ρ < backwardLaxCurve a 2 uR ρ := by
  obtain ⟨_, heq, hlt, hgt⟩ := laxIntersectionRho_spec ha huL huR
  refine ⟨hgt ρ, fun h ↦ ?_⟩
  rcases lt_trichotomy (laxIntersectionRho a uL uR) ρ with h1 | h1 | h1
  · exact h1
  · rw [← h1, heq] at h; exact absurd h (lt_irrefl _)
  · exact absurd (hlt ρ hρ h1) h.not_gt

/-! ### Section 5: `hatState`, `checkState`, and `sonicState` (`d:notation` items 3–5) -/

private lemma hatRho_spec {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) :
    IsGreatest {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = q₀} (hatRho a q₀ uL) ∧
      maxFlowRho a uL ≤ hatRho a q₀ uL := by
  have hρBar := maxFlowRho_pos ha huL
  suffices h : ∃ ρHat, IsGreatest {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = q₀} ρHat ∧
      maxFlowRho a uL ≤ ρHat by
    obtain ⟨ρHat, hG, hge⟩ := h
    rw [show hatRho a q₀ uL = ρHat by rw [hatRho_def, hG.csSup_eq]]; exact ⟨hG, hge⟩
  rcases eq_or_lt_of_le hq₀ with rfl | hq_lt
  · refine ⟨maxFlowRho a uL, ⟨⟨hρBar, (maxFlowQ_def a uL).symm⟩, fun ρ hρ ↦ ?_⟩, le_rfl⟩
    by_contra hlt
    exact absurd hρ.2 (forwardLaxCurve_one_lt_maxFlowQ ha huL hρ.1 (ne_of_gt (not_le.mp hlt))).ne
  · obtain ⟨R, hRge, hRM⟩ := ((eventually_ge_atTop (maxFlowRho a uL)).and
      ((tendsto_forwardLaxCurve_atTop_one ha huL) (Iic_mem_atBot (q₀ - 1)))).exists
    obtain ⟨ρHat, hρ_mem, hρ_eq⟩ := intermediate_value_Icc' hRge
      ((contDiffOn_two_forwardLaxCurve a (Or.inl rfl) huL).continuousOn.mono
        fun _ h ↦ hρBar.trans_le h.1)
      ⟨by linarith [Set.mem_Iic.mp hRM], (maxFlowQ_def a uL ▸ hq_lt).le⟩
    refine ⟨ρHat, ⟨⟨hρBar.trans_le hρ_mem.1, hρ_eq⟩, fun ρ hρ ↦ ?_⟩, hρ_mem.1⟩
    rcases le_or_gt ρ (maxFlowRho a uL) with hle | hgt
    · exact hle.trans hρ_mem.1
    · rcases lt_trichotomy ρ ρHat with h1 | rfl | h2
      · exact h1.le
      · exact le_rfl
      · exact absurd (hρ.2.trans hρ_eq.symm)
          ((strictAntiOn_forwardLaxCurve_one_Ici ha huL) hρ_mem.1 hgt.le h2).ne

/-- $\hat{\rho}(q_o, u_\ell)$ is the greatest positive root of
$\mathcal{FL}_1^{u_\ell}(\rho) = q_o$. -/
theorem hatRho_isGreatest {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) :
    IsGreatest {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 uL ρ = q₀} (hatRho a q₀ uL) :=
  (hatRho_spec ha huL hq₀).1

/-- Positivity $\hat{\rho}(q_o, u_\ell) > 0$. -/
theorem hatRho_pos {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) : 0 < hatRho a q₀ uL :=
  (hatRho_isGreatest ha huL hq₀).1.1

/-- Value $\mathcal{FL}_1^{u_\ell}(\hat{\rho}(q_o, u_\ell)) = q_o$. -/
theorem forwardLaxCurve_one_hatRho {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) : forwardLaxCurve a 1 uL (hatRho a q₀ uL) = q₀ :=
  (hatRho_isGreatest ha huL hq₀).1.2

/-- Lower bound $\bar{\rho}(u_\ell) \le \hat{\rho}(q_o, u_\ell)$. -/
theorem maxFlowRho_le_hatRho {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) : maxFlowRho a uL ≤ hatRho a q₀ uL :=
  (hatRho_spec ha huL hq₀).2

/-- Equality $\hat{\rho}(q_o, u_\ell) = \bar{\rho}(u_\ell) \iff q_o = \bar{q}(u_\ell)$. -/
theorem hatRho_eq_maxFlowRho_iff {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) : hatRho a q₀ uL = maxFlowRho a uL ↔ q₀ = maxFlowQ a uL :=
  ⟨fun h ↦ by rw [← forwardLaxCurve_one_hatRho ha huL hq₀, h, maxFlowQ_def],
   fun h ↦ le_antisymm (by
     by_contra hlt
     have := forwardLaxCurve_one_lt_maxFlowQ ha huL (hatRho_pos ha huL hq₀)
       (ne_of_gt (not_le.mp hlt))
     linarith [forwardLaxCurve_one_hatRho ha huL hq₀]) (maxFlowRho_le_hatRho ha huL hq₀)⟩

/-- Strict bound $\bar{\rho}(u_\ell) < \hat{\rho}(q_o, u_\ell)$ when $q_o < \bar{q}(u_\ell)$. -/
theorem maxFlowRho_lt_hatRho_of_lt {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ < maxFlowQ a uL) : maxFlowRho a uL < hatRho a q₀ uL :=
  lt_of_le_of_ne (maxFlowRho_le_hatRho ha huL hq₀.le)
    (Ne.symm (mt (hatRho_eq_maxFlowRho_iff ha huL hq₀.le).mp hq₀.ne))

/-- $\hat{u}(q_o, u_\ell) \in \Omega$. -/
theorem hatState_mem_stateDomain {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) : hatState a q₀ uL ∈ stateDomain := by
  rw [mem_stateDomain_iff, hatState_fst]; exact hatRho_pos ha huL hq₀

/-- $\hat{u}(q_o, u_\ell) \in \mathsf{FL}_1^{u_\ell}$. -/
theorem hatState_mem_forwardLaxGraph {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) : hatState a q₀ uL ∈ forwardLaxGraph a 1 uL := by
  rw [mem_forwardLaxGraph_iff, hatState_fst, hatState_snd]
  exact ⟨hatRho_pos ha huL hq₀, (forwardLaxCurve_one_hatRho ha huL hq₀).symm⟩

/-- Uniqueness of $\hat{\rho}(q_o, u_\ell)$ on $[\bar{\rho}(u_\ell), +\infty)$. -/
theorem hatRho_unique_of_ge {a q₀ ρ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) (hge : maxFlowRho a uL ≤ ρ)
    (heq : forwardLaxCurve a 1 uL ρ = q₀) : ρ = hatRho a q₀ uL :=
  (strictAntiOn_forwardLaxCurve_one_Ici ha huL).injOn hge (maxFlowRho_le_hatRho ha huL hq₀)
    (heq.trans (forwardLaxCurve_one_hatRho ha huL hq₀).symm)

/-- Ordering $\rho \le \hat{\rho}(q_o, u_\ell) \iff q_o \le \mathcal{FL}_1^{u_\ell}(\rho)$ on
$[\bar{\rho}(u_\ell), +\infty)$. -/
theorem le_hatRho_iff_of_ge {a q₀ ρ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) (hge : maxFlowRho a uL ≤ ρ) :
    ρ ≤ hatRho a q₀ uL ↔ q₀ ≤ forwardLaxCurve a 1 uL ρ := by
  have h := (strictAntiOn_forwardLaxCurve_one_Ici ha huL).le_iff_ge
    (maxFlowRho_le_hatRho ha huL hq₀) hge
  rw [forwardLaxCurve_one_hatRho ha huL hq₀] at h; exact h.symm

/-- Strict ordering $\rho < \hat{\rho}(q_o, u_\ell) \iff q_o < \mathcal{FL}_1^{u_\ell}(\rho)$ on
$[\bar{\rho}(u_\ell), +\infty)$. -/
theorem lt_hatRho_iff_of_ge {a q₀ ρ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain)
    (hq₀ : q₀ ≤ maxFlowQ a uL) (hge : maxFlowRho a uL ≤ ρ) :
    ρ < hatRho a q₀ uL ↔ q₀ < forwardLaxCurve a 1 uL ρ := by
  have h := (strictAntiOn_forwardLaxCurve_one_Ici ha huL).lt_iff_gt
    (maxFlowRho_le_hatRho ha huL hq₀) hge
  rw [forwardLaxCurve_one_hatRho ha huL hq₀] at h; exact h.symm

/-- $q_o \mapsto \hat{\rho}(q_o, u_\ell)$ is strictly decreasing on $(-\infty, \bar{q}(u_\ell)]$. -/
theorem strictAntiOn_hatRho {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ} (huL : uL ∈ stateDomain) :
    StrictAntiOn (fun q₀ ↦ hatRho a q₀ uL) (Iic (maxFlowQ a uL)) := by
  intro q₁ hq₁ q₂ hq₂ hq_lt; by_contra hle
  have hanti := (strictAntiOn_forwardLaxCurve_one_Ici ha huL).antitoneOn
    (maxFlowRho_le_hatRho ha huL hq₁) (maxFlowRho_le_hatRho ha huL hq₂) (not_lt.mp hle)
  rw [forwardLaxCurve_one_hatRho ha huL hq₁, forwardLaxCurve_one_hatRho ha huL hq₂] at hanti
  exact not_lt_of_ge hanti hq_lt

/-- Zero velocity $v(\hat{u}(0, u_\ell)) = 0$. -/
theorem velocity_hatState_zero (a : ℝ) (uL : ℝ × ℝ) : velocity (hatState a 0 uL) = 0 := by
  rw [velocity_def, hatState_snd, zero_div]

/-- For supersonic $u_\ell$, $\rho_\ell < \bar{\rho}(u_\ell) < \hat{\rho}(q_\ell, u_\ell)$. -/
theorem uL_fst_lt_hatRho_snd_of_supersonic {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hvel : a < velocity uL) :
    uL.1 < maxFlowRho a uL ∧ maxFlowRho a uL < hatRho a uL.2 uL := by
  have hlt := fst_lt_maxFlowRho_of_gt ha huL hvel
  exact ⟨hlt, maxFlowRho_lt_hatRho_of_lt ha huL (forwardLaxCurve_eq_self (a := a) (i := 1) huL ▸
    forwardLaxCurve_one_lt_maxFlowQ ha huL (mem_stateDomain_iff.mp huL) hlt.ne)⟩

/-- Velocity $\rho \mapsto \mathcal{FL}_1^{u_o}(\rho) / \rho$ is strictly decreasing on
$(0, +\infty)$. -/
theorem strictAntiOn_velocity_forwardLaxCurve_one {a : ℝ} (ha : 0 < a) {u₀ : ℝ × ℝ}
    (hu₀ : u₀ ∈ stateDomain) : StrictAntiOn (fun ρ ↦ forwardLaxCurve a 1 u₀ ρ / ρ) (Ioi 0) := by
  have hu₀' := mem_stateDomain_iff.mp hu₀
  refine strictAntiOn_glue hu₀' (fun x hx y hy hxy ↦ ?_) (fun x hx y hy hxy ↦ ?_)
  · simp only [forwardLaxCurve_one, hx.2, hy.2, ↓reduceIte, rarefactionCurve_def, pow_one,
      mul_div_cancel_right₀ _ hx.1.ne', mul_div_cancel_right₀ _ hy.1.ne']
    have := Real.log_lt_log (div_pos hx.1 hu₀') (div_lt_div_of_pos_right hxy hu₀'); nlinarith
  · have hgt : ∀ {ρ}, u₀.1 < ρ → forwardLaxCurve a 1 u₀ ρ / ρ =
        velocity u₀ - a * (Real.sqrt (ρ / u₀.1) - Real.sqrt (u₀.1 / ρ)) := fun {ρ} h ↦ by
      simp only [forwardLaxCurve_one, not_le.mpr h, ↓reduceIte, shockCurve_def, pow_one,
        mul_div_cancel_right₀ _ (hu₀'.trans h).ne']; ring
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx'
    · rw [forwardLaxCurve_eq_self hu₀, ← velocity_def, hgt (hx.trans_lt hxy)]
      have hs1 := Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hu₀').mpr (hx.trans_lt hxy))
      have hs2 := Real.sqrt_lt_sqrt (div_pos hu₀' (hu₀'.trans_le hy)).le
        ((div_lt_one (hu₀'.trans_le hy)).mpr (hx.trans_lt hxy))
      simp only [Real.sqrt_one] at hs1 hs2; nlinarith
    · rw [hgt hx', hgt (hx'.trans hxy)]
      have := Real.sqrt_lt_sqrt (div_pos (hu₀'.trans hx') hu₀').le
        (div_lt_div_of_pos_right hxy hu₀')
      have := Real.sqrt_lt_sqrt (div_pos hu₀' (hu₀'.trans_le hy)).le
        (div_lt_div_of_pos_left hu₀' (hu₀'.trans hx') hxy)
      nlinarith

/-- Subsonic outflow speed $v(\hat{u}(q_o, u_\ell)) < a$ when $v(u_\ell) \le a$ and
$q_o < \bar{q}(u_\ell)$. -/
theorem velocity_hatState_lt_of_le_of_lt {a q₀ : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) (hvel : velocity uL ≤ a) (hq₀ : q₀ < maxFlowQ a uL) :
    velocity (hatState a q₀ uL) < a := by
  have hanti := strictAntiOn_velocity_forwardLaxCurve_one ha huL
    (maxFlowRho_pos ha huL) (hatRho_pos ha huL hq₀.le) (maxFlowRho_lt_hatRho_of_lt ha huL hq₀)
  have hbar : forwardLaxCurve a 1 uL (maxFlowRho a uL) / maxFlowRho a uL = a := by
    rw [← maxFlowQ_def, ← maxFlowState_fst, ← maxFlowState_snd, ← velocity_def]
    exact velocity_maxFlowState_of_le ha huL hvel
  calc velocity (hatState a q₀ uL)
      = forwardLaxCurve a 1 uL (hatRho a q₀ uL) / hatRho a q₀ uL := by
        rw [velocity_def, hatState_fst, hatState_snd, forwardLaxCurve_one_hatRho ha huL hq₀.le]
    _ < forwardLaxCurve a 1 uL (maxFlowRho a uL) / maxFlowRho a uL := hanti
    _ = a := hbar

private lemma forwardLaxCurve_one_pos_of_le {a : ℝ} (ha : 0 < a) {uL : ℝ × ℝ}
    (huL : uL ∈ stateDomain) {ρ : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ maxFlowRho a uL) :
    0 < forwardLaxCurve a 1 uL ρ := by
  have hr0 : 0 < ρ / 2 := half_pos hρ; have hmono := strictMonoOn_forwardLaxCurve_one_Ioc ha huL
  have hev : ∀ᶠ ε in 𝓝[>] 0, forwardLaxCurve a 1 uL ε ≤ forwardLaxCurve a 1 uL (ρ / 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with ε hε0 hεr
    exact (hmono ⟨hε0, (Set.mem_Iio.mp hεr).le.trans ((half_lt_self hρ).le.trans hle)⟩
      ⟨hr0, (half_lt_self hρ).le.trans hle⟩ (Set.mem_Iio.mp hεr)).le
  exact (le_of_tendsto (tendsto_forwardLaxCurve_zero a (Or.inl rfl) huL) hev).trans_lt
    (hmono ⟨hr0, (half_lt_self hρ).le.trans hle⟩ ⟨hρ, hle⟩ (half_lt_self hρ))

private lemma checkRho_eq_hatRho_neg {a q₀ : ℝ} (uR : ℝ × ℝ) :
    checkRho a q₀ uR = hatRho a (-q₀) (uR.1, -uR.2) := by
  have hset : {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 2 uR ρ = q₀} =
      {ρ : ℝ | 0 < ρ ∧ forwardLaxCurve a 1 (uR.1, -uR.2) ρ = -q₀} := by
    ext ρ; simp only [Set.mem_ofPred_eq, forwardLaxCurve_one_neg_snd]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [checkRho_def, hatRho_def, hset]

/-- Existence of a unique global negative minimum $\rho_{\min} > 0$ of $\mathcal{BL}_2^{u_r}$. -/
theorem exists_min_backwardLaxCurve_two_neg {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) :
    ∃ ρMin > 0, backwardLaxCurve a 2 uR ρMin < 0 ∧
      StrictAntiOn (backwardLaxCurve a 2 uR) (Ioc 0 ρMin) ∧
      StrictMonoOn (backwardLaxCurve a 2 uR) (Ici ρMin) ∧
      ∀ ρ ∈ Ioc 0 ρMin, backwardLaxCurve a 2 uR ρ < 0 := by
  have huR' : (uR.1, -uR.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using huR
  refine ⟨maxFlowRho a (uR.1, -uR.2), maxFlowRho_pos ha huR', ?_, ?_, ?_, ?_⟩
  · have hq := maxFlowQ_pos ha huR'; rw [maxFlowQ_def, forwardLaxCurve_one_neg_snd] at hq; linarith
  · intro x hx y hy hxy; have h := strictMonoOn_forwardLaxCurve_one_Ioc ha huR' hx hy hxy
    rw [forwardLaxCurve_one_neg_snd, forwardLaxCurve_one_neg_snd] at h; linarith
  · intro x hx y hy hxy; have h := strictAntiOn_forwardLaxCurve_one_Ici ha huR' hx hy hxy
    rw [forwardLaxCurve_one_neg_snd, forwardLaxCurve_one_neg_snd] at h; linarith
  · intro ρ hρ; have hp := forwardLaxCurve_one_pos_of_le ha huR' hρ.1 hρ.2
    rw [forwardLaxCurve_one_neg_snd] at hp; linarith

private lemma checkRho_spec {a q₀ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hq₀ : 0 ≤ q₀) :
    0 < checkRho a q₀ uR ∧ backwardLaxCurve a 2 uR (checkRho a q₀ uR) = q₀ ∧
      ∀ ρ > 0, backwardLaxCurve a 2 uR ρ = q₀ → ρ = checkRho a q₀ uR := by
  have huR' : (uR.1, -uR.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using huR
  have hle : -q₀ ≤ maxFlowQ a (uR.1, -uR.2) := (neg_nonpos.mpr hq₀).trans (maxFlowQ_pos ha huR').le
  rw [checkRho_eq_hatRho_neg]
  refine ⟨hatRho_pos ha huR' hle, ?_, fun ρ hρ heq ↦ ?_⟩
  · have h := forwardLaxCurve_one_hatRho ha huR' hle
    rw [forwardLaxCurve_one_neg_snd] at h; linarith
  · have hge : maxFlowRho a (uR.1, -uR.2) ≤ ρ := by
      by_contra hlt; have hp := forwardLaxCurve_one_pos_of_le ha huR' hρ (not_le.mp hlt).le
      rw [forwardLaxCurve_one_neg_snd, heq] at hp; linarith
    exact hatRho_unique_of_ge ha huR' hle hge (by rw [forwardLaxCurve_one_neg_snd, heq])

/-- Existence and uniqueness of $\check{\rho}(q_o, u_r) > 0$ for $q_o \ge 0$. -/
theorem existsUnique_checkRho {a q₀ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hq₀ : 0 ≤ q₀) : ∃! ρ : ℝ, 0 < ρ ∧ backwardLaxCurve a 2 uR ρ = q₀ :=
  let ⟨hpos, heq, huniq⟩ := checkRho_spec ha huR hq₀
  ⟨checkRho a q₀ uR, ⟨hpos, heq⟩, fun ρ h ↦ huniq ρ h.1 h.2⟩

/-- Positivity $\check{\rho}(q_o, u_r) > 0$ for $q_o \ge 0$. -/
theorem checkRho_pos {a q₀ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hq₀ : 0 ≤ q₀) : 0 < checkRho a q₀ uR := (checkRho_spec ha huR hq₀).1

/-- Value $\mathcal{BL}_2^{u_r}(\check{\rho}(q_o, u_r)) = q_o$ for $q_o \ge 0$. -/
theorem backwardLaxCurve_two_checkRho {a q₀ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hq₀ : 0 ≤ q₀) : backwardLaxCurve a 2 uR (checkRho a q₀ uR) = q₀ :=
  (checkRho_spec ha huR hq₀).2.1

/-- $\check{u}(q_o, u_r) \in \Omega$ for $q_o \ge 0$. -/
theorem checkState_mem_stateDomain {a q₀ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hq₀ : 0 ≤ q₀) : checkState a q₀ uR ∈ stateDomain := by
  rw [mem_stateDomain_iff, checkState_fst]; exact checkRho_pos ha huR hq₀

/-- $\check{u}(q_o, u_r) \in \mathsf{BL}_2^{u_r}$ for $q_o \ge 0$. -/
theorem checkState_mem_backwardLaxGraph {a q₀ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hq₀ : 0 ≤ q₀) : checkState a q₀ uR ∈ backwardLaxGraph a 2 uR := by
  rw [mem_backwardLaxGraph_iff, checkState_fst, checkState_snd]
  exact ⟨checkRho_pos ha huR hq₀, (backwardLaxCurve_two_checkRho ha huR hq₀).symm⟩

/-- Uniqueness of $\check{\rho}(q_o, u_r)$ for $q_o \ge 0$. -/
theorem checkRho_unique {a q₀ ρ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hq₀ : 0 ≤ q₀) (hρ : 0 < ρ) (heq : backwardLaxCurve a 2 uR ρ = q₀) :
    ρ = checkRho a q₀ uR := (checkRho_spec ha huR hq₀).2.2 ρ hρ heq

/-- Equality equivalence $\mathcal{BL}_2^{u_r}(\rho) = q_o \iff \rho = \check{\rho}(q_o, u_r)$. -/
theorem backwardLaxCurve_two_eq_iff_eq_checkRho {a q₀ ρ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hρ : 0 < ρ) (hq₀ : 0 ≤ q₀) :
    backwardLaxCurve a 2 uR ρ = q₀ ↔ ρ = checkRho a q₀ uR :=
  ⟨checkRho_unique ha huR hq₀ hρ, fun h ↦ h ▸ backwardLaxCurve_two_checkRho ha huR hq₀⟩

/-- Inequality equivalence $\mathcal{BL}_2^{u_r}(\rho) \le q_o \iff
\rho \le \check{\rho}(q_o, u_r)$. -/
theorem backwardLaxCurve_two_le_iff_le_checkRho {a q₀ ρ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hρ : 0 < ρ) (hq₀ : 0 ≤ q₀) :
    backwardLaxCurve a 2 uR ρ ≤ q₀ ↔ ρ ≤ checkRho a q₀ uR := by
  obtain ⟨hlt, hgt⟩ := strictConvexOn_lt_gt_of_tendsto_zero
    (strictConvexOn_backwardLaxCurve_two ha huR) (tendsto_backwardLaxCurve_zero a (Or.inr rfl) huR)
    hq₀ (checkRho_pos ha huR hq₀) (backwardLaxCurve_two_checkRho ha huR hq₀)
  refine ⟨fun hle ↦ by by_contra h; exact absurd hle (not_le.mpr (hgt ρ (not_le.mp h))),
    fun hle ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt_rho
  · exact (backwardLaxCurve_two_checkRho ha huR hq₀).le
  · exact (hlt ρ hρ hlt_rho).le

/-- Strict inequality equivalence $\mathcal{BL}_2^{u_r}(\rho) < q_o \iff
\rho < \check{\rho}(q_o, u_r)$. -/
theorem backwardLaxCurve_two_lt_iff_lt_checkRho {a q₀ ρ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hρ : 0 < ρ) (hq₀ : 0 ≤ q₀) :
    backwardLaxCurve a 2 uR ρ < q₀ ↔ ρ < checkRho a q₀ uR := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne,
    backwardLaxCurve_two_le_iff_le_checkRho ha huR hρ hq₀,
    ne_eq, ne_eq, backwardLaxCurve_two_eq_iff_eq_checkRho ha huR hρ hq₀]

/-- $q_o \mapsto \check{\rho}(q_o, u_r)$ is strictly increasing on $[0, +\infty)$. -/
theorem strictMonoOn_checkRho {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    StrictMonoOn (fun q₀ ↦ checkRho a q₀ uR) (Ici 0) := by
  have huR' : (uR.1, -uR.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using huR
  intro q₁ hq₁ q₂ hq₂ hq_lt; dsimp only
  rw [checkRho_eq_hatRho_neg, checkRho_eq_hatRho_neg]
  exact strictAntiOn_hatRho ha huR'
    (Set.mem_Iic.mpr (by linarith [Set.mem_Ici.mp hq₂, maxFlowQ_pos ha huR']))
    (Set.mem_Iic.mpr (by linarith [Set.mem_Ici.mp hq₁, maxFlowQ_pos ha huR'])) (neg_lt_neg hq_lt)

/-- Velocity $\rho \mapsto \mathcal{BL}_2^{u_r}(\rho) / \rho$ is strictly increasing on
$(0, +\infty)$. -/
theorem strictMonoOn_velocity_backwardLaxCurve_two {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) : StrictMonoOn (fun ρ ↦ backwardLaxCurve a 2 uR ρ / ρ) (Ioi 0) := by
  have huR' : (uR.1, -uR.2) ∈ stateDomain := by simpa [mem_stateDomain_iff] using huR
  intro x hx y hy hxy; dsimp only
  have h := strictAntiOn_velocity_forwardLaxCurve_one ha huR' hx hy hxy
  dsimp only at h; rw [forwardLaxCurve_one_neg_snd, forwardLaxCurve_one_neg_snd] at h
  simp only [neg_div] at h; linarith

private lemma sonicRho_spec {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    0 < sonicRho a uR ∧ backwardLaxCurve a 2 uR (sonicRho a uR) = a * sonicRho a uR := by
  have huR' := mem_stateDomain_iff.mp huR
  have hh_dlim : Tendsto (deriv fun ρ ↦ backwardLaxCurve a 2 uR ρ - a * ρ) (𝓝[>] 0) atBot := by
    refine ((tendsto_deriv_backwardLaxCurve_zero_two ha huR).atBot_add
      (tendsto_const_nhds (x := -a))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hlin : HasDerivAt (fun r : ℝ ↦ a * r) a ρ := by simpa using (hasDerivAt_id' ρ).const_mul a
    rw [deriv_fun_sub (diffAt_bl2 huR hρ) hlin.differentiableAt, hlin.deriv, sub_eq_add_neg]
  have hh_top : Tendsto (fun ρ ↦ backwardLaxCurve a 2 uR ρ - a * ρ) atTop atTop := by
    have hvel : Tendsto (fun ρ ↦ backwardLaxCurve a 2 uR ρ / ρ - a) atTop atTop := by
      refine (tendsto_sqrt_lin_atTop ha huR' zero_lt_one (k₂ := 1)
        (d := velocity uR - a)).congr' ?_
      filter_upwards [eventually_gt_atTop uR.1, eventually_gt_atTop (0 : ℝ)] with ρ hρ hρ0
      simp only [backwardLaxCurve_two, not_le.mpr hρ, ↓reduceIte, shockCurve_def,
        show (-1 : ℝ) ^ 2 = (1 : ℝ) by norm_num, one_mul, mul_div_cancel_right₀ _ hρ0.ne']; ring
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((hvel.eventually_ge_atTop 1).and (eventually_ge_atTop (max b 1)))
    refine ⟨R, fun ρ hρ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hR ρ hρ
    have hρ0 : 0 < ρ := zero_lt_one.trans_le ((le_max_right b 1).trans h2)
    rw [show backwardLaxCurve a 2 uR ρ - a * ρ = (backwardLaxCurve a 2 uR ρ / ρ - a) * ρ by
      field_simp [hρ0.ne']]
    nlinarith [le_max_left b 1, le_max_right b 1]
  obtain ⟨ρ₀, hρ₀, hρ₀_eq⟩ := exists_root_of_tendsto_zero_of_deriv_atBot
    (g := fun ρ ↦ backwardLaxCurve a 2 uR ρ - a * ρ)
    ((contDiffOn_two_backwardLaxCurve a (Or.inr rfl) huR).continuousOn.sub
      (continuousOn_const.mul continuousOn_id))
    (fun ρ hρ ↦ ((diffAt_bl2 huR hρ).sub
      ((hasDerivAt_id' ρ).const_mul a).differentiableAt).hasDerivAt)
    (by have h0 := ((continuous_const (y := a)).mul continuous_id).tendsto 0
        simpa only [Pi.sub_apply, Pi.mul_apply, id_eq, mul_zero, sub_zero] using
          (tendsto_backwardLaxCurve_zero a (Or.inr rfl) huR).sub (h0.mono_left nhdsWithin_le_nhds))
    hh_dlim hh_top
  have heq : backwardLaxCurve a 2 uR ρ₀ = a * ρ₀ := sub_eq_zero.mp hρ₀_eq
  have hset : {ρ : ℝ | 0 < ρ ∧ backwardLaxCurve a 2 uR ρ = a * ρ} = {ρ₀} := by
    ext ρ; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨hρ, hρ_eq⟩ ↦ (strictMonoOn_velocity_backwardLaxCurve_two ha huR).injOn hρ hρ₀
      (by rw [hρ_eq, heq, mul_div_cancel_right₀ _ hρ.ne', mul_div_cancel_right₀ _ hρ₀.ne']),
      fun h ↦ h ▸ ⟨hρ₀, heq⟩⟩
  rw [show sonicRho a uR = ρ₀ by rw [sonicRho_def, hset, csSup_singleton]]
  exact ⟨hρ₀, heq⟩

/-- Uniqueness of $\rho^a(u_r)$. -/
theorem sonicRho_unique {a ρ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) (hρ : 0 < ρ)
    (heq : backwardLaxCurve a 2 uR ρ = a * ρ) : ρ = sonicRho a uR :=
  let ⟨hpos, h2⟩ := sonicRho_spec ha huR
  (strictMonoOn_velocity_backwardLaxCurve_two ha huR).injOn hρ hpos
    (by rw [heq, h2, mul_div_cancel_right₀ _ hρ.ne', mul_div_cancel_right₀ _ hpos.ne'])

/-- Existence and uniqueness of $\rho^a(u_r) > 0$ where $\mathcal{BL}_2^{u_r}(\rho) = a \rho$. -/
theorem existsUnique_sonicRho {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    ∃! ρ : ℝ, 0 < ρ ∧ backwardLaxCurve a 2 uR ρ = a * ρ :=
  let ⟨hpos, heq⟩ := sonicRho_spec ha huR
  ⟨sonicRho a uR, ⟨hpos, heq⟩, fun _ h ↦ sonicRho_unique ha huR h.1 h.2⟩

/-- Positivity $\rho^a(u_r) > 0$. -/
theorem sonicRho_pos {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    0 < sonicRho a uR := (sonicRho_spec ha huR).1

/-- Positivity $q^a(u_r) > 0$. -/
theorem sonicQ_pos {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    0 < sonicQ a uR := by rw [sonicQ_def]; exact mul_pos ha (sonicRho_pos ha huR)

/-- Value $\mathcal{BL}_2^{u_r}(\rho^a(u_r)) = a \rho^a(u_r)$. -/
theorem backwardLaxCurve_two_sonicRho {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    backwardLaxCurve a 2 uR (sonicRho a uR) = a * sonicRho a uR := (sonicRho_spec ha huR).2

/-- $u^a(u_r) \in \Omega$. -/
theorem sonicState_mem_stateDomain {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    sonicState a uR ∈ stateDomain := by
  rw [mem_stateDomain_iff, sonicState_fst]; exact sonicRho_pos ha huR

/-- $u^a(u_r) \in \mathsf{BL}_2^{u_r}$. -/
theorem sonicState_mem_backwardLaxGraph {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) : sonicState a uR ∈ backwardLaxGraph a 2 uR := by
  rw [mem_backwardLaxGraph_iff, sonicState_fst, sonicState_snd, sonicQ_def]
  exact ⟨sonicRho_pos ha huR, (backwardLaxCurve_two_sonicRho ha huR).symm⟩

/-- Sonic speed $v(u^a(u_r)) = a$. -/
theorem velocity_sonicState {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    velocity (sonicState a uR) = a := by
  rw [velocity_def, sonicState_fst, sonicState_snd, sonicQ_def,
    mul_div_cancel_right₀ _ (sonicRho_pos ha huR).ne']

/-- Identification $\rho^a(u_r) = \check{\rho}(q^a(u_r), u_r)$. -/
theorem sonicRho_eq_checkRho {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    sonicRho a uR = checkRho a (sonicQ a uR) uR :=
  checkRho_unique ha huR (sonicQ_pos ha huR).le (sonicRho_pos ha huR)
    ((backwardLaxCurve_two_sonicRho ha huR).trans (sonicQ_def a uR).symm)

/-- Subsonic-side ordering $\mathcal{BL}_2^{u_r}(\rho) < a \rho \iff \rho < \rho^a(u_r)$. -/
theorem backwardLaxCurve_two_lt_sonic_iff {a ρ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hρ : 0 < ρ) :
    backwardLaxCurve a 2 uR ρ < a * ρ ↔ ρ < sonicRho a uR := by
  have h2 : backwardLaxCurve a 2 uR (sonicRho a uR) / sonicRho a uR = a := by
    rw [backwardLaxCurve_two_sonicRho ha huR, mul_div_cancel_right₀ _ (sonicRho_pos ha huR).ne']
  have hlt := (strictMonoOn_velocity_backwardLaxCurve_two ha huR).lt_iff_lt hρ (sonicRho_pos ha huR)
  rw [h2] at hlt; rw [← div_lt_iff₀ hρ]; exact hlt

/-- Supersonic-side ordering $a \rho < \mathcal{BL}_2^{u_r}(\rho) \iff \rho^a(u_r) < \rho$. -/
theorem sonic_lt_backwardLaxCurve_two_iff {a ρ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ}
    (huR : uR ∈ stateDomain) (hρ : 0 < ρ) :
    a * ρ < backwardLaxCurve a 2 uR ρ ↔ sonicRho a uR < ρ := by
  have h2 : backwardLaxCurve a 2 uR (sonicRho a uR) / sonicRho a uR = a := by
    rw [backwardLaxCurve_two_sonicRho ha huR, mul_div_cancel_right₀ _ (sonicRho_pos ha huR).ne']
  have hlt := (strictMonoOn_velocity_backwardLaxCurve_two ha huR).lt_iff_lt (sonicRho_pos ha huR) hρ
  rw [h2] at hlt; rw [← lt_div_iff₀ hρ]; exact hlt

/-- Sonic threshold comparison $\check{\rho}(q_o, u_r) \le \rho^a(u_r) \iff q_o \le q^a(u_r)$. -/
theorem checkRho_le_sonicRho_iff {a q₀ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hq₀ : 0 ≤ q₀) : checkRho a q₀ uR ≤ sonicRho a uR ↔ q₀ ≤ sonicQ a uR := by
  rw [sonicRho_eq_checkRho ha huR]
  exact (strictMonoOn_checkRho ha huR).le_iff_le hq₀ (sonicQ_pos ha huR).le

/-- Strict sonic threshold $\check{\rho}(q_o, u_r) < \rho^a(u_r) \iff q_o < q^a(u_r)$. -/
theorem checkRho_lt_sonicRho_iff {a q₀ : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain)
    (hq₀ : 0 ≤ q₀) : checkRho a q₀ uR < sonicRho a uR ↔ q₀ < sonicQ a uR := by
  rw [sonicRho_eq_checkRho ha huR]
  exact (strictMonoOn_checkRho ha huR).lt_iff_lt hq₀ (sonicQ_pos ha huR).le

/-- Strict gap $\check{\rho}(0, u_r) < \rho^a(u_r)$. -/
theorem checkRho_zero_lt_sonicRho {a : ℝ} (ha : 0 < a) {uR : ℝ × ℝ} (huR : uR ∈ stateDomain) :
    checkRho a 0 uR < sonicRho a uR :=
  (checkRho_lt_sonicRho_iff ha huR le_rfl).mpr (sonicQ_pos ha huR)

end Papers.arxiv_2610_18242

end
