module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rocio Balderrama, Ignacio Ceresa Dussel,
   Constanza Sanchez de la Vega, "Optimal Control Strategies for Epidemic Dynamics: Integrating
   SIR-SI and Lotka--Volterra Models", arXiv:2602.06178, https://arxiv.org/abs/2602.06178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06178.Equilibria
public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.Compartmental

/-!
# Positive Invariance, Integrating Factors, and Global Well-Posedness

This module formalizes Section 3.1 (`\label{pr: soluciones globales}`, Proposition 3.1) of
Rocio Balderrama, Ignacio Ceresa Dussel, and Constanza Sanchez de la Vega,
*"Optimal Control Strategies for Epidemic Dynamics: Integrating SIR-SI and Lotka--Volterra
Models"*, arXiv:2602.06178v1, together with the counterexample and sharp repair for global
boundedness on the predator-free boundary `D(0) = 0`.

## Main results

- `Papers.«arxiv-2602.06178».scalar_integrating_factor_on_Icc`,
  `Papers.«arxiv-2602.06178».dimless_D_eq_init_mul_exp`,
  `Papers.«arxiv-2602.06178».dimless_Nv_eq_init_mul_exp`: exact exponential integrating-factor
  identities for `D(t)` and `N_v(t) = S_v(t) + I_v(t)`.
- `Papers.«arxiv-2602.06178».dimlessSol_mem_nonnegOrthant_on_Icc`,
  `Papers.«arxiv-2602.06178».dimlessSol_mem_nonnegOrthant_on_Ici`: forward invariance of
  $\mathbb{R}^5_+$ via `ODE.mem_nonnegOrthant_of_inward`.
- `Papers.«arxiv-2602.06178».dimless_human_sum_le`,
  `Papers.«arxiv-2602.06178».dimlessSol_mem_boxCube_on_Icc`: explicit compact-horizon bounds on
  `S_h + I_h`, `S_v + I_v`, and `D` on `[0, T]`.
- `Papers.«arxiv-2602.06178».existsUnique_globalForwardODESol_dimlessField`,
  `Papers.«arxiv-2602.06178».existsUnique_globalForwardODESol_dimField`: global existence,
  uniqueness, and nonnegativity on `[0, ∞)` for `(3.3)` and `(2.3)` from every state in
  $\mathbb{R}^5_+$.
- `Papers.«arxiv-2602.06178».erratum1_unbounded_predator_free_trajectory`: counterexample to the
  claim in Proposition 3.1 that every nonnegative trajectory is uniformly bounded on `[0, ∞)`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2602_06178

/-! ## 1. Compactness Helper for Hypercubes in `ℝ⁵` and Scalar Integrating Factors -/

section IntegratingFactor

/-- Compactness of closed hypercubes `ODE.boxCube (Fin 5) l u` in `EuclideanSpace ℝ (Fin 5)`. -/
theorem isCompact_boxCube5 (l u : ℝ) : IsCompact (ODE.boxCube (Fin 5) l u) := by
  refine isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 5) l u) ?_
  let B : ℝ := 5 * (max |l| |u|) ^ 2
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt B, fun x hx ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg x)]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm (i : Fin 5) : x i ^ 2 ≤ (max |l| |u|) ^ 2 := by
    have habs : |x i| ≤ max |l| |u| := by
      rw [abs_le]
      have hl : -max |l| |u| ≤ l := by linarith [neg_abs_le l, le_max_left |l| |u|]
      have hu : u ≤ max |l| |u| := (le_abs_self u).trans (le_max_right |l| |u|)
      exact ⟨hl.trans (hx i).1, (hx i).2.trans hu⟩
    have hnn : 0 ≤ max |l| |u| := by positivity
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg hnn] using habs)
  calc ∑ i : Fin 5, x i ^ 2 ≤ ∑ _ : Fin 5, (max |l| |u|) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = B := by simp [B]

/-- Exponential integrating factor on `[0, T]`: if `u` and `a` are continuous on `[0, T]` and
`u'(t) = a(t) * u(t)` within `[0, T]`, then `u(t) = u(0) * exp (∫_0^t a(s) ds)`. -/
theorem scalar_integrating_factor_on_Icc {T : ℝ} (hT : 0 ≤ T) {u a : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc 0 T)) (ha_cont : ContinuousOn a (Icc 0 T))
    (hu_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (a t * u t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, u t = u 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := by
  rcases hT.eq_or_lt with rfl | hTpos
  · intro t ht
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp
  let aExt : ℝ → ℝ := fun r ↦ a (Set.projIcc 0 T hT r)
  have haExt_cont : Continuous aExt :=
    ha_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun r ↦ (Set.projIcc 0 T hT r).2
  let J : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, aExt s
  have hJ_deriv : ∀ r : ℝ, HasDerivAt J (aExt r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (haExt_cont.intervalIntegrable 0 r)
      (haExt_cont.stronglyMeasurableAtFilter volume _) haExt_cont.continuousAt
  have hJ_cont : Continuous J := continuous_iff_continuousAt.mpr fun r ↦ (hJ_deriv r).continuousAt
  let g : ℝ → ℝ := fun r ↦ u r * Real.exp (-J r)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    hu_cont.mul ((Real.continuous_exp.comp hJ_cont.neg).continuousOn)
  have hg_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt g 0 (Icc 0 T) t := by
    intro t ht
    have ha_eq : aExt t = a t := by simp [aExt, Set.projIcc_of_mem hT ht]
    have hnegJ : HasDerivWithinAt (fun r ↦ Real.exp (-J r))
        (Real.exp (-J t) * (-a t)) (Icc 0 T) t := by
      have hd1 : HasDerivAt (fun r ↦ Real.exp (-J r)) (Real.exp (-J t) * (-aExt t)) t := by
        simpa [J, mul_comm] using ((hJ_deriv t).neg.exp)
      rw [ha_eq] at hd1
      exact hd1.hasDerivWithinAt
    refine ((hu_deriv t ht).mul hnegJ).congr_deriv ?_
    ring
  have hg_const : ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, g x = g y := fun _ hx _ hy ↦
    (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hg_deriv t ht).differentiableWithinAt) (fun t ht ↦ by
        ext
        exact (hg_deriv t ht).derivWithin (uniqueDiffOn_Icc hTpos t ht)) hx hy
  intro t ht
  have hgt : u t * Real.exp (-J t) = u 0 := by
    simpa [g, J] using hg_const t ht 0 ⟨le_rfl, hT⟩
  have hint_eq : J t = ∫ s in (0 : ℝ)..t, a s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [aExt, Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans ht.2⟩]
  calc u t = (u t * Real.exp (-J t)) * Real.exp (J t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = u 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) := by rw [hgt, hint_eq]

/-- Exponential integrating factor on `[0, ∞)`. -/
theorem scalar_integrating_factor_on_Ici {u a : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici 0)) (ha_cont : ContinuousOn a (Ici 0))
    (hu_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt u (a t * u t) (Ici 0) t) :
    ∀ t ∈ Ici 0, u t = u 0 * Real.exp (∫ s in (0 : ℝ)..t, a s) :=
  fun t ht ↦ scalar_integrating_factor_on_Icc ht (hu_cont.mono Icc_subset_Ici_self)
    (ha_cont.mono Icc_subset_Ici_self)
    (fun _ hs ↦ (hu_deriv _ hs.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩

end IntegratingFactor

/-! ## 2. Explicit Exponential Formulas for `D(t)` and `N_v(t) = S_v(t) + I_v(t)` -/

section VectorPredatorFormulas

/-- Integrating-factor representation `D(t) = D(0) * exp(∫_0^t μ_D (S_v + I_v - 1) ds)` on
`[0, T]` for solutions of `(3.3)`. -/
theorem dimless_D_eq_init_mul_exp {p : DimlessParameters} {T : ℝ} (hT : 0 ≤ T)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (dimlessField p (X t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T,
      X t 4 = X 0 4 * Real.exp (∫ s in (0 : ℝ)..t, p.μ_D * (X s 2 + X s 3 - 1)) := by
  have hc (i : Fin 5) : ContinuousOn (fun r ↦ X r i) (Icc 0 T) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn
      hX_cont
  have ha_cont : ContinuousOn (fun _ ↦ p.μ_D) (Icc 0 T) := continuousOn_const
  refine scalar_integrating_factor_on_Icc hT (hc 4)
    (ha_cont.mul (((hc 2).add (hc 3)).sub continuousOn_const)) fun t ht ↦ ?_
  have hd4 : HasDerivWithinAt (fun r ↦ X r 4) (dimlessField p (X t) 4) (Icc 0 T) t :=
    (EuclideanSpace.proj (4 : Fin 5) :
      EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hX_deriv t ht)
  refine hd4.congr_deriv ?_
  simp only [dimlessField_4]; ring

/-- Integrating-factor representation for `D(t)` on `[0, ∞)`. -/
theorem dimless_D_eq_init_mul_exp_Ici {p : DimlessParameters} {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X) :
    ∀ t ∈ Ici 0,
      X t 4 = X 0 4 * Real.exp (∫ s in (0 : ℝ)..t, p.μ_D * (X s 2 + X s 3 - 1)) :=
  fun t ht ↦ dimless_D_eq_init_mul_exp ht (hX.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ (hX.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩

/-- Integrating-factor representation `S_v(t) + I_v(t) = (S_v(0) + I_v(0)) * exp(∫_0^t (1 - D) ds)`
on `[0, T]` for solutions of `(3.3)`. -/
theorem dimless_Nv_eq_init_mul_exp {p : DimlessParameters} {T : ℝ} (hT : 0 ≤ T)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (dimlessField p (X t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T,
      X t 2 + X t 3 = (X 0 2 + X 0 3) * Real.exp (∫ s in (0 : ℝ)..t, (1 - X s 4)) := by
  have hc (i : Fin 5) : ContinuousOn (fun r ↦ X r i) (Icc 0 T) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn
      hX_cont
  refine scalar_integrating_factor_on_Icc hT ((hc 2).add (hc 3))
    (continuousOn_const.sub (hc 4)) fun t ht ↦ ?_
  have hd2 : HasDerivWithinAt (fun r ↦ X r 2) (dimlessField p (X t) 2) (Icc 0 T) t :=
    (EuclideanSpace.proj (2 : Fin 5) :
      EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hX_deriv t ht)
  have hd3 : HasDerivWithinAt (fun r ↦ X r 3) (dimlessField p (X t) 3) (Icc 0 T) t :=
    (EuclideanSpace.proj (3 : Fin 5) :
      EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hX_deriv t ht)
  refine (hd2.add hd3).congr_deriv ?_
  simp only [dimlessField_2, dimlessField_3]; ring

/-- Integrating-factor representation for `S_v(t) + I_v(t)` on `[0, ∞)`. -/
theorem dimless_Nv_eq_init_mul_exp_Ici {p : DimlessParameters} {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X) :
    ∀ t ∈ Ici 0,
      X t 2 + X t 3 = (X 0 2 + X 0 3) * Real.exp (∫ s in (0 : ℝ)..t, (1 - X s 4)) :=
  fun t ht ↦ dimless_Nv_eq_init_mul_exp ht (hX.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ (hX.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self) t ⟨ht, le_rfl⟩

end VectorPredatorFormulas

/-! ## 3. Positive Invariance of the Nonnegative Orthant `ℝ⁵₊` -/

section PositiveInvariance

/-- Clamping a nonnegative vector onto `[-M, M]` (`M ≥ 0`) preserves nonnegativity. -/
private lemma clampCube_nonneg_of_mem_nonnegOrthant {ι : Type*} {M : ℝ} (hM : 0 ≤ M)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ ODE.nonnegOrthant ι) :
    ODE.clampCube (by linarith : -M ≤ M) y ∈ ODE.nonnegOrthant ι := by
  have hlu : -M ≤ M := by linarith
  intro i
  rw [ODE.clampCube_apply]
  rcases le_total (y i) M with hle | hge
  · rw [Set.projIcc_of_mem hlu ⟨by linarith [hy i], hle⟩]
    exact hy i
  · rw [Set.projIcc_of_right_le hlu hge]
    exact hM

private lemma clampCube_apply_eq_zero_of_eq_zero {ι : Type*} {M : ℝ} (hM : 0 ≤ M)
    {y : EuclideanSpace ℝ ι} {i : ι} (hyi : y i = 0) :
    ODE.clampCube (by linarith : -M ≤ M) y i = 0 := by
  rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem (by linarith : -M ≤ M) ⟨by linarith, hM⟩]

/-- Global Lipschitz bound for `dimlessField p ∘ ODE.clampCube (-M) M` (`M ≥ 0`). -/
private lemma exists_lipschitz_dimlessField_clampCube {p : DimlessParameters} (hp : p.IsPositive)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ, ∀ y z : EuclideanSpace ℝ (Fin 5),
      ‖dimlessField p (ODE.clampCube (by linarith : -M ≤ M) y) -
        dimlessField p (ODE.clampCube (by linarith : -M ≤ M) z)‖ ≤ L * ‖y - z‖ := by
  have hlu : -M ≤ M := by linarith
  have ⟨hμh, hγ, hBh, hBv, hμD⟩ := hp
  let C : ℝ := p.μ_h + p.γ + 2 * (p.B_h + p.B_v + p.μ_D + 1) * (2 * M + 1)
  have hC_pos : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨5 * C, fun y z ↦ ?_⟩
  set a := ODE.clampCube hlu y
  set b := ODE.clampCube hlu z
  have ha (i : Fin 5) : |a i| ≤ M := by
    have hmem := ODE.clampCube_mem_boxCube hlu y i
    exact abs_le.mpr ⟨hmem.1, hmem.2⟩
  have hb (i : Fin 5) : |b i| ≤ M := by
    have hmem := ODE.clampCube_mem_boxCube hlu z i
    exact abs_le.mpr ⟨hmem.1, hmem.2⟩
  have hdiff (i : Fin 5) : |a i - b i| ≤ ‖y - z‖ := by
    have h1 : dist (a i) (b i) ≤ dist (y i) (z i) := by
      simpa only [a, b, NNReal.coe_one, one_mul, Subtype.dist_eq, ODE.clampCube_apply] using
        (LipschitzWith.projIcc hlu).dist_le_mul (y i) (z i)
    rw [Real.dist_eq, Real.dist_eq] at h1
    exact h1.trans (PiLp.norm_apply_le (y - z) i)
  have hprod (i j : Fin 5) : |a i * a j - b i * b j| ≤ 2 * M * ‖y - z‖ := by
    have heq : a i * a j - b i * b j = (a i - b i) * a j + b i * (a j - b j) := by ring
    rw [heq]
    calc |(a i - b i) * a j + b i * (a j - b j)|
      _ ≤ |(a i - b i) * a j| + |b i * (a j - b j)| := abs_add_le _ _
      _ = |a i - b i| * |a j| + |b i| * |a j - b j| := by rw [abs_mul, abs_mul]
      _ ≤ ‖y - z‖ * M + M * ‖y - z‖ := add_le_add
          (mul_le_mul (hdiff i) (ha j) (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul (hb i) (hdiff j) (abs_nonneg _) (by positivity))
      _ = 2 * M * ‖y - z‖ := by ring
  have hC_exp : C * ‖y - z‖ =
      p.μ_h * ‖y - z‖ + p.γ * ‖y - z‖ +
      p.B_h * (2 * M * ‖y - z‖) + p.B_h * (2 * M * ‖y - z‖) + p.B_h * ‖y - z‖ + p.B_h * ‖y - z‖ +
      p.B_v * (2 * M * ‖y - z‖) + p.B_v * (2 * M * ‖y - z‖) + p.B_v * ‖y - z‖ + p.B_v * ‖y - z‖ +
      p.μ_D * (2 * M * ‖y - z‖) + p.μ_D * (2 * M * ‖y - z‖) + p.μ_D * ‖y - z‖ + p.μ_D * ‖y - z‖ +
      (2 * M * ‖y - z‖) + (2 * M * ‖y - z‖) + ‖y - z‖ + ‖y - z‖ := by
    dsimp [C]; ring
  have hcoord (i : Fin 5) : |(dimlessField p a - dimlessField p b) i| ≤ C * ‖y - z‖ := by
    have hnn := norm_nonneg (y - z)
    have h01 : 0 ≤ p.μ_h * ‖y - z‖ := by positivity
    have h02 : 0 ≤ p.γ * ‖y - z‖ := by positivity
    have h03 : 0 ≤ p.B_h * (2 * M * ‖y - z‖) := by positivity
    have h04 : 0 ≤ p.B_h * ‖y - z‖ := by positivity
    have h05 : 0 ≤ p.B_v * (2 * M * ‖y - z‖) := by positivity
    have h06 : 0 ≤ p.B_v * ‖y - z‖ := by positivity
    have h07 : 0 ≤ p.μ_D * (2 * M * ‖y - z‖) := by positivity
    have h08 : 0 ≤ p.μ_D * ‖y - z‖ := by positivity
    have h09 : 0 ≤ 2 * M * ‖y - z‖ := by positivity
    have hp0 := hprod 0 3; have hp1 := hprod 2 1; have hp2 := hprod 4 2
    have hp3 := hprod 4 3; have hp4 := hprod 2 4; have hp5 := hprod 3 4
    have hd0 := hdiff 0; have hd1 := hdiff 1; have hd2 := hdiff 2
    have hd3 := hdiff 3; have hd4 := hdiff 4
    rw [hC_exp]
    fin_cases i
    · change |(dimlessField p a).ofLp 0 - (dimlessField p b).ofLp 0| ≤ _
      simp only [dimlessField_0]
      have heq : p.μ_h * (1 - a 0) - p.B_h * a 0 * a 3 -
          (p.μ_h * (1 - b 0) - p.B_h * b 0 * b 3) =
          (-p.μ_h) * (a 0 - b 0) + (-p.B_h) * (a 0 * a 3 - b 0 * b 3) := by ring
      rw [heq]
      calc |(-p.μ_h) * (a 0 - b 0) + (-p.B_h) * (a 0 * a 3 - b 0 * b 3)|
        _ ≤ |(-p.μ_h) * (a 0 - b 0)| + |(-p.B_h) * (a 0 * a 3 - b 0 * b 3)| := abs_add_le _ _
        _ = p.μ_h * |a 0 - b 0| + p.B_h * |a 0 * a 3 - b 0 * b 3| := by
            rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos hμh, abs_of_pos hBh]
        _ ≤ p.μ_h * ‖y - z‖ + p.B_h * (2 * M * ‖y - z‖) := by gcongr
        _ ≤ _ := by linarith
    · change |(dimlessField p a).ofLp 1 - (dimlessField p b).ofLp 1| ≤ _
      simp only [dimlessField_1]
      have heq : p.B_h * a 0 * a 3 - (p.γ + p.μ_h) * a 1 -
          (p.B_h * b 0 * b 3 - (p.γ + p.μ_h) * b 1) =
          p.B_h * (a 0 * a 3 - b 0 * b 3) + (-(p.γ + p.μ_h)) * (a 1 - b 1) := by ring
      rw [heq]
      have hgm_pos : 0 < p.γ + p.μ_h := by linarith
      calc |p.B_h * (a 0 * a 3 - b 0 * b 3) + (-(p.γ + p.μ_h)) * (a 1 - b 1)|
        _ ≤ |p.B_h * (a 0 * a 3 - b 0 * b 3)| + |(-(p.γ + p.μ_h)) * (a 1 - b 1)| := abs_add_le _ _
        _ = p.B_h * |a 0 * a 3 - b 0 * b 3| + (p.γ + p.μ_h) * |a 1 - b 1| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos hBh, abs_of_pos hgm_pos]
        _ ≤ p.B_h * (2 * M * ‖y - z‖) + (p.γ + p.μ_h) * ‖y - z‖ := by gcongr
        _ ≤ _ := by linarith
    · change |(dimlessField p a).ofLp 2 - (dimlessField p b).ofLp 2| ≤ _
      simp only [dimlessField_2]
      have heq : a 2 + a 3 - p.B_v * a 2 * a 1 - a 4 * a 2 -
          (b 2 + b 3 - p.B_v * b 2 * b 1 - b 4 * b 2) =
          (a 2 - b 2) + (a 3 - b 3) + (-p.B_v) * (a 2 * a 1 - b 2 * b 1) +
            (-1) * (a 4 * a 2 - b 4 * b 2) := by ring
      rw [heq]
      calc |(a 2 - b 2) + (a 3 - b 3) + (-p.B_v) * (a 2 * a 1 - b 2 * b 1) +
            (-1) * (a 4 * a 2 - b 4 * b 2)|
        _ ≤ |(a 2 - b 2) + (a 3 - b 3) + (-p.B_v) * (a 2 * a 1 - b 2 * b 1)| +
            |(-1) * (a 4 * a 2 - b 4 * b 2)| := abs_add_le _ _
        _ ≤ (|a 2 - b 2| + |a 3 - b 3|) + |(-p.B_v) * (a 2 * a 1 - b 2 * b 1)| +
            |(-1) * (a 4 * a 2 - b 4 * b 2)| := by
            gcongr; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |a 2 - b 2| + |a 3 - b 3| + p.B_v * |a 2 * a 1 - b 2 * b 1| +
            |a 4 * a 2 - b 4 * b 2| := by
            rw [abs_mul, abs_mul, abs_neg, abs_neg, abs_of_pos hBv, abs_one, one_mul]
        _ ≤ ‖y - z‖ + ‖y - z‖ + p.B_v * (2 * M * ‖y - z‖) + (2 * M * ‖y - z‖) := by gcongr
        _ ≤ _ := by linarith
    · change |(dimlessField p a).ofLp 3 - (dimlessField p b).ofLp 3| ≤ _
      simp only [dimlessField_3]
      have heq : p.B_v * a 2 * a 1 - a 4 * a 3 - (p.B_v * b 2 * b 1 - b 4 * b 3) =
          p.B_v * (a 2 * a 1 - b 2 * b 1) + (-1) * (a 4 * a 3 - b 4 * b 3) := by ring
      rw [heq]
      calc |p.B_v * (a 2 * a 1 - b 2 * b 1) + (-1) * (a 4 * a 3 - b 4 * b 3)|
        _ ≤ |p.B_v * (a 2 * a 1 - b 2 * b 1)| + |(-1) * (a 4 * a 3 - b 4 * b 3)| := abs_add_le _ _
        _ = p.B_v * |a 2 * a 1 - b 2 * b 1| + |a 4 * a 3 - b 4 * b 3| := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos hBv, abs_one, one_mul]
        _ ≤ p.B_v * (2 * M * ‖y - z‖) + (2 * M * ‖y - z‖) := by gcongr
        _ ≤ _ := by linarith
    · change |(dimlessField p a).ofLp 4 - (dimlessField p b).ofLp 4| ≤ _
      simp only [dimlessField_4]
      have heq : (a 2 + a 3) * p.μ_D * a 4 - p.μ_D * a 4 -
          ((b 2 + b 3) * p.μ_D * b 4 - p.μ_D * b 4) =
          p.μ_D * (a 2 * a 4 - b 2 * b 4) + p.μ_D * (a 3 * a 4 - b 3 * b 4) +
            (-p.μ_D) * (a 4 - b 4) := by ring
      rw [heq]
      calc |p.μ_D * (a 2 * a 4 - b 2 * b 4) + p.μ_D * (a 3 * a 4 - b 3 * b 4) +
            (-p.μ_D) * (a 4 - b 4)|
        _ ≤ |p.μ_D * (a 2 * a 4 - b 2 * b 4) + p.μ_D * (a 3 * a 4 - b 3 * b 4)| +
            |(-p.μ_D) * (a 4 - b 4)| := abs_add_le _ _
        _ ≤ |p.μ_D * (a 2 * a 4 - b 2 * b 4)| + |p.μ_D * (a 3 * a 4 - b 3 * b 4)| +
            |(-p.μ_D) * (a 4 - b 4)| := by gcongr; exact abs_add_le _ _
        _ = p.μ_D * |a 2 * a 4 - b 2 * b 4| + p.μ_D * |a 3 * a 4 - b 3 * b 4| +
            p.μ_D * |a 4 - b 4| := by rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hμD]
        _ ≤ p.μ_D * (2 * M * ‖y - z‖) + p.μ_D * (2 * M * ‖y - z‖) + p.μ_D * ‖y - z‖ := by gcongr
        _ ≤ _ := by linarith
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hsq (i : Fin 5) : (dimlessField p a - dimlessField p b) i ^ 2 ≤ (C * ‖y - z‖) ^ 2 := by
    have hi := hcoord i
    have hnnC : 0 ≤ C * ‖y - z‖ := by positivity
    simpa [sq_abs] using sq_le_sq.mpr (by simpa [abs_of_nonneg hnnC] using hi)
  calc ∑ i : Fin 5, (dimlessField p a - dimlessField p b) i ^ 2
    _ ≤ ∑ _ : Fin 5, (C * ‖y - z‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hsq i
    _ = 5 * (C * ‖y - z‖) ^ 2 := by simp
    _ ≤ (5 * C * ‖y - z‖) ^ 2 := by nlinarith [sq_nonneg (C * ‖y - z‖)]

/-- Forward invariance of `ODE.nonnegOrthant (Fin 5)` on `[0, T]` for solutions of `(3.3)`. -/
theorem dimlessSol_mem_nonnegOrthant_on_Icc {p : DimlessParameters} (hp : p.IsPositive)
    {T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (dimlessField p (X t)) (Icc 0 T) t)
    (hX0 : X 0 ∈ ODE.nonnegOrthant (Fin 5)) :
    ∀ t ∈ Icc 0 T, X t ∈ ODE.nonnegOrthant (Fin 5) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hX_cont).isBounded.exists_norm_le
  set M : ℝ := max M₀ 0 + 1
  have hM : 0 ≤ M := by positivity
  have hlu : -M ≤ M := by linarith
  have hX_box : ∀ t ∈ Icc 0 T, X t ∈ ODE.boxCube (Fin 5) (-M) M := by
    intro t ht i
    have hnorm : ‖X t‖ ≤ M :=
      (hM₀ _ ⟨t, ht, rfl⟩).trans (by dsimp [M]; linarith [le_max_left M₀ 0])
    exact abs_le.mp ((PiLp.norm_apply_le (X t) i).trans hnorm)
  let vClamped : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5) :=
    fun y ↦ dimlessField p (ODE.clampCube hlu y)
  obtain ⟨L, hL⟩ := exists_lipschitz_dimlessField_clampCube hp hM
  have hv_inward : ∀ y ∈ ODE.nonnegOrthant (Fin 5), ∀ i : Fin 5, y i = 0 → 0 ≤ vClamped y i := by
    intro y hy i hyi
    set z := ODE.clampCube hlu y
    have hz : z ∈ ODE.nonnegOrthant (Fin 5) := clampCube_nonneg_of_mem_nonnegOrthant hM hy
    have hzi : z i = 0 := clampCube_apply_eq_zero_of_eq_zero hM hyi
    have ⟨hμh, _, hBh, hBv, _⟩ := hp
    have hz0 := hz 0; have hz1 := hz 1; have hz2 := hz 2; have hz3 := hz 3; have hz4 := hz 4
    fin_cases i <;> dsimp at hzi
    · change 0 ≤ dimlessField p z 0; rw [dimlessField_0, hzi]; nlinarith
    · change 0 ≤ dimlessField p z 1; rw [dimlessField_1, hzi, mul_zero, sub_zero]; positivity
    · change 0 ≤ dimlessField p z 2; rw [dimlessField_2, hzi]; nlinarith
    · change 0 ≤ dimlessField p z 3; rw [dimlessField_3, hzi, mul_zero, sub_zero]; positivity
    · change 0 ≤ dimlessField p z 4; rw [dimlessField_4, hzi]; ring_nf; exact le_rfl
  refine ODE.mem_nonnegOrthant_of_inward (v := fun _ y ↦ vClamped y) (L := L) hX_cont
    (fun t ht ↦ ?_) hX0 (fun _ _ y z ↦ hL y z)
    (fun _ _ y hy i hyi ↦ hv_inward y hy i hyi)
  have hd := (hX_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hcl : ODE.clampCube hlu (X t) = X t :=
    ODE.clampCube_eq_self hlu (hX_box t (Ioo_subset_Icc_self ht))
  simpa [vClamped, hcl] using hd

/-- Forward invariance of `ODE.nonnegOrthant (Fin 5)` on `[0, ∞)` for global solutions of
`(3.3)`. -/
theorem dimlessSol_mem_nonnegOrthant_on_Ici {p : DimlessParameters} (hp : p.IsPositive)
    {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : ODE.IsGlobalForwardODESol (dimlessField p) univ (X 0) X)
    (hX0 : X 0 ∈ ODE.nonnegOrthant (Fin 5)) :
    ∀ t ∈ Ici 0, X t ∈ ODE.nonnegOrthant (Fin 5) :=
  fun t ht ↦ dimlessSol_mem_nonnegOrthant_on_Icc hp (hX.continuousOn.mono Icc_subset_Ici_self)
    (fun _ hs ↦ (hX.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self) hX0 t ⟨ht, le_rfl⟩

end PositiveInvariance

/-! ## 4. Compact-Horizon Bounds and Global Existence & Uniqueness (`Proposition 3.1`) -/

section GlobalExistence

/-- Along any nonnegative solution of `(3.3)` on `[0, T]`, total human density satisfies
`S_h(t) + I_h(t) ≤ max 1 (S_h(0) + I_h(0))`. -/
theorem dimless_human_sum_le {p : DimlessParameters} (hp : p.IsPositive)
    {T : ℝ} (hT : 0 ≤ T) {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX_cont : ContinuousOn X (Icc 0 T))
    (hX_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt X (dimlessField p (X t)) (Icc 0 T) t)
    (hX0 : X 0 ∈ ODE.nonnegOrthant (Fin 5)) :
    ∀ t ∈ Icc 0 T, X t 0 + X t 1 ≤ max 1 (X 0 0 + X 0 1) := by
  have hX_nn := dimlessSol_mem_nonnegOrthant_on_Icc hp hX_cont hX_deriv hX0
  let w : ℝ → ℝ := fun r ↦ Real.exp (p.μ_h * r) * (X r 0 + X r 1 - 1)
  have hc (i : Fin 5) : ContinuousOn (fun r ↦ X r i) (Icc 0 T) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn
      hX_cont
  have hw_cont : ContinuousOn w (Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((hc 0).add (hc 1)).sub continuousOn_const)
  have hw_deriv : ∀ t ∈ Icc 0 T,
      HasDerivWithinAt w (-p.γ * Real.exp (p.μ_h * t) * X t 1) (Icc 0 T) t := by
    intro t ht
    have hd0 : HasDerivWithinAt (fun r ↦ X r 0) (dimlessField p (X t) 0) (Icc 0 T) t :=
      (EuclideanSpace.proj (0 : Fin 5) :
        EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hX_deriv t ht)
    have hd1 : HasDerivWithinAt (fun r ↦ X r 1) (dimlessField p (X t) 1) (Icc 0 T) t :=
      (EuclideanSpace.proj (1 : Fin 5) :
        EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hX_deriv t ht)
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (p.μ_h * r))
        (Real.exp (p.μ_h * t) * p.μ_h) (Icc 0 T) t :=
      (((hasDerivAt_id' t).const_mul p.μ_h).congr_deriv (by ring)).exp.hasDerivWithinAt
    refine (hexp.mul ((hd0.add hd1).sub (hasDerivWithinAt_const t _ 1))).congr_deriv ?_
    simp only [dimlessField_0, dimlessField_1, Pi.add_apply, Pi.sub_apply]; ring
  have hw_anti : AntitoneOn w (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hw_cont
      (fun t ht ↦ (hw_deriv t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have hnn := hX_nn t (interior_subset ht) 1
    have hγ := hp.2.1
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (Real.exp_pos _).le) hnn
  intro t ht
  have hwt : Real.exp (p.μ_h * t) * (X t 0 + X t 1 - 1) ≤ X 0 0 + X 0 1 - 1 := by
    simpa [w] using hw_anti ⟨le_rfl, hT⟩ ht ht.1
  have hsub : X t 0 + X t 1 - 1 ≤ (X 0 0 + X 0 1 - 1) * Real.exp (-p.μ_h * t) := by
    calc X t 0 + X t 1 - 1
      _ = (Real.exp (p.μ_h * t) * (X t 0 + X t 1 - 1)) * Real.exp (-p.μ_h * t) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
            show p.μ_h * t + -p.μ_h * t = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (X 0 0 + X 0 1 - 1) * Real.exp (-p.μ_h * t) :=
          mul_le_mul_of_nonneg_right hwt (Real.exp_nonneg _)
  have hexp_le : Real.exp (-p.μ_h * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hp.1, ht.1]
  have hdiff_le :
      (X 0 0 + X 0 1 - 1) * Real.exp (-p.μ_h * t) ≤ max 0 (X 0 0 + X 0 1 - 1) := by
    rcases le_total (X 0 0 + X 0 1 - 1) 0 with hle | hge
    · exact (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_nonneg _)).trans (le_max_left _ _)
    · exact (mul_le_of_le_one_right hge hexp_le).trans (le_max_right _ _)
  rcases le_max_iff.mp hdiff_le with h1 | h2
  · linarith [le_max_left 1 (X 0 0 + X 0 1)]
  · linarith [le_max_right 1 (X 0 0 + X 0 1)]

/-- Explicit finite-horizon upper bound for every coordinate of a solution of `(3.3)` on
`[0, T]`. -/
noncomputable def horizonUpperBound (p : DimlessParameters)
    (X₀ : EuclideanSpace ℝ (Fin 5)) (T : ℝ) : ℝ :=
  max (max 1 (X₀ 0 + X₀ 1))
    (max ((X₀ 2 + X₀ 3) * Real.exp T)
      (X₀ 4 * Real.exp (p.μ_D * (X₀ 2 + X₀ 3) * Real.exp T * T)))

theorem horizonUpperBound_mono {p : DimlessParameters} (hp : p.IsPositive)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (h12 : T₁ ≤ T₂) :
    horizonUpperBound p X₀ T₁ ≤ horizonUpperBound p X₀ T₂ := by
  have hNv : 0 ≤ X₀ 2 + X₀ 3 := add_nonneg (hX0 2) (hX0 3)
  have hD : 0 ≤ X₀ 4 := hX0 4
  have hμD : 0 ≤ p.μ_D := hp.2.2.2.2.le
  refine max_le_max_left _ (max_le_max
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h12) hNv)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hD))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h12) (by positivity))
    h12 hT₁ (by positivity)

/-- Every local forward solution of `(3.3)` on `[0, T]` starting at `X₀ ∈ ℝ⁵₊` stays inside
`ODE.boxCube (Fin 5) 0 (horizonUpperBound p X₀ T)`. -/
theorem dimlessSol_mem_boxCube_on_Icc {p : DimlessParameters} (hp : p.IsPositive)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    {T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hX : ODE.IsLocalForwardODESol (dimlessField p) univ X₀ T X) :
    ∀ t ∈ Icc 0 T, X t ∈ ODE.boxCube (Fin 5) 0 (horizonUpperBound p X₀ T) := by
  have hT := hX.nonneg
  have hX0' : X 0 ∈ ODE.nonnegOrthant (Fin 5) := hX.apply_zero ▸ hX0
  have hX_nn := dimlessSol_mem_nonnegOrthant_on_Icc hp hX.continuousOn
    (fun _ hs ↦ hX.hasDerivWithinAt hs) hX0'
  have hH_le := dimless_human_sum_le hp hT hX.continuousOn
    (fun _ hs ↦ hX.hasDerivWithinAt hs) hX0'
  have hc (i : Fin 5) : ContinuousOn (fun r ↦ X r i) (Icc 0 T) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).continuous.comp_continuousOn
      hX.continuousOn
  have hNv_le : ∀ t ∈ Icc 0 T, X t 2 + X t 3 ≤ (X₀ 2 + X₀ 3) * Real.exp T := by
    intro t ht
    rw [dimless_Nv_eq_init_mul_exp hT hX.continuousOn (fun _ hs ↦ hX.hasDerivWithinAt hs) t ht,
      hX.apply_zero]
    have hint_le : ∫ s in (0 : ℝ)..t, (1 - X s 4) ≤ T := by
      have h1 : ∫ s in (0 : ℝ)..t, (1 - X s 4) ≤ ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on ht.1
          (((continuousOn_const.sub (hc 4)).mono
            (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable)
          (intervalIntegrable_const) fun s hs ↦ ?_
        linarith [hX_nn s ⟨hs.1, hs.2.trans ht.2⟩ 4]
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h1
      exact h1.trans ht.2
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (add_nonneg (hX0 2) (hX0 3))
  have hD_le : ∀ t ∈ Icc 0 T,
      X t 4 ≤ X₀ 4 * Real.exp (p.μ_D * (X₀ 2 + X₀ 3) * Real.exp T * T) := by
    intro t ht
    rw [dimless_D_eq_init_mul_exp hT hX.continuousOn (fun _ hs ↦ hX.hasDerivWithinAt hs) t ht,
      hX.apply_zero]
    have hint_le : ∫ s in (0 : ℝ)..t, p.μ_D * (X s 2 + X s 3 - 1) ≤
        p.μ_D * (X₀ 2 + X₀ 3) * Real.exp T * T := by
      have h1 : ∫ s in (0 : ℝ)..t, p.μ_D * (X s 2 + X s 3 - 1) ≤
          ∫ _ in (0 : ℝ)..t, (p.μ_D * (X₀ 2 + X₀ 3) * Real.exp T) := by
        refine intervalIntegral.integral_mono_on ht.1
          (((continuousOn_const.mul (((hc 2).add (hc 3)).sub continuousOn_const)).mono
            (uIcc_subset_Icc ⟨le_rfl, hT⟩ ht)).intervalIntegrable)
          (intervalIntegrable_const) fun s hs ↦ ?_
        have hNv_s := hNv_le s ⟨hs.1, hs.2.trans ht.2⟩
        have hμD : 0 ≤ p.μ_D := hp.2.2.2.2.le
        nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t] at h1
      have hconst_nn : 0 ≤ p.μ_D * (X₀ 2 + X₀ 3) * Real.exp T :=
        mul_nonneg (mul_nonneg hp.2.2.2.2.le (add_nonneg (hX0 2) (hX0 3))) (Real.exp_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hconst_nn)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hint_le) (hX0 4)
  intro t ht i
  refine ⟨hX_nn t ht i, ?_⟩
  have hH' : X t 0 + X t 1 ≤ max 1 (X₀ 0 + X₀ 1) := by simpa [hX.apply_zero] using hH_le t ht
  fin_cases i
  · exact (by linarith [hX_nn t ht 1] : X t 0 ≤ X t 0 + X t 1).trans
      (hH'.trans (le_max_left _ _))
  · exact (by linarith [hX_nn t ht 0] : X t 1 ≤ X t 0 + X t 1).trans
      (hH'.trans (le_max_left _ _))
  · exact (by linarith [hX_nn t ht 3] : X t 2 ≤ X t 2 + X t 3).trans
      ((hNv_le t ht).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (by linarith [hX_nn t ht 2] : X t 3 ≤ X t 2 + X t 3).trans
      ((hNv_le t ht).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (hD_le t ht).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **Proposition 3.1 (Dimensionless global well-posedness and positive invariance)**:
for every positive dimensionless parameter vector and every initial state $X_0 \in \mathbb{R}^5_+$,
the system `(3.3)` admits a unique global forward solution on $[0, \infty)$, and $X(t) \in
\mathbb{R}^5_+$ for all $t \ge 0$. -/
theorem existsUnique_globalForwardODESol_dimlessField {p : DimlessParameters} (hp : p.IsPositive)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalForwardODESol (dimlessField p) univ X₀ X ∧
      (∀ t ∈ Ici 0, X t ∈ ODE.nonnegOrthant (Fin 5)) ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (dimlessField p) univ X₀ Y → EqOn Y X (Ici 0) := by
  have hv_lip : LocallyLipschitzOn univ (dimlessField p) :=
    ((contDiff_dimlessField p).of_le le_top).locallyLipschitz.locallyLipschitzOn
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ X₀) with
    ⟨X, hX, _⟩ | ⟨T_max, _, X, _, hX, _, hexit⟩
  · exact ⟨X, hX, dimlessSol_mem_nonnegOrthant_on_Ici hp (hX.apply_zero ▸ hX) (hX.apply_zero ▸ hX0),
      fun Y hY ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hv_lip hY hX⟩
  · exfalso
    set K := ODE.boxCube (Fin 5) 0 (horizonUpperBound p X₀ T_max)
    obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_boxCube5 0 _) (subset_univ K)
    have hmem : X t₀ ∈ K := by
      have hb := dimlessSol_mem_boxCube_on_Icc hp hX0 (hX.restrict_Icc ht₀.1 ht₀.2) t₀
        ⟨ht₀.1, le_rfl⟩
      have hmono := horizonUpperBound_mono hp hX0 ht₀.1 ht₀.2.le
      intro i
      exact ⟨(hb i).1, (hb i).2.trans hmono⟩
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ hmem

/-- **Proposition 3.1 (Dimensional global well-posedness and positive invariance)**:
for every positive parameter vector and every initial state $X_0 \in \mathbb{R}^5_+$, the
dimensional system `(2.3)` admits a unique global forward solution on $[0, \infty)$ remaining in
$\mathbb{R}^5_+$. -/
theorem existsUnique_globalForwardODESol_dimField {p : DimParameters} (hp : p.IsPositive)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalForwardODESol (dimField p) univ X₀ X ∧
      (∀ t ∈ Ici 0, X t ∈ ODE.nonnegOrthant (Fin 5)) ∧
      ∀ Y : ℝ → EuclideanSpace ℝ (Fin 5),
        ODE.IsGlobalForwardODESol (dimField p) univ X₀ Y → EqOn Y X (Ici 0) := by
  have hX0' : rescaleState p X₀ ∈ ODE.nonnegOrthant (Fin 5) :=
    (rescaleState_mem_nonnegOrthant_iff hp).mpr hX0
  obtain ⟨Y, hY, hY_nn, hY_uniq⟩ :=
    existsUnique_globalForwardODESol_dimlessField hp.toDimless_isPositive hX0'
  have hμv := hp.2.1
  let X : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ unscaleState p (Y (p.μ_v * t))
  have hresc : (fun τ ↦ rescaleState p (X (τ / p.μ_v))) = Y := by
    ext τ i
    simp [X, mul_div_cancel₀ _ hμv.ne', rescaleState_unscaleState hp (Y τ)]
  have hX : ODE.IsGlobalForwardODESol (dimField p) univ X₀ X := by
    rw [dimSol_iff_dimlessSol hp, hresc]
    exact hY
  refine ⟨X, hX, fun t ht ↦ ?_, fun Z hZ t ht ↦ ?_⟩
  · have hmem : rescaleState p (X t) ∈ ODE.nonnegOrthant (Fin 5) := by
      simpa [X, rescaleState_unscaleState hp] using hY_nn (p.μ_v * t) (mul_nonneg hμv.le ht)
    exact (rescaleState_mem_nonnegOrthant_iff hp).mp hmem
  · have hZ' := (dimSol_iff_dimlessSol hp).mp hZ
    have heq := hY_uniq _ hZ' (mul_nonneg hμv.le ht)
    have hmul : p.μ_v * t / p.μ_v = t := mul_div_cancel_left₀ t hμv.ne'
    simp only [hmul] at heq
    calc Z t = unscaleState p (rescaleState p (Z t)) := (unscaleState_rescaleState hp (Z t)).symm
      _ = unscaleState p (Y (p.μ_v * t)) := congrArg (unscaleState p) heq

end GlobalExistence

/-! ## 5. Erratum #1: Unbounded Trajectories on the Predator-Free Boundary `D(0) = 0` -/

section ErratumOne

/-- **Erratum #1 (Unbounded solutions when `D(0) = 0` and `S_v(0) + I_v(0) > 0`)**:
Proposition 3.1 asserts that every nonnegative initial condition yields a trajectory bounded for
all $t \ge 0$, assuming $(N_v, D)$ is a periodic Lotka--Volterra orbit. On the predator-free
boundary $D(0) = 0$ with $S_v(0) + I_v(0) > 0$ (such as $X_0 = (1, 0, 1, 0, 0)$), $D(t) \equiv 0$
and $S_v(t) + I_v(t) = (S_v(0) + I_v(0)) e^t \to +\infty$, so the global solution is unbounded. -/
theorem erratum1_unbounded_predator_free_trajectory {p : DimlessParameters} (hp : p.IsPositive)
    {X₀ : EuclideanSpace ℝ (Fin 5)} (hX0 : X₀ ∈ ODE.nonnegOrthant (Fin 5))
    (hD0 : X₀ 4 = 0) (hNv0 : 0 < X₀ 2 + X₀ 3) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin 5),
      ODE.IsGlobalForwardODESol (dimlessField p) univ X₀ X ∧
      (∀ t ∈ Ici 0, X t 4 = 0) ∧
      (∀ t ∈ Ici 0, X t 2 + X t 3 = (X₀ 2 + X₀ 3) * Real.exp t) ∧
      (∀ B : ℝ, ∃ t ∈ Ici 0, B < ‖X t‖) := by
  obtain ⟨X, hX, hX_nn, _⟩ := existsUnique_globalForwardODESol_dimlessField hp hX0
  have hD : ∀ t ∈ Ici 0, X t 4 = 0 := by
    intro t ht
    have h := dimless_D_eq_init_mul_exp_Ici (hX.apply_zero ▸ hX) t ht
    rw [hX.apply_zero, hD0, zero_mul] at h
    exact h
  have hNv : ∀ t ∈ Ici 0, X t 2 + X t 3 = (X₀ 2 + X₀ 3) * Real.exp t := by
    intro t ht
    have h := dimless_Nv_eq_init_mul_exp_Ici (hX.apply_zero ▸ hX) t ht
    rw [hX.apply_zero] at h
    have hint : ∫ s in (0 : ℝ)..t, (1 - X s 4) = t := by
      have heq : ∫ s in (0 : ℝ)..t, (1 - X s 4) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht] at hs
          rw [hD s hs.1, sub_zero]
      simpa using heq
    rw [h, hint]
  refine ⟨X, hX, hD, hNv, fun B ↦ ?_⟩
  let t : ℝ := max 0 ((2 * max B 0 + 2) / (X₀ 2 + X₀ 3))
  have ht0 : 0 ≤ t := le_max_left _ _
  refine ⟨t, ht0, ?_⟩
  have hsum : X t 2 + X t 3 = (X₀ 2 + X₀ 3) * Real.exp t := hNv t ht0
  have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hgt : 2 * max B 0 + 2 ≤ X t 2 + X t 3 := by
    have ht1 : (2 * max B 0 + 2) / (X₀ 2 + X₀ 3) ≤ t := le_max_right _ _
    have hmul : 2 * max B 0 + 2 ≤ (X₀ 2 + X₀ 3) * t :=
      (div_le_iff₀' hNv0).mp ht1
    nlinarith
  have hcoord : 2 * max B 0 + 2 ≤ 2 * ‖X t‖ := by
    have h2 := (le_abs_self (X t 2)).trans (PiLp.norm_apply_le (X t) 2)
    have h3 := (le_abs_self (X t 3)).trans (PiLp.norm_apply_le (X t) 3)
    linarith [hX_nn t ht0 2, hX_nn t ht0 3]
  linarith [le_max_left B 0]

end ErratumOne

end Papers.arxiv_2602_06178
