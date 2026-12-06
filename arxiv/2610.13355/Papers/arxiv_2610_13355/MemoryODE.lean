module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Pflug, Michael Stingl, Max Zetzmann,
   "On the Convergence of the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic
   Model with a Bond-Breakage Criterion", arXiv:2610.13355, https://arxiv.org/abs/2610.13355.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13355.TimeSpaces
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Banach-Valued Memory ODEs and Volterra Grönwall Bounds

This module formalizes exponential and hyperbolic-cosine Volterra integral Grönwall inequalities,
order reduction, Picard existence and uniqueness for second-order and order-reduced Banach-valued
memory differential equations with Lipschitz history operators, and uniform a-priori $C^0$ and
time-Lipschitz bounds from Lukas Pflug, Michael Stingl, and Max Zetzmann, *On the Convergence of
the Mesh-Free Discretization of a Non-Linear Bond-Based Peridynamic Model with a Bond-Breakage
Criterion* (`arXiv:2610.13355`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_13355.volterra_gronwall_exp`,
  `Papers.arxiv_2610_13355.volterra_gronwall_cosh`: Volterra integral Grönwall bounds with
  constant and convolution kernels $(t - s) C$.
- `Papers.arxiv_2610_13355.IsSecondOrderMemorySol`,
  `Papers.arxiv_2610_13355.IsReducedMemorySol`,
  `Papers.arxiv_2610_13355.isReducedMemorySol_toReduced_iff`: second-order and first-order
  order-reduced memory ODE formulations and their equivalence.
- `Papers.arxiv_2610_13355.existsUnique_reducedMemorySol`,
  `Papers.arxiv_2610_13355.existsUnique_secondOrderMemorySol`: Picard existence and uniqueness
  on general Banach spaces.
- `Papers.arxiv_2610_13355.IsReducedMemorySol.norm_le_of_pos`,
  `Papers.arxiv_2610_13355.IsReducedMemorySol.norm_sub_le_of_pos`,
  `Papers.arxiv_2610_13355.IsReducedMemorySol.norm_le`,
  `Papers.arxiv_2610_13355.IsReducedMemorySol.norm_sub_le`: uniform a-priori $C^0$ and
  time-Lipschitz bounds.

## Source correspondence

- Continuous second-order memory problem and well-posedness: Section 2
  (`cnt/contmod.tex`, lines 65–75 and 94–96).
- Order reduction, Picard iteration, and exponential Volterra Grönwall estimate: Section 3
  (`cnt/semidiscr.tex`, lines 156–212 and 542–569).
- Uniform a-priori $C^0$ and time-Lipschitz bounds (`\label{lemm:aprioriboundssemidiscrete}`):
  Section 4 (`cnt/fulldiscr.tex`, lines 92–105).
- Pointwise memory-ODE well-posedness and hyperbolic-cosine Volterra Grönwall bound
  (`\label{eqn:fingroenregcontsol}`): Section 5 (`cnt/propcontsol.tex`, lines 18–46 and 150–163).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2610_13355

/-! ### 1. Volterra Grönwall inequalities -/

/-- Exponential Volterra Grönwall inequality on $[0, T]$: if $\Delta$ is continuous, $A$ is
monotone non-decreasing, $0 \le B$, and $\Delta(t) \le A(t) + \int_0^t B \Delta(s)\,\mathrm{d}s$,
then $\Delta(t) \le A(t) \exp(t B)$ for all $t \in [0, T]$. -/
theorem volterra_gronwall_exp {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) {Δ A : ℝ → ℝ}
    (hΔ_cont : ContinuousOn Δ (Set.Icc 0 T)) (hA_mono : MonotoneOn A (Set.Icc 0 T))
    (hineq : ∀ t ∈ Set.Icc 0 T, Δ t ≤ A t + ∫ s in (0 : ℝ)..t, B * Δ s) :
    ∀ t ∈ Set.Icc 0 T, Δ t ≤ A t * Real.exp (t * B) := by
  intro t₁ ht₁
  let δ : ℝ → ℝ := fun s => Δ (clampIcc hT s)
  have hδ_cont : Continuous δ :=
    (continuousOn_iff_continuous_domRestrict.mp hΔ_cont).comp (continuous_clampIcc hT)
  let I₀ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, δ s
  have hI₀_deriv : ∀ t : ℝ, HasDerivAt I₀ (δ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hδ_cont.intervalIntegrable 0 t)
      (hδ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hδ_cont.continuousAt
  let a := A t₁
  let W : ℝ → ℝ := fun t => (a + B * I₀ t) * Real.exp (-B * t)
  have hW_deriv : ∀ t : ℝ,
      HasDerivAt W (B * (δ t - (a + B * I₀ t)) * Real.exp (-B * t)) t := fun t => by
    have h1 : HasDerivAt (fun s => a + B * I₀ s) (B * δ t) t :=
      ((hI₀_deriv t).const_mul B).const_add a
    have h2 : HasDerivAt (fun s => Real.exp (-B * s)) (Real.exp (-B * t) * (-B * 1)) t :=
      ((hasDerivAt_id t).const_mul (-B)).exp
    exact (h1.mul h2).congr_deriv (by ring)
  have hBI₀ : ∀ t ∈ Set.Icc 0 t₁, B * I₀ t = ∫ s in (0 : ℝ)..t, B * Δ s := by
    intro t ht
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, (hs.2.trans ht.2).trans ht₁.2⟩
    simp [δ, clampIcc_of_mem hT hsT]
  have hbound : ∀ t ∈ Set.Icc 0 t₁, δ t ≤ a + B * I₀ t := by
    intro t ht
    have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans ht₁.2⟩
    have hδt : δ t = Δ t := by simp [δ, clampIcc_of_mem hT htT]
    rw [hδt, hBI₀ t ht]
    exact (hineq t htT).trans (add_le_add_left (hA_mono htT ht₁ ht.2) _)
  have hW_cont : Continuous W :=
    Differentiable.continuous (fun x => (hW_deriv x).differentiableAt)
  have hanti : AntitoneOn W (Set.Icc 0 t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁) hW_cont.continuousOn
      (fun t _ => (hW_deriv t).hasDerivWithinAt) (fun t ht => ?_)
    have htIcc : t ∈ Set.Icc 0 t₁ := interior_subset ht
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr (hbound t htIcc)))
      (Real.exp_nonneg _)
  have hW_le : W t₁ ≤ W 0 := hanti ⟨le_rfl, ht₁.1⟩ ⟨ht₁.1, le_rfl⟩ ht₁.1
  have hW0 : W 0 = a := by simp [W, I₀]
  rw [hW0] at hW_le
  have hexp : (a + B * I₀ t₁) ≤ a * Real.exp (t₁ * B) := by
    have hmul := mul_le_mul_of_nonneg_right hW_le (Real.exp_nonneg (t₁ * B))
    have hexp_cancel : Real.exp (-B * t₁) * Real.exp (t₁ * B) = 1 := by
      rw [← Real.exp_add, show -B * t₁ + t₁ * B = 0 by ring, Real.exp_zero]
    calc a + B * I₀ t₁ = (a + B * I₀ t₁) * (Real.exp (-B * t₁) * Real.exp (t₁ * B)) := by
          rw [hexp_cancel, mul_one]
      _ = W t₁ * Real.exp (t₁ * B) := by ring
      _ ≤ a * Real.exp (t₁ * B) := hmul
  exact (hineq t₁ ht₁).trans ((hBI₀ t₁ ⟨ht₁.1, le_rfl⟩) ▸ hexp)

/-- Hyperbolic-cosine Volterra Grönwall inequality on $[0, T]$: if $\Delta$ is continuous, $A$ is
monotone non-decreasing, $0 \le C$, and
$\Delta(t) \le A(t) + \int_0^t (t - s) C \Delta(s)\,\mathrm{d}s$, then
$\Delta(t) \le A(t) \cosh(t \sqrt{C})$ for all $t \in [0, T]$. -/
theorem volterra_gronwall_cosh {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {Δ A : ℝ → ℝ}
    (hΔ_cont : ContinuousOn Δ (Set.Icc 0 T)) (hA_mono : MonotoneOn A (Set.Icc 0 T))
    (hineq : ∀ t ∈ Set.Icc 0 T, Δ t ≤ A t + ∫ s in (0 : ℝ)..t, (t - s) * C * Δ s) :
    ∀ t ∈ Set.Icc 0 T, Δ t ≤ A t * Real.cosh (t * Real.sqrt C) := by
  intro t₁ ht₁
  rcases hC.eq_or_lt with rfl | hCpos
  · simpa using hineq t₁ ht₁
  · let ω := Real.sqrt C
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hCpos
    have hω_sq : ω ^ 2 = C := Real.sq_sqrt hC
    let δ : ℝ → ℝ := fun s => Δ (clampIcc hT s)
    have hδ_cont : Continuous δ :=
      (continuousOn_iff_continuous_domRestrict.mp hΔ_cont).comp (continuous_clampIcc hT)
    have hsδ_cont : Continuous (fun s : ℝ => s * δ s) := continuous_id.mul hδ_cont
    let I₀ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, δ s
    let I₁ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, s * δ s
    have hI₀_deriv : ∀ t : ℝ, HasDerivAt I₀ (δ t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hδ_cont.intervalIntegrable 0 t)
        (hδ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hδ_cont.continuousAt
    have hI₁_deriv : ∀ t : ℝ, HasDerivAt I₁ (t * δ t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hsδ_cont.intervalIntegrable 0 t)
        (hsδ_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds t)) hsδ_cont.continuousAt
    let K : ℝ → ℝ := fun t => t * I₀ t - I₁ t
    have hK_deriv : ∀ t : ℝ, HasDerivAt K (I₀ t) t := fun t =>
      (((hasDerivAt_id t).mul (hI₀_deriv t)).sub (hI₁_deriv t)).congr_deriv (by dsimp; ring)
    let a := A t₁
    let J : ℝ → ℝ := fun t => a + C * K t
    have hJ_deriv : ∀ t : ℝ, HasDerivAt J (C * I₀ t) t := fun t =>
      ((hK_deriv t).const_mul C).const_add a
    have hCK : ∀ t ∈ Set.Icc 0 t₁, C * K t = ∫ s in (0 : ℝ)..t, (t - s) * C * Δ s := by
      intro t ht
      have hint0 : IntervalIntegrable δ MeasureTheory.volume 0 t :=
        hδ_cont.intervalIntegrable 0 t
      have hint1 : IntervalIntegrable (fun s => s * δ s) MeasureTheory.volume 0 t :=
        hsδ_cont.intervalIntegrable 0 t
      have hsub : K t = ∫ s in (0 : ℝ)..t, (t - s) * δ s := by
        calc K t = (∫ s in (0 : ℝ)..t, t * δ s) - ∫ s in (0 : ℝ)..t, s * δ s := by
              simp [K, I₀, I₁, intervalIntegral.integral_const_mul]
          _ = ∫ s in (0 : ℝ)..t, (t * δ s - s * δ s) :=
              (intervalIntegral.integral_sub (hint0.const_mul t) hint1).symm
          _ = ∫ s in (0 : ℝ)..t, (t - s) * δ s := by
              refine intervalIntegral.integral_congr (fun s _ => by ring)
      rw [hsub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le ht.1] at hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, (hs.2.trans ht.2).trans ht₁.2⟩
      simp [δ, clampIcc_of_mem hT hsT]
      ring
    have hbound : ∀ t ∈ Set.Icc 0 t₁, δ t ≤ J t := by
      intro t ht
      have htT : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans ht₁.2⟩
      have hδt : δ t = Δ t := by simp [δ, clampIcc_of_mem hT htT]
      rw [hδt]
      calc Δ t ≤ A t + ∫ s in (0 : ℝ)..t, (t - s) * C * Δ s := hineq t htT
        _ ≤ a + ∫ s in (0 : ℝ)..t, (t - s) * C * Δ s :=
            add_le_add_left (hA_mono htT ht₁ ht.2) _
        _ = J t := by rw [← hCK t ht]
    let V : ℝ → ℝ := fun t =>
      ω * J t * Real.cosh (ω * (t₁ - t)) + C * I₀ t * Real.sinh (ω * (t₁ - t))
    have hV_deriv : ∀ t : ℝ,
        HasDerivAt V (C * (δ t - J t) * Real.sinh (ω * (t₁ - t))) t := fun t => by
      have hlin : HasDerivAt (fun s => ω * (t₁ - s)) (-ω) t :=
        (((hasDerivAt_const t t₁).sub (hasDerivAt_id t)).const_mul ω).congr_deriv (by ring)
      have h1 := ((hJ_deriv t).const_mul ω).mul hlin.cosh
      have h2 := ((hI₀_deriv t).const_mul C).mul hlin.sinh
      refine (h1.add h2).congr_deriv ?_
      calc ω * (C * I₀ t) * Real.cosh (ω * (t₁ - t)) +
            ω * J t * (Real.sinh (ω * (t₁ - t)) * -ω) +
            (C * δ t * Real.sinh (ω * (t₁ - t)) + C * I₀ t * (Real.cosh (ω * (t₁ - t)) * -ω))
          = (C * δ t - ω ^ 2 * J t) * Real.sinh (ω * (t₁ - t)) := by ring
        _ = C * (δ t - J t) * Real.sinh (ω * (t₁ - t)) := by rw [hω_sq]; ring
    have hV_cont : Continuous V :=
      Differentiable.continuous (fun x => (hV_deriv x).differentiableAt)
    have hanti : AntitoneOn V (Set.Icc 0 t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁) hV_cont.continuousOn
        (fun t _ => (hV_deriv t).hasDerivWithinAt) (fun t ht => ?_)
      have htIcc : t ∈ Set.Icc 0 t₁ := interior_subset ht
      have hsh_nn : 0 ≤ Real.sinh (ω * (t₁ - t)) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg hω_pos.le (sub_nonneg.mpr htIcc.2))
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hCpos.le (sub_nonpos.mpr (hbound t htIcc))) hsh_nn
    have hV_le : V t₁ ≤ V 0 := hanti ⟨le_rfl, ht₁.1⟩ ⟨ht₁.1, le_rfl⟩ ht₁.1
    have hVt₁ : V t₁ = ω * J t₁ := by simp [V]
    have hV0 : V 0 = ω * (a * Real.cosh (t₁ * ω)) := by
      simp [V, J, K, I₀, I₁, mul_comm ω t₁, mul_assoc]
    rw [hVt₁, hV0] at hV_le
    have hJ_le : J t₁ ≤ a * Real.cosh (t₁ * ω) := le_of_mul_le_mul_left hV_le hω_pos
    have hΔ_le_J : Δ t₁ ≤ J t₁ := by
      simpa [δ, clampIcc_of_mem hT ht₁] using hbound t₁ ⟨ht₁.1, le_rfl⟩
    exact hΔ_le_J.trans hJ_le

/-! ### 2. Memory-ODE well-posedness and uniform a-priori bounds -/

/-- Second-order Banach-valued memory ODE $\rho \ddot u(t) = F(u_t) + b(t)$ on $[0, T]$ with
initial displacement $u(0) = u_0$ and initial velocity $\dot u(0) = v_0$. -/
@[expose]
def IsSecondOrderMemorySol {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 ≤ T) (ρ : ℝ) (F : C(Set.Icc (-T) (0 : ℝ), E) → E)
    (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) (u : C2Space T E) : Prop :=
  (∀ t : Set.Icc (0 : ℝ) T, ρ • u.deriv2Map t = F (historyShift u.toContinuousMap t) + b t) ∧
    u ⟨0, le_rfl, hT⟩ = u₀ ∧ u.derivMap ⟨0, le_rfl, hT⟩ = v₀

/-- Explicit characterization of `IsSecondOrderMemorySol`. -/
theorem isSecondOrderMemorySol_def {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 ≤ T) (ρ : ℝ) (F : C(Set.Icc (-T) (0 : ℝ), E) → E)
    (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) (u : C2Space T E) :
    IsSecondOrderMemorySol hT ρ F b u₀ v₀ u ↔
      (∀ t : Set.Icc (0 : ℝ) T, ρ • u.deriv2Map t = F (historyShift u.toContinuousMap t) + b t) ∧
        u ⟨0, le_rfl, hT⟩ = u₀ ∧ u.derivMap ⟨0, le_rfl, hT⟩ = v₀ :=
  Iff.rfl

/-- First-order reduced memory ODE $\dot U(t) = (U_2(t), \rho^{-1} (F((U_1)_t) + b(t)))$ on
$[0, T]$ with initial state $U(0) = (u_0, v_0)$. -/
@[expose]
def IsReducedMemorySol {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 ≤ T) (ρ : ℝ) (F : C(Set.Icc (-T) (0 : ℝ), E) → E)
    (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) (U : C1Space T (E × E)) : Prop :=
  (∀ t : Set.Icc (0 : ℝ) T,
    U.derivMap t = ((U t).2, ρ⁻¹ • (F (historyShift (ContinuousMap.fst.comp U.toContinuousMap) t)
      + b t))) ∧
    U ⟨0, le_rfl, hT⟩ = (u₀, v₀)

/-- Explicit characterization of `IsReducedMemorySol`. -/
theorem isReducedMemorySol_def {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : 0 ≤ T) (ρ : ℝ) (F : C(Set.Icc (-T) (0 : ℝ), E) → E)
    (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) (U : C1Space T (E × E)) :
    IsReducedMemorySol hT ρ F b u₀ v₀ U ↔
      (∀ t : Set.Icc (0 : ℝ) T,
        U.derivMap t =
          ((U t).2, ρ⁻¹ • (F (historyShift (ContinuousMap.fst.comp U.toContinuousMap) t) + b t))) ∧
        U ⟨0, le_rfl, hT⟩ = (u₀, v₀) :=
  Iff.rfl

/-- For $0 < \rho$, $u \in C^2([0, T], E)$ solves the second-order memory ODE if and only if
`u.toReduced` solves the first-order reduced memory ODE. -/
theorem isReducedMemorySol_toReduced_iff {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hT : 0 ≤ T) {ρ : ℝ} (hρ : 0 < ρ)
    (F : C(Set.Icc (-T) (0 : ℝ), E) → E) (b : C(Set.Icc (0 : ℝ) T, E))
    (u₀ v₀ : E) (u : C2Space T E) :
    IsReducedMemorySol hT ρ F b u₀ v₀ u.toReduced ↔
      IsSecondOrderMemorySol hT ρ F b u₀ v₀ u := by
  have hfst : ContinuousMap.fst.comp u.toReduced.toContinuousMap = u.toContinuousMap := by
    ext t
    exact congrArg Prod.fst (C2Space.toReduced_apply u t)
  constructor
  · rintro ⟨hode, h0⟩
    rw [C2Space.toReduced_apply] at h0
    refine ⟨fun t => ?_, (Prod.mk.inj h0).1, (Prod.mk.inj h0).2⟩
    have ht := hode t
    rw [C2Space.toReduced_derivMap, C2Space.toReduced_apply, hfst] at ht
    calc ρ • u.deriv2Map t = ρ • (ρ⁻¹ • (F (historyShift u.toContinuousMap t) + b t)) :=
          congrArg (ρ • ·) (Prod.mk.inj ht).2
      _ = F (historyShift u.toContinuousMap t) + b t := by
          rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  · rintro ⟨hode, hu0, hv0⟩
    refine ⟨fun t => ?_, by rw [C2Space.toReduced_apply]; exact Prod.ext hu0 hv0⟩
    rw [C2Space.toReduced_derivMap, C2Space.toReduced_apply, hfst, ← hode t, smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul]

private noncomputable def reducedRHS {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : ℝ) {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F)
    (b : C(Set.Icc (0 : ℝ) T, E)) (U : C(Set.Icc (0 : ℝ) T, E × E)) :
    C(Set.Icc (0 : ℝ) T, E × E) where
  toFun t := ((U t).2, ρ⁻¹ • (F (historyShift (ContinuousMap.fst.comp U) t) + b t))
  continuous_toFun :=
    U.continuous.snd.prodMk
      (((hLip.continuous.comp (continuous_historyShift _)).add b.continuous).const_smul ρ⁻¹)

private theorem norm_reducedRHS_sub_le {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ : ℝ} (hρ : 0 < ρ)
    {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F)
    (b : C(Set.Icc (0 : ℝ) T, E)) (U V : C(Set.Icc (0 : ℝ) T, E × E))
    (t : Set.Icc (0 : ℝ) T) {C : ℝ} (hC : 0 ≤ C)
    (hpre : ∀ τ : Set.Icc (0 : ℝ) T, τ.1 ≤ t.1 → ‖U τ - V τ‖ ≤ C) :
    ‖reducedRHS ρ hLip b U t - reducedRHS ρ hLip b V t‖ ≤ max 1 ((K : ℝ) / ρ) * C := by
  let L := max 1 ((K : ℝ) / ρ)
  refine max_le ?_ ?_
  · calc ‖(U t).2 - (V t).2‖ ≤ ‖U t - V t‖ := le_max_right _ _
      _ ≤ 1 * C := by simpa using hpre t le_rfl
      _ ≤ L * C := mul_le_mul_of_nonneg_right (le_max_left _ _) hC
  · have hhist : ‖historyShift (ContinuousMap.fst.comp U) t -
        historyShift (ContinuousMap.fst.comp V) t‖ ≤ C := by
      rw [← historyShift_sub]
      refine norm_historyShift_le_of_prefix _ t hC (fun τ hτ => ?_)
      exact (le_max_left ‖(U τ - V τ).1‖ ‖(U τ - V τ).2‖).trans (hpre τ hτ)
    have hF : ‖F (historyShift (ContinuousMap.fst.comp U) t) -
        F (historyShift (ContinuousMap.fst.comp V) t)‖ ≤ (K : ℝ) * C :=
      (hLip.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hhist K.coe_nonneg)
    have hsmul : ‖ρ⁻¹ • (F (historyShift (ContinuousMap.fst.comp U) t) + b t) -
        ρ⁻¹ • (F (historyShift (ContinuousMap.fst.comp V) t) + b t)‖ ≤ ((K : ℝ) / ρ) * C := by
      rw [← smul_sub, add_sub_add_right_eq_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      calc ρ⁻¹ * ‖F (historyShift (ContinuousMap.fst.comp U) t) -
            F (historyShift (ContinuousMap.fst.comp V) t)‖
          ≤ ρ⁻¹ * ((K : ℝ) * C) := mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr hρ.le)
        _ = ((K : ℝ) / ρ) * C := by ring
    exact hsmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hC)

/-- Picard existence and uniqueness for the order-reduced memory ODE on $[0, T]$ ($0 < T$,
$0 < \rho$) with a globally Lipschitz history operator $F$. -/
theorem existsUnique_reducedMemorySol {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ)
    {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F)
    (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) :
    ∃! U : C1Space T (E × E), IsReducedMemorySol hT.le ρ F b u₀ v₀ U := by
  let P : C(Set.Icc (0 : ℝ) T, E × E) → C(Set.Icc (0 : ℝ) T, E × E) := fun U =>
    (C1Space.ofIntegral hT.le (u₀, v₀) (reducedRHS ρ hLip b U)).toContinuousMap
  let L := max 1 ((K : ℝ) / ρ)
  have hL : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  have hiter : ∀ (n : ℕ) (U V : C(Set.Icc (0 : ℝ) T, E × E)) (t : Set.Icc (0 : ℝ) T),
      ‖(P^[n] U) t - (P^[n] V) t‖ ≤ ‖U - V‖ * (L * t.1) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro U V t
      simpa using ContinuousMap.norm_coe_le_norm (U - V) t
    | succ n ih =>
      intro U V t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      let Un := P^[n] U
      let Vn := P^[n] V
      let gU := Function.extend Subtype.val (reducedRHS ρ hLip b Un) 0
      let gV := Function.extend Subtype.val (reducedRHS ρ hLip b Vn) 0
      have hgU_int : IntervalIntegrable gU MeasureTheory.volume 0 t.1 :=
        intervalIntegrable_extend_Icc (reducedRHS ρ hLip b Un) ⟨0, le_rfl, hT.le⟩ t
      have hgV_int : IntervalIntegrable gV MeasureTheory.volume 0 t.1 :=
        intervalIntegrable_extend_Icc (reducedRHS ρ hLip b Vn) ⟨0, le_rfl, hT.le⟩ t
      have hdiff : P Un t - P Vn t = ∫ s in (0 : ℝ)..t.1, (gU s - gV s) := by
        change C1Space.ofIntegral hT.le (u₀, v₀) (reducedRHS ρ hLip b Un) t -
          C1Space.ofIntegral hT.le (u₀, v₀) (reducedRHS ρ hLip b Vn) t = _
        rw [C1Space.ofIntegral_apply, C1Space.ofIntegral_apply, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hgU_int hgV_int]
      rw [hdiff]
      let C₀ := ‖U - V‖ * L ^ (n + 1) / (Nat.factorial n : ℝ)
      have hbound : ∀ s ∈ Set.Ioc (0 : ℝ) t.1, ‖gU s - gV s‖ ≤ C₀ * s ^ n := by
        intro s hs
        have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
        let s' : Set.Icc (0 : ℝ) T := ⟨s, hsT⟩
        have hgs : gU s - gV s = reducedRHS ρ hLip b Un s' - reducedRHS ρ hLip b Vn s' := by
          change Function.extend Subtype.val (reducedRHS ρ hLip b Un) 0 s -
            Function.extend Subtype.val (reducedRHS ρ hLip b Vn) 0 s = _
          rw [extend_Icc_of_mem _ hsT, extend_Icc_of_mem _ hsT]
        rw [hgs]
        have hCs : 0 ≤ ‖U - V‖ * (L * s) ^ n / (Nat.factorial n : ℝ) := by
          have : 0 ≤ L * s := mul_nonneg hL hs.1.le
          positivity
        have hpre : ∀ τ : Set.Icc (0 : ℝ) T, τ.1 ≤ s'.1 →
            ‖Un τ - Vn τ‖ ≤ ‖U - V‖ * (L * s) ^ n / (Nat.factorial n : ℝ) := by
          intro τ hτ
          refine (ih U V τ).trans ?_
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_left₀ (mul_nonneg hL τ.2.1) (mul_le_mul_of_nonneg_left hτ hL) n
        calc ‖reducedRHS ρ hLip b Un s' - reducedRHS ρ hLip b Vn s'‖
            ≤ L * (‖U - V‖ * (L * s) ^ n / (Nat.factorial n : ℝ)) :=
              norm_reducedRHS_sub_le hρ hLip b Un Vn s' hCs hpre
          _ = C₀ * s ^ n := by simp [C₀, mul_pow]; ring
      have hpow_int : IntervalIntegrable (fun s : ℝ => C₀ * s ^ n) MeasureTheory.volume 0 t.1 :=
        (continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t.1
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le t.2.1
        (Filter.Eventually.of_forall hbound) hpow_int
      calc ‖∫ s in (0 : ℝ)..t.1, (gU s - gV s)‖
          ≤ ∫ s in (0 : ℝ)..t.1, C₀ * s ^ n := hint_le
        _ = C₀ * ((t.1 ^ (n + 1) - 0 ^ (n + 1)) / (n + 1 : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, integral_pow]
        _ = ‖U - V‖ * (L * t.1) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
            have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
            have hnfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            simp only [C₀, Nat.factorial_succ, mul_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
            push_cast
            field_simp
  have htend : Filter.Tendsto (fun n : ℕ => (L * T) ^ n / (Nat.factorial n : ℝ))
      Filter.atTop (nhds 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (L * T)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hcontr : ContractingWith (1 / 2) (P^[N]) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr (fun U V => ?_)⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖U - V‖ := by positivity
    change ‖P^[N] U - P^[N] V‖ ≤ (1 / 2 : ℝ) * ‖U - V‖
    rw [ContinuousMap.norm_le _ hnn]
    intro t
    have ht_le : (L * t.1) ^ N / (Nat.factorial N : ℝ) ≤ (L * T) ^ N / (Nat.factorial N : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (mul_nonneg hL t.2.1) (mul_le_mul_of_nonneg_left t.2.2 hL) N
    calc ‖(P^[N] U) t - (P^[N] V) t‖
        ≤ ‖U - V‖ * ((L * t.1) ^ N / (Nat.factorial N : ℝ)) := by
          simpa [mul_div_assoc] using hiter N U V t
      _ ≤ ‖U - V‖ * ((L * T) ^ N / (Nat.factorial N : ℝ)) :=
          mul_le_mul_of_nonneg_left ht_le (norm_nonneg _)
      _ ≤ ‖U - V‖ * (1 / 2) := mul_le_mul_of_nonneg_left hN.le (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖U - V‖ := mul_comm _ _
  let U₀ : C(Set.Icc (0 : ℝ) T, E × E) := hcontr.fixedPoint (P^[N])
  have hfix : P U₀ = U₀ := hcontr.isFixedPt_fixedPoint_iterate
  let Usol : C1Space T (E × E) := C1Space.ofIntegral hT.le (u₀, v₀) (reducedRHS ρ hLip b U₀)
  have hUsol_map : Usol.toContinuousMap = U₀ := hfix
  refine ⟨Usol, ?_, fun W hW => ?_⟩
  · refine ⟨fun t => ?_, ?_⟩
    · change (C1Space.ofIntegral hT.le (u₀, v₀) (reducedRHS ρ hLip b U₀)).derivMap t = _
      rw [C1Space.ofIntegral_derivMap, hUsol_map]
      rfl
    · change C1Space.ofIntegral hT.le (u₀, v₀) (reducedRHS ρ hLip b U₀) ⟨0, le_rfl, hT.le⟩ =
        (u₀, v₀)
      simp
  · have hW_P : P W.toContinuousMap = W.toContinuousMap := by
      apply ContinuousMap.ext
      intro t
      have hftc := C1Space.ftc hT W t
      have hderiv_eq : W.derivMap = reducedRHS ρ hLip b W.toContinuousMap :=
        ContinuousMap.ext hW.1
      change C1Space.ofIntegral hT.le (u₀, v₀) (reducedRHS ρ hLip b W.toContinuousMap) t = W t
      rw [C1Space.ofIntegral_apply, ← hderiv_eq, ← hftc, hW.2, add_sub_cancel]
    have hW_fixN : Function.IsFixedPt (P^[N]) W.toContinuousMap :=
      Function.IsFixedPt.iterate hW_P N
    have hW_eq : W.toContinuousMap = U₀ := hcontr.fixedPoint_unique hW_fixN
    exact C1Space.ext_of_pos hT (fun t => congrArg (· t) (hW_eq.trans hUsol_map.symm))

/-- Picard existence and uniqueness for the second-order memory ODE on $[0, T]$ ($0 < T$,
$0 < \rho$) with a globally Lipschitz history operator $F$. -/
theorem existsUnique_secondOrderMemorySol {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ)
    {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F)
    (b : C(Set.Icc (0 : ℝ) T, E)) (u₀ v₀ : E) :
    ∃! u : C2Space T E, IsSecondOrderMemorySol hT.le ρ F b u₀ v₀ u := by
  obtain ⟨U, hU, hU_uniq⟩ := existsUnique_reducedMemorySol hT hρ hLip b u₀ v₀
  have hvel : ∀ t : Set.Icc (0 : ℝ) T, (U.derivMap t).1 = (U t).2 :=
    fun t => congrArg Prod.fst (hU.1 t)
  let u := U.toC2SpaceOfReduced hvel
  have hu_red : u.toReduced = U := C1Space.toC2SpaceOfReduced_toReduced hT U hvel
  refine ⟨u, (isReducedMemorySol_toReduced_iff hT.le hρ F b u₀ v₀ u).mp (hu_red ▸ hU), ?_⟩
  intro w hw
  have hw_red : w.toReduced = U :=
    hU_uniq w.toReduced ((isReducedMemorySol_toReduced_iff hT.le hρ F b u₀ v₀ w).mpr hw)
  refine C2Space.ext_of_pos hT (fun t => ?_)
  have hwt := congrArg (fun V : C1Space T (E × E) => (V t).1) (hw_red.trans hu_red.symm)
  simpa only [C2Space.toReduced_apply] using hwt

private theorem norm_derivMap_le_of_reducedMemorySol {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {hT : 0 ≤ T} {ρ : ℝ} (hρ : 0 < ρ)
    {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F) (hF0 : F 0 = 0)
    {b : C(Set.Icc (0 : ℝ) T, E)} {u₀ v₀ : E} {U : C1Space T (E × E)}
    (hU : IsReducedMemorySol hT ρ F b u₀ v₀ U) (s : Set.Icc (0 : ℝ) T) :
    ‖U.derivMap s‖ ≤
      max 1 ((K : ℝ) / ρ) * ‖historyShift U.toContinuousMap s‖ + ρ⁻¹ * ‖b‖ := by
  rw [hU.1 s]
  let L_G := max 1 ((K : ℝ) / ρ)
  refine max_le ?_ ?_
  · calc ‖(U s).2‖ ≤ ‖U s‖ := le_max_right _ _
      _ ≤ ‖historyShift U.toContinuousMap s‖ :=
          norm_le_norm_historyShift_of_le U.toContinuousMap le_rfl
      _ = 1 * ‖historyShift U.toContinuousMap s‖ := (one_mul _).symm
      _ ≤ L_G * ‖historyShift U.toContinuousMap s‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ L_G * ‖historyShift U.toContinuousMap s‖ + ρ⁻¹ * ‖b‖ :=
          le_add_of_nonneg_right (by positivity)
  · have hhist : ‖historyShift (ContinuousMap.fst.comp U.toContinuousMap) s‖ ≤
        ‖historyShift U.toContinuousMap s‖ := by
      refine norm_historyShift_le_of_prefix _ s (norm_nonneg _) (fun τ hτ => ?_)
      exact (le_max_left ‖(U τ).1‖ ‖(U τ).2‖).trans
        (norm_le_norm_historyShift_of_le U.toContinuousMap hτ)
    have hF : ‖F (historyShift (ContinuousMap.fst.comp U.toContinuousMap) s)‖ ≤
        (K : ℝ) * ‖historyShift U.toContinuousMap s‖ := by
      calc ‖F (historyShift (ContinuousMap.fst.comp U.toContinuousMap) s)‖
          = ‖F (historyShift (ContinuousMap.fst.comp U.toContinuousMap) s) -
              F (historyShift (0 : C(Set.Icc (0 : ℝ) T, E)) s)‖ := by simp [hF0]
        _ ≤ (K : ℝ) * ‖historyShift (ContinuousMap.fst.comp U.toContinuousMap) s‖ := by
            simpa using hLip.norm_sub_le
              (historyShift (ContinuousMap.fst.comp U.toContinuousMap) s) 0
        _ ≤ (K : ℝ) * ‖historyShift U.toContinuousMap s‖ :=
            mul_le_mul_of_nonneg_left hhist K.coe_nonneg
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    calc ρ⁻¹ * ‖F (historyShift (ContinuousMap.fst.comp U.toContinuousMap) s) + b s‖
        ≤ ρ⁻¹ * (‖F (historyShift (ContinuousMap.fst.comp U.toContinuousMap) s)‖ + ‖b s‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hρ.le)
      _ ≤ ρ⁻¹ * ((K : ℝ) * ‖historyShift U.toContinuousMap s‖ + ‖b‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add hF (ContinuousMap.norm_coe_le_norm b s)) (inv_nonneg.mpr hρ.le)
      _ = ((K : ℝ) / ρ) * ‖historyShift U.toContinuousMap s‖ + ρ⁻¹ * ‖b‖ := by ring
      _ ≤ L_G * ‖historyShift U.toContinuousMap s‖ + ρ⁻¹ * ‖b‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) le_rfl

/-- Uniform a-priori $C^0$ bound for solutions of the reduced memory ODE for general $0 < \rho$. -/
theorem IsReducedMemorySol.norm_le_of_pos {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ)
    {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F) (hF0 : F 0 = 0)
    {b : C(Set.Icc (0 : ℝ) T, E)} {u₀ v₀ : E} {U : C1Space T (E × E)}
    (hU : IsReducedMemorySol hT.le ρ F b u₀ v₀ U) {R : ℝ}
    (hR : ‖u₀‖ + ‖v₀‖ + ρ⁻¹ * ‖b‖ ≤ R) (t : Set.Icc (0 : ℝ) T) :
    ‖U t‖ ≤ R * (1 + T) * Real.exp (max 1 ((K : ℝ) / ρ) * T) := by
  have hR_nn : 0 ≤ R := le_trans (by positivity) hR
  let L_G := max 1 ((K : ℝ) / ρ)
  have hL_nn : 0 ≤ L_G := le_trans zero_le_one (le_max_left _ _)
  let Δ : ℝ → ℝ := fun s => ‖historyShift U.toContinuousMap (clampIcc hT.le s)‖
  have hΔ_cont : Continuous Δ :=
    ((continuous_historyShift U.toContinuousMap).comp (continuous_clampIcc hT.le)).norm
  have hineq : ∀ r ∈ Set.Icc 0 T, Δ r ≤ R * (1 + T) + ∫ s in (0 : ℝ)..r, L_G * Δ s := by
    intro r hr
    let r' : Set.Icc (0 : ℝ) T := ⟨r, hr⟩
    have hΔr : Δ r = ‖historyShift U.toContinuousMap r'‖ := by
      simp [Δ, r', clampIcc_of_mem hT.le hr]
    rw [hΔr]
    have hInt_nn : 0 ≤ ∫ s in (0 : ℝ)..r, L_G * Δ s :=
      intervalIntegral.integral_nonneg hr.1 (fun s _ => mul_nonneg hL_nn (norm_nonneg _))
    refine norm_historyShift_le_of_prefix U.toContinuousMap r' (by positivity) (fun τ hτ => ?_)
    have hftc : U τ = (u₀, v₀) + ∫ s in (0 : ℝ)..τ.1, Function.extend Subtype.val U.derivMap 0 s :=
      eq_add_of_sub_eq' (hU.2 ▸ C1Space.ftc hT U τ)
    have hU0 : ‖(u₀, v₀)‖ ≤ R :=
      (max_le (le_add_of_nonneg_right (norm_nonneg v₀))
        (le_add_of_nonneg_left (norm_nonneg u₀))).trans
        ((le_add_of_nonneg_right (by positivity)).trans hR)
    have hbound_int : ‖∫ s in (0 : ℝ)..τ.1, Function.extend Subtype.val U.derivMap 0 s‖ ≤
        ∫ s in (0 : ℝ)..τ.1, (L_G * Δ s + ρ⁻¹ * ‖b‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le τ.2.1 (Filter.Eventually.of_forall ?_)
        (((continuous_const.mul hΔ_cont).add continuous_const).intervalIntegrable 0 τ.1)
      intro s hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, (hs.2.trans hτ).trans hr.2⟩
      simpa [Δ, clampIcc_of_mem hT.le hsT, extend_subtype_apply U.derivMap ⟨s, hsT⟩] using
        norm_derivMap_le_of_reducedMemorySol hρ hLip hF0 hU ⟨s, hsT⟩
    have hmono_int : (∫ s in (0 : ℝ)..τ.1, L_G * Δ s) ≤ ∫ s in (0 : ℝ)..r, L_G * Δ s :=
      intervalIntegral.integral_mono_interval le_rfl τ.2.1 hτ
        (Filter.Eventually.of_forall (fun s => mul_nonneg hL_nn (norm_nonneg _)))
        ((continuous_const.mul hΔ_cont).intervalIntegrable 0 r)
    have hb_le : ρ⁻¹ * ‖b‖ ≤ R := (le_add_of_nonneg_left (by positivity)).trans hR
    rw [hftc]
    calc ‖(u₀, v₀) + ∫ s in (0 : ℝ)..τ.1, Function.extend Subtype.val U.derivMap 0 s‖
        ≤ ‖(u₀, v₀)‖ + ‖∫ s in (0 : ℝ)..τ.1, Function.extend Subtype.val U.derivMap 0 s‖ :=
          norm_add_le _ _
      _ ≤ R + ∫ s in (0 : ℝ)..τ.1, (L_G * Δ s + ρ⁻¹ * ‖b‖) := add_le_add hU0 hbound_int
      _ = R + ((∫ s in (0 : ℝ)..τ.1, L_G * Δ s) + τ.1 * (ρ⁻¹ * ‖b‖)) := by
          congr 1
          exact (intervalIntegral.integral_add
            ((continuous_const.mul hΔ_cont).intervalIntegrable 0 τ.1)
            intervalIntegrable_const).trans (by
              dsimp [L_G]
              simp [smul_eq_mul]
              ring)
      _ ≤ R + ((∫ s in (0 : ℝ)..r, L_G * Δ s) + T * R) :=
          add_le_add le_rfl (add_le_add hmono_int (mul_le_mul τ.2.2 hb_le (by positivity) hT.le))
      _ = R * (1 + T) + ∫ s in (0 : ℝ)..r, L_G * Δ s := by ring
  have hgron := volterra_gronwall_exp hT.le hL_nn hΔ_cont.continuousOn
    (monotoneOn_const (c := R * (1 + T))) hineq t.1 t.2
  have hUt_le : ‖U t‖ ≤ Δ t.1 := by
    simpa [Δ, clampIcc_of_mem hT.le t.2] using
      norm_le_norm_historyShift_of_le U.toContinuousMap (t := t) le_rfl
  calc ‖U t‖ ≤ Δ t.1 := hUt_le
    _ ≤ R * (1 + T) * Real.exp (t.1 * L_G) := hgron
    _ ≤ R * (1 + T) * Real.exp (L_G * T) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [mul_comm t.1 L_G]
        exact mul_le_mul_of_nonneg_left t.2.2 hL_nn

/-- Uniform time-Lipschitz bound for solutions of the reduced memory ODE for general $0 < \rho$. -/
theorem IsReducedMemorySol.norm_sub_le_of_pos {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ρ : ℝ} (hρ : 0 < ρ)
    {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F) (hF0 : F 0 = 0)
    {b : C(Set.Icc (0 : ℝ) T, E)} {u₀ v₀ : E} {U : C1Space T (E × E)}
    (hU : IsReducedMemorySol hT.le ρ F b u₀ v₀ U) {R : ℝ}
    (hR : ‖u₀‖ + ‖v₀‖ + ρ⁻¹ * ‖b‖ ≤ R) (t t' : Set.Icc (0 : ℝ) T) :
    ‖U t - U t'‖ ≤
      (max 1 ((K : ℝ) / ρ) * (R * (1 + T) * Real.exp (max 1 ((K : ℝ) / ρ) * T)) + R) *
        |t.1 - t'.1| := by
  have hR_nn : 0 ≤ R := le_trans (by positivity) hR
  let L_G := max 1 ((K : ℝ) / ρ)
  let M₀ := R * (1 + T) * Real.exp (L_G * T)
  have hM₀_nn : 0 ≤ M₀ := by positivity
  refine C1Space.norm_sub_le_of_derivMap_le hT U (fun s => ?_) t t'
  have hhist : ‖historyShift U.toContinuousMap s‖ ≤ M₀ :=
    norm_historyShift_le_of_prefix U.toContinuousMap s hM₀_nn
      (fun τ _ => hU.norm_le_of_pos hT hρ hLip hF0 hR τ)
  have hb_le : ρ⁻¹ * ‖b‖ ≤ R := (le_add_of_nonneg_left (by positivity)).trans hR
  calc ‖U.derivMap s‖
      ≤ L_G * ‖historyShift U.toContinuousMap s‖ + ρ⁻¹ * ‖b‖ :=
        norm_derivMap_le_of_reducedMemorySol hρ hLip hF0 hU s
    _ ≤ L_G * M₀ + R :=
        add_le_add (mul_le_mul_of_nonneg_left hhist (le_trans zero_le_one (le_max_left _ _))) hb_le

/-- Uniform a-priori $C^0$ bound for unit-density ($\rho = 1$) reduced memory ODE solutions:
$\|U(t)\| \le R (1 + T) \exp(\max(1, K) T)$ whenever $\|u_0\| + \|v_0\| + \|b\| \le R$. -/
theorem IsReducedMemorySol.norm_le {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F) (hF0 : F 0 = 0)
    {b : C(Set.Icc (0 : ℝ) T, E)} {u₀ v₀ : E} {U : C1Space T (E × E)}
    (hU : IsReducedMemorySol hT.le 1 F b u₀ v₀ U) {R : ℝ}
    (hR : ‖u₀‖ + ‖v₀‖ + ‖b‖ ≤ R) (t : Set.Icc (0 : ℝ) T) :
    ‖U t‖ ≤ R * (1 + T) * Real.exp (max 1 (K : ℝ) * T) := by
  simpa using hU.norm_le_of_pos hT zero_lt_one hLip hF0 (by simpa using hR) t

/-- Uniform time-Lipschitz bound for unit-density ($\rho = 1$) reduced memory ODE solutions:
$\|U(t) - U(t')\| \le (\max(1, K) M_0 + R) |t - t'|$ with $M_0 = R (1 + T) \exp(\max(1, K) T)$. -/
theorem IsReducedMemorySol.norm_sub_le {T : ℝ} (hT : 0 < T) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : C(Set.Icc (-T) (0 : ℝ), E) → E} {K : ℝ≥0} (hLip : LipschitzWith K F) (hF0 : F 0 = 0)
    {b : C(Set.Icc (0 : ℝ) T, E)} {u₀ v₀ : E} {U : C1Space T (E × E)}
    (hU : IsReducedMemorySol hT.le 1 F b u₀ v₀ U) {R : ℝ}
    (hR : ‖u₀‖ + ‖v₀‖ + ‖b‖ ≤ R) (t t' : Set.Icc (0 : ℝ) T) :
    ‖U t - U t'‖ ≤
      (max 1 (K : ℝ) * (R * (1 + T) * Real.exp (max 1 (K : ℝ) * T)) + R) * |t.1 - t'.1| := by
  simpa using hU.norm_sub_le_of_pos hT zero_lt_one hLip hF0 (by simpa using hR) t t'

end Papers.arxiv_2610_13355
