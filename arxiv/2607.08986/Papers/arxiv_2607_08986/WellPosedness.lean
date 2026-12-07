module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08986.CharacteristicFlow

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global Forward Well-Posedness of the Nonlinear Vlasov Equation

This module constructs a global forward Lagrangian solution $f : [0, \infty) \to
\mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$ of the nonlinear Vlasov equation for any initial
datum $f_0 \in \mathcal{P}_1$ and any interaction potential $W$ satisfying `AssW` with globally
Lipschitz gradient (with arbitrary Lipschitz constant $L$), using a Bielecki-weighted Banach fixed
point on `(ℝ × PhaseSpace d) →ᵇ PhaseSpace d`, and proves narrow continuity against bounded
continuous test functions (`vlasovWellPosedness`), following Joseph K. Miller,
*A Formalization of the Mean-Field Derivation of the Vlasov Equation* (`arXiv:2607.08986v2`).

## Main declarations

* `Papers.arxiv_2607_08986.vlasovWellPosedness`: global forward existence of a curve
  $f : \mathbb{R} \to \mathrm{Measure}(\mathrm{PhaseSpace}\ d)$ with $f(0) = f_0$, finite first
  moments on $[0, \infty)$, windowed Lagrangian Vlasov solution property on every $[0, T]$
  ($T > 0$), and narrow continuity on $[0, \infty)$.

## Source correspondence

* Section 1.3, Theorem 1.3 (`\label{thm:wp}`), Section 3.3 (`\label{ssec:dynamical-core}`), and
  Appendix A lines 1259–1269 -> `vlasovWellPosedness`
-/

public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08986

/-! ### Bielecki-Weighted Fixed-Point Setup -/

/-- Bielecki weight $(1 + \|z\|) e^{\alpha \max(t, 0)}$ on $\mathbb{R} \times \mathbb{R}^{2d}$. -/
private def bieleckiWeight {d : ℕ} (α : ℝ) (t : ℝ) (z : PhaseSpace d) : ℝ :=
  (1 + ‖z‖) * Real.exp (α * max t 0)

private theorem bieleckiWeight_pos {d : ℕ} {α : ℝ} (t : ℝ) (z : PhaseSpace d) :
    0 < bieleckiWeight α t z :=
  mul_pos (by linarith [norm_nonneg z]) (Real.exp_pos _)

private theorem continuous_bieleckiWeight {d : ℕ} (α : ℝ) :
    Continuous (fun p : ℝ × PhaseSpace d ↦ bieleckiWeight α p.1 p.2) := by
  dsimp [bieleckiWeight]
  exact (continuous_const.add (continuous_norm.comp continuous_snd)).mul
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.max continuous_const)))

/-- Candidate phase-space flow
$\Phi_\xi(t, z) = z + \mathrm{bieleckiWeight}(\alpha, t, z)\,\xi(t, z)$
associated with a bounded continuous perturbation $\xi$. -/
private def bieleckiFlow {d : ℕ} (α : ℝ)
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (t : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  z + bieleckiWeight α t z • ξ (t, z)

private theorem continuous_bieleckiFlow {d : ℕ} (α : ℝ)
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d)) :
    Continuous (fun p : ℝ × PhaseSpace d ↦ bieleckiFlow α ξ p.1 p.2) :=
  continuous_snd.add ((continuous_bieleckiWeight α).smul ξ.continuous)

private theorem continuous_bieleckiFlow_t {d : ℕ} (α : ℝ)
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d)) (t : ℝ) :
    Continuous (bieleckiFlow α ξ t) :=
  (continuous_bieleckiFlow α ξ).comp (continuous_const.prodMk continuous_id)

private theorem norm_bieleckiFlow_le {d : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (t : ℝ) (z : PhaseSpace d) :
    ‖bieleckiFlow α ξ t z‖ ≤ bieleckiWeight α t z * (1 + ‖ξ‖) := by
  have hexp : 1 ≤ Real.exp (α * max t 0) :=
    Real.one_le_exp (mul_nonneg hα (le_max_right t 0))
  have hz : ‖z‖ ≤ bieleckiWeight α t z := by
    calc ‖z‖ ≤ (1 + ‖z‖) * 1 := by linarith
      _ ≤ (1 + ‖z‖) * Real.exp (α * max t 0) :=
          mul_le_mul_of_nonneg_left hexp (by linarith [norm_nonneg z])
  have hξ : ‖bieleckiWeight α t z • ξ (t, z)‖ ≤ bieleckiWeight α t z * ‖ξ‖ := by
    rw [norm_smul_of_nonneg (bieleckiWeight_pos t z).le]
    exact mul_le_mul_of_nonneg_left (ξ.norm_coe_le_norm (t, z)) (bieleckiWeight_pos t z).le
  calc ‖bieleckiFlow α ξ t z‖
      ≤ ‖z‖ + ‖bieleckiWeight α t z • ξ (t, z)‖ := norm_add_le _ _
    _ ≤ bieleckiWeight α t z + bieleckiWeight α t z * ‖ξ‖ := add_le_add hz hξ
    _ = bieleckiWeight α t z * (1 + ‖ξ‖) := by ring

private theorem dist_bieleckiFlow_le {d : ℕ} (α : ℝ)
    (ξ₁ ξ₂ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (t : ℝ) (z : PhaseSpace d) :
    dist (bieleckiFlow α ξ₁ t z) (bieleckiFlow α ξ₂ t z) ≤
      bieleckiWeight α t z * dist ξ₁ ξ₂ := by
  rw [bieleckiFlow, bieleckiFlow, dist_add_left, dist_eq_norm, ← smul_sub,
    norm_smul_of_nonneg (bieleckiWeight_pos t z).le, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (ξ₁.dist_coe_le_dist (t, z)) (bieleckiWeight_pos t z).le

/-- Spatial marginal curve $\rho_\xi(t) = (\pi_x)_\# ((\Phi_\xi(t, \cdot))_\# f_0)$. -/
private def bieleckiMarginal {d : ℕ} (α : ℝ) (f₀ : Measure (PhaseSpace d))
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (t : ℝ) : Measure (PhysSpace d) :=
  spatialMarginal (Measure.map (bieleckiFlow α ξ t) f₀)

/-- Phase-space Vlasov vector field evaluated along `bieleckiFlow α ξ`. -/
private def bieleckiRHS {d : ℕ} (gradW : PhysSpace d → PhysSpace d) (α : ℝ)
    (f₀ : Measure (PhaseSpace d))
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (s : ℝ) (z : PhaseSpace d) : PhaseSpace d :=
  vlasovField gradW (bieleckiMarginal α f₀ ξ) s (bieleckiFlow α ξ s z)

private theorem isProbabilityMeasure_bieleckiMarginal {d : ℕ} (α : ℝ)
    {f₀ : Measure (PhaseSpace d)} [IsProbabilityMeasure f₀]
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d)) (t : ℝ) :
    IsProbabilityMeasure (bieleckiMarginal α f₀ ξ t) := by
  have : IsProbabilityMeasure (Measure.map (bieleckiFlow α ξ t) f₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable
      (continuous_bieleckiFlow_t α ξ t).measurable.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  rw [bieleckiMarginal, spatialMarginal_def]
  exact ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private theorem convolve_bieleckiMarginal_eq {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (α : ℝ) {f₀ : Measure (PhaseSpace d)}
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (s : ℝ) (x : PhysSpace d) :
    convolveFunctionMeasure gradW (bieleckiMarginal α f₀ ξ s) x =
      ∫ w, gradW (x - (bieleckiFlow α ξ s w).1) ∂f₀ := by
  have hΦ_meas : Measurable (bieleckiFlow α ξ s) :=
    (continuous_bieleckiFlow_t α ξ s).measurable
  have hmap : bieleckiMarginal α f₀ ξ s =
      Measure.map (fun w ↦ (bieleckiFlow α ξ s w).1) f₀ := by
    rw [bieleckiMarginal, spatialMarginal_def, Measure.map_map measurable_fst hΦ_meas]
    rfl
  have hg_cont : Continuous (fun y : PhysSpace d ↦ gradW (x - y)) :=
    hL.continuous.comp (continuous_const.sub continuous_id)
  rw [convolveFunctionMeasure_def, hmap,
    integral_map hΦ_meas.fst.aemeasurable hg_cont.aestronglyMeasurable]

private theorem integrable_gradW_bieleckiFlow {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (hgradW0 : gradW 0 = 0) {α : ℝ} (hα : 0 ≤ α)
    {f₀ : Measure (PhaseSpace d)} (hf₀ : HasFiniteFirstMoment f₀)
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (s : ℝ) (x : PhysSpace d) :
    Integrable (fun w : PhaseSpace d ↦ gradW (x - (bieleckiFlow α ξ s w).1)) f₀ := by
  have : IsProbabilityMeasure f₀ := hf₀.isProbabilityMeasure
  let C_s : ℝ := Real.exp (α * max s 0) * (1 + ‖ξ‖)
  have hdom : Integrable
      (fun w : PhaseSpace d ↦ (L : ℝ) * ‖x‖ + (L : ℝ) * C_s * (1 + ‖w‖)) f₀ := by
    have h1 : Integrable (fun w : PhaseSpace d ↦ ((L : ℝ) * C_s) * (1 + ‖w‖)) f₀ :=
      ((integrable_const 1).add hf₀.integrable_norm).const_mul ((L : ℝ) * C_s)
    exact ((integrable_const ((L : ℝ) * ‖x‖)).add h1).congr
      (.of_forall fun w ↦ by simp only [Pi.add_apply, mul_assoc])
  have hcont : Continuous (fun w : PhaseSpace d ↦ gradW (x - (bieleckiFlow α ξ s w).1)) :=
    hL.continuous.comp
      (continuous_const.sub (continuous_fst.comp (continuous_bieleckiFlow_t α ξ s)))
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  have h1 := norm_sub_le_of_lipschitzWith hL x (bieleckiFlow α ξ s w).1
  rw [hgradW0, norm_zero, zero_add] at h1
  have h2 : ‖(bieleckiFlow α ξ s w).1‖ ≤ C_s * (1 + ‖w‖) := by
    calc ‖(bieleckiFlow α ξ s w).1‖
        ≤ ‖bieleckiFlow α ξ s w‖ := le_max_left _ _
      _ ≤ bieleckiWeight α s w * (1 + ‖ξ‖) := norm_bieleckiFlow_le hα ξ s w
      _ = C_s * (1 + ‖w‖) := by dsimp [bieleckiWeight, C_s]; ring
  calc ‖gradW (x - (bieleckiFlow α ξ s w).1)‖
      ≤ (L : ℝ) * ‖x‖ + (L : ℝ) * ‖(bieleckiFlow α ξ s w).1‖ := h1
    _ ≤ (L : ℝ) * ‖x‖ + (L : ℝ) * (C_s * (1 + ‖w‖)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L))
    _ = (L : ℝ) * ‖x‖ + (L : ℝ) * C_s * (1 + ‖w‖) := by ring

private theorem continuous_uncurry_bieleckiRHS {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (hgradW0 : gradW 0 = 0) {α : ℝ} (hα : 0 ≤ α)
    {f₀ : Measure (PhaseSpace d)} (hf₀ : HasFiniteFirstMoment f₀)
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d)) :
    Continuous (uncurry (bieleckiRHS gradW α f₀ ξ)) := by
  have : IsProbabilityMeasure f₀ := hf₀.isProbabilityMeasure
  have hρ_prob : ∀ t, IsProbabilityMeasure (bieleckiMarginal α f₀ ξ t) :=
    isProbabilityMeasure_bieleckiMarginal α ξ
  have h_cont : ∀ x, Continuous (fun t ↦
      convolveFunctionMeasure gradW (bieleckiMarginal α f₀ ξ t) x) := by
    intro x
    rw [continuous_iff_continuousAt]
    intro t₀
    let a : ℝ := t₀ - 1
    let b : ℝ := t₀ + 1
    let R : ℝ := max (|a| + 1) (|b| + 1)
    have hR_nn : 0 ≤ R := by positivity
    let C_R : ℝ := Real.exp (α * R) * (1 + ‖ξ‖)
    let bound : PhaseSpace d → ℝ :=
      fun w ↦ (L : ℝ) * ‖x‖ + (L : ℝ) * C_R * (1 + ‖w‖)
    have hbound_int : Integrable bound f₀ := by
      have h1 : Integrable (fun w : PhaseSpace d ↦ ((L : ℝ) * C_R) * (1 + ‖w‖)) f₀ :=
        ((integrable_const 1).add hf₀.integrable_norm).const_mul ((L : ℝ) * C_R)
      exact ((integrable_const ((L : ℝ) * ‖x‖)).add h1).congr
        (.of_forall fun w ↦ by simp only [bound, Pi.add_apply, mul_assoc])
    have hcont_Icc : ContinuousOn
        (fun t ↦ ∫ w, gradW (x - (bieleckiFlow α ξ t w).1) ∂f₀) (Set.Icc a b) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := bound)
        (fun s _ ↦ (integrable_gradW_bieleckiFlow hL hgradW0 hα hf₀ ξ s x).aestronglyMeasurable)
        (fun s hs ↦ .of_forall fun w ↦ ?_) hbound_int ?_
      · have h1 := norm_sub_le_of_lipschitzWith hL x (bieleckiFlow α ξ s w).1
        rw [hgradW0, norm_zero, zero_add] at h1
        have hs_R : max s 0 ≤ R := by
          refine max_le ?_ hR_nn
          have : s ≤ |b| := hs.2.trans (le_abs_self b)
          linarith [le_max_right (|a| + 1) (|b| + 1)]
        have hexp_le : Real.exp (α * max s 0) ≤ Real.exp (α * R) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_R hα)
        have h2 : ‖(bieleckiFlow α ξ s w).1‖ ≤ C_R * (1 + ‖w‖) := by
          calc ‖(bieleckiFlow α ξ s w).1‖
              ≤ bieleckiWeight α s w * (1 + ‖ξ‖) :=
                (le_max_left _ _).trans (norm_bieleckiFlow_le hα ξ s w)
            _ ≤ ((1 + ‖w‖) * Real.exp (α * R)) * (1 + ‖ξ‖) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp_le (by linarith [norm_nonneg w]))
                  (by linarith [norm_nonneg ξ])
            _ = C_R * (1 + ‖w‖) := by dsimp [C_R]; ring
        calc ‖gradW (x - (bieleckiFlow α ξ s w).1)‖
            ≤ (L : ℝ) * ‖x‖ + (L : ℝ) * ‖(bieleckiFlow α ξ s w).1‖ := h1
          _ ≤ (L : ℝ) * ‖x‖ + (L : ℝ) * (C_R * (1 + ‖w‖)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L))
          _ = bound w := by dsimp [bound]; ring
      · refine .of_forall fun w s _ ↦ ?_
        have hc : Continuous (fun r ↦ gradW (x - (bieleckiFlow α ξ r w).1)) :=
          hL.continuous.comp (continuous_const.sub
            (continuous_fst.comp ((continuous_bieleckiFlow α ξ).comp
              (continuous_id.prodMk continuous_const))))
        exact hc.continuousWithinAt
    have hfun : (fun t ↦ convolveFunctionMeasure gradW (bieleckiMarginal α f₀ ξ t) x) =
        fun t ↦ ∫ w, gradW (x - (bieleckiFlow α ξ t w).1) ∂f₀ :=
      funext fun s ↦ convolve_bieleckiMarginal_eq hL α ξ s x
    rw [hfun]
    exact hcont_Icc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hv_cont := continuous_uncurry_vlasovField hL hρ_prob h_cont
  exact hv_cont.comp (continuous_fst.prodMk (continuous_bieleckiFlow α ξ))

private theorem norm_bieleckiRHS_le {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (hgradW0 : gradW 0 = 0) {α : ℝ} (hα : 0 ≤ α)
    {f₀ : Measure (PhaseSpace d)} (hf₀ : HasFiniteFirstMoment f₀)
    (ξ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (s : ℝ) (z : PhaseSpace d) :
    ‖bieleckiRHS gradW α f₀ ξ s z‖ ≤
      (max 1 (L : ℝ)) * (2 + ∫ w, ‖w‖ ∂f₀) * (1 + ‖ξ‖) * bieleckiWeight α s z := by
  have : IsProbabilityMeasure f₀ := hf₀.isProbabilityMeasure
  let M : ℝ := max 1 (L : ℝ)
  let m₀ : ℝ := 1 + ∫ w, ‖w‖ ∂f₀
  have hm₀_nn : 0 ≤ ∫ w, ‖w‖ ∂f₀ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [bieleckiRHS, vlasovField_def, Prod.norm_mk, norm_neg]
  refine max_le ?_ ?_
  · have h1 : ‖(bieleckiFlow α ξ s z).2‖ ≤ bieleckiWeight α s z * (1 + ‖ξ‖) :=
      (le_max_right _ _).trans (norm_bieleckiFlow_le hα ξ s z)
    have h2 : (1 : ℝ) ≤ M * (2 + ∫ w, ‖w‖ ∂f₀) := by
      have : (1 : ℝ) ≤ M := le_max_left 1 (L : ℝ)
      nlinarith
    calc ‖(bieleckiFlow α ξ s z).2‖
        ≤ 1 * (bieleckiWeight α s z * (1 + ‖ξ‖)) := by linarith
      _ ≤ (M * (2 + ∫ w, ‖w‖ ∂f₀)) * (bieleckiWeight α s z * (1 + ‖ξ‖)) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (bieleckiWeight_pos s z).le (by positivity))
      _ = M * (2 + ∫ w, ‖w‖ ∂f₀) * (1 + ‖ξ‖) * bieleckiWeight α s z := by ring
  · rw [convolve_bieleckiMarginal_eq hL α ξ s]
    have hint := integrable_gradW_bieleckiFlow hL hgradW0 hα hf₀ ξ s (bieleckiFlow α ξ s z).1
    let C_s : ℝ := Real.exp (α * max s 0) * (1 + ‖ξ‖)
    have hC_s_nn : 0 ≤ C_s := by positivity
    let dom : PhaseSpace d → ℝ :=
      fun w ↦ (L : ℝ) * (bieleckiWeight α s z * (1 + ‖ξ‖)) + (L : ℝ) * C_s * (1 + ‖w‖)
    have hint_mul : Integrable (fun w : PhaseSpace d ↦ ((L : ℝ) * C_s) * (1 + ‖w‖)) f₀ :=
      ((integrable_const 1).add hf₀.integrable_norm).const_mul ((L : ℝ) * C_s)
    have hdom_int : Integrable dom f₀ :=
      ((integrable_const ((L : ℝ) * (bieleckiWeight α s z * (1 + ‖ξ‖)))).add hint_mul).congr
        (.of_forall fun w ↦ by simp only [dom, Pi.add_apply, mul_assoc])
    calc ‖∫ w, gradW ((bieleckiFlow α ξ s z).1 - (bieleckiFlow α ξ s w).1) ∂f₀‖
        ≤ ∫ w, ‖gradW ((bieleckiFlow α ξ s z).1 - (bieleckiFlow α ξ s w).1)‖ ∂f₀ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w, dom w ∂f₀ := by
          refine integral_mono hint.norm hdom_int fun w ↦ ?_
          have h1 := norm_sub_le_of_lipschitzWith hL
            (bieleckiFlow α ξ s z).1 (bieleckiFlow α ξ s w).1
          rw [hgradW0, norm_zero, zero_add] at h1
          have hz_le : ‖(bieleckiFlow α ξ s z).1‖ ≤ bieleckiWeight α s z * (1 + ‖ξ‖) :=
            (le_max_left _ _).trans (norm_bieleckiFlow_le hα ξ s z)
          have hw_le : ‖(bieleckiFlow α ξ s w).1‖ ≤ C_s * (1 + ‖w‖) := by
            calc ‖(bieleckiFlow α ξ s w).1‖
                ≤ bieleckiWeight α s w * (1 + ‖ξ‖) :=
                  (le_max_left _ _).trans (norm_bieleckiFlow_le hα ξ s w)
              _ = C_s * (1 + ‖w‖) := by dsimp [bieleckiWeight, C_s]; ring
          calc ‖gradW ((bieleckiFlow α ξ s z).1 - (bieleckiFlow α ξ s w).1)‖
              ≤ (L : ℝ) * ‖(bieleckiFlow α ξ s z).1‖ + (L : ℝ) * ‖(bieleckiFlow α ξ s w).1‖ := h1
            _ ≤ (L : ℝ) * (bieleckiWeight α s z * (1 + ‖ξ‖)) + (L : ℝ) * (C_s * (1 + ‖w‖)) :=
                add_le_add (mul_le_mul_of_nonneg_left hz_le (NNReal.coe_nonneg L))
                  (mul_le_mul_of_nonneg_left hw_le (NNReal.coe_nonneg L))
            _ = dom w := by dsimp [dom]; ring
      _ = (L : ℝ) * (bieleckiWeight α s z * (1 + ‖ξ‖)) + (L : ℝ) * C_s * m₀ := by
          have hadd : (∫ w, dom w ∂f₀) =
              (∫ w, (L : ℝ) * (bieleckiWeight α s z * (1 + ‖ξ‖)) ∂f₀) +
                ∫ w, ((L : ℝ) * C_s) * (1 + ‖w‖) ∂f₀ := by
            have hfun : dom = fun w ↦
                (L : ℝ) * (bieleckiWeight α s z * (1 + ‖ξ‖)) + ((L : ℝ) * C_s) * (1 + ‖w‖) := by
              funext w; dsimp [dom]
            rw [hfun, integral_add (integrable_const _) hint_mul]
          rw [hadd, integral_const, integral_const_mul,
            integral_add (integrable_const (1 : ℝ)) hf₀.integrable_norm, integral_const]
          simp only [probReal_univ, smul_eq_mul, m₀]
          ring
      _ ≤ M * (2 + ∫ w, ‖w‖ ∂f₀) * (1 + ‖ξ‖) * bieleckiWeight α s z := by
          have hLM : (L : ℝ) ≤ M := le_max_right 1 (L : ℝ)
          have hm0_pos : 0 ≤ m₀ := by dsimp [m₀]; linarith
          have h1z : C_s * m₀ ≤ m₀ * (1 + ‖ξ‖) * bieleckiWeight α s z := by
            have hle1 : C_s ≤ (1 + ‖ξ‖) * bieleckiWeight α s z := by
              dsimp [C_s, bieleckiWeight]
              have hle_z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
              calc Real.exp (α * max s 0) * (1 + ‖ξ‖)
                  = 1 * (Real.exp (α * max s 0) * (1 + ‖ξ‖)) := (one_mul _).symm
                _ ≤ (1 + ‖z‖) * (Real.exp (α * max s 0) * (1 + ‖ξ‖)) :=
                    mul_le_mul_of_nonneg_right hle_z (by positivity)
                _ = (1 + ‖ξ‖) * ((1 + ‖z‖) * Real.exp (α * max s 0)) := by ring
            calc C_s * m₀ ≤ ((1 + ‖ξ‖) * bieleckiWeight α s z) * m₀ :=
                  mul_le_mul_of_nonneg_right hle1 hm0_pos
              _ = m₀ * (1 + ‖ξ‖) * bieleckiWeight α s z := by ring
          have hbw_nn : 0 ≤ bieleckiWeight α s z * (1 + ‖ξ‖) :=
            mul_nonneg (bieleckiWeight_pos s z).le (by positivity)
          calc (L : ℝ) * (bieleckiWeight α s z * (1 + ‖ξ‖)) + (L : ℝ) * C_s * m₀
              ≤ M * (bieleckiWeight α s z * (1 + ‖ξ‖)) +
                  M * (m₀ * (1 + ‖ξ‖) * bieleckiWeight α s z) := by
                refine add_le_add (mul_le_mul_of_nonneg_right hLM hbw_nn) ?_
                rw [mul_assoc (L : ℝ) C_s m₀]
                exact mul_le_mul hLM h1z (mul_nonneg hC_s_nn hm0_pos) (by positivity)
            _ = M * (2 + ∫ w, ‖w‖ ∂f₀) * (1 + ‖ξ‖) * bieleckiWeight α s z := by
                dsimp [m₀]; ring

private theorem dist_bieleckiRHS_le {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (hgradW0 : gradW 0 = 0) {α : ℝ} (hα : 0 ≤ α)
    {f₀ : Measure (PhaseSpace d)} (hf₀ : HasFiniteFirstMoment f₀)
    (ξ₁ ξ₂ : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d))
    (s : ℝ) (z : PhaseSpace d) :
    dist (bieleckiRHS gradW α f₀ ξ₁ s z) (bieleckiRHS gradW α f₀ ξ₂ s z) ≤
      (max 1 (L : ℝ)) * (2 + ∫ w, ‖w‖ ∂f₀) * bieleckiWeight α s z * dist ξ₁ ξ₂ := by
  have : IsProbabilityMeasure f₀ := hf₀.isProbabilityMeasure
  let M : ℝ := max 1 (L : ℝ)
  let m₀ : ℝ := 1 + ∫ w, ‖w‖ ∂f₀
  have hm₀_nn : 0 ≤ ∫ w, ‖w‖ ∂f₀ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [bieleckiRHS, bieleckiRHS, vlasovField_def, vlasovField_def, Prod.dist_eq, dist_neg_neg]
  refine max_le ?_ ?_
  · have h1 : dist (bieleckiFlow α ξ₁ s z).2 (bieleckiFlow α ξ₂ s z).2 ≤
        bieleckiWeight α s z * dist ξ₁ ξ₂ :=
      (le_max_right _ _).trans (dist_bieleckiFlow_le α ξ₁ ξ₂ s z)
    have h2 : (1 : ℝ) ≤ M * (2 + ∫ w, ‖w‖ ∂f₀) := by
      have : (1 : ℝ) ≤ M := le_max_left 1 (L : ℝ)
      nlinarith
    calc dist (bieleckiFlow α ξ₁ s z).2 (bieleckiFlow α ξ₂ s z).2
        ≤ 1 * (bieleckiWeight α s z * dist ξ₁ ξ₂) := by linarith
      _ ≤ (M * (2 + ∫ w, ‖w‖ ∂f₀)) * (bieleckiWeight α s z * dist ξ₁ ξ₂) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (bieleckiWeight_pos s z).le dist_nonneg)
      _ = M * (2 + ∫ w, ‖w‖ ∂f₀) * bieleckiWeight α s z * dist ξ₁ ξ₂ := by ring
  · rw [convolve_bieleckiMarginal_eq hL α ξ₁ s, convolve_bieleckiMarginal_eq hL α ξ₂ s,
      dist_eq_norm,
      ← integral_sub (integrable_gradW_bieleckiFlow hL hgradW0 hα hf₀ ξ₁ s _)
        (integrable_gradW_bieleckiFlow hL hgradW0 hα hf₀ ξ₂ s _)]
    have hint_sub := (integrable_gradW_bieleckiFlow hL hgradW0 hα hf₀ ξ₁ s
      (bieleckiFlow α ξ₁ s z).1).sub
      (integrable_gradW_bieleckiFlow hL hgradW0 hα hf₀ ξ₂ s (bieleckiFlow α ξ₂ s z).1)
    let E_s : ℝ := Real.exp (α * max s 0) * dist ξ₁ ξ₂
    have hE_s_nn : 0 ≤ E_s := by positivity
    let dom : PhaseSpace d → ℝ :=
      fun w ↦ (L : ℝ) * (bieleckiWeight α s z * dist ξ₁ ξ₂) + (L : ℝ) * E_s * (1 + ‖w‖)
    have hint_mul : Integrable (fun w : PhaseSpace d ↦ ((L : ℝ) * E_s) * (1 + ‖w‖)) f₀ :=
      ((integrable_const 1).add hf₀.integrable_norm).const_mul ((L : ℝ) * E_s)
    have hdom_int : Integrable dom f₀ :=
      ((integrable_const ((L : ℝ) * (bieleckiWeight α s z * dist ξ₁ ξ₂))).add hint_mul).congr
        (.of_forall fun w ↦ by simp only [dom, Pi.add_apply, mul_assoc])
    calc ‖∫ w, (gradW ((bieleckiFlow α ξ₁ s z).1 - (bieleckiFlow α ξ₁ s w).1) -
            gradW ((bieleckiFlow α ξ₂ s z).1 - (bieleckiFlow α ξ₂ s w).1)) ∂f₀‖
        ≤ ∫ w, ‖gradW ((bieleckiFlow α ξ₁ s z).1 - (bieleckiFlow α ξ₁ s w).1) -
            gradW ((bieleckiFlow α ξ₂ s z).1 - (bieleckiFlow α ξ₂ s w).1)‖ ∂f₀ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w, dom w ∂f₀ := by
          refine integral_mono hint_sub.norm hdom_int fun w ↦ ?_
          have hlip := hL.dist_le_mul
            ((bieleckiFlow α ξ₁ s z).1 - (bieleckiFlow α ξ₁ s w).1)
            ((bieleckiFlow α ξ₂ s z).1 - (bieleckiFlow α ξ₂ s w).1)
          rw [dist_eq_norm, dist_eq_norm] at hlip
          have hdecomp : ((bieleckiFlow α ξ₁ s z).1 - (bieleckiFlow α ξ₁ s w).1) -
              ((bieleckiFlow α ξ₂ s z).1 - (bieleckiFlow α ξ₂ s w).1) =
              ((bieleckiFlow α ξ₁ s z).1 - (bieleckiFlow α ξ₂ s z).1) -
                ((bieleckiFlow α ξ₁ s w).1 - (bieleckiFlow α ξ₂ s w).1) := by abel
          have hz_d : ‖(bieleckiFlow α ξ₁ s z).1 - (bieleckiFlow α ξ₂ s z).1‖ ≤
              bieleckiWeight α s z * dist ξ₁ ξ₂ := by
            rw [← dist_eq_norm]
            exact (le_max_left _ _).trans (dist_bieleckiFlow_le α ξ₁ ξ₂ s z)
          have hw_d : ‖(bieleckiFlow α ξ₁ s w).1 - (bieleckiFlow α ξ₂ s w).1‖ ≤
              E_s * (1 + ‖w‖) := by
            rw [← dist_eq_norm]
            calc dist (bieleckiFlow α ξ₁ s w).1 (bieleckiFlow α ξ₂ s w).1
                ≤ bieleckiWeight α s w * dist ξ₁ ξ₂ :=
                  (le_max_left _ _).trans (dist_bieleckiFlow_le α ξ₁ ξ₂ s w)
              _ = E_s * (1 + ‖w‖) := by dsimp [bieleckiWeight, E_s]; ring
          have htri : ‖((bieleckiFlow α ξ₁ s z).1 - (bieleckiFlow α ξ₁ s w).1) -
              ((bieleckiFlow α ξ₂ s z).1 - (bieleckiFlow α ξ₂ s w).1)‖ ≤
              bieleckiWeight α s z * dist ξ₁ ξ₂ + E_s * (1 + ‖w‖) := by
            rw [hdecomp]
            exact (norm_sub_le _ _).trans (add_le_add hz_d hw_d)
          calc ‖gradW ((bieleckiFlow α ξ₁ s z).1 - (bieleckiFlow α ξ₁ s w).1) -
                gradW ((bieleckiFlow α ξ₂ s z).1 - (bieleckiFlow α ξ₂ s w).1)‖
              ≤ (L : ℝ) * (bieleckiWeight α s z * dist ξ₁ ξ₂ + E_s * (1 + ‖w‖)) :=
                hlip.trans (mul_le_mul_of_nonneg_left htri (NNReal.coe_nonneg L))
            _ = dom w := by dsimp [dom]; ring
      _ = (L : ℝ) * (bieleckiWeight α s z * dist ξ₁ ξ₂) + (L : ℝ) * E_s * m₀ := by
          have hadd : (∫ w, dom w ∂f₀) =
              (∫ w, (L : ℝ) * (bieleckiWeight α s z * dist ξ₁ ξ₂) ∂f₀) +
                ∫ w, ((L : ℝ) * E_s) * (1 + ‖w‖) ∂f₀ := by
            have hfun : dom = fun w ↦
                (L : ℝ) * (bieleckiWeight α s z * dist ξ₁ ξ₂) + ((L : ℝ) * E_s) * (1 + ‖w‖) := by
              funext w; dsimp [dom]
            rw [hfun, integral_add (integrable_const _) hint_mul]
          rw [hadd, integral_const, integral_const_mul,
            integral_add (integrable_const (1 : ℝ)) hf₀.integrable_norm, integral_const]
          simp only [probReal_univ, smul_eq_mul, m₀]
          ring
      _ ≤ M * (2 + ∫ w, ‖w‖ ∂f₀) * bieleckiWeight α s z * dist ξ₁ ξ₂ := by
          have hLM : (L : ℝ) ≤ M := le_max_right 1 (L : ℝ)
          have hm0_pos : 0 ≤ m₀ := by dsimp [m₀]; linarith
          have h1z : E_s * m₀ ≤ m₀ * bieleckiWeight α s z * dist ξ₁ ξ₂ := by
            have hle1 : E_s ≤ bieleckiWeight α s z * dist ξ₁ ξ₂ := by
              dsimp [E_s, bieleckiWeight]
              have hle_z : (1 : ℝ) ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
              calc Real.exp (α * max s 0) * dist ξ₁ ξ₂
                  = 1 * (Real.exp (α * max s 0) * dist ξ₁ ξ₂) := (one_mul _).symm
                _ ≤ (1 + ‖z‖) * (Real.exp (α * max s 0) * dist ξ₁ ξ₂) :=
                    mul_le_mul_of_nonneg_right hle_z (by positivity)
                _ = ((1 + ‖z‖) * Real.exp (α * max s 0)) * dist ξ₁ ξ₂ := by ring
            calc E_s * m₀ ≤ (bieleckiWeight α s z * dist ξ₁ ξ₂) * m₀ :=
                  mul_le_mul_of_nonneg_right hle1 hm0_pos
              _ = m₀ * bieleckiWeight α s z * dist ξ₁ ξ₂ := by ring
          have hbw_nn : 0 ≤ bieleckiWeight α s z * dist ξ₁ ξ₂ :=
            mul_nonneg (bieleckiWeight_pos s z).le dist_nonneg
          calc (L : ℝ) * (bieleckiWeight α s z * dist ξ₁ ξ₂) + (L : ℝ) * E_s * m₀
              ≤ M * (bieleckiWeight α s z * dist ξ₁ ξ₂) +
                  M * (m₀ * bieleckiWeight α s z * dist ξ₁ ξ₂) := by
                refine add_le_add (mul_le_mul_of_nonneg_right hLM hbw_nn) ?_
                rw [mul_assoc (L : ℝ) E_s m₀]
                exact mul_le_mul hLM h1z (mul_nonneg hE_s_nn hm0_pos) (by positivity)
            _ = M * (2 + ∫ w, ‖w‖ ∂f₀) * bieleckiWeight α s z * dist ξ₁ ξ₂ := by
                dsimp [m₀]; ring

/-- Continuity of the parametric interval integral $(t, z) \mapsto \int_0^{\max(t, 0)} G(s, z)\,ds$
for any jointly continuous $G : \mathbb{R} \to \mathrm{PhaseSpace}\ d \to E$. -/
private theorem continuous_intervalIntegral_max_zero {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → PhaseSpace d → E} (hG : Continuous (uncurry G)) :
    Continuous (fun p : ℝ × PhaseSpace d ↦ ∫ s in (0 : ℝ)..max p.1 0, G s p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  let τ₀ : ℝ := max t₀ 0
  have hτ₀ : 0 ≤ τ₀ := le_max_right t₀ 0
  let K : Set (ℝ × PhaseSpace d) := Set.Icc 0 (τ₀ + 1) ×ˢ Metric.closedBall z₀ 1
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall z₀ 1)
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hG.continuousOn
  let C₁ : ℝ := max C 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right C 0
  have hG_le : ∀ s ∈ Set.Icc 0 (τ₀ + 1), ∀ z ∈ Metric.closedBall z₀ 1, ‖G s z‖ ≤ C₁ :=
    fun s hs z hz ↦ (hC (s, z) ⟨hs, hz⟩).trans (le_max_left C 0)
  have hG_s_cont : ∀ z, Continuous (fun s ↦ G s z) :=
    fun z ↦ hG.comp (continuous_id.prodMk continuous_const)
  have hG_z_cont : ∀ s, Continuous (fun z ↦ G s z) :=
    fun s ↦ hG.comp (continuous_const.prodMk continuous_id)
  have hz_cont : ContinuousAt (fun z ↦ ∫ s in (0 : ℝ)..τ₀, G s z) z₀ := by
    simp only [intervalIntegral.integral_of_le hτ₀]
    have : Fact (volume (Set.Ioc 0 τ₀) < ⊤) := ⟨measure_Ioc_lt_top⟩
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun _ : ℝ ↦ C₁) (F := fun z s ↦ G s z)
      (Eventually.of_forall fun z ↦ (hG_s_cont z).aestronglyMeasurable)
      ?_ (integrable_const C₁) (.of_forall fun s ↦ (hG_z_cont s).continuousAt)
    filter_upwards [Metric.closedBall_mem_nhds z₀ zero_lt_one] with z hz
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      hG_le s ⟨hs.1.le, hs.2.trans (by linarith)⟩ z hz
  rw [Metric.continuousAt_iff] at hz_cont ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := hz_cont (ε / 2) (half_pos hε)
  let δ : ℝ := min (min δ₁ 1) ((ε / 2) / (C₁ + 1))
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ zero_lt_one) (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨t, z⟩ hdist
  have ht_dist : dist t t₀ < δ := (le_max_left _ _).trans_lt hdist
  have hz_dist : dist z z₀ < δ := (le_max_right _ _).trans_lt hdist
  have ht_le1 : dist t t₀ ≤ 1 :=
    ht_dist.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hz_ball : z ∈ Metric.closedBall z₀ 1 :=
    Metric.mem_closedBall.mpr (hz_dist.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h1 : dist (∫ s in (0 : ℝ)..τ₀, G s z) (∫ s in (0 : ℝ)..τ₀, G s z₀) < ε / 2 :=
    hδ₁_bound (hz_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 : dist (∫ s in (0 : ℝ)..max t 0, G s z) (∫ s in (0 : ℝ)..τ₀, G s z) < ε / 2 := by
    rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left
      ((hG_s_cont z).intervalIntegrable _ _) ((hG_s_cont z).intervalIntegrable _ _)]
    have hmax_le : max t 0 ≤ τ₀ + 1 := by
      have hsub : t - t₀ ≤ 1 := (le_abs_self (t - t₀)).trans (by simpa [Real.dist_eq] using ht_le1)
      exact max_le (by linarith [le_max_left t₀ 0]) (by linarith)
    have hbound_s : ∀ s ∈ Set.uIoc τ₀ (max t 0), ‖G s z‖ ≤ C₁ := by
      intro s hs
      have hs_Icc : s ∈ Set.Icc 0 (τ₀ + 1) := by
        rcases Set.mem_uIoc.mp hs with ⟨h_lo, h_hi⟩ | ⟨h_lo, h_hi⟩
        · exact ⟨hτ₀.trans h_lo.le, h_hi.trans hmax_le⟩
        · exact ⟨(le_max_right t 0).trans h_lo.le, h_hi.trans (by linarith)⟩
      exact hG_le s hs_Icc z hz_ball
    have hmax_lip : |max t 0 - τ₀| ≤ dist t t₀ := by
      rw [Real.dist_eq]; exact abs_max_sub_max_le_abs t t₀ 0
    calc ‖∫ s in τ₀..max t 0, G s z‖
        ≤ C₁ * |max t 0 - τ₀| := intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
      _ ≤ (C₁ + 1) * dist t t₀ := by nlinarith [abs_nonneg (max t 0 - τ₀)]
      _ < (C₁ + 1) * ((ε / 2) / (C₁ + 1)) := by
          gcongr
          exact ht_dist.trans_le (min_le_right _ _)
      _ = ε / 2 := by field_simp [show C₁ + 1 ≠ 0 by linarith]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add h2 h1) |>.trans_eq (add_halves ε)

/-- Upper bound $\int_0^\tau e^{\alpha s}\,ds \le \alpha^{-1} e^{\alpha \tau}$ for $\alpha > 0$. -/
private theorem integral_exp_mul_le {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, Real.exp (α * s) ≤ α⁻¹ * Real.exp (α * τ) := by
  have hd : ∀ s ∈ Set.uIcc 0 τ,
      HasDerivAt (fun r ↦ α⁻¹ * Real.exp (α * r)) (Real.exp (α * s)) s := fun s _ ↦
    (((hasDerivAt_id s).const_mul α).exp.const_mul α⁻¹).congr_deriv
      (by simp only [id_eq]; field_simp [hα.ne'])
  have hint : IntervalIntegrable (fun s ↦ Real.exp (α * s)) volume 0 τ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have : 0 ≤ α⁻¹ * Real.exp (α * 0) := by positivity
  linarith

/-! ### Global Forward Well-Posedness Theorem -/

/-- **Global forward well-posedness of Lagrangian Vlasov solutions.** For any potential $W$
satisfying `AssW W` with $L$-Lipschitz gradient `gradW` and any initial measure $f_0 \in
\mathcal{P}_1(\mathbb{R}^d \times \mathbb{R}^d)$, there exists a global curve $f : \mathbb{R} \to
\mathrm{Measure}(\mathrm{PhaseSpace}\ d)$ with $f(0) = f_0$ which has finite first moment for
every $t \ge 0$, is a windowed Lagrangian Vlasov solution on $[0, T_{\mathrm{target}}]$ for every
$T_{\mathrm{target}} > 0$, and is narrowly continuous against all bounded continuous functions on
$[0, \infty)$. -/
theorem vlasovWellPosedness {d : ℕ} (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (L : NNReal) (hL : LipschitzWith L gradW)
    (f₀ : Measure (PhaseSpace d)) (hf₀ : HasFiniteFirstMoment f₀) :
    ∃ f : ℝ → Measure (PhaseSpace d),
      f 0 = f₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasFiniteFirstMoment (f t)) ∧
      (∀ T_target : ℝ, 0 < T_target →
        IsLagrangianVlasovSolutionOn gradW f T_target) ∧
      (∀ g : PhaseSpace d → ℝ, Continuous g → Bornology.IsBounded (Set.range g) →
        ContinuousOn (fun t ↦ ∫ z, g z ∂f t) (Set.Ici 0)) := by
  have hgradW0 : gradW 0 = 0 := by rw [hgradW 0, AssW.gradient_zero W]
  let M : ℝ := max 1 (L : ℝ)
  have hM_pos : 0 < M := lt_max_of_lt_left zero_lt_one
  have hm₀_nn : 0 ≤ ∫ w, ‖w‖ ∂f₀ := integral_nonneg fun _ ↦ norm_nonneg _
  let K₀ : ℝ := M * (2 + ∫ w, ‖w‖ ∂f₀)
  have hK₀_pos : 0 < K₀ := mul_pos hM_pos (by linarith)
  let α : ℝ := 2 * K₀
  have hα_pos : 0 < α := by positivity
  let T_raw : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d) →
      (ℝ × PhaseSpace d) → PhaseSpace d :=
    fun ξ p ↦ (bieleckiWeight α p.1 p.2)⁻¹ •
      ∫ s in (0 : ℝ)..max p.1 0, bieleckiRHS gradW α f₀ ξ s p.2
  have hT_cont : ∀ ξ, Continuous (T_raw ξ) := fun ξ ↦
    ((continuous_bieleckiWeight α).inv₀ fun p ↦ (bieleckiWeight_pos p.1 p.2).ne').smul
      (continuous_intervalIntegral_max_zero
        (continuous_uncurry_bieleckiRHS hL hgradW0 hα_pos.le hf₀ ξ))
  have hT_norm : ∀ ξ p, ‖T_raw ξ p‖ ≤ (1 + ‖ξ‖) / 2 := by
    rintro ξ ⟨t, z⟩
    let τ : ℝ := max t 0
    have hτ : 0 ≤ τ := le_max_right t 0
    have hbw_pos : 0 < bieleckiWeight α t z := bieleckiWeight_pos t z
    dsimp [T_raw]
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hbw_pos.le)]
    have hG_cont : Continuous (fun s ↦ bieleckiRHS gradW α f₀ ξ s z) :=
      (continuous_uncurry_bieleckiRHS hL hgradW0 hα_pos.le hf₀ ξ).comp
        (continuous_id.prodMk continuous_const)
    have hbound_int : IntervalIntegrable
        (fun s ↦ (K₀ * (1 + ‖ξ‖) * (1 + ‖z‖)) * Real.exp (α * s)) volume 0 τ :=
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable 0 τ
    have hint_le : ‖∫ s in (0 : ℝ)..τ, bieleckiRHS gradW α f₀ ξ s z‖ ≤
        (K₀ * (1 + ‖ξ‖) * (1 + ‖z‖)) * ∫ s in (0 : ℝ)..τ, Real.exp (α * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hτ
        (.of_forall fun s hs ↦ ?_) hbound_int
      have h1 := norm_bieleckiRHS_le hL hgradW0 hα_pos.le hf₀ ξ s z
      have hs_max : max s 0 = s := max_eq_left hs.1.le
      dsimp [bieleckiWeight] at h1
      rw [hs_max] at h1
      linarith
    have hexp_int := integral_exp_mul_le hα_pos τ
    calc (bieleckiWeight α t z)⁻¹ * ‖∫ s in (0 : ℝ)..τ, bieleckiRHS gradW α f₀ ξ s z‖
        ≤ (bieleckiWeight α t z)⁻¹ *
          ((K₀ * (1 + ‖ξ‖) * (1 + ‖z‖)) * (α⁻¹ * Real.exp (α * τ))) :=
          mul_le_mul_of_nonneg_left
            (hint_le.trans (mul_le_mul_of_nonneg_left hexp_int (by positivity)))
            (inv_nonneg.mpr hbw_pos.le)
      _ = (1 + ‖ξ‖) / 2 := by
          dsimp [bieleckiWeight, τ, α]
          have hz1 : 1 + ‖z‖ ≠ 0 := by linarith [norm_nonneg z]
          have hexp_ne : Real.exp (2 * K₀ * max t 0) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hK₀_pos.ne', hz1, hexp_ne]
  let T_map : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d) →
      BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d) :=
    fun ξ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (T_raw ξ) (hT_cont ξ) ((1 + ‖ξ‖) / 2) (hT_norm ξ)
  have hT_dist : ∀ ξ₁ ξ₂, dist (T_map ξ₁) (T_map ξ₂) ≤ (1 / 2 : ℝ) * dist ξ₁ ξ₂ := by
    intro ξ₁ ξ₂
    refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun p ↦ ?_
    rcases p with ⟨t, z⟩
    let τ : ℝ := max t 0
    have hτ : 0 ≤ τ := le_max_right t 0
    have hbw_pos : 0 < bieleckiWeight α t z := bieleckiWeight_pos t z
    change dist (T_raw ξ₁ (t, z)) (T_raw ξ₂ (t, z)) ≤ (1 / 2 : ℝ) * dist ξ₁ ξ₂
    dsimp [T_raw]
    have hG₁ : Continuous (fun s ↦ bieleckiRHS gradW α f₀ ξ₁ s z) :=
      (continuous_uncurry_bieleckiRHS hL hgradW0 hα_pos.le hf₀ ξ₁).comp
        (continuous_id.prodMk continuous_const)
    have hG₂ : Continuous (fun s ↦ bieleckiRHS gradW α f₀ ξ₂ s z) :=
      (continuous_uncurry_bieleckiRHS hL hgradW0 hα_pos.le hf₀ ξ₂).comp
        (continuous_id.prodMk continuous_const)
    rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hbw_pos.le),
      ← intervalIntegral.integral_sub (hG₁.intervalIntegrable 0 τ) (hG₂.intervalIntegrable 0 τ)]
    have hbound_int : IntervalIntegrable
        (fun s ↦ (K₀ * dist ξ₁ ξ₂ * (1 + ‖z‖)) * Real.exp (α * s)) volume 0 τ :=
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable 0 τ
    have hint_le : ‖∫ s in (0 : ℝ)..τ,
          (bieleckiRHS gradW α f₀ ξ₁ s z - bieleckiRHS gradW α f₀ ξ₂ s z)‖ ≤
        (K₀ * dist ξ₁ ξ₂ * (1 + ‖z‖)) * ∫ s in (0 : ℝ)..τ, Real.exp (α * s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.norm_integral_le_of_norm_le hτ
        (.of_forall fun s hs ↦ ?_) hbound_int
      have h1 := dist_bieleckiRHS_le hL hgradW0 hα_pos.le hf₀ ξ₁ ξ₂ s z
      rw [dist_eq_norm] at h1
      have hs_max : max s 0 = s := max_eq_left hs.1.le
      dsimp [bieleckiWeight] at h1
      rw [hs_max] at h1
      linarith
    have hexp_int := integral_exp_mul_le hα_pos τ
    calc (bieleckiWeight α t z)⁻¹ *
          ‖∫ s in (0 : ℝ)..τ, (bieleckiRHS gradW α f₀ ξ₁ s z - bieleckiRHS gradW α f₀ ξ₂ s z)‖
        ≤ (bieleckiWeight α t z)⁻¹ *
          ((K₀ * dist ξ₁ ξ₂ * (1 + ‖z‖)) * (α⁻¹ * Real.exp (α * τ))) :=
          mul_le_mul_of_nonneg_left
            (hint_le.trans (mul_le_mul_of_nonneg_left hexp_int (by positivity)))
            (inv_nonneg.mpr hbw_pos.le)
      _ = (1 / 2 : ℝ) * dist ξ₁ ξ₂ := by
          dsimp [bieleckiWeight, τ, α]
          have hz1 : 1 + ‖z‖ ≠ 0 := by linarith [norm_nonneg z]
          have hexp_ne : Real.exp (2 * K₀ * max t 0) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hK₀_pos.ne', hz1, hexp_ne]
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) T_map :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by simpa using hT_dist ξ₁ ξ₂⟩
  let ξ_star := ContractingWith.fixedPoint T_map hcontract
  have hfix : T_map ξ_star = ξ_star := hcontract.fixedPoint_isFixedPt
  have hfix_pt : ∀ t z, ξ_star (t, z) =
      (bieleckiWeight α t z)⁻¹ •
        ∫ s in (0 : ℝ)..max t 0, bieleckiRHS gradW α f₀ ξ_star s z :=
    fun t z ↦ (congrArg
      (fun g : BoundedContinuousFunction (ℝ × PhaseSpace d) (PhaseSpace d) ↦ g (t, z))
      hfix).symm
  let Φ : ℝ → PhaseSpace d → PhaseSpace d := bieleckiFlow α ξ_star
  let cX : ℝ → PhaseSpace d → PhysSpace d := fun t z ↦ (Φ t z).1
  let cV : ℝ → PhaseSpace d → PhysSpace d := fun t z ↦ (Φ t z).2
  let f : ℝ → Measure (PhaseSpace d) := fun t ↦ Measure.map (Φ t) f₀
  have hΦ_eq_int : ∀ t z, Φ t z =
      z + ∫ s in (0 : ℝ)..max t 0, bieleckiRHS gradW α f₀ ξ_star s z := by
    intro t z
    dsimp [Φ, bieleckiFlow]
    rw [hfix_pt t z, smul_smul, mul_inv_cancel₀ (bieleckiWeight_pos t z).ne', one_smul]
  have hΦ0 : ∀ z, Φ 0 z = z := fun z ↦ by
    rw [hΦ_eq_int 0 z, max_self, intervalIntegral.integral_same, add_zero]
  have hf0 : f 0 = f₀ := by
    dsimp [f]
    rw [show Φ 0 = id from funext hΦ0, Measure.map_id]
  have hflow_T : ∀ T_target : ℝ, 0 ≤ T_target →
      IsCharacteristicFlowOn gradW (fun t ↦ spatialMarginal (f t)) cX cV T_target := by
    intro T_target _
    rw [isCharacteristicFlowOn_def]
    refine ⟨fun z ↦ ⟨by simp [cX, hΦ0 z], by simp [cV, hΦ0 z]⟩,
      fun t ht z ↦ ?_, fun t ht z ↦ ?_⟩
    · have hG_cont : Continuous (fun s ↦ bieleckiRHS gradW α f₀ ξ_star s z) :=
        (continuous_uncurry_bieleckiRHS hL hgradW0 hα_pos.le hf₀ ξ_star).comp
          (continuous_id.prodMk continuous_const)
      have hd_int := ((intervalIntegral.integral_hasDerivAt_right
        (hG_cont.intervalIntegrable 0 t)
        hG_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hG_cont.continuousAt).const_add z).hasDerivWithinAt (s := Set.Icc 0 T_target)
      have hcongr : ∀ s ∈ Set.Icc (0 : ℝ) T_target,
          Φ s z = z + ∫ r in (0 : ℝ)..s, bieleckiRHS gradW α f₀ ξ_star r z := by
        intro s hs
        rw [hΦ_eq_int s z, max_eq_left hs.1]
      have hd_Φ := hd_int.congr hcongr (hcongr t ht)
      have hd_fst := hd_Φ.fst
      rw [bieleckiRHS, vlasovField_def] at hd_fst
      exact hd_fst
    · have hG_cont : Continuous (fun s ↦ bieleckiRHS gradW α f₀ ξ_star s z) :=
        (continuous_uncurry_bieleckiRHS hL hgradW0 hα_pos.le hf₀ ξ_star).comp
          (continuous_id.prodMk continuous_const)
      have hd_int := ((intervalIntegral.integral_hasDerivAt_right
        (hG_cont.intervalIntegrable 0 t)
        hG_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hG_cont.continuousAt).const_add z).hasDerivWithinAt (s := Set.Icc 0 T_target)
      have hcongr : ∀ s ∈ Set.Icc (0 : ℝ) T_target,
          Φ s z = z + ∫ r in (0 : ℝ)..s, bieleckiRHS gradW α f₀ ξ_star r z := by
        intro s hs
        rw [hΦ_eq_int s z, max_eq_left hs.1]
      have hd_Φ := hd_int.congr hcongr (hcongr t ht)
      have hd_snd := hd_Φ.snd
      rw [bieleckiRHS, vlasovField_def] at hd_snd
      exact hd_snd
  have hmap_f : ∀ t, f t = Measure.map (fun z ↦ (cX t z, cV t z)) (f 0) := fun t ↦ by
    rw [hf0]
  have hmeas_f : ∀ s, AEMeasurable (fun z ↦ (cX s z, cV s z)) (f 0) := fun s ↦
    (continuous_bieleckiFlow_t α ξ_star s).measurable.aemeasurable
  refine ⟨f, hf0, fun t ht ↦ ?_, fun T_target hT ↦ ?_, fun g hg_cont hg_bd ↦ ?_⟩
  · exact (isLagrangianVlasovSolutionOn_of_isCharacteristicFlowOn hL (hflow_T t ht)
      (fun s _ ↦ hmap_f s) (fun s _ ↦ hmeas_f s) (hf0 ▸ hf₀)).2 t ⟨ht, le_rfl⟩
  · exact (isLagrangianVlasovSolutionOn_of_isCharacteristicFlowOn hL (hflow_T T_target hT.le)
      (fun s _ ↦ hmap_f s) (fun s _ ↦ hmeas_f s) (hf0 ▸ hf₀)).1
  · obtain ⟨C_g, hC_g⟩ := isBounded_iff_forall_norm_le.1 hg_bd
    have hmeas_Φ : ∀ t : ℝ, Measurable (Φ t) :=
      fun t ↦ (continuous_bieleckiFlow_t α ξ_star t).measurable
    have hmap_int : ∀ t : ℝ, ∫ z, g z ∂(f t) = ∫ z, g (Φ t z) ∂f₀ := fun t ↦ by
      change ∫ z, g z ∂(Measure.map (Φ t) f₀) = _
      rw [integral_map (hmeas_Φ t).aemeasurable hg_cont.aestronglyMeasurable]
    simp_rw [hmap_int]
    have : IsProbabilityMeasure f₀ := hf₀.isProbabilityMeasure
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ max C_g 0)
      (fun t _ ↦ (hg_cont.comp (continuous_bieleckiFlow_t α ξ_star t)).aestronglyMeasurable)
      (fun t _ ↦ .of_forall fun z ↦ (hC_g (g (Φ t z)) ⟨Φ t z, rfl⟩).trans (le_max_left _ _))
      (integrable_const (max C_g 0)) (.of_forall fun z t _ ↦ ?_)
    exact (hg_cont.comp ((continuous_bieleckiFlow α ξ_star).comp
      (continuous_id.prodMk continuous_const))).continuousWithinAt

end Papers.arxiv_2607_08986

end
