/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.Defs
public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Positivity, Equilibria, and Eventual Boundedness for Delayed Lotka–Volterra Systems

Formalization of Section 4 of Carlo Cattani's delayed generalized Lotka–Volterra paper
(`arXiv:2606.20685`, `4_delayed.tex`), proved under standard Lean axioms:

1. **Local well-posedness**: clamping `clampR`/`clampedLVField`,
   retarded Lipschitz bound, `exists_isLocalDelayedLVSol`, `eqOn_of_isLocalDelayedLVSol`, and
   `exists_continuousDependence_localDelayedLVSol`.
2. **Positive invariance & strict positivity**: `localDelayedLVSol_eq_mul_exp_integral` and
local/global
   cone invariance.
3. **Equilibria (`\label{prop:interior-equilibrium}`, `\eqref{eq:five-variable-equilibrium}`)**:
   constant solutions, $r + Ax^\ast = 0$, $x^\ast = -A^{-1}r$, and the five-variable system.
4. **Sharp repair of eventual boundedness & non-vacuity**:
   $(b_i/m_i)\exp(b_i\delta_{ii}) + \varepsilon$, zero-self-delay recovery $b_i/m_i + \varepsilon$,
   and a joint 1D non-vacuity witness (see `BoundednessErratum.lean` for the refutation).

## Main declarations

* `clampR`, `clampedLVField`, `isRetardedLipschitz_clampedLVField`, `exists_isLocalDelayedLVSol`,
  `eqOn_of_isLocalDelayedLVSol`, `exists_continuousDependence_localDelayedLVSol` (all in
  `Papers.arxiv_2606_20685`).
* `localDelayedLVSol_eq_mul_exp_integral`, `nonneg_of_isLocalDelayedLVSol_nonnegHistory`,
  `pos_of_isLocalDelayedLVSol_posHistory`, `nonneg_of_isGlobalDelayedLVSol_nonnegHistory`,
  `pos_of_isGlobalDelayedLVSol_posHistory`.
* `isGlobalDelayedLVSol_const_iff_isDelayedLVEquilibrium`,
  `isInteriorEquilibrium_iff_add_mulVec_eq_zero`, `interiorEquilibrium_eq_neg_inv_mulVec`,
  `isInteriorEquilibrium_iff_neg_inv_pos`, `isInteriorEquilibrium_civilizational_iff`.
* `eventual_boundedness_of_isDiagonallyDissipative`, `eventual_boundedness_zero_self_delay`,
  `diagonallyDissipative_nonempty_witness`.

## References

* Carlo Cattani, *A Delayed Generalized Lotka–Volterra Model for Threshold Instability and
  Structural Recognition*, `arXiv:2606.20685`, Section 4 (`4_delayed.tex`, L901–1238).

## Formalization notes

* For `\label{thm:eventual-boundedness}` (`4_delayed.tex:1202-1214`), the claimed bound
  $b_i / m_i + \varepsilon$ fails for large $\delta_{ii} > 0$; the sharp bound
  $(b_i / m_i)\exp(b_i \delta_{ii}) + \varepsilon$ and $\delta_{ii} = 0$ recovery are proved here
  (see `Papers/arxiv_2606_20685/README.md`, `## Formalization Notes`, and
  `BoundednessErratum.lean`).
-/

public section

namespace Papers.arxiv_2606_20685

open Filter Metric Set Topology
open scoped Matrix

/-! ### 1. Local Existence, Uniqueness, and Continuous Dependence -/

section LocalWellPosedness

/-- Coordinatewise clamping map $t \mapsto \max(-R, \min(R, t))$ onto $[-R, R]$. -/
@[expose]
def clampR (R t : ℝ) : ℝ :=
  max (-R) (min R t)

/-- Definitional unfolding of `clampR`. -/
theorem clampR_def (R t : ℝ) : clampR R t = max (-R) (min R t) := rfl

/-- Clamped values satisfy $|{\mathrm{clampR}}(R, t)| \le R$ whenever $R \ge 0$. -/
theorem abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (t : ℝ) : |clampR R t| ≤ R := by
  rw [clampR_def, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Clamping is the identity on $[-R, R]$. -/
theorem clampR_eq_self {R t : ℝ} (ht : |t| ≤ R) : clampR R t = t := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rw [clampR_def, min_eq_right h2, max_eq_right h1]

/-- Coordinatewise clamping is $1$-Lipschitz on $\mathbb{R}$. -/
theorem abs_clampR_sub_le (R t₁ t₂ : ℝ) : |clampR R t₁ - clampR R t₂| ≤ |t₁ - t₂| := by
  have hmin : ∀ a b : ℝ, min R a - min R b ≤ |a - b| := fun a b ↦ by
    rcases le_total R b with hb | hb
    · rw [min_eq_left hb]; linarith [min_le_left R a, abs_nonneg (a - b)]
    · rw [min_eq_right hb]; linarith [min_le_right R a, le_abs_self (a - b)]
  have hmax : ∀ a b : ℝ, max (-R) a - max (-R) b ≤ |a - b| := fun a b ↦ by
    rcases le_total (-R) a with ha | ha
    · rw [max_eq_right ha]; linarith [le_max_right (-R) b, le_abs_self (a - b)]
    · rw [max_eq_left ha]; linarith [le_max_left (-R) b, abs_nonneg (a - b)]
  have hle : ∀ u v : ℝ, clampR R u - clampR R v ≤ |u - v| := fun u v ↦
    (hmax (min R u) (min R v)).trans
      (abs_le.mpr ⟨by linarith [hmin v u, abs_sub_comm u v], hmin u v⟩)
  exact abs_le.mpr ⟨by rw [abs_sub_comm]; linarith [hle t₂ t₁], hle t₁ t₂⟩

/-- Clamped delayed Lotka–Volterra vector field obtained by clamping every delayed and current
coordinate onto $[-R, R]$. -/
@[expose]
def clampedLVField {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ) (δ : ι → ι → ℝ)
    (R : ℝ) (ϕ : ℝ → ι → ℝ) : ι → ℝ :=
  fun i ↦ clampR R (ϕ 0 i) * (r i + ∑ j : ι, A i j * clampR R (ϕ (-δ i j) j))

/-- Definitional unfolding of `clampedLVField`. -/
theorem clampedLVField_def {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (R : ℝ) (ϕ : ℝ → ι → ℝ) :
    clampedLVField r A δ R ϕ =
      fun i ↦ clampR R (ϕ 0 i) * (r i + ∑ j : ι, A i j * clampR R (ϕ (-δ i j) j)) := rfl

/-- Coordinatewise evaluation of `clampedLVField`. -/
@[simp, grind =]
theorem clampedLVField_apply {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) (R : ℝ) (ϕ : ℝ → ι → ℝ) (i : ι) :
    clampedLVField r A δ R ϕ i =
      clampR R (ϕ 0 i) * (r i + ∑ j : ι, A i j * clampR R (ϕ (-δ i j) j)) := rfl

/-- When all history values on $[-\delta_{\max}, 0]$ lie in the ball of radius $R$,
`clampedLVField` coincides with `delayedLVField`. -/
theorem clampedLVField_eq_delayedLVField_of_norm_le {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {R : ℝ} {ϕ : ℝ → ι → ℝ}
    (hϕ : ∀ θ ∈ Icc (-maxDelay δ) 0, ‖ϕ θ‖ ≤ R) :
    clampedLVField r A δ R ϕ = delayedLVField r A δ ϕ := by
  ext i
  have h0 : |ϕ 0 i| ≤ R :=
    (norm_le_pi_norm (ϕ 0) i).trans (hϕ 0 ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩)
  have hdel : ∀ j : ι, |ϕ (-δ i j) j| ≤ R := fun j ↦
    (norm_le_pi_norm (ϕ (-δ i j)) j).trans (hϕ (-δ i j) (neg_delay_mem_Icc hδ i j))
  simp only [clampedLVField_apply, delayedLVField_apply, clampR_eq_self h0]
  refine congrArg (fun s ↦ ϕ 0 i * (r i + s)) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [clampR_eq_self (hdel j)]

/-- Global uniform norm bound on `clampedLVField` for $R \ge 0$. -/
theorem norm_clampedLVField_le {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (δ : ι → ι → ℝ) {R : ℝ} (hR : 0 ≤ R) (ϕ : ℝ → ι → ℝ) :
    ‖clampedLVField r A δ R ϕ‖ ≤ R * ∑ i : ι, (|r i| + ∑ j : ι, |A i j| * R) := by
  have hbound_nn : 0 ≤ R * ∑ i : ι, (|r i| + ∑ j : ι, |A i j| * R) :=
    mul_nonneg hR (Finset.sum_nonneg fun _ _ ↦ by positivity)
  refine (pi_norm_le_iff_of_nonneg hbound_nn).mpr fun i ↦ ?_
  change |clampR R (ϕ 0 i) * (r i + ∑ j : ι, A i j * clampR R (ϕ (-δ i j) j))| ≤ _
  have hinner : |r i + ∑ j : ι, A i j * clampR R (ϕ (-δ i j) j)| ≤
      |r i| + ∑ j : ι, |A i j| * R := (abs_add_le _ _).trans <| add_le_add le_rfl <|
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_clampR_le hR _) (abs_nonneg _)
  have hrow : |clampR R (ϕ 0 i) * (r i + ∑ j : ι, A i j * clampR R (ϕ (-δ i j) j))| ≤
      R * (|r i| + ∑ j : ι, |A i j| * R) := by
    rw [abs_mul]; exact mul_le_mul (abs_clampR_le hR _) hinner (abs_nonneg _) hR
  exact hrow.trans <| mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun k ↦ |r k| + ∑ j : ι, |A k j| * R) (fun k _ ↦ by positivity) (Finset.mem_univ i)) hR

/-- `clampedLVField r A δ R` is globally history-Lipschitz on $[-\delta_{\max}, 0]$. -/
theorem isRetardedLipschitz_clampedLVField {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {R : ℝ} (hR : 0 ≤ R) :
    ODE.IsRetardedLipschitz (clampedLVField r A δ R) (maxDelay δ)
      (∑ i : ι, (|r i| + 2 * R * ∑ j : ι, |A i j|)) := by
  set L : ℝ := ∑ i : ι, (|r i| + 2 * R * ∑ j : ι, |A i j|)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨hL, fun ϕ₁ ϕ₂ h₁ h₂ ↦ ?_⟩
  set M : ℝ := ODE.historySupNorm (maxDelay δ) (ϕ₁ - ϕ₂)
  have hM : 0 ≤ M := ODE.historySupNorm_nonneg _ _
  have hsub : ContinuousOn (ϕ₁ - ϕ₂) (Icc (-maxDelay δ) 0) := h₁.sub h₂
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL hM)).mpr fun i ↦ ?_
  change |clampedLVField r A δ R ϕ₁ i - clampedLVField r A δ R ϕ₂ i| ≤ L * M
  set u₁ := clampR R (ϕ₁ 0 i)
  set u₂ := clampR R (ϕ₂ 0 i)
  set v₁ := r i + ∑ j : ι, A i j * clampR R (ϕ₁ (-δ i j) j)
  set v₂ := r i + ∑ j : ι, A i j * clampR R (ϕ₂ (-δ i j) j)
  have hu₁₂ : |u₁ - u₂| ≤ M := (abs_clampR_sub_le R (ϕ₁ 0 i) (ϕ₂ 0 i)).trans <|
    (norm_le_pi_norm ((ϕ₁ - ϕ₂) 0) i).trans <|
      ODE.norm_apply_le_historySupNorm hsub ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩
  have hv₁ : |v₁| ≤ |r i| + ∑ j : ι, |A i j| * R := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_clampR_le hR _) (abs_nonneg _)
  have hv₁₂ : |v₁ - v₂| ≤ (∑ j : ι, |A i j|) * M := by
    have hdiff : v₁ - v₂ =
        ∑ j : ι, A i j * (clampR R (ϕ₁ (-δ i j) j) - clampR R (ϕ₂ (-δ i j) j)) := by
      simp only [v₁, v₂, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_clampR_sub_le R _ _).trans <|
      (norm_le_pi_norm ((ϕ₁ - ϕ₂) (-δ i j)) j).trans <|
        ODE.norm_apply_le_historySupNorm hsub (neg_delay_mem_Icc hδ i j)) (abs_nonneg _)
  have hprod : |u₁ * v₁ - u₂ * v₂| ≤ (|r i| + 2 * R * ∑ j : ι, |A i j|) * M := by
    rw [show u₁ * v₁ - u₂ * v₂ = (u₁ - u₂) * v₁ + u₂ * (v₁ - v₂) by ring]
    calc |(u₁ - u₂) * v₁ + u₂ * (v₁ - v₂)|
        ≤ |u₁ - u₂| * |v₁| + |u₂| * |v₁ - v₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M * (|r i| + ∑ j : ι, |A i j| * R) + R * ((∑ j : ι, |A i j|) * M) :=
          add_le_add (mul_le_mul hu₁₂ hv₁ (abs_nonneg _) hM)
            (mul_le_mul (abs_clampR_le hR _) hv₁₂ (abs_nonneg _) hR)
      _ = (|r i| + 2 * R * ∑ j : ι, |A i j|) * M := by rw [← Finset.sum_mul]; ring
  have hrow : |r i| + 2 * R * ∑ j : ι, |A i j| ≤ L :=
    Finset.single_le_sum (f := fun k ↦ |r k| + 2 * R * ∑ j : ι, |A k j|)
      (fun k _ ↦ by positivity) (Finset.mem_univ i)
  exact hprod.trans (mul_le_mul_of_nonneg_right hrow hM)

private theorem exists_globalClampedSol_isLocalDelayedLVSol {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    {R : ℝ} (ψ : HistorySpace δ) (hψR : ‖ψ‖ + 1 ≤ R) :
    let M_R := R * (∑ i : ι, (|r i| + ∑ j : ι, |A i j| * R)) + 1
    let Tmax := 1 / M_R
    0 < Tmax ∧ ∃ x : ℝ → ι → ℝ,
      ODE.IsGlobalRetardedSol (maxDelay δ) (clampedLVField r A δ R) (extendHistory hδ ψ) x ∧
        IsLocalDelayedLVSol r A δ ψ Tmax x := by
  have hR : 0 ≤ R := by linarith [norm_nonneg ψ]
  set M_R : ℝ := R * (∑ i : ι, (|r i| + ∑ j : ι, |A i j| * R)) + 1
  have hMR_pos : 0 < M_R := by
    linarith [mul_nonneg hR (Finset.sum_nonneg fun _ _ ↦ by positivity :
      0 ≤ ∑ i : ι, (|r i| + ∑ j : ι, |A i j| * R))]
  set Tmax : ℝ := 1 / M_R
  have hTmax_pos : 0 < Tmax := one_div_pos.mpr hMR_pos
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz (maxDelay_nonneg hδ)
    (isRetardedLipschitz_clampedLVField r A hδ hR) (continuous_extendHistory hδ ψ).continuousOn
  have hx_bound : ∀ t ∈ Icc (-maxDelay δ) Tmax, ‖x t‖ ≤ R := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · have hmem : t ∈ Icc (-maxDelay δ) 0 := ⟨ht.1, ht0⟩
      rw [hx.eqOn hmem, extendHistory_of_mem hδ ψ hmem]
      exact (ψ.norm_coe_le_norm ⟨t, hmem⟩).trans (by linarith)
    · have ht_Icc : t ∈ Icc 0 Tmax := ⟨(not_le.mp ht0).le, ht.2⟩
      have hderiv : ∀ s ∈ Icc (0 : ℝ) Tmax,
          HasDerivWithinAt x (clampedLVField r A δ R (ODE.historySegment x s))
            (Icc 0 Tmax) s :=
        fun s hs ↦ (hx.hasDerivWithinAt s hs.1).mono Icc_subset_Ici_self
      have hmvt : ‖x t - x 0‖ ≤ M_R * ‖t - 0‖ :=
        convex_Icc (0 : ℝ) Tmax |>.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
          (fun s _ ↦ (norm_clampedLVField_le r A δ hR _).trans (by linarith))
          ⟨le_rfl, hTmax_pos.le⟩ ht_Icc
      have ht_le : M_R * ‖t - 0‖ ≤ 1 := by
        rw [sub_zero, Real.norm_of_nonneg ht_Icc.1]
        exact (mul_le_mul_of_nonneg_left ht_Icc.2 hMR_pos.le).trans_eq
          (mul_one_div_cancel hMR_pos.ne')
      have hx0 : ‖x 0‖ ≤ ‖ψ‖ := by
        have hmem0 : (0 : ℝ) ∈ Icc (-maxDelay δ) 0 := ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩
        rw [hx.eqOn hmem0, extendHistory_of_mem hδ ψ hmem0]
        exact ψ.norm_coe_le_norm _
      calc ‖x t‖ = ‖x 0 + (x t - x 0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x 0‖ + ‖x t - x 0‖ := norm_add_le _ _
        _ ≤ ‖ψ‖ + 1 := add_le_add hx0 (hmvt.trans ht_le)
        _ ≤ R := hψR
  refine ⟨hTmax_pos, x, hx, hTmax_pos,
    fun s ↦ (hx.eqOn s.2).trans (extendHistory_of_mem hδ ψ s.2),
    hx.continuousOn.mono Ico_subset_Ici_self, fun τ hτ ↦ ?_⟩
  rw [← clampedLVField_eq_delayedLVField_of_norm_le r A hδ (R := R)
    (ϕ := ODE.historySegment x τ) fun θ hθ ↦ by
      rw [ODE.historySegment_apply]
      exact hx_bound (τ + θ) ⟨by linarith [hτ.1, hθ.1], by linarith [hτ.2, hθ.2]⟩]
  exact (hx.hasDerivWithinAt τ hτ.1).mono Ico_subset_Ici_self

/-- **Local existence**: every continuous initial history
$\varphi \in \mathcal{C}$ admits a local solution on $[-\delta_{\max}, T_{\max})$ for some
$T_{\max} > 0$. -/
theorem exists_isLocalDelayedLVSol {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (φ : HistorySpace δ) :
    ∃ Tmax > (0 : ℝ), ∃ x : ℝ → ι → ℝ, IsLocalDelayedLVSol r A δ φ Tmax x := by
  obtain ⟨hTmax, x, _, hx_local⟩ :=
    exists_globalClampedSol_isLocalDelayedLVSol r A hδ φ (R := ‖φ‖ + 1) le_rfl
  exact ⟨_, hTmax, x, hx_local⟩

/-- **Local uniqueness**: two local solutions from the same
history $\varphi$ on $[-\delta_{\max}, T_{\max})$ coincide on $[-\delta_{\max}, T_{\max})$. -/
theorem eqOn_of_isLocalDelayedLVSol {ι : Type*} [Fintype ι] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {φ : HistorySpace δ} {Tmax : ℝ}
    {x₁ x₂ : ℝ → ι → ℝ} (hx₁ : IsLocalDelayedLVSol r A δ φ Tmax x₁)
    (hx₂ : IsLocalDelayedLVSol r A δ φ Tmax x₂) :
    EqOn x₁ x₂ (Ico (-maxDelay δ) Tmax) := by
  intro τ hτ
  by_cases hτ0 : τ ≤ 0
  · exact (hx₁.2.1 ⟨τ, hτ.1, hτ0⟩).trans (hx₂.2.1 ⟨τ, hτ.1, hτ0⟩).symm
  · have hτ_pos : 0 < τ := not_le.mp hτ0
    have hsub : Icc (-maxDelay δ) τ ⊆ Ico (-maxDelay δ) Tmax := fun s hs ↦
      ⟨hs.1, hs.2.trans_lt hτ.2⟩
    have hS_ne : (Icc (-maxDelay δ) τ).Nonempty :=
      ⟨0, neg_nonpos.mpr (maxDelay_nonneg hδ), hτ_pos.le⟩
    have hc₁ : ContinuousOn x₁ (Icc (-maxDelay δ) τ) := hx₁.2.2.1.mono hsub
    have hc₂ : ContinuousOn x₂ (Icc (-maxDelay δ) τ) := hx₂.2.2.1.mono hsub
    obtain ⟨t₁, _, ht₁⟩ :=
      isCompact_Icc.exists_isMaxOn hS_ne (continuous_norm.comp_continuousOn hc₁)
    obtain ⟨t₂, _, ht₂⟩ :=
      isCompact_Icc.exists_isMaxOn hS_ne (continuous_norm.comp_continuousOn hc₂)
    set R : ℝ := max ‖x₁ t₁‖ ‖x₂ t₂‖ + 1
    have hR : 0 < R := by linarith [norm_nonneg (x₁ t₁), le_max_left ‖x₁ t₁‖ ‖x₂ t₂‖]
    have hLip := isRetardedLipschitz_clampedLVField r A hδ hR.le
    obtain ⟨x₀, _, _, _, _, huniq⟩ := ODE.existsUnique_on_Icc_of_isRetardedLipschitz
      (maxDelay_nonneg hδ) hτ_pos.le hLip (continuous_extendHistory hδ φ).continuousOn
    have hint_of_sol : ∀ {y : ℝ → ι → ℝ}, IsLocalDelayedLVSol r A δ φ Tmax y →
        ContinuousOn y (Icc (-maxDelay δ) τ) →
        (∀ t ∈ Icc (-maxDelay δ) τ, ‖y t‖ ≤ R) →
        ∀ t ∈ Icc (0 : ℝ) τ, y t = extendHistory hδ φ 0 +
          ∫ s in (0 : ℝ)..t, clampedLVField r A δ R (ODE.historySegment y s) :=
      fun {y} hy hy_cont hy_le t ht ↦ by
        have hint : IntervalIntegrable
            (fun s ↦ clampedLVField r A δ R (ODE.historySegment y s)) MeasureTheory.volume 0 t :=
          ((hLip.continuousOn_historySegment (maxDelay_nonneg hδ) hy_cont).mono
            (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
        have hderiv : ∀ s ∈ Ioo (0 : ℝ) t,
            HasDerivAt y (clampedLVField r A δ R (ODE.historySegment y s)) s := fun s hs ↦ by
          rw [clampedLVField_eq_delayedLVField_of_norm_le r A hδ (ϕ := ODE.historySegment y s)
            fun θ hθ ↦ by
              rw [ODE.historySegment_apply]
              exact hy_le (s + θ) ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, ht.2, hθ.2]⟩]
          exact hy.hasDerivAt ⟨hs.1, hs.2.trans (ht.2.trans_lt hτ.2)⟩
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (hy_cont.mono fun s hs ↦ ⟨(neg_nonpos.mpr (maxDelay_nonneg hδ)).trans hs.1,
            hs.2.trans ht.2⟩) hderiv hint
        have hy0 : y 0 = extendHistory hδ φ 0 := by
          have h0 : (0 : ℝ) ∈ Icc (-maxDelay δ) 0 := ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩
          rw [hy.2.1 ⟨0, h0⟩, extendHistory_of_mem hδ φ h0]
        rw [hftc, hy0, add_sub_cancel]
    have hle₁ : ∀ t ∈ Icc (-maxDelay δ) τ, ‖x₁ t‖ ≤ R := fun t ht ↦
      (ht₁ ht).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
    have hle₂ : ∀ t ∈ Icc (-maxDelay δ) τ, ‖x₂ t‖ ≤ R := fun t ht ↦
      (ht₂ ht).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
    have heq₁ : EqOn x₁ x₀ (Icc (-maxDelay δ) τ) := huniq x₁
      (fun s hs ↦ (hx₁.2.1 ⟨s, hs⟩).trans (extendHistory_of_mem hδ φ hs).symm) hc₁
      (hint_of_sol hx₁ hc₁ hle₁)
    have heq₂ : EqOn x₂ x₀ (Icc (-maxDelay δ) τ) := huniq x₂
      (fun s hs ↦ (hx₂.2.1 ⟨s, hs⟩).trans (extendHistory_of_mem hδ φ hs).symm) hc₂
      (hint_of_sol hx₂ hc₂ hle₂)
    exact (heq₁ ⟨by linarith [maxDelay_nonneg hδ], le_rfl⟩).trans
      (heq₂ ⟨by linarith [maxDelay_nonneg hδ], le_rfl⟩).symm

/-- **Continuous dependence on initial history**: near any
initial history $\varphi \in \mathcal{C}$, there is a uniform local time horizon $T_{\max} > 0$
and a local solution $x_\varphi$ on $[-\delta_{\max}, T_{\max})$ such that for every
$\varepsilon > 0$, all sufficiently close initial histories admit local solutions on
$[-\delta_{\max}, T_{\max})$ uniformly within $\varepsilon$ of $x_\varphi$. -/
theorem exists_continuousDependence_localDelayedLVSol {ι : Type*} [Fintype ι] (r : ι → ℝ)
    (A : Matrix ι ι ℝ) {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) (φ : HistorySpace δ) :
    ∃ Tmax > (0 : ℝ), ∃ x_φ : ℝ → ι → ℝ,
      IsLocalDelayedLVSol r A δ φ Tmax x_φ ∧
      ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ ψ : HistorySpace δ, ‖ψ - φ‖ < η →
        ∃ x_ψ : ℝ → ι → ℝ,
          IsLocalDelayedLVSol r A δ ψ Tmax x_ψ ∧
          ∀ τ ∈ Ico (-maxDelay δ) Tmax, ‖x_ψ τ - x_φ τ‖ < ε := by
  set R : ℝ := ‖φ‖ + 2
  have hR : 0 ≤ R := by linarith [norm_nonneg φ]
  set L_R : ℝ := ∑ i : ι, (|r i| + 2 * R * ∑ j : ι, |A i j|)
  have hLip := isRetardedLipschitz_clampedLVField r A hδ hR
  obtain ⟨hTmax, x_φ, hx_φ_glob, hx_φ_loc⟩ :=
    exists_globalClampedSol_isLocalDelayedLVSol r A hδ φ (R := R) (by linarith)
  set Tmax : ℝ := 1 / (R * (∑ i : ι, (|r i| + ∑ j : ι, |A i j| * R)) + 1)
  have hexp_pos : 0 < Real.exp (L_R * Tmax) + 1 := by positivity
  refine ⟨Tmax, hTmax, x_φ, hx_φ_loc, fun ε hε ↦ ?_⟩
  set η : ℝ := min 1 (ε / (Real.exp (L_R * Tmax) + 1))
  refine ⟨η, lt_min zero_lt_one (div_pos hε hexp_pos), fun ψ hψ ↦ ?_⟩
  have hψ_lt1 : ‖ψ - φ‖ < 1 := hψ.trans_le (min_le_left _ _)
  have hψR : ‖ψ‖ + 1 ≤ R := by
    have htri : ‖ψ‖ ≤ ‖φ‖ + ‖ψ - φ‖ := by
      simpa only [add_sub_cancel] using norm_add_le φ (ψ - φ)
    linarith
  obtain ⟨_, x_ψ, hx_ψ_glob, hx_ψ_loc⟩ :=
    exists_globalClampedSol_isLocalDelayedLVSol r A hδ ψ (R := R) hψR
  refine ⟨x_ψ, hx_ψ_loc, fun τ hτ ↦ ?_⟩
  have hlt_exp : ‖ψ - φ‖ * Real.exp (L_R * Tmax) < ε := by
    calc ‖ψ - φ‖ * Real.exp (L_R * Tmax)
        < (ε / (Real.exp (L_R * Tmax) + 1)) * Real.exp (L_R * Tmax) :=
          mul_lt_mul_of_pos_right (hψ.trans_le (min_le_right _ _)) (Real.exp_pos _)
      _ < (ε / (Real.exp (L_R * Tmax) + 1)) * (Real.exp (L_R * Tmax) + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hexp_pos)
      _ = ε := div_mul_cancel₀ ε hexp_pos.ne'
  by_cases hτ0 : τ ≤ 0
  · rw [hx_ψ_loc.2.1 ⟨τ, hτ.1, hτ0⟩, hx_φ_loc.2.1 ⟨τ, hτ.1, hτ0⟩]
    calc ‖ψ ⟨τ, hτ.1, hτ0⟩ - φ ⟨τ, hτ.1, hτ0⟩‖
        ≤ ‖ψ - φ‖ := (ψ - φ).norm_coe_le_norm ⟨τ, hτ.1, hτ0⟩
      _ ≤ ‖ψ - φ‖ * Real.exp (L_R * Tmax) :=
          le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hLip.nonneg hTmax.le))
      _ < ε := hlt_exp
  · have hgr := ODE.norm_sub_le_of_isGlobalRetardedSol (maxDelay_nonneg hδ) hLip
      hx_ψ_glob hx_φ_glob (not_le.mp hτ0).le
    have hsup : ODE.historySupNorm (maxDelay δ) (extendHistory hδ ψ - extendHistory hδ φ) =
        ‖ψ - φ‖ :=
      ODE.historySupNorm_projIcc_eq_norm (maxDelay_nonneg hδ) (ψ - φ)
    calc ‖x_ψ τ - x_φ τ‖
        ≤ ‖ψ - φ‖ * Real.exp (L_R * τ) := by simpa only [hsup] using hgr
      _ ≤ ‖ψ - φ‖ * Real.exp (L_R * Tmax) := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hLip.nonneg)) (norm_nonneg _)
      _ < ε := hlt_exp

end LocalWellPosedness

/-! ### 2. Positive Invariance and Strict Positivity -/

section Positivity

/-- **Integrating factor formula**: for any local solution $x$ on $[-\delta_{\max}, T_{\max})$,
every coordinate satisfies $x_i(\tau) = \varphi_i(0)\exp\bigl(\int_0^\tau g_i(s)\,\mathrm{d}s\bigr)$
with $g_i(s) = r_i + \sum_j a_{ij} x_j(s - \delta_{ij})$. -/
theorem localDelayedLVSol_eq_mul_exp_integral {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {φ : HistorySpace δ}
    {Tmax : ℝ} {x : ℝ → ι → ℝ} (hx : IsLocalDelayedLVSol r A δ φ Tmax x)
    {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) Tmax) (i : ι) :
    x τ i =
      φ ⟨0, ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩⟩ i *
        Real.exp (∫ s in (0 : ℝ)..τ, (r i + ∑ j : ι, A i j * x (s - δ i j) j)) := by
  let g : ℝ → ℝ := fun s ↦ r i + ∑ j : ι, A i j * x (s - δ i j) j
  have hg_cont : ContinuousOn g (Ico 0 Tmax) :=
    continuousOn_const.add (continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul ((continuous_apply j).comp_continuousOn
        (hx.2.2.1.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
          ⟨by linarith [hs.1, le_maxDelay δ i j], by linarith [hs.2, hδ i j]⟩)))
  have hu_deriv : ∀ s ∈ Ico (0 : ℝ) Tmax,
      HasDerivWithinAt (fun t ↦ x t i) (g s • x s i) (Ico 0 Tmax) s := fun s hs ↦ by
    have hd := (hasDerivWithinAt_pi.mp (hx.2.2.2 s hs)) i
    rw [delayedLVField_historySegment] at hd
    simpa only [g, smul_eq_mul, mul_comm] using hd
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul Set.ordConnected_Ico
    hg_cont hu_deriv ⟨le_rfl, hx.1⟩ hτ
  have h0 : x 0 i = φ ⟨0, ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩⟩ i :=
    congrFun (hx.2.1 ⟨0, ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩⟩) i
  rw [smul_eq_mul, mul_comm, h0] at hsol
  exact hsol

/-- **Positive invariance of $\mathbb{R}_+^n$**: if
$\varphi \in \mathcal{C}_+$, then any local solution stays in $\mathbb{R}_+^n$ on $[0, T_{\max})$.
-/
theorem nonneg_of_isLocalDelayedLVSol_nonnegHistory {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {φ : HistorySpace δ}
    (hφ : φ ∈ NonnegHistory δ) {Tmax : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsLocalDelayedLVSol r A δ φ Tmax x) :
    ∀ τ ∈ Ico (0 : ℝ) Tmax, ∀ i : ι, 0 ≤ x τ i := fun τ hτ i ↦ by
  rw [localDelayedLVSol_eq_mul_exp_integral hδ hx hτ i]
  exact mul_nonneg (hφ ⟨0, ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩⟩ i) (Real.exp_pos _).le

/-- **Strict positivity**: if $\varphi \in \mathcal{C}_{++}$,
then every coordinate of a local solution remains strictly positive on $[0, T_{\max})$. -/
theorem pos_of_isLocalDelayedLVSol_posHistory {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {φ : HistorySpace δ}
    (hφ : φ ∈ PosHistory δ) {Tmax : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsLocalDelayedLVSol r A δ φ Tmax x) :
    ∀ τ ∈ Ico (0 : ℝ) Tmax, ∀ i : ι, 0 < x τ i := fun τ hτ i ↦ by
  rw [localDelayedLVSol_eq_mul_exp_integral hδ hx hτ i]
  exact mul_pos (hφ ⟨0, ⟨neg_nonpos.mpr (maxDelay_nonneg hδ), le_rfl⟩⟩ i) (Real.exp_pos _)

/-- **Global positive invariance of $\mathbb{R}_+^n$**: if $\varphi \in \mathcal{C}_+$, then any
global solution stays in $\mathbb{R}_+^n$ for all $\tau \ge 0$. -/
theorem nonneg_of_isGlobalDelayedLVSol_nonnegHistory {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} {hδ : IsInteractionDelay δ} {φ : HistorySpace δ}
    (hφ : φ ∈ NonnegHistory δ) {x : ℝ → ι → ℝ} (hx : IsGlobalDelayedLVSol r A δ hδ φ x) :
    ∀ τ ≥ (0 : ℝ), ∀ i : ι, 0 ≤ x τ i := fun τ hτ i ↦
  nonneg_of_isLocalDelayedLVSol_nonnegHistory hδ hφ
    (hx.isLocalDelayedLVSol (by linarith : (0 : ℝ) < τ + 1)) τ ⟨hτ, by linarith⟩ i

/-- **Global strict positivity**: if $\varphi \in \mathcal{C}_{++}$, then any global solution
remains strictly positive for all $\tau \ge 0$. -/
theorem pos_of_isGlobalDelayedLVSol_posHistory {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} {hδ : IsInteractionDelay δ} {φ : HistorySpace δ}
    (hφ : φ ∈ PosHistory δ) {x : ℝ → ι → ℝ} (hx : IsGlobalDelayedLVSol r A δ hδ φ x) :
    ∀ τ ≥ (0 : ℝ), ∀ i : ι, 0 < x τ i := fun τ hτ i ↦
  pos_of_isLocalDelayedLVSol_posHistory hδ hφ
    (hx.isLocalDelayedLVSol (by linarith : (0 : ℝ) < τ + 1)) τ ⟨hτ, by linarith⟩ i

private theorem pos_on_Ici_of_isGlobalDelayedLVSol_posHistory {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} {hδ : IsInteractionDelay δ}
    {φ : HistorySpace δ} (hφ : φ ∈ PosHistory δ) {x : ℝ → ι → ℝ}
    (hx : IsGlobalDelayedLVSol r A δ hδ φ x) :
    ∀ τ ≥ -maxDelay δ, ∀ i : ι, 0 < x τ i := fun τ hτ i ↦ by
  by_cases hτ0 : τ ≤ 0
  · have hmem : τ ∈ Icc (-maxDelay δ) 0 := ⟨hτ, hτ0⟩
    rw [hx.eqOn hmem, extendHistory_of_mem hδ φ hmem]
    exact hφ ⟨τ, hmem⟩ i
  · exact pos_of_isGlobalDelayedLVSol_posHistory hφ hx τ (not_le.mp hτ0).le i

end Positivity

/-! ### 3. Equilibria and Five-Variable Algebraic System -/

section Equilibria

/-- A constant curve $x(\tau) \equiv x^\ast$ is a global delayed Lotka–Volterra solution if and
only if $x^\ast$ is a delayed Lotka–Volterra equilibrium. -/
theorem isGlobalDelayedLVSol_const_iff_isDelayedLVEquilibrium {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (xStar : ι → ℝ) :
    IsGlobalDelayedLVSol r A δ hδ (ContinuousMap.const _ xStar) (fun _ ↦ xStar) ↔
      IsDelayedLVEquilibrium r A xStar := by
  constructor
  · intro hsol
    have h0 := (hasDerivAt_const (1 : ℝ) xStar).unique (hsol.hasDerivAt (t := 1) zero_lt_one)
    rw [isDelayedLVEquilibrium_iff]
    intro i
    simpa [delayedLVField_apply] using (congrFun h0 i).symm
  · intro heq
    refine ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_⟩
    have hzero : delayedLVField r A δ (ODE.historySegment (fun _ ↦ xStar) t) = 0 := by
      ext i; rw [delayedLVField_historySegment]; exact (isDelayedLVEquilibrium_iff.mp heq) i
    rw [hzero]
    exact hasDerivWithinAt_const t (Ici 0) xStar

/-- **Interior equilibrium condition**: for
$x^\ast \in \mathbb{R}_{++}^n$, $x^\ast$ is an equilibrium if and only if $r + A x^\ast = 0$. -/
theorem isInteriorEquilibrium_iff_add_mulVec_eq_zero {ι : Type*} [Fintype ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ} (hx : ∀ i : ι, 0 < xStar i) :
    IsDelayedLVEquilibrium r A xStar ↔ r + A *ᵥ xStar = 0 := by
  simp only [isDelayedLVEquilibrium_iff, funext_iff, Pi.add_apply, Pi.zero_apply,
    Matrix.mulVec, dotProduct]
  exact ⟨fun h i ↦ (mul_eq_zero.mp (h i)).resolve_left (hx i).ne',
    fun h i ↦ by rw [h i, mul_zero]⟩

/-- **Invertible interior equilibrium formula**: if $A$ is
invertible and $r + A x^\ast = 0$, then $x^\ast = -A^{-1} r$. -/
theorem interiorEquilibrium_eq_neg_inv_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} {xStar : ι → ℝ} (hA : IsUnit A)
    (hr : r + A *ᵥ xStar = 0) :
    xStar = -(A⁻¹ *ᵥ r) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  calc xStar = (1 : Matrix ι ι ℝ) *ᵥ xStar := (Matrix.one_mulVec xStar).symm
    _ = (A⁻¹ * A) *ᵥ xStar := by rw [Matrix.nonsing_inv_mul A hdet]
    _ = A⁻¹ *ᵥ (A *ᵥ xStar) := by rw [Matrix.mulVec_mulVec]
    _ = A⁻¹ *ᵥ (-r) := by rw [eq_neg_of_add_eq_zero_right hr]
    _ = -(A⁻¹ *ᵥ r) := by rw [Matrix.mulVec_neg]

/-- **Feasibility criterion**: when $A$ is invertible,
$-A^{-1} r$ is an interior equilibrium if and only if $-A^{-1} r \in \mathbb{R}_{++}^n$. -/
theorem isInteriorEquilibrium_iff_neg_inv_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ} {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    IsInteriorEquilibrium r A (-(A⁻¹ *ᵥ r)) ↔ ∀ i : ι, 0 < (-(A⁻¹ *ᵥ r)) i := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hr : r + A *ᵥ (-(A⁻¹ *ᵥ r)) = 0 := by
    calc r + A *ᵥ (-(A⁻¹ *ᵥ r))
        = r + -(A *ᵥ (A⁻¹ *ᵥ r)) := by rw [Matrix.mulVec_neg]
      _ = r + -((A * A⁻¹) *ᵥ r) := by rw [← Matrix.mulVec_mulVec]
      _ = r + -((1 : Matrix ι ι ℝ) *ᵥ r) := by rw [Matrix.mul_nonsing_inv A hdet]
      _ = r + -r := by rw [Matrix.one_mulVec]
      _ = 0 := add_neg_cancel r
  rw [isInteriorEquilibrium_iff]
  exact ⟨fun h ↦ h.2, fun hpos ↦ ⟨(isInteriorEquilibrium_iff_add_mulVec_eq_zero hpos).mpr hr, hpos⟩⟩

private theorem civilizationalMatrix_mulVec_civState
    (aCH aCP aCR aHC aHR aHL aPC aPH aPR aRC aRH aRP aRL aLC aLH aLP aLR C H P R L : ℝ) :
    civilizationalMatrix 0 aCH aCP aCR aHC 0 aHR aHL aPC aPH 0 aPR
        aRC aRH aRP 0 aRL aLC aLH aLP aLR 0 *ᵥ civState C H P R L =
      civState (aCH * H + aCP * P - aCR * R) (aHC * C - aHR * R - aHL * L)
        (aPC * C + aPH * H - aPR * R) (-aRC * C - aRH * H - aRP * P + aRL * L)
        (-aLC * C - aLH * H - aLP * P + aLR * R) := by
  refine funext fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, civState_zero, civState_one,
    civState_two, civState_three, civState_four]
  fin_cases i
  · change 0 * C + aCH * H + aCP * P + (-aCR) * R + 0 * L = aCH * H + aCP * P - aCR * R; ring
  · change aHC * C + 0 * H + 0 * P + (-aHR) * R + (-aHL) * L = aHC * C - aHR * R - aHL * L; ring
  · change aPC * C + aPH * H + 0 * P + (-aPR) * R + 0 * L = aPC * C + aPH * H - aPR * R; ring
  · change (-aRC) * C + (-aRH) * H + (-aRP) * P + 0 * R + aRL * L =
      -aRC * C - aRH * H - aRP * P + aRL * L; ring
  · change (-aLC) * C + (-aLH) * H + (-aLP) * P + aLR * R + 0 * L =
      -aLC * C - aLH * H - aLP * P + aLR * R; ring

/-- **Five-variable civilizational interior equilibrium (`\eqref{eq:five-variable-equilibrium}`)**:
explicit equivalence between `IsInteriorEquilibrium` for the zero-diagonal five-variable matrix
and positivity together with the five linear algebraic equations. -/
theorem isInteriorEquilibrium_civilizational_iff (r : Fin 5 → ℝ)
    (aCH aCP aCR aHC aHR aHL aPC aPH aPR aRC aRH aRP aRL aLC aLH aLP aLR
      C H P R L : ℝ) :
    IsInteriorEquilibrium r
        (civilizationalMatrix 0 aCH aCP aCR aHC 0 aHR aHL aPC aPH 0 aPR
          aRC aRH aRP 0 aRL aLC aLH aLP aLR 0)
        (civState C H P R L) ↔
      (0 < C ∧ 0 < H ∧ 0 < P ∧ 0 < R ∧ 0 < L) ∧
        (r 0 + aCH * H - aCR * R + aCP * P = 0) ∧
        (r 1 + aHC * C - aHL * L - aHR * R = 0) ∧
        (r 2 + aPC * C + aPH * H - aPR * R = 0) ∧
        (r 3 - aRC * C - aRH * H - aRP * P + aRL * L = 0) ∧
        (r 4 - aLC * C - aLH * H - aLP * P + aLR * R = 0) := by
  have hpos_iff : (∀ i : Fin 5, 0 < civState C H P R L i) ↔
      0 < C ∧ 0 < H ∧ 0 < P ∧ 0 < R ∧ 0 < L := by
    refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨hC, hH, hP, hR, hL⟩ i ↦ ?_⟩
    fin_cases i <;> assumption
  rw [isInteriorEquilibrium_iff, hpos_iff]
  constructor
  · intro ⟨heq, hpos⟩
    refine ⟨hpos, ?_⟩
    have hmul := (isInteriorEquilibrium_iff_add_mulVec_eq_zero (hpos_iff.mpr hpos)).mp heq
    rw [civilizationalMatrix_mulVec_civState] at hmul
    have h0 := congrFun hmul 0; have h1 := congrFun hmul 1; have h2 := congrFun hmul 2
    have h3 := congrFun hmul 3; have h4 := congrFun hmul 4
    simp only [Pi.add_apply, Pi.zero_apply, civState_zero, civState_one, civState_two,
      civState_three, civState_four] at h0 h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hpos, h0, h1, h2, h3, h4⟩
    refine ⟨(isInteriorEquilibrium_iff_add_mulVec_eq_zero (hpos_iff.mpr hpos)).mpr ?_, hpos⟩
    rw [civilizationalMatrix_mulVec_civState]
    ext i
    fin_cases i
    · change r 0 + (aCH * H + aCP * P - aCR * R) = 0; linarith
    · change r 1 + (aHC * C - aHR * R - aHL * L) = 0; linarith
    · change r 2 + (aPC * C + aPH * H - aPR * R) = 0; linarith
    · change r 3 + (-aRC * C - aRH * H - aRP * P + aRL * L) = 0; linarith
    · change r 4 + (-aLC * C - aLH * H - aLP * P + aLR * R) = 0; linarith

end Equilibria

/-! ### 4. Eventual Boundedness under Diagonal Dissipativity and Non-Vacuity -/

section EventualBoundedness

private theorem antitone_of_hasDerivWithinAt_Ici_nonpos {c : ℝ} {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Ici c)) (hf' : ∀ t ∈ Ici c, HasDerivWithinAt f (f' t) (Ici c) t)
    (hnonpos : ∀ t ∈ Ici c, f' t ≤ 0) {a b : ℝ} (ha : c ≤ a) (hab : a ≤ b) : f b ≤ f a :=
  image_le_of_deriv_right_le_deriv_boundary (hf.mono fun _ ht ↦ ha.trans ht.1)
    (fun t ht ↦ (hf' t (ha.trans ht.1)).mono (Ici_subset_Ici.mpr (ha.trans ht.1)))
    (B := fun _ : ℝ ↦ f a) (B' := fun _ : ℝ ↦ 0) le_rfl continuousOn_const
    (fun t _ ↦ hasDerivWithinAt_const t (Ici t) (f a))
    (fun t ht ↦ hnonpos t (ha.trans ht.1)) ⟨hab, le_rfl⟩

private theorem scalar_delayed_logistic_eventual_le {u g : ℝ → ℝ} {b m δ₀ ε : ℝ}
    (hb : 0 < b) (hm : 0 < m) (hδ₀ : 0 ≤ δ₀) (hε : 0 < ε)
    (hu_cont : ContinuousOn u (Ici 0)) (hu_pos : ∀ τ ≥ (0 : ℝ), 0 < u τ)
    (hstep_pos : ∀ τ ≥ (0 : ℝ), 0 < u (τ - δ₀))
    (hu_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt u (u τ * g τ) (Ici 0) τ)
    (hg_le : ∀ τ ≥ (0 : ℝ), g τ ≤ b - m * u (τ - δ₀)) :
    ∃ T > (0 : ℝ), ∀ τ ≥ T, u τ ≤ (b / m) * Real.exp (b * δ₀) + ε := by
  let z : ℝ → ℝ := fun τ ↦ u τ * Real.exp (-b * τ)
  have hz_cont : ContinuousOn z (Ici 0) :=
    hu_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hz_deriv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivWithinAt z ((u τ * g τ - b * u τ) * Real.exp (-b * τ)) (Ici 0) τ := fun τ hτ ↦ by
    have hexp : HasDerivWithinAt (fun t ↦ Real.exp (-b * t))
        (Real.exp (-b * τ) * (-b)) (Ici 0) τ := by
      simpa using ((hasDerivAt_id' τ).const_mul (-b)).exp.hasDerivWithinAt
    exact ((hu_deriv τ hτ).fun_mul hexp).congr_deriv (by ring)
  have hz_nonpos : ∀ τ ∈ Ici (0 : ℝ), (u τ * g τ - b * u τ) * Real.exp (-b * τ) ≤ 0 := by
    intro τ hτ
    have hg_b : g τ ≤ b :=
      (hg_le τ hτ).trans (sub_le_self _ (mul_nonneg hm.le (hstep_pos τ hτ).le))
    have hdiff : u τ * g τ - b * u τ ≤ 0 := by nlinarith [hu_pos τ hτ]
    exact mul_nonpos_of_nonpos_of_nonneg hdiff (Real.exp_pos _).le
  have hlag_exp : ∀ τ ≥ δ₀, u τ ≤ u (τ - δ₀) * Real.exp (b * δ₀) := fun τ hτ ↦ by
    have hanti := antitone_of_hasDerivWithinAt_Ici_nonpos hz_cont hz_deriv hz_nonpos
      (a := τ - δ₀) (b := τ) (sub_nonneg.mpr hτ) (sub_le_self τ hδ₀)
    have hmul := mul_le_mul_of_nonneg_right hanti (Real.exp_pos (b * τ)).le
    have he1 : z τ * Real.exp (b * τ) = u τ := by
      dsimp only [z]
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have he2 : z (τ - δ₀) * Real.exp (b * τ) = u (τ - δ₀) * Real.exp (b * δ₀) := by
      dsimp only [z]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rwa [he1, he2] at hmul
  set K : ℝ := (b / m) * Real.exp (b * δ₀)
  have hK_pos : 0 < K := mul_pos (div_pos hb hm) (Real.exp_pos _)
  have hK_inv : b / K = m * Real.exp (-b * δ₀) := by
    dsimp only [K]; rw [neg_mul, Real.exp_neg]
    field_simp [hb.ne', hm.ne', (Real.exp_pos (b * δ₀)).ne']
  let w : ℝ → ℝ := fun τ ↦ (1 / K - 1 / u τ) * Real.exp (b * τ)
  have hw_cont : ContinuousOn w (Ici δ₀) :=
    (continuousOn_const.sub (continuousOn_const.div (hu_cont.mono (Ici_subset_Ici.mpr hδ₀))
      fun τ hτ ↦ (hu_pos τ (hδ₀.trans hτ)).ne')).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hw_deriv : ∀ τ ∈ Ici δ₀,
      HasDerivWithinAt w ((u τ * g τ / (u τ) ^ 2 + b * (1 / K - 1 / u τ)) * Real.exp (b * τ))
        (Ici δ₀) τ := fun τ hτ ↦ by
    have hu_d := (hu_deriv τ (hδ₀.trans hτ)).mono (Ici_subset_Ici.mpr hδ₀)
    have hinv : HasDerivWithinAt (fun t ↦ 1 / u t) (-(u τ * g τ) / (u τ) ^ 2) (Ici δ₀) τ := by
      simpa only [one_div] using hu_d.fun_inv (hu_pos τ (hδ₀.trans hτ)).ne'
    have hsub :
        HasDerivWithinAt (fun t ↦ 1 / K - 1 / u t) ((u τ * g τ) / (u τ) ^ 2) (Ici δ₀) τ := by
      simpa only [zero_sub, neg_div, neg_neg] using
        (hasDerivWithinAt_const τ (Ici δ₀) (1 / K)).fun_sub hinv
    have hexp :
        HasDerivWithinAt (fun t ↦ Real.exp (b * t)) (Real.exp (b * τ) * b) (Ici δ₀) τ := by
      simpa using ((hasDerivAt_id' τ).const_mul b).exp.hasDerivWithinAt
    exact (hsub.fun_mul hexp).congr_deriv (by ring)
  have hw_nonpos : ∀ τ ∈ Ici δ₀,
      (u τ * g τ / (u τ) ^ 2 + b * (1 / K - 1 / u τ)) * Real.exp (b * τ) ≤ 0 := by
    intro τ hτ
    have huτ : 0 < u τ := hu_pos τ (hδ₀.trans hτ)
    have hlag : u τ * Real.exp (-b * δ₀) ≤ u (τ - δ₀) := by
      have h1 := mul_le_mul_of_nonneg_right (hlag_exp τ hτ) (Real.exp_pos (-b * δ₀)).le
      rwa [mul_assoc, ← Real.exp_add, show b * δ₀ + -b * δ₀ = 0 by ring,
        Real.exp_zero, mul_one] at h1
    have hg_upper : g τ ≤ b - (b / K) * u τ := by
      calc g τ ≤ b - m * u (τ - δ₀) := hg_le τ (hδ₀.trans hτ)
        _ ≤ b - m * (u τ * Real.exp (-b * δ₀)) :=
            sub_le_sub_left (mul_le_mul_of_nonneg_left hlag hm.le) _
        _ = b - (b / K) * u τ := by rw [hK_inv]; ring
    have hdiv_le : u τ * g τ / (u τ) ^ 2 ≤ b / u τ - b / K := by
      refine (div_le_iff₀ (sq_pos_of_pos huτ)).mpr ?_
      calc u τ * g τ ≤ u τ * (b - (b / K) * u τ) := mul_le_mul_of_nonneg_left hg_upper huτ.le
        _ = (b / u τ - b / K) * (u τ) ^ 2 := by field_simp [huτ.ne']
    have hbr : u τ * g τ / (u τ) ^ 2 + b * (1 / K - 1 / u τ) ≤ 0 := by
      rw [mul_sub, mul_one_div, mul_one_div]; linarith
    exact mul_nonpos_of_nonpos_of_nonneg hbr (Real.exp_pos _).le
  let η : ℝ := ε / (K * (K + ε))
  have hη : 0 < η := div_pos hε (mul_pos hK_pos (by linarith))
  let C : ℝ := max (w δ₀) 0
  let T : ℝ := max (δ₀ + 1) (C / (b * η) + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨T, hT_pos, fun τ hτ ↦ ?_⟩
  have hτ_ge_δ : δ₀ ≤ τ := by linarith [le_trans (le_max_left _ _) hτ]
  have hanti_w := antitone_of_hasDerivWithinAt_Ici_nonpos hw_cont hw_deriv hw_nonpos
    (a := δ₀) (b := τ) le_rfl hτ_ge_δ
  have hw_bd : 1 / K - 1 / u τ ≤ w δ₀ * Real.exp (-b * τ) := by
    have hmul := mul_le_mul_of_nonneg_right hanti_w (Real.exp_pos (-b * τ)).le
    have he : w τ * Real.exp (-b * τ) = 1 / K - 1 / u τ := by
      dsimp only [w]
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [he] at hmul
  have hexp_decay : w δ₀ * Real.exp (-b * τ) ≤ η := by
    have hbτ_pos : 0 < b * τ := mul_pos hb (lt_of_lt_of_le hT_pos hτ)
    have hinv_exp : Real.exp (-b * τ) ≤ (b * τ)⁻¹ := by
      rw [neg_mul, Real.exp_neg]
      exact inv_anti₀ hbτ_pos (by linarith [Real.add_one_le_exp (b * τ)])
    have hC_le : C * (b * τ)⁻¹ ≤ η := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hτ) (mul_pos hb hη).le
      rw [mul_add, mul_div_cancel₀ _ (mul_pos hb hη).ne'] at hmul
      rw [mul_inv_le_iff₀ hbτ_pos]; linarith [mul_pos hb hη]
    calc w δ₀ * Real.exp (-b * τ)
        ≤ C * Real.exp (-b * τ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ C * (b * τ)⁻¹ := mul_le_mul_of_nonneg_left hinv_exp (le_max_right _ _)
      _ ≤ η := hC_le
  have hid : 1 / (K + ε) = 1 / K - η := by
    dsimp only [η]; field_simp [hK_pos.ne', (by linarith : K + ε ≠ 0)]; ring
  exact (one_div_le_one_div (by linarith) (hu_pos τ (hδ₀.trans hτ_ge_δ))).mp (by linarith)

/-- **Sharp repair of eventual boundedness**: under diagonal
dissipativity (`IsDiagonallyDissipative`) with nonnegative delays (`IsInteractionDelay δ`) and
$\varphi \in \mathcal{C}_{++}$, $x_i(\tau) \le (b_i / m_i)\exp(b_i \delta_{ii}) + \varepsilon$
for all sufficiently large $\tau$. -/
theorem eventual_boundedness_of_isDiagonallyDissipative {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ) {φ : HistorySpace δ}
    (hφ : φ ∈ PosHistory δ) {x : ℝ → ι → ℝ} (hx : IsGlobalDelayedLVSol r A δ hδ φ x)
    {b m : ι → ℝ} (hdiss : IsDiagonallyDissipative r A δ b m) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > (0 : ℝ), ∀ τ ≥ T, ∀ i : ι, x τ i ≤ (b i / m i) * Real.exp (b i * δ i i) + ε := by
  have hx_pos := pos_on_Ici_of_isGlobalDelayedLVSol_posHistory hφ hx
  obtain ⟨hbm, hdiss_bd⟩ := isDiagonallyDissipative_iff.mp hdiss
  have hg_le : ∀ τ ≥ (0 : ℝ), ∀ i : ι,
      r i + ∑ j : ι, A i j * x (τ - δ i j) j ≤ b i - m i * x (τ - δ i i) i := fun τ hτ i ↦ by
    let ϕ : ℝ → ι → ℝ := fun s j ↦ max 0 (x (τ + s) j)
    have hϕ_eq : ∀ j : ι, ϕ (-δ i j) j = x (τ - δ i j) j := fun j ↦ by
      simp only [ϕ, ← sub_eq_add_neg, max_eq_right
        (hx_pos (τ - δ i j) (by linarith [le_maxDelay δ i j]) j).le]
    simpa only [hϕ_eq] using hdiss_bd ϕ (fun _ _ ↦ le_max_left _ _) i
  have hcoord : ∀ i : ι, ∃ T_i > (0 : ℝ), ∀ τ ≥ T_i,
      x τ i ≤ (b i / m i) * Real.exp (b i * δ i i) + ε := fun i ↦
    scalar_delayed_logistic_eventual_le (hbm i).1 (hbm i).2 (hδ i i) hε
      ((continuous_apply i).comp_continuousOn
        (hx.continuousOn.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr (maxDelay_nonneg hδ)))))
      (fun τ hτ ↦ hx_pos τ (le_trans (neg_nonpos.mpr (maxDelay_nonneg hδ)) hτ) i)
      (fun τ hτ ↦ hx_pos (τ - δ i i) (by linarith [le_maxDelay δ i i]) i)
      (fun τ hτ ↦ by
        have hd := (hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt τ hτ)) i
        rwa [delayedLVField_historySegment] at hd)
      (fun τ hτ ↦ hg_le τ hτ i)
  choose T_fn hT_pos hT_bd using hcoord
  refine ⟨1 + ∑ i : ι, T_fn i,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ ↦ (hT_pos i).le),
    fun τ hτ i ↦ hT_bd i τ ?_⟩
  linarith [Finset.single_le_sum (f := T_fn) (fun j _ ↦ (hT_pos j).le) (Finset.mem_univ i)]

/-- **Zero-self-delay recovery**: when $\delta_{ii} = 0$ for all $i$, diagonal dissipativity
recovers the exact asymptotic bound $x_i(\tau) \le b_i / m_i + \varepsilon$. -/
theorem eventual_boundedness_zero_self_delay {ι : Type*} [Fintype ι] {r : ι → ℝ}
    {A : Matrix ι ι ℝ} {δ : ι → ι → ℝ} (hδ : IsInteractionDelay δ)
    (hdiag : ∀ i : ι, δ i i = 0) {φ : HistorySpace δ} (hφ : φ ∈ PosHistory δ)
    {x : ℝ → ι → ℝ} (hx : IsGlobalDelayedLVSol r A δ hδ φ x)
    {b m : ι → ℝ} (hdiss : IsDiagonallyDissipative r A δ b m) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > (0 : ℝ), ∀ τ ≥ T, ∀ i : ι, x τ i ≤ b i / m i + ε := by
  obtain ⟨T, hT, hbd⟩ := eventual_boundedness_of_isDiagonallyDissipative hδ hφ hx hdiss hε
  refine ⟨T, hT, fun τ hτ i ↦ ?_⟩
  simpa only [hdiag i, mul_zero, Real.exp_zero, mul_one] using hbd τ hτ i

/-- **Joint non-vacuity witness**: explicit $1$-dimensional delayed Lotka–Volterra system
($n = 1, r = 1, A = [-1], b = 1, m = 1, \delta = 0$) satisfying `IsInteractionDelay`,
`IsDiagonallyDissipative`, `IsInteriorEquilibrium`, `PosHistory`, and `IsGlobalDelayedLVSol`. -/
theorem diagonallyDissipative_nonempty_witness :
    ∃ (r : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (δ : Fin 1 → Fin 1 → ℝ)
      (hδ : IsInteractionDelay δ) (b m xStar : Fin 1 → ℝ) (φ : HistorySpace δ),
      IsDiagonallyDissipative r A δ b m ∧
        IsInteriorEquilibrium r A xStar ∧
        φ ∈ PosHistory δ ∧
        IsGlobalDelayedLVSol r A δ hδ φ (fun _ ↦ xStar) := by
  have heq : IsInteriorEquilibrium (fun _ : Fin 1 ↦ (1 : ℝ)) (Matrix.of fun _ _ ↦ -1)
      (fun _ ↦ 1) := by
    refine ⟨isDelayedLVEquilibrium_iff.mpr fun i ↦ ?_, fun _ ↦ zero_lt_one⟩
    fin_cases i; simp
  refine ⟨_, _, 0, fun _ _ ↦ le_rfl, fun _ ↦ 1, fun _ ↦ 1, _, ContinuousMap.const _ _,
    isDiagonallyDissipative_iff.mpr
      ⟨fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, fun ϕ _ i ↦ by fin_cases i; simp⟩,
    heq, fun _ _ ↦ zero_lt_one,
    (isGlobalDelayedLVSol_const_iff_isDelayedLVEquilibrium (fun _ _ ↦ le_rfl) _).mpr heq.1⟩

end EventualBoundedness

end Papers.arxiv_2606_20685
