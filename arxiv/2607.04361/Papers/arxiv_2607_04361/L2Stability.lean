module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, "Approximate Feedback
   Linearization for a Nonlinear Hyperbolic PDE Class -- Part I: Volterra Truncation",
   arXiv:2607.04361 (v1), https://arxiv.org/abs/2607.04361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04361.AppendixAErratum
public import Papers.arxiv_2607_04361.StabilityEnvelopes
public import Papers.arxiv_2607_04361.WellPosednessL2
import Papers.arxiv_2607_04361.TargetIdentity

/-!
# Closed-Loop $L^2(0, 1)$ Stability Under Truncated Volterra Feedback

This module establishes the main $L^2(0, 1)$ stabilization theorem (Theorem 2) for the nonlinear
hyperbolic PDE closed-loop system under order-$N$ truncated Volterra backstepping feedback,
together with the quantitative frame comparison against the sup-norm theory (Remark 1) and a
non-degenerate witness on the constant quadratic plant `constQuadPlant`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv-2607.04361.main_l2_global_existence`: global existence ($T_{\max}^{(2)} = \infty$)
  and forward invariance $\|u(\cdot, t)\|_{L^2(0,1)} \le r_0$ for all $t \ge 0$ (Step 1).
* `Papers.arxiv-2607.04361.main_l2_practical_stability`: quantitative practical stability envelope
  for all $t \ge 0$ (Step 2).
* `Papers.arxiv-2607.04361.main_l2_finite_time_attractivity`: practical finite-time attractivity
  to the residual ball of radius $2\,\mathrm{Lip}_{\mathcal{T}^{-1}}^{(2)}(r_0)\,\varepsilon_N(r_0)$
  for all $t \ge 1$ (Step 3).
* `Papers.arxiv-2607.04361.main_l2_asymptotic_stability`: class-$\mathcal{KL}$ asymptotic
  stability envelope $\beta_2(\|u_0\|_{L^2(0,1)}, t)$ on
  $[0, \rho_u^{0,(2)}(r_0)) \times [0, \infty)$ (Step 4).
* `Papers.arxiv-2607.04361.main_l2_limits_at_top`: geometric decay $O((C_K r_0)^N)$ of the
  truncation residual, collapse of the practical stability envelope to the exact-feedback linear
  gain, and convergence of the initial-state ball radius $\rho_u^{0,(2)}(r_0)$ as $N \to \infty$
  (Step 5).
* `Papers.arxiv-2607.04361.main_l2_stability`: unified Theorem 2 combining global existence,
  a.e. uniqueness in $\overline{B}_{r_0}^{(2)}$, initial-data satisfaction, forward invariance,
  practical stability, finite-time attractivity, and class-$\mathcal{KL}$ asymptotic stability.
* `Papers.arxiv-2607.04361.remark_l2_more_conservative`: quantitative comparison showing that
  every $L^2$ radius and gain constant is at least as conservative as its sup-norm counterpart
  (Remark 1).
* `Papers.arxiv-2607.04361.main_l2_stability_nonvacuous`: unconditional non-vacuity witness on
  `constQuadPlant` ($D_f = 1$, $\rho_f = 1$) with nonzero constant initial state.

## Source correspondence

Formalizes Section 10 (`sec:L2`) of `arXiv:2607.04361v1`:
* Theorem 2 (`thm:L2`, `eq:cond_residL2`–`eq:alpha2def`, `Trunc-Aut-14.tex:950-1018`):
  `main_l2_global_existence`, `main_l2_practical_stability`, `main_l2_finite_time_attractivity`,
  `main_l2_asymptotic_stability`, `main_l2_limits_at_top`, `main_l2_stability`.
* Remark 1 (`rem:L2frames`, `Trunc-Aut-14.tex:1020-1022`): `remark_l2_more_conservative`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Target-System $L^2(0, 1)$ A Priori Bounds on Compact Horizons -/

private lemma l2Norm_congr_ae {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[unitIntervalMeasure] u₂) :
    l2Norm u₁ = l2Norm u₂ := by
  rw [l2Norm_def, l2Norm_def, eLpNorm_congr_ae h]

private lemma l2Norm_const (c : ℝ) : l2Norm (fun _ : ℝ ↦ c) = |c| := by
  have hmem : MemL201 (fun _ : ℝ ↦ c) := memL201_const c
  have hsq : l2Norm (fun _ : ℝ ↦ c) ^ 2 = |c| ^ 2 := by
    rw [l2Norm_sq_eq_integral hmem, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  nlinarith [l2Norm_nonneg (fun _ : ℝ ↦ c), abs_nonneg c]

private lemma apriori_target_bounds_l2
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {u0 : ℝ → ℝ} (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) :
    let DK := controllerDK D_f
    let CK := controllerCK D_f rho_f
    let UK := controllerUpsilonK
    r0 ∈ Set.Ioo 0 (r2Star DK CK UK) ∧
    r0 < rho_f ∧
    r0 ∈ Set.Ico 0 (1 / (Real.sqrt 2 * CK)) ∧
    r0 ∈ Set.Ico 0 (1 / CK) ∧
    l2Norm u0 < r0 ∧
    MemL201 (backsteppingT f u0) ∧
    l2Norm (backsteppingT f u0) ≤ (1 + lipK2 DK CK UK r0) * l2Norm u0 ∧
    (1 + lipK2 DK CK UK r0) * l2Norm u0 + 2 * epsN DK CK UK N r0 < rhoW2 DK CK UK r0 := by
  intro DK CK UK
  have hDK : 0 < DK := hf.controllerDK_pos
  have hCK : 0 < CK := hf.controllerCK_pos
  have hr0_2star : r0 ∈ Set.Ioo 0 (r2Star DK CK UK) :=
    ⟨hr0.1, hr0.2.trans_le (by rw [rBar2_def]; exact min_le_left _ _)⟩
  have hr0_half_rho : r0 ∈ Set.Ioo 0 (rho_f / 2) :=
    ⟨hr0.1, hr0.2.trans_le (by rw [rBar2_def]; exact min_le_right _ _)⟩
  have hr0_rho : r0 < rho_f := by linarith [hr0_half_rho.2, hf.rho_f_pos]
  have hr0_inv2 : r0 < 1 / (Real.sqrt 2 * CK) :=
    hr0_2star.2.trans (r2Star_lt_inv_sqrt_two_CK hDK hCK)
  have hr0_Ico2 : r0 ∈ Set.Ico 0 (1 / (Real.sqrt 2 * CK)) := ⟨hr0.1.le, hr0_inv2⟩
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
  have hinv : 1 / (Real.sqrt 2 * CK) ≤ 1 / CK :=
    one_div_le_one_div_of_le hCK (le_mul_of_one_le_left hCK.le hsqrt2)
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / CK) := ⟨hr0.1.le, hr0_inv2.trans_le hinv⟩
  have hu0_lt_r0 : l2Norm u0 < r0 := hu0_lt.trans (rhoU02_lt_r0 hDK hCK hr0_2star)
  have hw0_mem : MemL201 (backsteppingT f u0) :=
    memL201_backsteppingT hf hu0 (hu0_lt_r0.trans hr0_Ico.2)
  have hw0_le : l2Norm (backsteppingT f u0) ≤ (1 + lipK2 DK CK UK r0) * l2Norm u0 := by
    have hsub := l2Norm_backsteppingT_sub_le hf hr0_Ico2 hu0 memL201_zero hu0_lt_r0.le
      (by rw [l2Norm_zero]; exact hr0.1.le)
    simpa [backsteppingT_zero] using hsub
  have h1lip_pos : 0 < 1 + lipK2 DK CK UK r0 := by linarith [lipK2_pos hDK hCK hr0_2star]
  have hu0_mul : (1 + lipK2 DK CK UK r0) * l2Norm u0 <
      rhoW2 DK CK UK r0 - 2 * epsN DK CK UK N r0 := by
    rw [rhoU02_def] at hu0_lt
    exact (lt_div_iff₀' h1lip_pos).mp hu0_lt
  exact ⟨hr0_2star, hr0_rho, hr0_Ico2, hr0_Ico, hu0_lt_r0, hw0_mem, hw0_le, by linarith⟩

private lemma closedLoopResidualOn_abs_le_l2
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr_CK : r < 1 / controllerCK D_f rho_f)
    (hu_on : IsL2CanonicalMildSolOn f N u0 τ u)
    {s : ℝ} (hs : s ∈ Set.Icc 0 τ) (hus : l2Norm (u s) ≤ r) :
    |closedLoopResidualOn f N τ u s| ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r := by
  have hu_s : MemL201 (u s) := hu_on.memL201 hs
  have hus_CK : l2Norm (u s) < 1 / controllerCK D_f rho_f := hus.trans_lt hr_CK
  have hsum := summable_volterraTerm_controllerKernel_of_l2Norm_lt hf hu_s hus_CK
    ⟨zero_le_one, le_rfl⟩
  rw [closedLoopResidualOn_of_mem f N u hs, closedLoopResidual_def,
    volterraK_eq_truncVolterraK_add_tailVolterraK hN hsum, sub_add_cancel_left, abs_neg]
  exact (abs_tailVolterraK_unit_le_l2Norm hf hu_s hus_CK hN).trans
    (monotoneOn_epsN hf.controllerDK_pos hf.controllerCK_pos
      ⟨l2Norm_nonneg (u s), hus_CK⟩ ⟨(l2Norm_nonneg (u s)).trans hus, hr_CK⟩ hus)

private lemma l2Norm_at_end_le_of_transport_bound
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 τ M_tr M_tail : ℝ} {N : ℕ}
    {u0 : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
    (hτ : 0 ≤ τ) (hu_on : IsL2CanonicalMildSolOn f N u0 τ u)
    (hu_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u s) ≤ r0)
    (hM_tr : l2Norm (transportSol (backsteppingT f u0) (closedLoopResidualOn f N τ u) τ) ≤ M_tr)
    (hM_tail : M_tail ∈ Set.Icc 0 r0) (hu_tail : l2Norm (u τ) ≤ M_tail)
    (hM_sum : M_tr + epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N M_tail ≤
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    l2Norm (u τ) ≤
      lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
        (M_tr + epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N M_tail) := by
  set DK := controllerDK D_f
  set CK := controllerCK D_f rho_f
  set UK := controllerUpsilonK
  obtain ⟨hr0_2star, hr0_rho, _, hr0_Ico, _, hw0_mem, _, _⟩ :=
    apriori_target_bounds_l2 hf hr0 hu0 hu0_lt
  have hDK := hf.controllerDK_pos
  have hCK := hf.controllerCK_pos
  have hτ_mem : τ ∈ Set.Icc 0 τ := ⟨hτ, le_rfl⟩
  have hτ_CK : l2Norm (u τ) < 1 / CK := (hu_bd τ hτ_mem).trans_lt hr0_Ico.2
  have hM_Ico : M_tail ∈ Set.Ico 0 (1 / CK) := ⟨hM_tail.1, hM_tail.2.trans_lt hr0_Ico.2⟩
  let b := closedLoopResidualOn f N τ u
  have hb_mem : MemLinfIci0 b := memLinfIci0_closedLoopResidualOn hf hN hτ hr0_Ico.2 hu_on hu_bd
  have hw_tr_mem : MemL201 (transportSol (backsteppingT f u0) b τ) :=
    memL201_transportSol hw0_mem hb_mem hτ
  have htail_mem : MemL201 (tailVolterraK f N (u τ)) :=
    memL201_tailVolterraK hf (hu_on.memL201 hτ_mem) hτ_CK hN
  have htail_le : l2Norm (tailVolterraK f N (u τ)) ≤ epsN DK CK UK N M_tail :=
    (l2Norm_tailVolterraK_le_l2Norm hf (hu_on.memL201 hτ_mem) hτ_CK hN).trans
      (monotoneOn_epsN hDK hCK ⟨l2Norm_nonneg _, hτ_CK⟩ hM_Ico hu_tail)
  have hwN_le : l2Norm (transportSol (backsteppingT f u0) b τ + tailVolterraK f N (u τ)) ≤
      M_tr + epsN DK CK UK N M_tail :=
    (l2Norm_add_le hw_tr_mem htail_mem).trans (add_le_add hM_tr htail_le)
  have hae : truncBacksteppingT f N (u τ) =ᵐ[unitIntervalMeasure]
      transportSol (backsteppingT f u0) b τ + tailVolterraK f N (u τ) := by
    have htr_ae :=
      backsteppingT_ae_eq_transportSol hf hN hτ hu0 hr0_Ico.2 hr0_rho hu_on hu_bd hτ_mem
    have hx01 : ∀ᵐ x ∂unitIntervalMeasure, x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [unitIntervalMeasure_def]; exact self_mem_ae_restrict measurableSet_Icc
    filter_upwards [htr_ae, hx01] with x htx hx
    have hsum := summable_volterraTerm_controllerKernel_of_l2Norm_lt hf (hu_on.memL201 hτ_mem)
      hτ_CK hx
    rw [Pi.add_apply, truncBacksteppingT_eq_backsteppingT_add_tailVolterraK hN hsum, htx]
  have hu_le := l2Norm_le_lipTInv2_mul_of_truncBacksteppingT_ae_eq hf hN hr0_2star
    (hu_on.memL201 hτ_mem) (hu_bd τ hτ_mem) (hw_tr_mem.add htail_mem)
    (hwN_le.trans hM_sum) hae
  exact hu_le.trans (mul_le_mul_of_nonneg_left hwN_le (lipTInv2_pos hDK hCK hr0_2star).le)

private lemma l2Norm_at_end_le_add
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
    (hτ : 0 ≤ τ) (hu_on : IsL2CanonicalMildSolOn f N u0 τ u)
    (hu_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u s) ≤ r0)
    (hr : r ∈ Set.Icc 0 r0) (hu_r : ∀ s ∈ Set.Icc 0 τ, l2Norm (u s) ≤ r) :
    l2Norm (u τ) ≤
      lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
        (l2Norm (backsteppingT f u0) +
          2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r) := by
  set DK := controllerDK D_f
  set CK := controllerCK D_f rho_f
  set UK := controllerUpsilonK
  obtain ⟨_, _, _, hr0_Ico, _, hw0_mem, hw0_le, hw0_add_lt⟩ :=
    apriori_target_bounds_l2 hf hr0 hu0 hu0_lt
  have hDK := hf.controllerDK_pos
  have hCK := hf.controllerCK_pos
  have hr_Ico : r ∈ Set.Ico 0 (1 / CK) := ⟨hr.1, hr.2.trans_lt hr0_Ico.2⟩
  have heps_nn : 0 ≤ epsN DK CK UK N r := epsN_nonneg hDK hCK hr_Ico
  have heps_le : epsN DK CK UK N r ≤ epsN DK CK UK N r0 :=
    monotoneOn_epsN hDK hCK hr_Ico hr0_Ico hr.2
  let b := closedLoopResidualOn f N τ u
  have hb_mem : MemLinfIci0 b := memLinfIci0_closedLoopResidualOn hf hN hτ hr0_Ico.2 hu_on hu_bd
  have hess_le : essSupIcc b 0 τ ≤ epsN DK CK UK N r :=
    essSupIcc_le_of_forall_Icc heps_nn fun s hs ↦
      closedLoopResidualOn_abs_le_l2 (r := r) hf hN hr_Ico.2 hu_on hs (hu_r s hs)
  have hw_tr_le : l2Norm (transportSol (backsteppingT f u0) b τ) ≤
      l2Norm (backsteppingT f u0) + epsN DK CK UK N r := by
    have hsq1 := l2Norm_sq_transportSol_le hw0_mem hb_mem hτ
    have hsq2 : essSupIcc b 0 τ ^ 2 ≤ epsN DK CK UK N r ^ 2 :=
      pow_le_pow_left₀ (essSupIcc_nonneg b 0 τ) hess_le 2
    have hprod : 0 ≤ 2 * l2Norm (backsteppingT f u0) * epsN DK CK UK N r :=
      mul_nonneg (mul_nonneg zero_le_two (l2Norm_nonneg _)) heps_nn
    have hsum_nn : 0 ≤ l2Norm (backsteppingT f u0) + epsN DK CK UK N r :=
      add_nonneg (l2Norm_nonneg _) heps_nn
    nlinarith [l2Norm_nonneg (transportSol (backsteppingT f u0) b τ)]
  have hsum_le : (l2Norm (backsteppingT f u0) + epsN DK CK UK N r) + epsN DK CK UK N r ≤
      rhoW2 DK CK UK r0 := by linarith [hw0_le, hw0_add_lt, heps_le]
  have hres := l2Norm_at_end_le_of_transport_bound hf hN hr0 hu0 hu0_lt hτ hu_on hu_bd
    hw_tr_le hr (hu_r τ ⟨hτ, le_rfl⟩) hsum_le
  rwa [add_assoc, ← two_mul] at hres

private lemma l2Norm_at_end_le_phi2Map
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : 2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
    (hτ1 : 1 ≤ τ) (hu_on : IsL2CanonicalMildSolOn f N u0 τ u)
    (hu_bd : ∀ s ∈ Set.Icc 0 τ, l2Norm (u s) ≤ r0)
    (hr : r ∈ Set.Icc 0 r0) (hu_r : ∀ s ∈ Set.Icc (τ - 1) τ, l2Norm (u s) ≤ r) :
    l2Norm (u τ) ≤
      phi2Map (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 r := by
  set DK := controllerDK D_f
  set CK := controllerCK D_f rho_f
  set UK := controllerUpsilonK
  have hτ : 0 ≤ τ := zero_le_one.trans hτ1
  obtain ⟨_, _, _, hr0_Ico, _, hw0_mem, _, _⟩ := apriori_target_bounds_l2 hf hr0 hu0 hu0_lt
  have hDK := hf.controllerDK_pos
  have hCK := hf.controllerCK_pos
  have hr_Ico : r ∈ Set.Ico 0 (1 / CK) := ⟨hr.1, hr.2.trans_lt hr0_Ico.2⟩
  have heps_nn : 0 ≤ epsN DK CK UK N r := epsN_nonneg hDK hCK hr_Ico
  have heps_le : epsN DK CK UK N r ≤ epsN DK CK UK N r0 :=
    monotoneOn_epsN hDK hCK hr_Ico hr0_Ico hr.2
  let b := closedLoopResidualOn f N τ u
  have hb_mem : MemLinfIci0 b := memLinfIci0_closedLoopResidualOn hf hN hτ hr0_Ico.2 hu_on hu_bd
  have hess_le : essSupIcc b (τ - 1) τ ≤ epsN DK CK UK N r :=
    essSupIcc_le_of_forall_Icc heps_nn fun s hs ↦
      closedLoopResidualOn_abs_le_l2 (r := r) hf hN hr_Ico.2 hu_on
        ⟨by linarith [hs.1], hs.2⟩ (hu_r s hs)
  have hw_tr_le : l2Norm (transportSol (backsteppingT f u0) b τ) ≤ epsN DK CK UK N r :=
    (l2Norm_transportSol_le_of_one_le hw0_mem hb_mem hτ1).trans hess_le
  have hsum_le : epsN DK CK UK N r + epsN DK CK UK N r ≤ rhoW2 DK CK UK r0 := by
    linarith [hresid, heps_le]
  have hres := l2Norm_at_end_le_of_transport_bound hf hN hr0 hu0 hu0_lt hτ hu_on hu_bd
    hw_tr_le hr (hu_r τ ⟨by linarith, le_rfl⟩) hsum_le
  rw [phi2Map_apply]
  rwa [← two_mul, mul_left_comm _ 2, ← mul_assoc] at hres

/-! ## Section 2: Steps 1–5 of Theorem 2 (`thm:L2`) -/

/-- **Theorem 2, Step 1 (Global existence and forward invariance):** Under the $L^2$
small-residual and small-initial-data conditions, the maximal $L^2$ canonical mild solution exists
globally ($T_{\max}^{(2)} = \infty$) and satisfies $\|u(\cdot, t)\|_{L^2(0,1)} \le r_0$ for all
$t \ge 0$. -/
theorem main_l2_global_existence
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : 2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) :
    tmaxL2 f N r0 u0 = ⊤ ∧
      IsL2CanonicalMildSol f N u0 (maximalMildSolL2 f N r0 u0) ∧
      ∀ t ≥ 0, l2Norm (maximalMildSolL2 f N r0 u0 t) ≤ r0 := by
  have _ := hresid
  obtain ⟨hr0_2star, _, _, _, hu0_lt_r0, _, hw0_le, hw0_add_lt⟩ :=
    apriori_target_bounds_l2 hf hr0 hu0 hu0_lt
  set q : ℝ :=
    lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
      ((1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) * l2Norm u0 +
        2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
  have hq_lt : q < r0 := by
    calc
      q < lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
          mul_lt_mul_of_pos_left hw0_add_lt
            (lipTInv2_pos hf.controllerDK_pos hf.controllerCK_pos hr0_2star)
      _ = r0 := lipTInv2_mul_rhoW2 hf.controllerDK_pos hf.controllerCK_pos hr0_2star
  have htop : tmaxL2 f N r0 u0 = ⊤ := by
    refine tmaxL2_eq_top_of_bound_lt hf hN hr0 hu0 hu0_lt_r0 hq_lt fun t ht0 ht_lt ↦ ?_
    have hu_on :=
      (isL2CanonicalMildSolIio_iff ..).mp
        (maximalMildSolL2_isL2CanonicalMildSolIio hf hN hr0 hu0 hu0_lt_r0) t ht0 ht_lt
    have hu_bd : ∀ s ∈ Set.Icc 0 t, l2Norm (maximalMildSolL2 f N r0 u0 s) ≤ r0 := fun s hs ↦
      maximalMildSolL2_l2Norm_le hf hN hr0 hu0 hu0_lt_r0 hs.1
        ((ENNReal.ofReal_le_ofReal hs.2).trans_lt ht_lt)
    have h1 := l2Norm_at_end_le_add hf hN hr0 hu0 hu0_lt ht0 hu_on hu_bd ⟨hr0.1.le, le_rfl⟩ hu_bd
    have hlip_nn :
        0 ≤ lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
      (lipTInv2_pos hf.controllerDK_pos hf.controllerCK_pos hr0_2star).le
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hw0_le le_rfl) hlip_nn)
  have hsol : IsL2CanonicalMildSol f N u0 (maximalMildSolL2 f N r0 u0) := by
    rw [← isL2CanonicalMildSolIio_top_iff, ← htop]
    exact maximalMildSolL2_isL2CanonicalMildSolIio hf hN hr0 hu0 hu0_lt_r0
  have hbd : ∀ t ≥ 0, l2Norm (maximalMildSolL2 f N r0 u0 t) ≤ r0 := fun t ht0 ↦
    maximalMildSolL2_l2Norm_le hf hN hr0 hu0 hu0_lt_r0 ht0 (htop ▸ ENNReal.ofReal_lt_top)
  exact ⟨htop, hsol, hbd⟩

/-- **Theorem 2, Step 2 (Practical stability, `eq:thmL2_ii`):** For all $t \ge 0$, the closed-loop
state $L^2(0, 1)$ norm satisfies the additive envelope combining linear amplification of
$\|u_0\|_{L^2(0,1)}$ and the doubled truncation residual
$2\,\mathrm{Lip}_{\mathcal{T}^{-1}}^{(2)}(r_0)\,\varepsilon_N(r_0)$. -/
theorem main_l2_practical_stability
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : 2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) :
    ∀ t ≥ 0,
      l2Norm (maximalMildSolL2 f N r0 u0 t) ≤
        ((1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
          (1 - lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
            l2Norm u0 +
          2 * lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 := by
  set DK := controllerDK D_f
  set CK := controllerCK D_f rho_f
  set UK := controllerUpsilonK
  obtain ⟨hr0_2star, _, _, _, _, _, hw0_le, _⟩ := apriori_target_bounds_l2 hf hr0 hu0 hu0_lt
  obtain ⟨_, hsol, hbd⟩ := main_l2_global_existence hf hN hr0 hresid hu0 hu0_lt
  have hsol_on := (isL2CanonicalMildSol_iff ..).mp hsol
  intro t ht
  have hlip_nn : 0 ≤ lipTInv2 DK CK UK r0 :=
    (lipTInv2_pos hf.controllerDK_pos hf.controllerCK_pos hr0_2star).le
  have h1 := l2Norm_at_end_le_add hf hN hr0 hu0 hu0_lt ht (hsol_on t ht)
    (fun s hs ↦ hbd s hs.1) ⟨hr0.1.le, le_rfl⟩ (fun s hs ↦ hbd s hs.1)
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add hw0_le le_rfl) hlip_nn)
  refine h2.trans_eq ?_
  rw [mul_add, ← mul_assoc, lipTInv2_def, one_div_mul_eq_div, mul_left_comm _ 2, ← mul_assoc]

/-- **Theorem 2, Step 3 (Practical finite-time attractivity, `eq:thmL2_iii`):** For all $t \ge 1$,
after the initial data has been swept out of $[0, 1]$ along characteristics, the closed-loop state
$L^2(0, 1)$ norm enters the residual ball of radius
$2\,\mathrm{Lip}_{\mathcal{T}^{-1}}^{(2)}(r_0)\,\varepsilon_N(r_0)$. -/
theorem main_l2_finite_time_attractivity
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : 2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) :
    ∀ t ≥ 1,
      l2Norm (maximalMildSolL2 f N r0 u0 t) ≤
        2 * lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
          epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 := by
  obtain ⟨_, hsol, hbd⟩ := main_l2_global_existence hf hN hr0 hresid hu0 hu0_lt
  have hsol_on := (isL2CanonicalMildSol_iff ..).mp hsol
  intro t ht1
  have h1 := l2Norm_at_end_le_phi2Map hf hN hr0 hresid hu0 hu0_lt ht1
    (hsol_on t (zero_le_one.trans ht1)) (fun s hs ↦ hbd s hs.1) ⟨hr0.1.le, le_rfl⟩
    (fun s hs ↦ hbd s (by linarith [ht1, hs.1]))
  simpa [phi2Map_apply] using h1

/-- **Theorem 2, Step 4 (Asymptotic stability, `eq:thmL2_iv`):** The recursive envelope
`klEnvelope2` is of class $\mathcal{KL}$ on $[0, \rho_u^{0,(2)}(r_0)) \times [0, \infty)$ and
majorizes $\|u(\cdot, t)\|_{L^2(0,1)}$ for all $t \ge 0$. -/
theorem main_l2_asymptotic_stability
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : 2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) :
    IsClassKL
        (rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
        (klEnvelope2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) ∧
      ∀ t ≥ 0,
        l2Norm (maximalMildSolL2 f N r0 u0 t) ≤
          klEnvelope2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0
            (l2Norm u0) t := by
  set DK := controllerDK D_f
  set CK := controllerCK D_f rho_f
  set UK := controllerUpsilonK
  obtain ⟨hr0_2star, _, _, _, _, _, hw0_le, _⟩ := apriori_target_bounds_l2 hf hr0 hu0 hu0_lt
  obtain ⟨_, hsol, hbd⟩ := main_l2_global_existence hf hN hr0 hresid hu0 hu0_lt
  have hsol_on := (isL2CanonicalMildSol_iff ..).mp hsol
  have hKL := isClassKL_klEnvelope2 hf.controllerDK_pos hf.controllerCK_pos
    (by omega : 1 ≤ N) hr0_2star hresid
  refine ⟨hKL, ?_⟩
  let ρ : ℝ → ℝ := fun t ↦ l2Norm (maximalMildSolL2 f N r0 u0 t)
  have hY_mem : ∀ k : ℕ, sSup (ρ '' Set.Ici (k : ℝ)) ∈ Set.Icc 0 r0 ∧
      ∀ s ≥ (k : ℝ), ρ s ≤ sSup (ρ '' Set.Ici (k : ℝ)) := by
    intro k
    have hbdd : BddAbove (ρ '' Set.Ici (k : ℝ)) :=
      ⟨r0, fun y ⟨s, hs, hy⟩ ↦ hy ▸ hbd s (le_trans (Nat.cast_nonneg k) hs)⟩
    have hlo : 0 ≤ sSup (ρ '' Set.Ici (k : ℝ)) :=
      (l2Norm_nonneg _).trans (le_csSup hbdd ⟨(k : ℝ), le_rfl, rfl⟩)
    have hhi : sSup (ρ '' Set.Ici (k : ℝ)) ≤ r0 :=
      csSup_le ⟨ρ (k : ℝ), (k : ℝ), le_rfl, rfl⟩
        fun y ⟨s, hs, hy⟩ ↦ hy ▸ hbd s (le_trans (Nat.cast_nonneg k) hs)
    exact ⟨⟨hlo, hhi⟩, fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩⟩
  refine le_klEnvelope2_of_step_bounds hf.controllerDK_pos hf.controllerCK_pos
    (by omega : 1 ≤ N) hr0_2star hresid ⟨l2Norm_nonneg u0, hu0_lt⟩
    (fun t _ ↦ l2Norm_nonneg _) hbd (fun t ht ↦ ?_) (fun k t hk1 ↦ ?_)
  · obtain ⟨hY0_mem, hY0_ge⟩ := hY_mem 0
    have h1 := l2Norm_at_end_le_add hf hN hr0 hu0 hu0_lt ht (hsol_on t ht)
      (fun s hs ↦ hbd s hs.1) hY0_mem fun s hs ↦ hY0_ge s (by simpa using hs.1)
    have hlip_nn : 0 ≤ lipTInv2 DK CK UK r0 :=
      (lipTInv2_pos hf.controllerDK_pos hf.controllerCK_pos hr0_2star).le
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (add_le_add hw0_le le_rfl) hlip_nn)
    refine h2.trans_eq ?_
    rw [phi2Map_apply, mul_add, mul_left_comm _ 2, ← mul_assoc, ← mul_assoc, Nat.cast_zero]
  · obtain ⟨hYk_mem, hYk_ge⟩ := hY_mem k
    have ht1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact l2Norm_at_end_le_phi2Map hf hN hr0 hresid hu0 hu0_lt ht1
      (hsol_on t (zero_le_one.trans ht1)) (fun s hs ↦ hbd s hs.1) hYk_mem
      fun s hs ↦ hYk_ge s (by linarith [hs.1])

/-- **Theorem 2, Step 5 (Geometric decay and large-$N$ asymptotic limits):** For any
$r_0 \in (0, \bar r_2)$, the truncation bound $\varepsilon_N(r_0)$ factors geometrically as
$O((C_K r_0)^N)$ with $0 < C_K r_0 < 1$ and converges to $0$ as $N \to \infty$; consequently, the
practical-stability envelope converges to the exact-feedback linear gain
$\frac{1 + \mathrm{Lip}_K^{(2)}(r_0)}{1 - \mathrm{Lip}_K^{(2)}(r_0)}\,\|u_0\|_{L^2(0,1)}$, and
the admissible initial-state radius $\rho_u^{0,(2)}(r_0)$ converges to
$r_0\,\frac{1 - \mathrm{Lip}_K^{(2)}(r_0)}{1 + \mathrm{Lip}_K^{(2)}(r_0)}$. -/
theorem main_l2_limits_at_top
    {D_f rho_f r0 : ℝ} (hDf : 0 < D_f) (hrho : 0 < rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (u0 : ℝ → ℝ) :
    (∀ N : ℕ,
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 =
        ((controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
          ((controllerCK D_f rho_f * r0) / (1 - controllerCK D_f rho_f * r0))) *
          (controllerCK D_f rho_f * r0) ^ N) ∧
    (0 < controllerCK D_f rho_f * r0 ∧ controllerCK D_f rho_f * r0 < 1) ∧
    Filter.Tendsto
      (fun N : ℕ ↦
        epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun N : ℕ ↦
        ((1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
          (1 - lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
            l2Norm u0 +
          2 * lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
      Filter.atTop
      (nhds (((1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
        (1 - lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
          l2Norm u0)) ∧
    Filter.Tendsto
      (fun N : ℕ ↦
        rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
      Filter.atTop
      (nhds (r0 *
        ((1 - lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
          (1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)))) := by
  have hDK := controllerDK_pos hDf
  have hCK := controllerCK_pos hDf hrho
  have hr0_2star : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) :=
    ⟨hr0.1, hr0.2.trans_le (by rw [rBar2_def]; exact min_le_left _ _)⟩
  have hr0_star : r0 ∈ Set.Ioo 0
      (rStar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK) :=
    ⟨hr0_2star.1, hr0_2star.2.trans_le (r2Star_le_rStar hDK hCK)⟩
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) :=
    ⟨hr0.1.le, lt_trans hr0_star.2 (rStar_lt_inv_CK hDK hCK)⟩
  have hlim_eps := tendsto_epsN_atTop_zero (Upsilon_K := controllerUpsilonK) hDK hCK hr0_Ico
  have hlim_env :
      Filter.Tendsto
        (fun N : ℕ ↦
          ((1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
            (1 - lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
              l2Norm u0 +
            2 * lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
              epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
        Filter.atTop
        (nhds (((1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
          (1 - lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
            l2Norm u0)) := by
    have hprod :
        Filter.Tendsto
          (fun N : ℕ ↦
            2 * lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
              epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
          Filter.atTop (nhds 0) := by
      simpa using hlim_eps.const_mul
        (2 * lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    simpa using tendsto_const_nhds.add hprod
  have hlim_rhoU02 :
      Filter.Tendsto
        (fun N : ℕ ↦
          rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
        Filter.atTop
        (nhds (r0 *
          ((1 - lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
            (1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)))) := by
    have hnum :
        Filter.Tendsto
          (fun N : ℕ ↦
            rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 -
              2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
          Filter.atTop
          (nhds (rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) := by
      simpa using tendsto_const_nhds.sub (hlim_eps.const_mul 2)
    have hdiv := hnum.div_const
      (1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    refine hdiv.congr' (Filter.Eventually.of_forall fun N ↦ (rhoU02_def ..).symm) |>.trans_eq ?_
    rw [rhoW2_def, mul_div_assoc]
  exact ⟨fun N ↦ epsN_geometric_decay (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N r0,
    epsN_geometric_decay_ratio hDK hCK hr0_star, hlim_eps, hlim_env, hlim_rhoU02⟩

/-! ## Section 3: Unified Theorem 2 (`thm:L2`), Remark 1 (`rem:L2frames`), and Witness -/

/-- **Theorem 2 (Closed-loop $L^2$ stability under truncated feedback, `thm:L2`):** Under
`PlantAssump f D_f rho_f`, for any $r_0 \in (0, \bar r_2)$, truncation order $N \ge 2$ with
$2\,\varepsilon_N(r_0) < \rho_w^{(2)}(r_0)$, and initial state $u_0 \in L^2(0, 1)$ with
$\|u_0\|_{L^2(0,1)} < \rho_u^{0,(2)}(r_0)$, the closed-loop system admits a unique global $L^2$
canonical mild solution $u$ remaining in $\overline{B}_{r_0}^{(2)}$ with
$u(\cdot, 0) = u_0$ a.e. on $[0, 1]$, satisfying:
(i) forward invariance $\|u(\cdot, t)\|_{L^2(0,1)} \le r_0$ for all $t \ge 0$;
(ii) practical stability for all $t \ge 0$;
(iii) practical finite-time attractivity for all $t \ge 1$;
(iv) asymptotic stability with a class-$\mathcal{KL}$ envelope $\beta_2$ on
$[0, \rho_u^{0,(2)}(r_0)) \times [0, \infty)$. -/
theorem main_l2_stability
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : 2 * epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemL201 u0)
    (hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) :
    ∃ u : ℝ → ℝ → ℝ,
      IsL2CanonicalMildSol f N u0 u ∧
      (∀ u' : ℝ → ℝ → ℝ, IsL2CanonicalMildSol f N u0 u' →
        (∀ t ≥ 0, l2Norm (u' t) ≤ r0) →
        ∀ t ≥ 0, u' t =ᵐ[unitIntervalMeasure] u t) ∧
      u 0 =ᵐ[unitIntervalMeasure] u0 ∧
      (∀ t ≥ 0, l2Norm (u t) ≤ r0) ∧
      (∀ t ≥ 0,
        l2Norm (u t) ≤
          ((1 + lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
            (1 - lipK2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
              l2Norm u0 +
            2 * lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
              epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) ∧
      (∀ t ≥ 1,
        l2Norm (u t) ≤
          2 * lipTInv2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) ∧
      (∃ β₂ : ℝ → ℝ → ℝ,
        IsClassKL
          (rhoU02 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) β₂ ∧
        ∀ t ≥ 0, l2Norm (u t) ≤ β₂ (l2Norm u0) t) := by
  obtain ⟨_, hsol, hbd⟩ := main_l2_global_existence hf hN hr0 hresid hu0 hu0_lt
  have hsol_on := (isL2CanonicalMildSol_iff ..).mp hsol
  have huniq :
      ∀ u' : ℝ → ℝ → ℝ, IsL2CanonicalMildSol f N u0 u' →
        (∀ t ≥ 0, l2Norm (u' t) ≤ r0) →
        ∀ t ≥ 0, u' t =ᵐ[unitIntervalMeasure] maximalMildSolL2 f N r0 u0 t := by
    intro u' hu' hu'_bd t ht
    exact unique_l2CanonicalMildSolOn_of_le_R hf hN hr0
      ((isL2CanonicalMildSol_iff ..).mp hu' t ht) (hsol_on t ht)
      (fun s hs ↦ hu'_bd s hs.1) (fun s hs ↦ hbd s hs.1) t ⟨ht, le_rfl⟩
  have hinit : maximalMildSolL2 f N r0 u0 0 =ᵐ[unitIntervalMeasure] u0 :=
    (hsol_on 0 le_rfl).initial_ae le_rfl
  obtain ⟨hKL, hasymp⟩ := main_l2_asymptotic_stability hf hN hr0 hresid hu0 hu0_lt
  exact ⟨maximalMildSolL2 f N r0 u0, hsol, huniq, hinit, hbd,
    main_l2_practical_stability hf hN hr0 hresid hu0 hu0_lt,
    main_l2_finite_time_attractivity hf hN hr0 hresid hu0 hu0_lt,
    ⟨klEnvelope2 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0, hKL, hasymp⟩⟩

/-- **Remark 1 (`rem:L2frames`, quantitative comparison of norm frames):** Every stability radius
and inverse-operator gain in the $L^2(0, 1)$ frame is at least as conservative as its sup-norm
counterpart: $r_2^* \le r^*$, $\bar r_2 \le \bar r$, and for $r_0 \in (0, r_2^*)$ and
$N \in \mathbb{N}$,
$\mathrm{Lip}_{\mathcal{T}^{-1}}(r_0) \le \mathrm{Lip}_{\mathcal{T}^{-1}}^{(2)}(r_0)$,
$\rho_w^{(2)}(r_0) \le \rho_w(r_0)$, and $\rho_u^{0,(2)}(r_0) \le \rho_u^0(r_0)$. -/
theorem remark_l2_more_conservative
    {D_K C_K Upsilon_K rho_f : ℝ} (hD : 0 < D_K) (hC : 0 < C_K) (hrho : 0 < rho_f) :
    r2Star D_K C_K Upsilon_K ≤ rStar D_K C_K Upsilon_K ∧
    rBar2 D_K C_K Upsilon_K rho_f ≤ rBar D_K C_K Upsilon_K rho_f ∧
    ∀ r0 ∈ Set.Ioo 0 (r2Star D_K C_K Upsilon_K),
      lipTInv D_K C_K Upsilon_K r0 ≤ lipTInv2 D_K C_K Upsilon_K r0 ∧
      rhoW2 D_K C_K Upsilon_K r0 ≤ rhoW D_K C_K Upsilon_K r0 ∧
      ∀ N : ℕ, rhoU02 D_K C_K Upsilon_K N r0 ≤ rhoU0 D_K C_K Upsilon_K r0 := by
  refine ⟨r2Star_le_rStar hD hC, rBar2_le_rBar hD hC hrho, fun r0 hr0 ↦ ?_⟩
  have hr0_star : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K) :=
    ⟨hr0.1, hr0.2.trans_le (r2Star_le_rStar hD hC)⟩
  have hr0_Ico2 : r0 ∈ Set.Ico 0 (1 / (Real.sqrt 2 * C_K)) :=
    ⟨hr0.1.le, hr0.2.trans (r2Star_lt_inv_sqrt_two_CK hD hC)⟩
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / C_K) :=
    ⟨hr0.1.le, hr0_star.2.trans (rStar_lt_inv_CK hD hC)⟩
  have hlip_le : lipK D_K C_K Upsilon_K r0 ≤ lipK2 D_K C_K Upsilon_K r0 :=
    lipK_le_lipK2 hD hC hr0_Ico2
  have hrhoW_le : rhoW2 D_K C_K Upsilon_K r0 ≤ rhoW D_K C_K Upsilon_K r0 := by
    rw [rhoW2_def, rhoW_def]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hlip_le 1) hr0.1.le
  refine ⟨lipTInv_le_lipTInv2 hD hC hr0, hrhoW_le, fun N ↦ ?_⟩
  have heps_nn : 0 ≤ epsN D_K C_K Upsilon_K N r0 := epsN_nonneg hD hC hr0_Ico
  have h1lip_pos : 0 < 1 + lipK D_K C_K Upsilon_K r0 := by
    linarith [lipK_pos hD hC hr0_star]
  have h1lip_le : 1 + lipK D_K C_K Upsilon_K r0 ≤ 1 + lipK2 D_K C_K Upsilon_K r0 :=
    add_le_add le_rfl hlip_le
  have hrhoW_pos : 0 < rhoW D_K C_K Upsilon_K r0 := rhoW_pos hD hC hr0_star
  rw [rhoU02_def, rhoU0_def, ← mul_div_assoc, ← rhoW_def]
  have hstep1 :
      (rhoW2 D_K C_K Upsilon_K r0 - 2 * epsN D_K C_K Upsilon_K N r0) /
          (1 + lipK2 D_K C_K Upsilon_K r0) ≤
        rhoW D_K C_K Upsilon_K r0 / (1 + lipK2 D_K C_K Upsilon_K r0) :=
    div_le_div_of_nonneg_right (by linarith) (h1lip_pos.trans_le h1lip_le).le
  have hstep2 :
      rhoW D_K C_K Upsilon_K r0 / (1 + lipK2 D_K C_K Upsilon_K r0) ≤
        rhoW D_K C_K Upsilon_K r0 / (1 + lipK D_K C_K Upsilon_K r0) :=
    div_le_div_of_nonneg_left hrhoW_pos.le h1lip_pos h1lip_le
  exact hstep1.trans hstep2

/-- **Non-vacuity witness for Theorem 2 (`thm:L2`):** On the constant quadratic plant
`constQuadPlant` ($D_f = 1$, $\rho_f = 1$) with $r_0 = \bar r_2 / 2$, there exists a truncation
order $N \ge 2$ satisfying $2\,\varepsilon_N(r_0) < \rho_w^{(2)}(r_0)$ such that the nonzero
constant profile $u_0 \equiv \rho_u^{0,(2)}(r_0) / 2$ satisfies
$0 < \|u_0\|_{L^2(0,1)} < \rho_u^{0,(2)}(r_0)$ and yields a non-trivial global $L^2$ canonical mild
solution ($\|u(\cdot, 0)\|_{L^2(0,1)} > 0$) obeying all conclusions of Theorem 2. -/
theorem main_l2_stability_nonvacuous :
    let r0 : ℝ := rBar2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK 1 / 2
    ∃ N ≥ 2,
      let u0 : ℝ → ℝ :=
        fun _ ↦ rhoU02 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0 / 2
      r0 ∈ Set.Ioo 0 (rBar2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK 1) ∧
      2 * epsN (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0 <
        rhoW2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 ∧
      MemL201 u0 ∧
      0 < l2Norm u0 ∧
      l2Norm u0 < rhoU02 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0 ∧
      ∃ u : ℝ → ℝ → ℝ,
        IsL2CanonicalMildSol constQuadPlant N u0 u ∧
        0 < l2Norm (u 0) ∧
        (∀ t ≥ 0, l2Norm (u t) ≤ r0) ∧
        (∀ t ≥ 0,
          l2Norm (u t) ≤
            ((1 + lipK2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0) /
              (1 - lipK2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0)) *
                l2Norm u0 +
              2 * lipTInv2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 *
                epsN (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0) ∧
        (∀ t ≥ 1,
          l2Norm (u t) ≤
            2 * lipTInv2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 *
              epsN (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0) ∧
        (∃ β₂ : ℝ → ℝ → ℝ,
          IsClassKL
            (rhoU02 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0) β₂ ∧
          ∀ t ≥ 0, l2Norm (u t) ≤ β₂ (l2Norm u0) t) := by
  intro r0
  have hf := constQuadPlant_assump
  have hDK := hf.controllerDK_pos
  have hCK := hf.controllerCK_pos
  have hrBar2_pos : 0 < rBar2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK 1 :=
    rBar2_pos hDK hCK zero_lt_one
  have hr0 : r0 ∈ Set.Ioo 0 (rBar2 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK 1) :=
    ⟨half_pos hrBar2_pos, half_lt_self hrBar2_pos⟩
  have hr0_2star : r0 ∈ Set.Ioo 0
      (r2Star (controllerDK 1) (controllerCK 1 1) controllerUpsilonK) :=
    ⟨hr0.1, hr0.2.trans_le (by rw [rBar2_def]; exact min_le_left _ _)⟩
  obtain ⟨N, hN, hresid⟩ := exists_N_two_mul_epsN_lt_rhoW2 hDK hCK hr0_2star
  let u0 : ℝ → ℝ :=
    fun _ ↦ rhoU02 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0 / 2
  have hrhoU02_pos := rhoU02_pos hDK hCK hr0_2star hresid
  have hc_pos : 0 < rhoU02 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0 / 2 :=
    half_pos hrhoU02_pos
  have hu0 : MemL201 u0 := memL201_const _
  have hl2 : l2Norm u0 =
      rhoU02 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0 / 2 := by
    dsimp only [u0]
    rw [l2Norm_const, abs_of_pos hc_pos]
  have hu0_pos : 0 < l2Norm u0 := hl2 ▸ hc_pos
  have hu0_lt : l2Norm u0 <
      rhoU02 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0 :=
    hl2 ▸ half_lt_self hrhoU02_pos
  obtain ⟨u, hsol, _, hinit, hbd, hprac, hattr, hasymp⟩ :=
    main_l2_stability hf hN hr0 hresid hu0 hu0_lt
  have hu_nontriv : 0 < l2Norm (u 0) := by
    rwa [l2Norm_congr_ae hinit]
  exact ⟨N, hN, hr0, hresid, hu0, hu0_pos, hu0_lt, u, hsol, hu_nontriv, hbd, hprac, hattr, hasymp⟩

end Papers.arxiv_2607_04361
