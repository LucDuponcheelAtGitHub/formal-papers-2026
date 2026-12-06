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
public import Papers.arxiv_2607_04361.WellPosednessSup
import Papers.arxiv_2607_04361.TargetIdentity

/-!
# Closed-Loop $L^\infty(0, 1)$ Stability Under Truncated Volterra Feedback

This module establishes the main sup-norm stabilization theorem (Theorem 1) for the nonlinear
hyperbolic PDE closed-loop system under order-$N$ truncated Volterra backstepping feedback,
together with a non-degenerate witness on the constant quadratic plant `constQuadPlant`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv-2607.04361.main_sup_global_existence`: global existence ($T_{\max} = \infty$) and
  forward invariance $\|u(\cdot, t)\|_{L^\infty(0,1)} \le r_0$ for all $t \ge 0$ (Step 1).
* `Papers.arxiv-2607.04361.main_sup_practical_stability`: quantitative practical stability envelope
  for all $t \ge 0$ (Step 2).
* `Papers.arxiv-2607.04361.main_sup_finite_time_attractivity`: practical finite-time attractivity
  to the residual ball of radius $\mathrm{Lip}_{\mathcal{T}^{-1}}(r_0)\,\varepsilon_N(r_0)$ for
  all $t \ge 1$ (Step 3).
* `Papers.arxiv-2607.04361.main_sup_asymptotic_stability`: class-$\mathcal{KL}$ asymptotic
  stability envelope $\beta(\|u_0\|_{L^\infty(0,1)}, t)$ on $[0, \rho_u^0(r_0)) \times [0, \infty)$
  (Step 4).
* `Papers.arxiv-2607.04361.main_sup_residual_geometric_decay`,
  `Papers.arxiv-2607.04361.main_sup_practical_bound_limit`: geometric decay $O((C_K r_0)^N)$ of the
  truncation residual and collapse of the practical stability envelope to the exact-feedback linear
  gain as $N \to \infty$ (Step 5).
* `Papers.arxiv-2607.04361.main_sup_stability`: unified Theorem 1 combining global existence,
  uniqueness in $\overline{B}_{r_0}$, initial-data satisfaction, forward invariance, practical
  stability, finite-time attractivity, and class-$\mathcal{KL}$ asymptotic stability.
* `Papers.arxiv-2607.04361.main_sup_stability_nonvacuous`: unconditional non-vacuity witness on
  `constQuadPlant` ($D_f = 1$, $\rho_f = 1$) with nonzero constant initial state.

## Source correspondence

Formalizes Theorem 1 (`thm:main`, `eq:cond_resid`–`eq:thm_iv`, `Trunc-Aut-14.tex:190-222`) and its
complete five-step proof in Section 9 (`sec:mainproof`, `eq:w0_bound`–`eq:KL_assembled`,
`Trunc-Aut-14.tex:588-810`) of `arXiv:2607.04361v1`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2607_04361

/-! ## Section 1: Target-System A Priori Bounds on Compact Horizons -/

private lemma linfNorm_const (c : ℝ) : linfNorm (fun _ : ℝ ↦ c) = |c| := by
  have hμ : unitIntervalMeasure ≠ 0 := by
    intro h0
    have h1 := unitIntervalMeasure_univ
    rw [h0] at h1
    simp at h1
  rw [linfNorm_def, eLpNorm_const c ENNReal.top_ne_zero hμ, ENNReal.toReal_top, div_zero,
    ENNReal.rpow_zero, mul_one, toReal_eNorm, Real.norm_eq_abs]

private lemma apriori_target_bounds
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ}
    (hf : PlantAssump f D_f rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    {u0 : ℝ → ℝ} (hu0 : MemLinf01 u0)
    (hu0_lt : linfNorm u0 <
      rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    let D_K := controllerDK D_f
    let C_K := controllerCK D_f rho_f
    let Upsilon_K := controllerUpsilonK
    r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K) ∧
    r0 < rho_f ∧
    r0 ∈ Set.Ico 0 (1 / C_K) ∧
    linfNorm u0 < r0 ∧
    MemLinf01 (backsteppingT f u0) ∧
    linfNorm (backsteppingT f u0) ≤ (1 + lipK D_K C_K Upsilon_K r0) * linfNorm u0 ∧
    linfNorm (backsteppingT f u0) < rhoW D_K C_K Upsilon_K r0 := by
  intro D_K C_K Upsilon_K
  have hDK : 0 < D_K := hf.controllerDK_pos
  have hCK : 0 < C_K := hf.controllerCK_pos
  have hr0_star : r0 ∈ Set.Ioo 0 (rStar D_K C_K Upsilon_K) :=
    mem_Ioo_rStar_of_mem_Ioo_rBar hr0
  have hr0_rho : r0 < rho_f := lt_rho_f_of_mem_Ioo_rBar hr0
  have hr0_invCK : r0 < 1 / C_K := lt_trans hr0_star.2 (rStar_lt_inv_CK hDK hCK)
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / C_K) := ⟨hr0.1.le, hr0_invCK⟩
  have hu0_lt_r0 : linfNorm u0 < r0 := lt_trans hu0_lt (rhoU0_lt_r0 hDK hCK hr0_star)
  have hw0_mem : MemLinf01 (backsteppingT f u0) :=
    memLinf01_backsteppingT hf hu0 (lt_trans hu0_lt_r0 hr0_invCK)
  have hw0_le : linfNorm (backsteppingT f u0) ≤ (1 + lipK D_K C_K Upsilon_K r0) * linfNorm u0 :=
    linfNorm_backsteppingT_le hf hr0_Ico hu0 hu0_lt_r0.le
  have h1lip_pos : 0 < 1 + lipK D_K C_K Upsilon_K r0 := by
    linarith [lipK_nonneg (Upsilon_K := Upsilon_K) hDK hCK hr0_Ico]
  have hw0_lt : linfNorm (backsteppingT f u0) < rhoW D_K C_K Upsilon_K r0 := by
    calc
      linfNorm (backsteppingT f u0)
          ≤ (1 + lipK D_K C_K Upsilon_K r0) * linfNorm u0 := hw0_le
      _ < (1 + lipK D_K C_K Upsilon_K r0) * rhoU0 D_K C_K Upsilon_K r0 :=
          mul_lt_mul_of_pos_left hu0_lt h1lip_pos
      _ = rhoW D_K C_K Upsilon_K r0 := one_add_lipK_mul_rhoU0 hDK hCK hr0_star
  exact ⟨hr0_star, hr0_rho, hr0_Ico, hu0_lt_r0, hw0_mem, hw0_le, hw0_lt⟩

private lemma closedLoopResidualOn_abs_le
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr_Ico : r ∈ Set.Ico 0 (1 / controllerCK D_f rho_f))
    (hu_on : IsCanonicalMildSolOn f N u0 τ u)
    {s : ℝ} (hs : s ∈ Set.Icc 0 τ) (hus : linfNorm (u s) ≤ r) :
    |closedLoopResidualOn f N τ u s| ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r := by
  rw [closedLoopResidualOn_of_mem f N u hs, closedLoopResidual_def, abs_sub_comm]
  exact abs_volterraK_sub_truncVolterraK_unit_le hf hr_Ico (hu_on.memLinf01 hs) hus hN

private lemma linfNorm_at_end_le_max
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemLinf01 u0)
    (hu0_lt : linfNorm u0 <
      rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hτ : 0 ≤ τ) (hu_on : IsCanonicalMildSolOn f N u0 τ u)
    (hu_bd : ∀ s ∈ Set.Icc 0 τ, linfNorm (u s) ≤ r0)
    (hr : r ∈ Set.Icc 0 r0) (hu_r : ∀ s ∈ Set.Icc 0 τ, linfNorm (u s) ≤ r) :
    linfNorm (u τ) ≤
      lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
        max (linfNorm (backsteppingT f u0))
          (epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r) := by
  obtain ⟨hr0_star, hr0_rho, hr0_Ico, _, hw0_mem, _, hw0_lt⟩ :=
    apriori_target_bounds hf hr0 hu0 hu0_lt
  have hr_Ico : r ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) :=
    ⟨hr.1, lt_of_le_of_lt hr.2 hr0_Ico.2⟩
  have heps_nn : 0 ≤ epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r :=
    epsN_nonneg hf.controllerDK_pos hf.controllerCK_pos hr_Ico
  have heps_le :
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r ≤
        epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 :=
    monotoneOn_epsN hf.controllerDK_pos hf.controllerCK_pos hr_Ico hr0_Ico hr.2
  let b := closedLoopResidualOn f N τ u
  have hb_mem : MemLinfIci0 b :=
    memLinfIci0_closedLoopResidualOn hf hN hτ hr0_Ico.2 hu_on.to_L2
      fun s hs ↦ (l2Norm_le_linfNorm (hu_on.memLinf01 hs)).trans (hu_bd s hs)
  have hess_le : essSupIcc b 0 τ ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r :=
    essSupIcc_le_of_forall_Icc heps_nn fun s hs ↦
      closedLoopResidualOn_abs_le hf hN hr_Ico hu_on hs (hu_r s hs)
  have hw_mem : MemLinf01 (transportSol (backsteppingT f u0) b τ) :=
    memLinf01_transportSol hw0_mem hb_mem hτ
  have hw_max : linfNorm (transportSol (backsteppingT f u0) b τ) ≤
      max (linfNorm (backsteppingT f u0))
        (epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r) :=
    (linfNorm_transportSol_le_max hw0_mem hb_mem hτ).trans (max_le_max_left _ hess_le)
  have hw_rhoW : linfNorm (transportSol (backsteppingT f u0) b τ) ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
    hw_max.trans (max_le hw0_lt.le (heps_le.trans hresid.le))
  have hae : backsteppingT f (u τ) =ᵐ[unitIntervalMeasure]
      transportSol (backsteppingT f u0) b τ := by
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x hx ↦
      backsteppingT_eq_transportSol hf hN hτ hu0 hr0_Ico.2 hr0_rho hu_on hu_bd ⟨hτ, le_rfl⟩ hx
  have hu_le := linfNorm_le_lipTInv_mul_of_backsteppingT_ae_eq hf hr0_star
    (hu_on.memLinf01 ⟨hτ, le_rfl⟩) (hu_bd τ ⟨hτ, le_rfl⟩) hw_mem hw_rhoW hae
  exact hu_le.trans (mul_le_mul_of_nonneg_left hw_max
    (lipTInv_pos hf.controllerDK_pos hf.controllerCK_pos hr0_star).le)

private lemma linfNorm_at_end_le_phiMap
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 τ r : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemLinf01 u0)
    (hu0_lt : linfNorm u0 <
      rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hτ1 : 1 ≤ τ) (hu_on : IsCanonicalMildSolOn f N u0 τ u)
    (hu_bd : ∀ s ∈ Set.Icc 0 τ, linfNorm (u s) ≤ r0)
    (hr : r ∈ Set.Icc 0 r0) (hu_r : ∀ s ∈ Set.Icc (τ - 1) τ, linfNorm (u s) ≤ r) :
    linfNorm (u τ) ≤
      phiMap (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 r := by
  have hτ : 0 ≤ τ := zero_le_one.trans hτ1
  obtain ⟨hr0_star, hr0_rho, hr0_Ico, _, hw0_mem, _, _⟩ :=
    apriori_target_bounds hf hr0 hu0 hu0_lt
  have hr_Ico : r ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) :=
    ⟨hr.1, lt_of_le_of_lt hr.2 hr0_Ico.2⟩
  have heps_nn : 0 ≤ epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r :=
    epsN_nonneg hf.controllerDK_pos hf.controllerCK_pos hr_Ico
  have heps_le :
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r ≤
        epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 :=
    monotoneOn_epsN hf.controllerDK_pos hf.controllerCK_pos hr_Ico hr0_Ico hr.2
  let b := closedLoopResidualOn f N τ u
  have hb_mem : MemLinfIci0 b :=
    memLinfIci0_closedLoopResidualOn hf hN hτ hr0_Ico.2 hu_on.to_L2
      fun s hs ↦ (l2Norm_le_linfNorm (hu_on.memLinf01 hs)).trans (hu_bd s hs)
  have hess_le : essSupIcc b (τ - 1) τ ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r :=
    essSupIcc_le_of_forall_Icc heps_nn fun s hs ↦
      closedLoopResidualOn_abs_le hf hN hr_Ico hu_on ⟨by linarith [hs.1], hs.2⟩ (hu_r s hs)
  have hw_mem : MemLinf01 (transportSol (backsteppingT f u0) b τ) :=
    memLinf01_transportSol hw0_mem hb_mem hτ
  have hw_eps : linfNorm (transportSol (backsteppingT f u0) b τ) ≤
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r :=
    (linfNorm_transportSol_le_of_one_le hw0_mem hb_mem hτ1).trans hess_le
  have hw_rhoW : linfNorm (transportSol (backsteppingT f u0) b τ) ≤
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
    hw_eps.trans (heps_le.trans hresid.le)
  have hae : backsteppingT f (u τ) =ᵐ[unitIntervalMeasure]
      transportSol (backsteppingT f u0) b τ := by
    rw [Filter.EventuallyEq, unitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun x hx ↦
      backsteppingT_eq_transportSol hf hN hτ hu0 hr0_Ico.2 hr0_rho hu_on hu_bd ⟨hτ, le_rfl⟩ hx
  have hu_le := linfNorm_le_lipTInv_mul_of_backsteppingT_ae_eq hf hr0_star
    (hu_on.memLinf01 ⟨hτ, le_rfl⟩) (hu_bd τ ⟨hτ, le_rfl⟩) hw_mem hw_rhoW hae
  rw [phiMap_apply]
  exact hu_le.trans (mul_le_mul_of_nonneg_left hw_eps
    (lipTInv_pos hf.controllerDK_pos hf.controllerCK_pos hr0_star).le)

/-! ## Section 2: Steps 1–5 of Theorem 1 (`thm:main`) -/

/-- **Theorem 1, Step 1 (Global existence and forward invariance):** Under the small-residual
and small-initial-data conditions, the maximal canonical mild solution exists globally
($T_{\max} = \infty$) and satisfies $\|u(\cdot, t)\|_{L^\infty(0,1)} \le r_0$ for all $t \ge 0$. -/
theorem main_sup_global_existence
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemLinf01 u0)
    (hu0_lt : linfNorm u0 <
      rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    tmaxSup f N r0 u0 = ⊤ ∧
      IsCanonicalMildSol f N u0 (maximalMildSol f N r0 u0) ∧
      ∀ t ≥ 0, linfNorm (maximalMildSol f N r0 u0 t) ≤ r0 := by
  obtain ⟨hr0_star, _, _, hu0_lt_r0, _, _, hw0_lt⟩ :=
    apriori_target_bounds hf hr0 hu0 hu0_lt
  set q : ℝ :=
    lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
      max (linfNorm (backsteppingT f u0))
        (epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
  have hq_lt : q < r0 := by
    calc
      q < lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
          mul_lt_mul_of_pos_left (max_lt hw0_lt hresid)
            (lipTInv_pos hf.controllerDK_pos hf.controllerCK_pos hr0_star)
      _ = r0 := lipTInv_mul_rhoW hf.controllerDK_pos hf.controllerCK_pos hr0_star
  have htop : tmaxSup f N r0 u0 = ⊤ := by
    refine tmaxSup_eq_top_of_bound_lt hf hN hr0 hu0 hu0_lt_r0 hq_lt fun t ht0 ht_lt ↦ ?_
    have hu_on :=
      (isCanonicalMildSolIio_iff ..).mp
        (maximalMildSol_isCanonicalMildSolIio hf hN hr0 hu0 hu0_lt_r0) t ht0 ht_lt
    have hu_bd : ∀ s ∈ Set.Icc 0 t, linfNorm (maximalMildSol f N r0 u0 s) ≤ r0 := fun s hs ↦
      maximalMildSol_linfNorm_le hf hN hr0 hu0 hu0_lt_r0 hs.1
        ((ENNReal.ofReal_le_ofReal hs.2).trans_lt ht_lt)
    exact linfNorm_at_end_le_max hf hN hr0 hresid hu0 hu0_lt ht0 hu_on hu_bd
      ⟨hr0.1.le, le_rfl⟩ hu_bd
  have hsol : IsCanonicalMildSol f N u0 (maximalMildSol f N r0 u0) := by
    rw [← isCanonicalMildSolIio_top_iff, ← htop]
    exact maximalMildSol_isCanonicalMildSolIio hf hN hr0 hu0 hu0_lt_r0
  have hbd : ∀ t ≥ 0, linfNorm (maximalMildSol f N r0 u0 t) ≤ r0 := fun t ht0 ↦
    maximalMildSol_linfNorm_le hf hN hr0 hu0 hu0_lt_r0 ht0 (htop ▸ ENNReal.ofReal_lt_top)
  exact ⟨htop, hsol, hbd⟩

/-- **Theorem 1, Step 2 (Practical stability, `eq:thm_ii`):** For all $t \ge 0$, the closed-loop
state norm satisfies the explicit max envelope combining linear amplification of
$\|u_0\|_{L^\infty}$
and the truncation residual $\mathrm{Lip}_{\mathcal{T}^{-1}}(r_0)\,\varepsilon_N(r_0)$. -/
theorem main_sup_practical_stability
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemLinf01 u0)
    (hu0_lt : linfNorm u0 <
      rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    ∀ t ≥ 0,
      linfNorm (maximalMildSol f N r0 u0 t) ≤
        max (((1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
          (1 - lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
            linfNorm u0)
          (lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) := by
  obtain ⟨hr0_star, _, _, _, _, hw0_le, _⟩ := apriori_target_bounds hf hr0 hu0 hu0_lt
  obtain ⟨_, hsol, hbd⟩ := main_sup_global_existence hf hN hr0 hresid hu0 hu0_lt
  rw [isCanonicalMildSol_iff] at hsol
  intro t ht
  have hlip_nn :
      0 ≤ lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
    (lipTInv_pos hf.controllerDK_pos hf.controllerCK_pos hr0_star).le
  have h1 := linfNorm_at_end_le_max hf hN hr0 hresid hu0 hu0_lt ht (hsol t ht)
    (fun s hs ↦ hbd s hs.1) ⟨hr0.1.le, le_rfl⟩ (fun s hs ↦ hbd s hs.1)
  rw [mul_max_of_nonneg _ _ hlip_nn] at h1
  refine h1.trans (max_le_max_right _ ?_)
  calc
    lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
        linfNorm (backsteppingT f u0)
        ≤ lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            ((1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) *
              linfNorm u0) := mul_le_mul_of_nonneg_left hw0_le hlip_nn
    _ = ((1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
          (1 - lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
            linfNorm u0 := by
        rw [lipTInv_mul_one_add_lipK_mul, alphaMap_apply]

/-- **Theorem 1, Step 3 (Practical finite-time attractivity, `eq:thm_iii`):** For all $t \ge 1$,
after the initial data has been swept out of $[0, 1]$ along characteristics, the closed-loop state
norm enters the residual ball of radius
$\mathrm{Lip}_{\mathcal{T}^{-1}}(r_0)\,\varepsilon_N(r_0)$. -/
theorem main_sup_finite_time_attractivity
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemLinf01 u0)
    (hu0_lt : linfNorm u0 <
      rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    ∀ t ≥ 1,
      linfNorm (maximalMildSol f N r0 u0 t) ≤
        lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
          epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 := by
  obtain ⟨_, hsol, hbd⟩ := main_sup_global_existence hf hN hr0 hresid hu0 hu0_lt
  rw [isCanonicalMildSol_iff] at hsol
  intro t ht1
  have h1 := linfNorm_at_end_le_phiMap hf hN hr0 hresid hu0 hu0_lt ht1
    (hsol t (zero_le_one.trans ht1)) (fun s hs ↦ hbd s hs.1) ⟨hr0.1.le, le_rfl⟩
    (fun s hs ↦ hbd s (by linarith [ht1, hs.1]))
  simpa [phiMap_apply] using h1

/-- **Theorem 1, Step 4 (Asymptotic stability, `eq:thm_iv`):** The recursive envelope
`klEnvelope` is of class $\mathcal{KL}$ on $[0, \rho_u^0(r_0)) \times [0, \infty)$ and majorizes
$\|u(\cdot, t)\|_{L^\infty(0,1)}$ for all $t \ge 0$. -/
theorem main_sup_asymptotic_stability
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemLinf01 u0)
    (hu0_lt : linfNorm u0 <
      rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    IsClassKL (rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
        (klEnvelope (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) ∧
      ∀ t ≥ 0,
        linfNorm (maximalMildSol f N r0 u0 t) ≤
          klEnvelope (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0
            (linfNorm u0) t := by
  obtain ⟨hr0_star, _, _, _, _, hw0_le, _⟩ := apriori_target_bounds hf hr0 hu0 hu0_lt
  obtain ⟨_, hsol, hbd⟩ := main_sup_global_existence hf hN hr0 hresid hu0 hu0_lt
  rw [isCanonicalMildSol_iff] at hsol
  have hKL := isClassKL_klEnvelope hf.controllerDK_pos hf.controllerCK_pos
    (by omega : 1 ≤ N) hr0_star hresid
  refine ⟨hKL, ?_⟩
  let ρ : ℝ → ℝ := fun t ↦ linfNorm (maximalMildSol f N r0 u0 t)
  have hY_mem : ∀ k : ℕ, sSup (ρ '' Set.Ici (k : ℝ)) ∈ Set.Icc 0 r0 ∧
      ∀ s ≥ (k : ℝ), ρ s ≤ sSup (ρ '' Set.Ici (k : ℝ)) := by
    intro k
    have hbdd : BddAbove (ρ '' Set.Ici (k : ℝ)) :=
      ⟨r0, fun y ⟨s, hs, hy⟩ ↦ hy ▸ hbd s (le_trans (Nat.cast_nonneg k) hs)⟩
    have hlo : 0 ≤ sSup (ρ '' Set.Ici (k : ℝ)) :=
      (linfNorm_nonneg _).trans (le_csSup hbdd ⟨(k : ℝ), le_rfl, rfl⟩)
    have hhi : sSup (ρ '' Set.Ici (k : ℝ)) ≤ r0 :=
      csSup_le ⟨ρ (k : ℝ), (k : ℝ), le_rfl, rfl⟩
        fun y ⟨s, hs, hy⟩ ↦ hy ▸ hbd s (le_trans (Nat.cast_nonneg k) hs)
    exact ⟨⟨hlo, hhi⟩, fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩⟩
  refine le_klEnvelope_of_step_bounds hf.controllerDK_pos hf.controllerCK_pos
    (by omega : 1 ≤ N) hr0_star hresid ⟨linfNorm_nonneg u0, hu0_lt⟩
    (fun t _ ↦ linfNorm_nonneg _) hbd (fun t ht ↦ ?_) (fun k t hk1 ↦ ?_)
  · obtain ⟨hY0_mem, hY0_ge⟩ := hY_mem 0
    rw [Nat.cast_zero] at hY0_mem hY0_ge
    have h1 := linfNorm_at_end_le_max hf hN hr0 hresid hu0 hu0_lt ht (hsol t ht)
      (fun s hs ↦ hbd s hs.1) hY0_mem fun s hs ↦ hY0_ge s hs.1
    have hlip_nn :
        0 ≤ lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 :=
      (lipTInv_pos hf.controllerDK_pos hf.controllerCK_pos hr0_star).le
    rw [mul_max_of_nonneg _ _ hlip_nn, ← phiMap_apply] at h1
    refine h1.trans (max_le_max_right _ ?_)
    calc
      lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
          linfNorm (backsteppingT f u0)
          ≤ lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
              ((1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) *
                linfNorm u0) := mul_le_mul_of_nonneg_left hw0_le hlip_nn
      _ = alphaMap (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0
            (linfNorm u0) := lipTInv_mul_one_add_lipK_mul ..
  · obtain ⟨hYk_mem, hYk_ge⟩ := hY_mem k
    have ht1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact linfNorm_at_end_le_phiMap hf hN hr0 hresid hu0 hu0_lt ht1
      (hsol t (zero_le_one.trans ht1)) (fun s hs ↦ hbd s hs.1) hYk_mem
      fun s hs ↦ hYk_ge s (by linarith [hs.1])

/-- **Theorem 1, Step 5a (Geometric decay of the truncation residual in $N$):** For any
$r_0 \in (0, \bar r)$, the truncation bound $\varepsilon_N(r_0)$ factors geometrically as
$O((C_K r_0)^N)$ with $0 < C_K r_0 < 1$, and converges to $0$ as $N \to \infty$. -/
theorem main_sup_residual_geometric_decay
    {D_f rho_f r0 : ℝ} (hDf : 0 < D_f) (hrho : 0 < rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f)) :
    (∀ N : ℕ,
      epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 =
        ((controllerDK D_f * Real.exp controllerUpsilonK / controllerCK D_f rho_f) *
          ((controllerCK D_f rho_f * r0) / (1 - controllerCK D_f rho_f * r0))) *
          (controllerCK D_f rho_f * r0) ^ N) ∧
    (0 < controllerCK D_f rho_f * r0 ∧ controllerCK D_f rho_f * r0 < 1) ∧
    Filter.Tendsto
      (fun N : ℕ ↦
        epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
      Filter.atTop (nhds 0) := by
  have hDK := controllerDK_pos hDf
  have hCK := controllerCK_pos hDf hrho
  have hr0_star := mem_Ioo_rStar_of_mem_Ioo_rBar hr0
  have hr0_Ico : r0 ∈ Set.Ico 0 (1 / controllerCK D_f rho_f) :=
    ⟨hr0.1.le, lt_trans hr0_star.2 (rStar_lt_inv_CK hDK hCK)⟩
  exact ⟨fun N ↦ epsN_geometric_decay (controllerDK D_f) (controllerCK D_f rho_f)
      controllerUpsilonK N r0,
    epsN_geometric_decay_ratio hDK hCK hr0_star,
    tendsto_epsN_atTop_zero hDK hCK hr0_Ico⟩

/-- **Theorem 1, Step 5b (Collapse of the practical-stability envelope as $N \to \infty$):** As
the truncation order $N \to \infty$, the practical-stability max bound converges to the
exact-feedback linear envelope $\frac{1 + \mathrm{Lip}_K(r_0)}{1 - \mathrm{Lip}_K(r_0)}\,
\|u_0\|_{L^\infty(0,1)}$. -/
theorem main_sup_practical_bound_limit
    {D_f rho_f r0 : ℝ} (hDf : 0 < D_f) (hrho : 0 < rho_f)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (u0 : ℝ → ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        max (((1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
          (1 - lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
            linfNorm u0)
          (lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0))
      Filter.atTop
      (nhds (((1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
        (1 - lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
          linfNorm u0)) := by
  have hDK := controllerDK_pos hDf
  have hCK := controllerCK_pos hDf hrho
  have hr0_star := mem_Ioo_rStar_of_mem_Ioo_rBar hr0
  have hlip_pos := lipK_pos hDK hCK hr0_star
  have hlip_lt := lipK_lt_one hDK hCK hr0_star
  set a : ℝ :=
    ((1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
      (1 - lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
        linfNorm u0
  have ha_nn : 0 ≤ a :=
    mul_nonneg (div_nonneg (by linarith) (sub_pos.mpr hlip_lt).le) (linfNorm_nonneg u0)
  have hlim_eps := (main_sup_residual_geometric_decay hDf hrho hr0).2.2
  have hlim_prod :
      Filter.Tendsto
        (fun N : ℕ ↦
          lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)
        Filter.atTop (nhds 0) := by
    simpa using hlim_eps.const_mul
      (lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
  simpa [max_eq_left ha_nn] using (tendsto_const_nhds (x := a)).max hlim_prod

/-! ## Section 3: Unified Theorem 1 (`thm:main`) and Non-Vacuity Witness -/

/-- **Theorem 1 (Closed-loop $L^\infty$ stability under truncated feedback, `thm:main`):** Under
`PlantAssump f D_f rho_f`, for any $r_0 \in (0, \bar r)$, truncation order $N \ge 2$ with
$\varepsilon_N(r_0) < \rho_w(r_0)$, and initial state $u_0 \in L^\infty(0, 1)$ with
$\|u_0\|_{L^\infty(0,1)} < \rho_u^0(r_0)$, the closed-loop system admits a unique global canonical
mild solution $u$ remaining in $\overline{B}_{r_0}$ with $u(\cdot, 0) = u_0$ on $[0, 1]$,
satisfying:
(i) forward invariance $\|u(\cdot, t)\|_{L^\infty(0,1)} \le r_0$ for all $t \ge 0$;
(ii) practical stability for all $t \ge 0$;
(iii) practical finite-time attractivity for all $t \ge 1$;
(iv) asymptotic stability with a class-$\mathcal{KL}$ envelope $\beta$ on
$[0, \rho_u^0(r_0)) \times [0, \infty)$. -/
theorem main_sup_stability
    {f : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ} {D_f rho_f r0 : ℝ} {N : ℕ} {u0 : ℝ → ℝ}
    (hf : PlantAssump f D_f rho_f) (hN : 2 ≤ N)
    (hr0 : r0 ∈ Set.Ioo 0
      (rBar (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK rho_f))
    (hresid : epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0 <
      rhoW (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)
    (hu0 : MemLinf01 u0)
    (hu0_lt : linfNorm u0 <
      rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) :
    ∃ u : ℝ → ℝ → ℝ,
      IsCanonicalMildSol f N u0 u ∧
      (∀ u' : ℝ → ℝ → ℝ, IsCanonicalMildSol f N u0 u' →
        (∀ t ≥ 0, linfNorm (u' t) ≤ r0) →
        ∀ t ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, u' t x = u t x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, u 0 x = u0 x) ∧
      (∀ t ≥ 0, linfNorm (u t) ≤ r0) ∧
      (∀ t ≥ 0,
        linfNorm (u t) ≤
          max (((1 + lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) /
            (1 - lipK (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0)) *
              linfNorm u0)
            (lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
              epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0)) ∧
      (∀ t ≥ 1,
        linfNorm (u t) ≤
          lipTInv (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0 *
            epsN (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0) ∧
      (∃ β : ℝ → ℝ → ℝ,
        IsClassKL (rhoU0 (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK r0) β ∧
        ∀ t ≥ 0, linfNorm (u t) ≤ β (linfNorm u0) t) := by
  obtain ⟨_, hsol, hbd⟩ := main_sup_global_existence hf hN hr0 hresid hu0 hu0_lt
  have huniq :
      ∀ u' : ℝ → ℝ → ℝ, IsCanonicalMildSol f N u0 u' →
        (∀ t ≥ 0, linfNorm (u' t) ≤ r0) →
        ∀ t ≥ 0, ∀ x ∈ Set.Icc (0 : ℝ) 1, u' t x = maximalMildSol f N r0 u0 t x := by
    intro u' hu' hu'_bd t ht x hx
    exact unique_canonicalMildSolOn_of_le_R hf hN hr0
      ((isCanonicalMildSol_iff ..).mp hu' t ht) ((isCanonicalMildSol_iff ..).mp hsol t ht)
      (fun s hs ↦ hu'_bd s hs.1) (fun s hs ↦ hbd s hs.1) t ⟨ht, le_rfl⟩ x hx
  have hinit : ∀ x ∈ Set.Icc (0 : ℝ) 1, maximalMildSol f N r0 u0 0 x = u0 x :=
    ((isCanonicalMildSol_iff ..).mp hsol 0 le_rfl).initial le_rfl
  obtain ⟨hKL, hasymp⟩ := main_sup_asymptotic_stability hf hN hr0 hresid hu0 hu0_lt
  exact ⟨maximalMildSol f N r0 u0, hsol, huniq, hinit, hbd,
    main_sup_practical_stability hf hN hr0 hresid hu0 hu0_lt,
    main_sup_finite_time_attractivity hf hN hr0 hresid hu0 hu0_lt,
    ⟨klEnvelope (controllerDK D_f) (controllerCK D_f rho_f) controllerUpsilonK N r0, hKL, hasymp⟩⟩

/-- **Non-vacuity witness for Theorem 1 (`thm:main`):** On the constant quadratic plant
`constQuadPlant` ($D_f = 1$, $\rho_f = 1$) with $r_0 = \bar r / 2$, there exists a truncation order
$N \ge 2$ satisfying the small-residual condition $\varepsilon_N(r_0) < \rho_w(r_0)$ such that the
nonzero constant profile $u_0 \equiv \rho_u^0(r_0) / 2$ satisfies $0 < \|u_0\|_{L^\infty(0,1)} <
\rho_u^0(r_0)$ and yields a non-trivial global canonical mild solution ($u(0, 0) \ne 0$) obeying all
conclusions of Theorem 1. -/
theorem main_sup_stability_nonvacuous :
    let r0 : ℝ := rBar (controllerDK 1) (controllerCK 1 1) controllerUpsilonK 1 / 2
    let u0 : ℝ → ℝ :=
      fun _ ↦ rhoU0 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 / 2
    ∃ N ≥ 2,
      r0 ∈ Set.Ioo 0 (rBar (controllerDK 1) (controllerCK 1 1) controllerUpsilonK 1) ∧
      epsN (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0 <
        rhoW (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 ∧
      MemLinf01 u0 ∧
      0 < linfNorm u0 ∧
      linfNorm u0 < rhoU0 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 ∧
      ∃ u : ℝ → ℝ → ℝ,
        IsCanonicalMildSol constQuadPlant N u0 u ∧
        u 0 0 ≠ 0 ∧
        (∀ t ≥ 0, linfNorm (u t) ≤ r0) ∧
        (∀ t ≥ 0,
          linfNorm (u t) ≤
            max (((1 + lipK (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0) /
              (1 - lipK (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0)) *
                linfNorm u0)
              (lipTInv (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 *
                epsN (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0)) ∧
        (∀ t ≥ 1,
          linfNorm (u t) ≤
            lipTInv (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 *
              epsN (controllerDK 1) (controllerCK 1 1) controllerUpsilonK N r0) ∧
        (∃ β : ℝ → ℝ → ℝ,
          IsClassKL (rhoU0 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0) β ∧
          ∀ t ≥ 0, linfNorm (u t) ≤ β (linfNorm u0) t) := by
  intro r0 u0
  have hf := constQuadPlant_assump
  have hDK := hf.controllerDK_pos
  have hCK := hf.controllerCK_pos
  have hrBar_pos : 0 < rBar (controllerDK 1) (controllerCK 1 1) controllerUpsilonK 1 :=
    rBar_pos hDK hCK zero_lt_one
  have hr0 : r0 ∈ Set.Ioo 0 (rBar (controllerDK 1) (controllerCK 1 1) controllerUpsilonK 1) :=
    ⟨half_pos hrBar_pos, half_lt_self hrBar_pos⟩
  have hr0_star := mem_Ioo_rStar_of_mem_Ioo_rBar hr0
  obtain ⟨N, hN, hresid⟩ := exists_N_epsN_lt_rhoW hDK hCK hr0_star
  have hrhoU0_pos := rhoU0_pos hDK hCK hr0_star
  have hc_pos : 0 < rhoU0 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 / 2 :=
    half_pos hrhoU0_pos
  have hu0 : MemLinf01 u0 := memLinf01_const _
  have hlinf : linfNorm u0 =
      rhoU0 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 / 2 := by
    dsimp only [u0]
    rw [linfNorm_const, abs_of_pos hc_pos]
  have hu0_pos : 0 < linfNorm u0 := hlinf ▸ hc_pos
  have hu0_lt : linfNorm u0 < rhoU0 (controllerDK 1) (controllerCK 1 1) controllerUpsilonK r0 :=
    hlinf ▸ half_lt_self hrhoU0_pos
  obtain ⟨u, hsol, _, hinit, hbd, hprac, hattr, hasymp⟩ :=
    main_sup_stability hf hN hr0 hresid hu0 hu0_lt
  have hu_nontriv : u 0 0 ≠ 0 := by
    rw [hinit 0 ⟨le_rfl, zero_le_one⟩]
    exact hc_pos.ne'
  exact ⟨N, hN, hr0, hresid, hu0, hu0_pos, hu0_lt, u, hsol, hu_nontriv, hbd, hprac, hattr, hasymp⟩

end Papers.arxiv_2607_04361
