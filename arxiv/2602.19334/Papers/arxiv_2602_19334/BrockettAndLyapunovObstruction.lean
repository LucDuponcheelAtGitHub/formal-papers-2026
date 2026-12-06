module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   Sebastian Eisner, "Implementation of Time-Varying Controllers for a Nonholonomic Mobile
   Robot: Experimental Studies", arXiv:2602.19334, https://arxiv.org/abs/2602.19334, DOI:
   https://doi.org/10.1007/978-3-032-32210-4_16. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19334.GradientIndex

import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Dynamics.Flow

/-!
# Brockett's Necessary Condition and Non-Existence of Control-Lyapunov Functions

This module formalizes the topological obstruction to continuous time-invariant feedback
stabilization and smooth control-Lyapunov functions (CLFs) for the driftless unicycle
kinematic model on $\mathbb{R}^3$, building on the $C^1$ gradient index theorem in
`Papers.arxiv_2602_19334.GradientIndex`.

## Main declarations

- `Papers.arxiv_2602_19334.IsLocallyAsymptoticallyStableODE`,
  `Papers.arxiv_2602_19334.isLocallyAsymptoticallyStableODE_iff`,
  `Papers.arxiv_2602_19334.zero_mem_interior_image_of_isLocallyAsymptoticallyStableODE`,
  `Papers.arxiv_2602_19334.zero_mem_interior_range_brockettContinuous`,
  `Papers.arxiv_2602_19334.not_isLocallyAsymptoticallyStableODE_unicycle`:
  continuous-time local asymptotic stability, Brockett's necessary open-image condition
  $0 \in \mathrm{int}(v(B_r(0)))$ and $0 \in \mathrm{int}(\mathrm{range}\, f)$,
  and non-existence of any $C^1$ time-invariant stabilizing state feedback for the unicycle.
- `Papers.arxiv_2602_19334.IsC1ControlLyapunovFunctionOn`,
  `Papers.arxiv_2602_19334.isC1ControlLyapunovFunctionOn_iff`,
  `Papers.arxiv_2602_19334.not_exists_c1_controlLyapunovFunction_unicycle`,
  `Papers.arxiv_2602_19334.not_exists_c2_controlLyapunovFunction_unicycle`,
  `Papers.arxiv_2602_19334.not_exists_quadratic_controlLyapunovFunction_unicycle`,
  `Papers.arxiv_2602_19334.not_isC1ControlLyapunovFunctionOn_diagQuadratic`,
  `Papers.arxiv_2602_19334.not_isC1ControlLyapunovFunctionOn_quadraticPotential`,
  `Papers.arxiv_2602_19334.holonomic_stabilization_and_clf_witness`:
  non-existence of $C^1$, $C^2$, general quadratic, diagonal quadratic, and anisotropic
  $V_\alpha$ control-Lyapunov functions for the unicycle, together with a positive witness on
  the 3D holonomic integrator.

## Source correspondence

- `PCC_arxiv.tex` (`arXiv:2602.19334`):
  - Section 3, remarks following Eq. `\eqref{V_alpha}` (line 253): non-existence of quadratic and
    $C^1$ control-Lyapunov functions for the unicycle system `\eqref{uni}` via Brockett's
    necessary stabilizability condition.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_19334

open scoped Matrix RealInnerProductSpace NNReal

section BrockettNecessaryCondition

private lemma brouwerDegree_open_image_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → E} {r : ℝ} (hcont : ContinuousOn ψ (Metric.closedBall 0 r))
    (hfr : (0 : E) ∉ ψ '' frontier (Metric.ball 0 r))
    (hdeg : TauCeti.brouwerDegree ψ (Metric.ball 0 r) 0 ≠ 0) :
    ∃ η > 0, Metric.ball (0 : E) η ⊆ ψ '' Metric.ball 0 r ∧
      (0 : E) ∈ interior (ψ '' Metric.ball 0 r) := by
  have hcomp_fr : IsCompact (frontier (Metric.ball (0 : E) r)) :=
    Metric.isBounded_ball.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  have himg_closed : IsClosed (ψ '' frontier (Metric.ball 0 r)) :=
    (hcomp_fr.image_of_continuousOn
      (hcont.mono (frontier_subset_closure.trans Metric.closure_ball_subset_closedBall))).isClosed
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (himg_closed.compl_mem_nhds hfr)
  have hsub : Metric.ball (0 : E) η ⊆ ψ '' Metric.ball 0 r := by
    intro y hy
    let H : ℝ × E → E := fun tx ↦ ψ tx.2 - tx.1 • y
    have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ closure (Metric.ball (0 : E) r)) := by
      refine ContinuousOn.sub ?_ (continuousOn_fst.smul continuousOn_const)
      exact hcont.comp continuousOn_snd fun tx htx ↦ Metric.closure_ball_subset_closedBall htx.2
    have hH_fr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier (Metric.ball (0 : E) r), H (t, x) ≠ 0 := by
      intro t ht x hx hHx
      have hψx : ψ x = t • y := sub_eq_zero.1 hHx
      have hty_norm : ‖t • y‖ < η := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        have hy_lt : ‖y‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hy
        calc t * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)
          _ = ‖y‖ := one_mul ‖y‖
          _ < η := hy_lt
      have hty_mem : t • y ∈ Metric.ball (0 : E) η := by
        simpa [Metric.mem_ball, dist_zero_right] using hty_norm
      exact hball hty_mem ⟨x, hx, hψx⟩
    have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn
      Metric.isOpen_ball Metric.isBounded_ball hH_cont hH_fr
    have hdeg_y : TauCeti.brouwerDegree (fun x ↦ ψ x - y) (Metric.ball 0 r) 0 ≠ 0 := by
      rw [show (fun x ↦ ψ x - y) = fun x ↦ H (1, x) by ext x; simp [H], ← hhom]
      simpa [H] using hdeg
    obtain ⟨x, hx, hxy⟩ := TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg_y
    exact ⟨x, hx, sub_eq_zero.1 hxy⟩
  exact ⟨η, hη, hsub,
    mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hη) hsub)⟩

/-- A vector field `v : E → E` is **locally asymptotically stable** at the origin on an open set
`Ω ⊆ E` if `0 ∈ Ω`, `v 0 = 0`, the origin is Lyapunov stable in forward time within `Ω`, and
every sufficiently small initial state admits a forward trajectory in `Ω` converging to `0` as
`t → +∞`. -/
def IsLocallyAsymptoticallyStableODE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (Ω : Set E) : Prop :=
  IsOpen Ω ∧ (0 : E) ∈ Ω ∧ v 0 = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀‖ < δ →
      ∃ x : ℝ → E, x 0 = x₀ ∧
        (∀ t ≥ 0, x t ∈ Ω ∧ HasDerivWithinAt x (v (x t)) (Set.Ici 0) t ∧ ‖x t‖ < ε) ∧
        Filter.Tendsto x Filter.atTop (nhds 0))

/-- Logical characterization of `IsLocallyAsymptoticallyStableODE`. -/
@[simp]
lemma isLocallyAsymptoticallyStableODE_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (Ω : Set E) :
    IsLocallyAsymptoticallyStableODE v Ω ↔
      IsOpen Ω ∧ (0 : E) ∈ Ω ∧ v 0 = 0 ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x₀ : E, ‖x₀‖ < δ →
          ∃ x : ℝ → E, x 0 = x₀ ∧
            (∀ t ≥ 0, x t ∈ Ω ∧ HasDerivWithinAt x (v (x t)) (Set.Ici 0) t ∧ ‖x t‖ < ε) ∧
            Filter.Tendsto x Filter.atTop (nhds 0)) :=
  Iff.rfl

private lemma flow_eq_of_ball_trajectory
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v w : E → E} {K : ℝ≥0} (hw : LipschitzWith K w) {R : ℝ}
    (hvw : Set.EqOn v w (Metric.closedBall 0 R))
    {x : ℝ → E} (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (v (x t)) (Set.Ici 0) t)
    (hx_ball : ∀ t ≥ 0, ‖x t‖ < R) {t : ℝ} (ht : 0 ≤ t) :
    x t = TauCeti.flowOfLipschitz w hw t (x 0) := by
  let φ := TauCeti.flowOfLipschitz w hw
  have hx_cont : ContinuousOn x (Set.Icc 0 t) :=
    fun s hs ↦ ((hx_deriv s hs.1).continuousWithinAt).mono (fun _ h ↦ h.1)
  have hx_deriv' : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt x (w (x s)) (Set.Ici s) s := by
    intro s hs
    have hws : v (x s) = w (x s) := hvw (by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hx_ball s hs.1).le)
    rw [← hws]
    exact (hx_deriv s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
  have hφ_cont : ContinuousOn (fun s ↦ φ s (x 0)) (Set.Icc 0 t) :=
    (continuous_flow_const_point hw (x 0)).continuousOn
  have hφ_deriv : ∀ s ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun s ↦ φ s (x 0)) (w (φ s (x 0))) (Set.Ici s) s :=
    fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hw (x 0) s).hasDerivWithinAt
  have hdist := dist_le_of_trajectories_ODE (δ := 0) (fun _ ↦ hw) hx_cont hx_deriv'
    hφ_cont hφ_deriv (by simp [φ]) t ⟨ht, le_rfl⟩
  rw [zero_mul, dist_le_zero] at hdist
  exact hdist

private lemma exists_contraction_time_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {Ω : Set E} {v w : E → E} {K : ℝ≥0} (hw_lip : LipschitzWith K w)
    {R : ℝ} (hw_eq : Set.EqOn w v (Metric.closedBall 0 (R / 2)))
    {r δ₁ : ℝ} (hr_pos : 0 < r) (hR_pos : 0 < R) (hδ₁_pos : 0 < δ₁)
    (hφ_tendsto : ∀ x₀ ∈ Metric.closedBall (0 : E) r,
      Filter.Tendsto (fun t ↦ TauCeti.flowOfLipschitz w hw_lip t x₀) Filter.atTop (nhds 0))
    (hδ₁ : ∀ x₀ : E, ‖x₀‖ < δ₁ →
      ∃ x : ℝ → E, x 0 = x₀ ∧
        (∀ t ≥ 0, x t ∈ Ω ∧ HasDerivWithinAt x (v (x t)) (Set.Ici 0) t ∧
          ‖x t‖ < min (R / 2) (r / 2)) ∧
        Filter.Tendsto x Filter.atTop (nhds 0)) :
    ∃ T : ℝ, 0 < T ∧
      ∀ x₀ ∈ Metric.closedBall (0 : E) r, ‖TauCeti.flowOfLipschitz w hw_lip T x₀‖ < r / 2 := by
  let φ := TauCeti.flowOfLipschitz w hw_lip
  let η : ℝ := min (r / 4) (min (R / 2) δ₁)
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (half_pos hR_pos) hδ₁_pos)
  have hcover : ∀ y ∈ Metric.closedBall (0 : E) r, ∃ Ty : ℝ, 0 < Ty ∧ ‖φ Ty y‖ < η := by
    intro y hy
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      ((hφ_tendsto y hy).norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hη_pos)))
    exact ⟨max 1 T₀, by positivity, hT₀ (max 1 T₀) (le_max_right 1 T₀)⟩
  choose Ty _ hTy_lt using fun y : Metric.closedBall (0 : E) r ↦ hcover y.1 y.2
  have hopen_cov : ∀ y : Metric.closedBall (0 : E) r,
      IsOpen {x : E | ‖φ (Ty y) x‖ < η} := fun y ↦
    isOpen_lt (continuous_norm.comp (continuous_flow_const_time hw_lip (Ty y))) continuous_const
  obtain ⟨s_fin, hs_cov⟩ := (isCompact_closedBall (0 : E) r).elim_finite_subcover
    (fun y : Metric.closedBall (0 : E) r ↦ {x : E | ‖φ (Ty y) x‖ < η})
    hopen_cov fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hTy_lt ⟨x, hx⟩⟩
  have hs_ne : s_fin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0_mem : (0 : E) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr_pos.le
    have := hs_cov h0_mem
    simp [hemp] at this
  refine ⟨max 1 (s_fin.sup' hs_ne Ty), by positivity, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨y, hy_s, hy_x₀⟩ := Set.mem_iUnion₂.mp (hs_cov hx₀)
  have hTy_le : Ty y ≤ max 1 (s_fin.sup' hs_ne Ty) :=
    (Finset.le_sup' Ty hy_s).trans (le_max_right _ _)
  have hnorm_z : ‖φ (Ty y) x₀‖ < min (R / 2) δ₁ :=
    hy_x₀.trans_le (min_le_right _ _)
  obtain ⟨z_traj, hz0, hz_props, _⟩ := hδ₁ (φ (Ty y) x₀)
    (hnorm_z.trans_le (min_le_right _ _))
  have hsplit : φ (max 1 (s_fin.sup' hs_ne Ty)) x₀ =
      φ (max 1 (s_fin.sup' hs_ne Ty) - Ty y) (φ (Ty y) x₀) := by
    rw [← Flow.map_add, sub_add_cancel]
  rw [hsplit, ← hz0, ← flow_eq_of_ball_trajectory hw_lip hw_eq.symm
    (fun s hs ↦ (hz_props s hs).2.1)
    (fun s hs ↦ (hz_props s hs).2.2.trans_le (min_le_left _ _))
    (sub_nonneg.mpr hTy_le)]
  exact (hz_props (max 1 (s_fin.sup' hs_ne Ty) - Ty y)
    (sub_nonneg.mpr hTy_le)).2.2.trans_le (min_le_right _ _)

/-- **Continuous-time Brockett open-image condition**: if a $C^1$ vector field
$v : \mathbb{R}^n \to \mathbb{R}^n$ is locally asymptotically stable at $0$ on an open set
$\Omega$, then $0 \in \mathrm{int}(v(B_r(0)))$ for all sufficiently small $r > 0$. -/
theorem zero_mem_interior_image_of_isLocallyAsymptoticallyStableODE
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv : ContDiffOn ℝ 1 v Ω) (hstab : IsLocallyAsymptoticallyStableODE v Ω) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ →
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (v '' Metric.ball 0 r) := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [isLocallyAsymptoticallyStableODE_iff] at hstab
  rcases hstab with ⟨hΩ, h0Ω, -, hlyap⟩
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ 0 h0Ω
  have hR_cb : Metric.closedBall (0 : E) (R / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
  obtain ⟨K, w, hw_lip, hw_eq⟩ := exists_lipschitzExtension_closedBall hΩ hv (half_pos hR_pos) hR_cb
  let φ := TauCeti.flowOfLipschitz w hw_lip
  obtain ⟨δ, hδ_pos, hδ⟩ := hlyap (R / 2) (half_pos hR_pos)
  refine ⟨min (R / 2) δ, lt_min (half_pos hR_pos) hδ_pos, fun r hr_pos hr_lt ↦ ?_⟩
  have hr_R : r < R / 2 := hr_lt.trans_le (min_le_left _ _)
  have hr_δ : r < δ := hr_lt.trans_le (min_le_right _ _)
  have hφ_tendsto : ∀ x₀ ∈ Metric.closedBall (0 : E) r,
      Filter.Tendsto (fun t ↦ φ t x₀) Filter.atTop (nhds 0) := by
    intro x₀ hx₀
    rw [Metric.mem_closedBall, dist_zero_right] at hx₀
    obtain ⟨x, hx0, hx_traj, hx_lim⟩ := hδ x₀ (hx₀.trans_lt hr_δ)
    have heq : (fun t ↦ φ t x₀) =ᶠ[Filter.atTop] x := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      rw [flow_eq_of_ball_trajectory hw_lip hw_eq.symm
        (fun s hs ↦ (hx_traj s hs).2.1) (fun s hs ↦ (hx_traj s hs).2.2) ht, hx0]
    exact hx_lim.congr' heq.symm
  have hv_fr : (0 : E) ∉ v '' frontier (Metric.ball 0 r) := by
    rintro ⟨x₀, hx₀_fr, hvx₀⟩
    rw [Metric.isOpen_ball.frontier_eq, closure_ball 0 hr_pos.ne'] at hx₀_fr
    have hx₀_norm : ‖x₀‖ = r := le_antisymm
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_fr.1)
      (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx₀_fr.2))
    have hwx₀ : w x₀ = 0 := by
      rw [hw_eq (Metric.closedBall_subset_closedBall hr_R.le hx₀_fr.1), hvx₀]
    have hconst : ∀ t : ℝ, φ t x₀ = x₀ :=
      (TauCeti.forall_flowOfLipschitz_eq_self_iff hw_lip x₀).mpr hwx₀
    have hlim := (hφ_tendsto x₀ hx₀_fr.1).norm
    simp only [hconst, hx₀_norm, norm_zero] at hlim
    have hr0 : r = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := r)) hlim
    exact hr_pos.ne' hr0
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hlyap (min (R / 2) (r / 2))
    (lt_min (half_pos hR_pos) (half_pos hr_pos))
  obtain ⟨T, hT_pos, hφT_small⟩ := exists_contraction_time_closedBall
    hw_lip hw_eq hr_pos hR_pos hδ₁_pos hφ_tendsto hδ₁
  let H : ℝ × E → E := fun sx ↦ ∫ θ in (0 : ℝ)..1, w (φ (sx.1 * T * θ) sx.2)
  have hH_fr : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ frontier (Metric.ball (0 : E) r), H (s, x) ≠ 0 := by
    intro s hs x hx
    rw [Metric.isOpen_ball.frontier_eq, closure_ball 0 hr_pos.ne'] at hx
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · dsimp only [H]
      rw [flowIntegralHomotopy_zero hw_lip T x,
        hw_eq (Metric.closedBall_subset_closedBall hr_R.le hx.1)]
      intro hvx
      exact hv_fr ⟨x, by rwa [Metric.isOpen_ball.frontier_eq, closure_ball 0 hr_pos.ne'], hvx⟩
    · dsimp only [H]
      rw [flowIntegralHomotopy_pos hw_lip hs_pos hT_pos x, ne_eq, smul_eq_zero, sub_eq_zero]
      rintro (hinv | hfix)
      · exact inv_ne_zero (mul_pos hs_pos hT_pos).ne' hinv
      · have hiter : ∀ k : ℕ, φ ((k : ℝ) * (s * T)) x = x := by
          intro k
          induction k with
          | zero => rw [Nat.cast_zero, zero_mul, Flow.map_zero_apply]
          | succ k ih =>
            push_cast
            rw [add_mul, one_mul, Flow.map_add, hfix, ih]
        have hlim := (hφ_tendsto x hx.1).comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos hs_pos hT_pos))
        have hconst_fn : ((fun t ↦ φ t x) ∘ fun k : ℕ ↦ (k : ℝ) * (s * T)) = fun _ ↦ x :=
          funext hiter
        rw [hconst_fn] at hlim
        have hx0 : x = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
        subst hx0
        exact hx.2 (Metric.mem_ball_self hr_pos)
  have hdeg_v_flow :
      TauCeti.brouwerDegree v (Metric.ball 0 r) 0 =
        TauCeti.brouwerDegree (fun x ↦ φ T x - x) (Metric.ball 0 r) 0 := by
    have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn Metric.isOpen_ball Metric.isBounded_ball
      (continuousOn_flowIntegralHomotopy hw_lip T (closure (Metric.ball 0 r))) hH_fr
    have h0_eq : Set.EqOn (fun x ↦ H (0, x)) v (Metric.ball 0 r) := by
      intro x hx
      dsimp only [H]
      rw [flowIntegralHomotopy_zero hw_lip T x,
        hw_eq (Metric.closedBall_subset_closedBall hr_R.le (Metric.ball_subset_closedBall hx))]
    have h1_eq : Set.EqOn (fun x ↦ H (1, x)) (fun x ↦ T⁻¹ • (φ T x - x)) (Metric.ball 0 r) := by
      intro x _
      dsimp only [H]
      rw [flowIntegralHomotopy_pos hw_lip zero_lt_one hT_pos x, one_mul]
    have hhom' : TauCeti.brouwerDegree v (Metric.ball 0 r) 0 =
        TauCeti.brouwerDegree (fun x ↦ T⁻¹ • (φ T x - x)) (Metric.ball 0 r) 0 := by
      rw [← TauCeti.brouwerDegree_congr_on h0_eq, ← TauCeti.brouwerDegree_congr_on h1_eq]
      exact hhom
    rw [hhom']
    refine TauCeti.brouwerDegree_eq_of_segment_ne Metric.isOpen_ball Metric.isBounded_ball
      (ContinuousOn.smul (f := fun _ : E ↦ T⁻¹) (g := fun x : E ↦ φ T x - x)
        continuousOn_const ((continuous_flow_const_time hw_lip T).continuousOn.sub continuousOn_id))
      ((continuous_flow_const_time hw_lip T).continuousOn.sub continuousOn_id)
      fun t ht x hx heq ↦ ?_
    have hcomb : (1 - t) • (T⁻¹ • (φ T x - x)) + t • (φ T x - x) =
        ((1 - t) * T⁻¹ + t) • (φ T x - x) := by module
    rw [hcomb, smul_eq_zero, sub_eq_zero] at heq
    rcases heq with hcoeff | hfix
    · have hpos : 0 < (1 - t) * T⁻¹ + t := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [inv_pos.mpr hT_pos]
        · linarith [mul_nonneg (sub_nonneg.mpr ht.2) (inv_nonneg.mpr hT_pos.le)]
      exact hpos.ne' hcoeff
    · rw [Metric.isOpen_ball.frontier_eq, closure_ball 0 hr_pos.ne'] at hx
      have hlt := hφT_small x hx.1
      rw [hfix] at hlt
      have hx_norm : r ≤ ‖x‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)
      linarith [half_lt_self hr_pos]
  have hdeg_flow_neg :
      TauCeti.brouwerDegree (fun x : E ↦ φ T x - x) (Metric.ball 0 r) 0 =
        TauCeti.brouwerDegree (fun x : E ↦ -x) (Metric.ball 0 r) 0 := by
    refine (TauCeti.brouwerDegree_eq_of_norm_sub_lt Metric.isOpen_ball Metric.isBounded_ball
      (continuous_neg (G := E)).continuousOn
      ((continuous_flow_const_time hw_lip T).continuousOn.sub continuousOn_id)
      fun x hx ↦ ?_).symm
    rw [Metric.isOpen_ball.frontier_eq, closure_ball 0 hr_pos.ne'] at hx
    have hx_norm : ‖x‖ = r := le_antisymm
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1)
      (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx.2))
    have hdiff : (φ T x - x) - (-x) = φ T x := by
      abel
    change ‖φ T x - x - -x‖ < ‖-x - 0‖
    rw [hdiff, sub_zero, norm_neg, hx_norm]
    exact (hφT_small x hx.1).trans (half_lt_self hr_pos)
  have hdeg_neg_ne : TauCeti.brouwerDegree (fun x : E ↦ -x) (Metric.ball 0 r) 0 ≠ 0 := by
    let e : E ≃ₗ[ℝ] E := LinearEquiv.neg ℝ
    have hdet : (-ContinuousLinearMap.id ℝ E).det ≠ 0 := by
      have he : ((-ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = (e : E →ₗ[ℝ] E) := by
        ext x; simp [e]
      rw [ContinuousLinearMap.det, he, ← LinearEquiv.coe_det]
      exact Units.ne_zero e.det
    rw [TauCeti.brouwerDegree_eq_sign_det_of_unique Metric.isOpen_ball Metric.isBounded_ball
      (continuous_neg (G := E)).continuousOn (Metric.mem_ball_self hr_pos) neg_zero
      (fun x _ hx ↦ neg_eq_zero.mp hx) (hasFDerivAt_id (0 : E)).neg hdet]
    rcases lt_trichotomy (-ContinuousLinearMap.id ℝ E).det 0 with hneg | hzero | hpos
    · simp [sign_neg hneg]
    · exact absurd hzero hdet
    · simp [sign_pos hpos]
  have hdeg_v_ne : TauCeti.brouwerDegree v (Metric.ball 0 r) 0 ≠ 0 := by
    rwa [hdeg_v_flow, hdeg_flow_neg]
  obtain ⟨-, -, -, h0⟩ := brouwerDegree_open_image_zero
    (hv.continuousOn.mono ((Metric.closedBall_subset_closedBall (x :=
      (0 : E)) hr_R.le).trans hR_cb))
    hv_fr hdeg_v_ne
  exact h0

/-- **Continuous-time Brockett necessary condition**: if a $C^1$ feedback law $u(x)$ locally
asymptotically stabilizes the origin for $\dot{x} = f(x, u(x))$ on an open neighborhood $\Omega$
of $0$, then $0 \in \mathrm{int}(\mathrm{range}\, f)$. -/
theorem zero_mem_interior_range_brockettContinuous
    {n p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    (hfu : ContDiffOn ℝ 1 (fun x ↦ f (x, u x)) Ω)
    (hstab : IsLocallyAsymptoticallyStableODE (fun x ↦ f (x, u x)) Ω) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (Set.range f) := by
  obtain ⟨r₀, hr₀, hr⟩ := zero_mem_interior_image_of_isLocallyAsymptoticallyStableODE hfu hstab
  refine interior_mono (fun y hy ↦ ?_) (hr (r₀ / 2) (half_pos hr₀) (half_lt_self hr₀))
  rcases hy with ⟨x, _, rfl⟩
  exact ⟨(x, u x), rfl⟩

/-- **Topological obstruction to continuous time-invariant unicycle stabilization**: no $C^1$
time-invariant state-feedback law $u(x)$ locally asymptotically stabilizes the origin for the
driftless unicycle kinematic system on any open neighborhood $\Omega$ of $0$. -/
theorem not_isLocallyAsymptoticallyStableODE_unicycle
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 1 u Ω) :
    ¬ IsLocallyAsymptoticallyStableODE (fun x ↦ unicycleRHS x (u x)) Ω := by
  intro hstab
  have hf₁_eq : f₁ = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![Real.cos (x 2), Real.sin (x 2), 0] := by
    ext x i; simp [f₁_apply]
  have hf₂_eq : f₂ = fun _ : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![0, 0, 1] := by
    ext x i; simp [f₂_apply]
  have hf₁_cd : ContDiff ℝ 1 f₁ := by
    rw [hf₁_eq]
    refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap.contDiff.comp ?_
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    · exact contDiff_const
  have hf₂_cd : ContDiff ℝ 1 f₂ := by
    rw [hf₂_eq]
    exact contDiff_const
  have hcl_cd : ContDiffOn ℝ 1 (fun x ↦ unicycleRHS x (u x)) Ω := by
    have heq : (fun x ↦ unicycleRHS x (u x)) =
        fun x ↦ (u x 0) • f₁ x + (u x 1) • f₂ x := by
      ext x i; simp [unicycleRHS_apply]
    rw [heq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hu).smul
      hf₁_cd.contDiffOn).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hu).smul
        hf₂_cd.contDiffOn)
  obtain ⟨r₀, hr₀, hr⟩ :=
    zero_mem_interior_image_of_isLocallyAsymptoticallyStableODE hcl_cd hstab
  let r : ℝ := min (r₀ / 2) (Real.pi / 4)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (by positivity)
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 (hr r hr_pos hr_lt)
  let y : EuclideanSpace ℝ (Fin 3) := (η / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hy_mem : y ∈ interior ((fun x ↦ unicycleRHS x (u x)) '' Metric.ball 0 r) := by
    refine hη_ball ?_
    simp [y, Metric.mem_ball, norm_smul, Real.norm_of_nonneg (half_pos hη_pos).le,
      half_lt_self hη_pos]
  obtain ⟨x, hx_ball, hxy⟩ := interior_subset hy_mem
  have hx2_lt : |x 2| < Real.pi / 2 := by
    have hcomp : |x 2| ≤ ‖x‖ := PiLp.norm_apply_le x 2
    rw [Metric.mem_ball, dist_zero_right] at hx_ball
    exact hcomp.trans_lt (hx_ball.trans_le ((min_le_right _ _).trans (by linarith [Real.pi_pos])))
  have hcos_pos : 0 < Real.cos (x 2) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx2_lt)
  have hy0 : u x 0 * Real.cos (x 2) = 0 := by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hxy
    simpa [y, unicycleRHS_apply, f₁_apply, EuclideanSpace.single] using h0
  have hu0 : u x 0 = 0 := (mul_eq_zero.mp hy0).resolve_right hcos_pos.ne'
  have hy1 : u x 0 * Real.sin (x 2) = η / 2 := by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hxy
    simpa [y, unicycleRHS_apply, f₁_apply, EuclideanSpace.single] using h1
  rw [hu0, zero_mul] at hy1
  linarith [half_pos hη_pos]

end BrockettNecessaryCondition

section ControlLyapunovObstruction

/-- A function $V : \mathbb{R}^3 \to \mathbb{R}$ is a **$C^1$ control-Lyapunov function** for
the unicycle system on an open neighborhood $\Omega$ of $0$ if $0 \in \Omega$, $V$ is $C^1$ on
$\Omega$, $V$ is positive definite on $\Omega$ ($V(0) = 0$ and $V(x) > 0$ for
$x \in \Omega \setminus \{0\}$), and at every $x \in \Omega \setminus \{0\}$ there exists
$u \in \mathbb{R}^2$ such that $\langle \nabla V(x), u_1 f_1(x) + u_2 f_2(x) \rangle < 0$. -/
def IsC1ControlLyapunovFunctionOn
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsOpen Ω ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω ∧ ContDiffOn ℝ 1 V Ω ∧ V 0 = 0 ∧
    (∀ x ∈ Ω, x ≠ 0 → 0 < V x) ∧
    (∀ x ∈ Ω, x ≠ 0 → ∃ u : EuclideanSpace ℝ (Fin 2), ⟪gradient V x, unicycleRHS x u⟫ < 0)

/-- Logical characterization of `IsC1ControlLyapunovFunctionOn`. -/
@[simp]
lemma isC1ControlLyapunovFunctionOn_iff
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    IsC1ControlLyapunovFunctionOn V Ω ↔
      IsOpen Ω ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω ∧ ContDiffOn ℝ 1 V Ω ∧ V 0 = 0 ∧
        (∀ x ∈ Ω, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ Ω, x ≠ 0 → ∃ u : EuclideanSpace ℝ (Fin 2), ⟪gradient V x, unicycleRHS x u⟫ < 0) :=
  Iff.rfl

/-- **Non-existence of $C^1$ control-Lyapunov functions for the unicycle** (Coron–Rosier /
Ryan): there exists no open neighborhood $\Omega$ of $0$ in $\mathbb{R}^3$ and no $C^1$
control-Lyapunov function $V : \mathbb{R}^3 \to \mathbb{R}$ on $\Omega$ for the unicycle
kinematic model. -/
theorem not_exists_c1_controlLyapunovFunction_unicycle :
    ¬ ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (V : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsC1ControlLyapunovFunctionOn V Ω := by
  rintro ⟨Ω, V, hΩ, h0Ω, hV_cd, hV0, hVpos, hclf⟩
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hΩ 0 h0Ω
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hr_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub
  have hgrad_ne : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r, x ≠ 0 →
      gradient V x ≠ 0 := by
    intro x hx hx0 h0
    obtain ⟨u, hu⟩ := hclf x (hr_sub hx) hx0
    rw [h0, inner_zero_left] at hu
    exact lt_irrefl 0 hu
  have hdeg_one :
      TauCeti.brouwerDegree (gradient V) (Metric.ball 0 r) 0 = 1 :=
    brouwerDegree_gradient_eq_one_of_contDiffOn_one_of_strictLocalMin
      hΩ hV_cd hr_pos hr_sub hV0 hVpos hgrad_ne
  have hpair_ne : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r,
      gradient V x 0 * Real.cos (x 2) + gradient V x 1 * Real.sin (x 2) ≠ 0 ∨
        gradient V x 2 ≠ 0 := by
    intro x hx
    have hx_cb : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r :=
      Metric.sphere_subset_closedBall hx
    have hx_ne : x ≠ 0 := by
      intro h0; subst h0; simp at hx; linarith
    obtain ⟨u, hu⟩ := hclf x (hr_sub hx_cb) hx_ne
    have hinner : ⟪gradient V x, unicycleRHS x u⟫ =
        u 0 * (gradient V x 0 * Real.cos (x 2) + gradient V x 1 * Real.sin (x 2)) +
          u 1 * gradient V x 2 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, unicycleRHS_apply, f₁_apply, f₂_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        Nat.succ_eq_add_one, Nat.reduceAdd, Function.comp_apply, Fin.succ_zero_eq_one]
      ring
    rw [hinner] at hu
    by_contra! hboth
    rcases hboth with ⟨h1, h2⟩
    rw [h1, h2] at hu
    linarith
  have hgrad_cont :
      ContinuousOn (gradient V) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp_continuousOn
      ((hV_cd.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hr_sub)
  let H₁ : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun tx ↦
    WithLp.toLp 2
      ![gradient V tx.2 0 * Real.cos (tx.1 * tx.2 2) +
          gradient V tx.2 1 * Real.sin (tx.1 * tx.2 2),
        -gradient V tx.2 0 * Real.sin (tx.1 * tx.2 2) +
          gradient V tx.2 1 * Real.cos (tx.1 * tx.2 2),
        gradient V tx.2 2]
  have hH₁_cont : ContinuousOn H₁
      (Set.Icc (0 : ℝ) 1 ×ˢ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)) := by
    rw [closure_ball 0 hr_pos.ne']
    have hg0 : ContinuousOn (fun tx : ℝ × EuclideanSpace ℝ (Fin 3) ↦ gradient V tx.2 0)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 r) :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn
        (hgrad_cont.comp continuousOn_snd fun _ h ↦ h.2)
    have hg1 : ContinuousOn (fun tx : ℝ × EuclideanSpace ℝ (Fin 3) ↦ gradient V tx.2 1)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 r) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn
        (hgrad_cont.comp continuousOn_snd fun _ h ↦ h.2)
    have hg2 : ContinuousOn (fun tx : ℝ × EuclideanSpace ℝ (Fin 3) ↦ gradient V tx.2 2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 r) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
        (hgrad_cont.comp continuousOn_snd fun _ h ↦ h.2)
    have hang : Continuous (fun tx : ℝ × EuclideanSpace ℝ (Fin 3) ↦ tx.1 * tx.2 2) :=
      continuous_fst.mul ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_snd)
    have hcos : ContinuousOn (fun tx : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.cos (tx.1 * tx.2 2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 r) :=
      (Real.continuous_cos.comp hang).continuousOn
    have hsin : ContinuousOn (fun tx : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.sin (tx.1 * tx.2 2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 r) :=
      (Real.continuous_sin.comp hang).continuousOn
    let eLp := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap
    refine eLp.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]
    intro i; fin_cases i
    · exact (hg0.mul hcos).add (hg1.mul hsin)
    · exact (hg0.neg.mul hsin).add (hg1.mul hcos)
    · exact hg2
  have hH₁_fr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r), H₁ (t, x) ≠ 0 := by
    intro t _ x hx hH
    rw [Metric.isOpen_ball.frontier_eq, closure_ball 0 hr_pos.ne'] at hx
    have hx_ne : x ≠ 0 := by
      intro h0; subst h0
      exact hx.2 (Metric.mem_ball_self hr_pos)
    have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hH
    have hc1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hH
    have hc2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hH
    simp only [H₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd,
      Function.comp_apply, Fin.succ_zero_eq_one, PiLp.zero_apply] at hc0 hc1 hc2
    have hsq : gradient V x 0 ^ 2 + gradient V x 1 ^ 2 = 0 := by
      have hid : (gradient V x 0 * Real.cos (t * x 2) + gradient V x 1 * Real.sin (t * x 2)) ^ 2 +
          (-gradient V x 0 * Real.sin (t * x 2) + gradient V x 1 * Real.cos (t * x 2)) ^ 2 =
          (gradient V x 0 ^ 2 + gradient V x 1 ^ 2) *
            (Real.sin (t * x 2) ^ 2 + Real.cos (t * x 2) ^ 2) := by ring
      rw [Real.sin_sq_add_cos_sq, mul_one, hc0, hc1] at hid
      linarith
    have hg0 : gradient V x 0 = 0 :=
      by nlinarith [sq_nonneg (gradient V x 0), sq_nonneg (gradient V x 1)]
    have hg1 : gradient V x 1 = 0 :=
      by nlinarith [sq_nonneg (gradient V x 0), sq_nonneg (gradient V x 1)]
    apply hgrad_ne x hx.1 hx_ne
    ext i; fin_cases i <;> simp [hg0, hg1, hc2]
  have hdeg_rot :
      TauCeti.brouwerDegree (gradient V) (Metric.ball 0 r) 0 =
        TauCeti.brouwerDegree (fun x ↦ H₁ (1, x)) (Metric.ball 0 r) 0 := by
    have hhom := TauCeti.brouwerDegree_eq_of_homotopyOn
      Metric.isOpen_ball Metric.isBounded_ball hH₁_cont hH₁_fr
    rw [TauCeti.brouwerDegree_congr_on (f := fun x ↦ H₁ (0, x)) (g := gradient V)
      (fun x _ ↦ by ext i; fin_cases i <;> simp [H₁])] at hhom
    exact hhom
  let g₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    WithLp.toLp 2
      ![gradient V x 0 * Real.cos (x 2) + gradient V x 1 * Real.sin (x 2), 0, gradient V x 2]
  have hg₀_cont : ContinuousOn g₀ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r) := by
    have hg0 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ gradient V x 0)
        (Metric.closedBall 0 r) :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous.comp_continuousOn hgrad_cont
    have hg1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ gradient V x 1)
        (Metric.closedBall 0 r) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous.comp_continuousOn hgrad_cont
    have hg2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ gradient V x 2)
        (Metric.closedBall 0 r) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn hgrad_cont
    have hcos : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.cos (x 2))
        (Metric.closedBall 0 r) :=
      (Real.continuous_cos.comp (EuclideanSpace.proj (2 : Fin 3)).continuous).continuousOn
    have hsin : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.sin (x 2))
        (Metric.closedBall 0 r) :=
      (Real.continuous_sin.comp (EuclideanSpace.proj (2 : Fin 3)).continuous).continuousOn
    let eLp := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearMap
    refine eLp.continuous.comp_continuousOn ?_
    rw [continuousOn_pi]
    intro i; fin_cases i
    · exact (hg0.mul hcos).add (hg1.mul hsin)
    · exact continuousOn_const
    · exact hg2
  have hdeg_g₀ :
      TauCeti.brouwerDegree (fun x ↦ H₁ (1, x)) (Metric.ball 0 r) 0 =
        TauCeti.brouwerDegree g₀ (Metric.ball 0 r) 0 := by
    refine TauCeti.brouwerDegree_eq_of_segment_ne Metric.isOpen_ball Metric.isBounded_ball
      (hH₁_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, hx⟩))
      (hg₀_cont.mono Metric.closure_ball_subset_closedBall) fun t _ x hx heq ↦ ?_
    have hsp : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r :=
      Metric.frontier_ball_subset_sphere hx
    have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) heq
    have hc2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) heq
    simp only [H₁, g₀, one_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd,
      Function.comp_apply, Fin.succ_zero_eq_one, PiLp.zero_apply] at hc0 hc2
    have h0' : gradient V x 0 * Real.cos (x 2) + gradient V x 1 * Real.sin (x 2) = 0 := by
      linarith
    have h2' : gradient V x 2 = 0 := by linarith
    rcases hpair_ne x hsp with h1 | h2
    · exact h1 h0'
    · exact h2 h2'
  have hg₀_zero : TauCeti.brouwerDegree g₀ (Metric.ball 0 r) 0 = 0 := by
    by_contra hne
    have hg₀_fr : (0 : EuclideanSpace ℝ (Fin 3)) ∉ g₀ '' frontier (Metric.ball 0 r) := by
      rintro ⟨x, hx, hg₀x⟩
      have hsp : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r :=
        Metric.frontier_ball_subset_sphere hx
      have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hg₀x
      have hc2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hg₀x
      simp only [g₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Nat.succ_eq_add_one, Nat.reduceAdd,
        Function.comp_apply, Fin.succ_zero_eq_one, PiLp.zero_apply] at hc0 hc2
      rcases hpair_ne x hsp with h1 | h2
      · exact h1 hc0
      · exact h2 hc2
    obtain ⟨η, hη_pos, hη_sub, _⟩ :=
      brouwerDegree_open_image_zero hg₀_cont hg₀_fr hne
    let y : EuclideanSpace ℝ (Fin 3) := (η / 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) η := by
      simp [y, Metric.mem_ball, norm_smul, Real.norm_of_nonneg (half_pos hη_pos).le,
        half_lt_self hη_pos]
    obtain ⟨x, _, hgx⟩ := hη_sub hy_ball
    have hc1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hgx
    simp only [g₀, y, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc1
    linarith [half_pos hη_pos]
  omega

/-- **Non-existence of $C^2$ control-Lyapunov functions for the unicycle**: no $C^2$ function
$V : \mathbb{R}^3 \to \mathbb{R}$ is a control-Lyapunov function for the unicycle on any open
neighborhood $\Omega$ of $0$. -/
theorem not_exists_c2_controlLyapunovFunction_unicycle :
    ¬ ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (V : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsOpen Ω ∧ (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω ∧ ContDiffOn ℝ 2 V Ω ∧ V 0 = 0 ∧
        (∀ x ∈ Ω, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ Ω, x ≠ 0 → ∃ u : EuclideanSpace ℝ (Fin 2), ⟪gradient V x, unicycleRHS x u⟫ < 0) := by
  rintro ⟨Ω, V, hΩ, h0Ω, hV2, hV0, hVpos, hclf⟩
  exact not_exists_c1_controlLyapunovFunction_unicycle
    ⟨Ω, V, hΩ, h0Ω, hV2.of_le (by norm_num), hV0, hVpos, hclf⟩

/-- **Non-existence of quadratic control-Lyapunov functions for the unicycle**: for any
$3 \times 3$ real matrix $A$ and any open set $\Omega \subseteq \mathbb{R}^3$, the quadratic form
$V(x) = \sum_{i,j} A_{ij} x_i x_j$ is not a $C^1$ control-Lyapunov function for the unicycle
on $\Omega$. -/
theorem not_exists_quadratic_controlLyapunovFunction_unicycle
    (A : Matrix (Fin 3) (Fin 3) ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsC1ControlLyapunovFunctionOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑ i : Fin 3, ∑ j : Fin 3, A i j * x i * x j) Ω :=
  fun h ↦ not_exists_c1_controlLyapunovFunction_unicycle ⟨Ω, _, h⟩

/-- **Non-existence of diagonal quadratic control-Lyapunov functions for the unicycle**: for
any weights $c_1, c_2, c_3 \in \mathbb{R}$ (including the anisotropic potentials $V_\alpha$) and
any open set $\Omega \subseteq \mathbb{R}^3$,
$V(x) = c_1 x_1^2 + c_2 x_2^2 + c_3 x_3^2$ is not a $C^1$ control-Lyapunov function for the
unicycle on $\Omega$. -/
theorem not_isC1ControlLyapunovFunctionOn_diagQuadratic
    (c₁ c₂ c₃ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsC1ControlLyapunovFunctionOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ c₁ * x 0 ^ 2 + c₂ * x 1 ^ 2 + c₃ * x 2 ^ 2) Ω :=
  fun h ↦ not_exists_c1_controlLyapunovFunction_unicycle ⟨Ω, _, h⟩

/-- **Non-existence of the anisotropic quadratic potential $V_\alpha$ as a CLF**: for any
$\alpha \in \mathbb{R}$ and any open set $\Omega \subseteq \mathbb{R}^3$, the anisotropic
potential $V_\alpha(x) = \alpha(x_1^2 + x_3^2) + \alpha^{-1} x_2^2$ is not a $C^1$
control-Lyapunov function for the unicycle on $\Omega$. -/
theorem not_isC1ControlLyapunovFunctionOn_quadraticPotential
    (α : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsC1ControlLyapunovFunctionOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ α * (x 0 ^ 2 + x 2 ^ 2) + x 1 ^ 2 / α) Ω :=
  fun h ↦ not_exists_c1_controlLyapunovFunction_unicycle ⟨Ω, _, h⟩

/-- **Positive contrast witness on the 3D holonomic integrator**: for the unconstrained
holonomic system $\dot{x} = u$ on $\mathbb{R}^3$, the linear feedback $u(x) = -x$ renders the
closed-loop field $v(x) = -x$ globally (hence locally) asymptotically stable on `Set.univ`, and
$V(x) = \|x\|^2$ is a smooth control-Lyapunov function on `Set.univ`. -/
theorem holonomic_stabilization_and_clf_witness :
    IsLocallyAsymptoticallyStableODE (fun x : EuclideanSpace ℝ (Fin 3) ↦ -x) Set.univ ∧
      let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
      IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ContDiffOn ℝ 1 V Set.univ ∧
      V 0 = 0 ∧
      (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), x ≠ 0 → 0 < V x) ∧
      (∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), x ≠ 0 →
        ∃ u : EuclideanSpace ℝ (Fin 3), ⟪gradient V x, u⟫ < 0) := by
  refine ⟨⟨isOpen_univ, Set.mem_univ 0, neg_zero, fun ε hε ↦ ⟨ε, hε, fun x₀ hx₀ ↦ ?_⟩⟩, ?_⟩
  · refine ⟨fun t : ℝ ↦ Real.exp (-t) • x₀, by simp, fun t ht ↦ ?_, ?_⟩
    · refine ⟨Set.mem_univ _, ?_, ?_⟩
      · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • x₀) (-Real.exp (-t) • x₀) t := by
          simpa [neg_smul] using
            ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const x₀
        simpa [neg_smul] using hd.hasDerivWithinAt
      · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [norm_nonneg x₀]
    · have hlim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
      simpa using hlim.smul_const x₀
  · dsimp only
    refine ⟨isOpen_univ, Set.mem_univ 0, (contDiff_norm_sq ℝ).contDiffOn, by simp,
      fun x _ hx ↦ sq_pos_of_pos (norm_pos_iff.mpr hx), fun x _ hx ↦ ?_⟩
    have hgrad_x :
        HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hid := (hasFDerivAt_id (𝕜 := ℝ) x).inner (𝕜 := ℝ) (hasFDerivAt_id (𝕜 := ℝ) x)
      convert hid using 1
      · ext y; exact (real_inner_self_eq_norm_sq y).symm
      · ext v
        simp [InnerProductSpace.toDual_apply_apply, two_smul, real_inner_comm]
    refine ⟨-x, ?_⟩
    rw [hgrad_x.gradient, inner_neg_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]

end ControlLyapunovObstruction

end Papers.arxiv_2602_19334

end
