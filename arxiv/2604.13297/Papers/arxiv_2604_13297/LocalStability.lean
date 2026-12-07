module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh Nguyen, Nam T. Nguyen, Truong X.
   Nghiem, "Structure- and Stability-Preserving Learning of Port-Hamiltonian Systems",
   arXiv:2604.13297 (v1), https://arxiv.org/abs/2604.13297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13297.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Strict Local Minima, Class-$\mathcal{K}$ Lower Bounds, and Local Stability of PHS Equilibria

Formalization of Section III-A and Appendices A--B of `arXiv:2604.13297v1`:

1. **Definition 3**: Strict local minima of a
   Hamiltonian $H : \mathbb{R}^n \to \mathbb{R}$, class-$\mathcal{K}$ comparison functions
   $\alpha : \mathbb{R} \to \mathbb{R}$, the equivalence between strict local minimality of a
   continuous Hamiltonian and existence of a class-$\mathcal{K}$ lower bound
   $H(\mathbf{x}) - H(\mathbf{x}_{\mathrm{eq}}) \ge
   \alpha(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$,
   and the first-order necessary condition $\nabla_{\mathbf{x}} H(\mathbf{x}_{\mathrm{eq}}) = 0$.
2. **Lemma 1 and Appendix A**:
   - The repaired local uniqueness of critical points under the strict radial
     directional-derivative condition
     $\langle \nabla_{\mathbf{x}} H(\mathbf{x}), \mathbf{x} - \mathbf{x}_{\mathrm{eq}} \rangle > 0$
     used at the end of Appendix A (`unique_gradient_eq_zero_of_radial_pos`,
     `exists_unique_gradient_eq_zero_of_radial_pos`).
   - An explicit $C^1$ nonnegative counterexample on $\mathbb{R}^1$,
     $H(t) = t^4(2 + \sin(1/t))$ for $t \neq 0$ and $H(0) = 0$, proving that a $C^1$ strict local
     minimum obeying Equation (5) with $\alpha(r) = r^4$ can have stationary points accumulating at
     $\mathbf{x}_{\mathrm{eq}}$ (`oscStrictMinHamiltonian`,
     `not_forall_unique_gradient_eq_zero_of_isStrictLocalMin`).
3. **Lemma 2 and Appendix B**:
   - Sublevel set inclusion $\mathcal{S}_{H\delta} \subseteq \mathcal{S}_{\alpha\delta}$
     (`sublevelBall`, `classKBall`, `sublevelBall_subset_classKBall`).
   - Unconditional Lyapunov stability of any strict local minimum of a differentiable Hamiltonian
     along forward trajectories `IsAutonomousTrajectoryOn` on $[t_0, T]$
     (`PortHamiltonianSystem.isLyapunovStable_of_isStrictLocalMin`).
   - Asymptotic trajectory convergence along forward trajectories `IsAutonomousTrajectoryOn` on
     $[t_0, \infty)$ inside a bounded positively invariant ball under strictly positive dissipation
     rate (`PortHamiltonianSystem.tendsto_autonomousTrajectory_of_pos_dissipationRate`),
     persistence of positive definiteness $R(\mathbf{x}) \succ 0$ near $\mathbf{x}_{\mathrm{eq}}$
     (`eventually_posDef_of_continuousAt_of_posDef`), and local asymptotic stability
     (`PortHamiltonianSystem.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef`).
   - Continuity counterexample showing necessity of `ContinuousAt S.R x_eq` in Lemma 2, Part 2
     (`not_isAsymptoticallyStable_of_discontinuous_R`), critical-point isolation counterexample
     (`not_isAsymptoticallyStable_of_nonisolated_critical_point`), and a non-degenerate 2D
     quadratic witness (`isAsymptoticallyStable_quadraticPHS_witness`).

## Main declarations

- `Papers.arxiv_2604_13297.IsStrictLocalMin`,
  `Papers.arxiv_2604_13297.IsClassK`,
  `Papers.arxiv_2604_13297.isStrictLocalMin_of_classK_lowerBound`,
  `Papers.arxiv_2604_13297.exists_classK_lowerBound_of_isStrictLocalMin`,
  `Papers.arxiv_2604_13297.isStrictLocalMin_iff_exists_classK`,
  `Papers.arxiv_2604_13297.IsStrictLocalMin.gradient_eq_zero`,
  `Papers.arxiv_2604_13297.PortHamiltonianSystem.isEquilibrium_of_isStrictLocalMin`.
- `Papers.arxiv_2604_13297.unique_gradient_eq_zero_of_radial_pos`,
  `Papers.arxiv_2604_13297.exists_unique_gradient_eq_zero_of_radial_pos`,
  `Papers.arxiv_2604_13297.oscStrictMin1D`,
  `Papers.arxiv_2604_13297.oscStrictMinHamiltonian`,
  `Papers.arxiv_2604_13297.exists_ne_zero_gradient_eq_zero_in_closedBall_oscStrictMinHamiltonian`,
  `Papers.arxiv_2604_13297.not_forall_unique_gradient_eq_zero_of_isStrictLocalMin`.
- `sublevelBall`, `classKBall`, `sublevelBall_subset_classKBall`,
  `PortHamiltonianSystem.isLyapunovStable_of_isStrictLocalMin`,
  `PortHamiltonianSystem.tendsto_autonomousTrajectory_of_pos_dissipationRate`,
  `eventually_posDef_of_continuousAt_of_posDef`,
  `PortHamiltonianSystem.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef`,
  `Papers.arxiv_2604_13297.not_isAsymptoticallyStable_of_discontinuous_R`,
  `Papers.arxiv_2604_13297.not_isAsymptoticallyStable_of_nonisolated_critical_point`,
  `Papers.arxiv_2604_13297.isAsymptoticallyStable_quadraticPHS_witness`.

## Source correspondence

In `3-Data-drivenModelReduction.tex` and
`7-Appendix.tex` (`arXiv:2604.13297v1`):
- Definition 3, Equation (5) (`3-Data-drivenModelReduction.tex:11-20`):
  `IsStrictLocalMin`, `IsClassK`, `isStrictLocalMin_of_classK_lowerBound`,
  `exists_classK_lowerBound_of_isStrictLocalMin`, `isStrictLocalMin_iff_exists_classK`,
  `IsStrictLocalMin.fderiv_eq_zero`, `IsStrictLocalMin.gradient_eq_zero`,
  `PortHamiltonianSystem.isEquilibrium_of_isStrictLocalMin`.
- Lemma 1 and Appendix A (`3-Data-drivenModelReduction.tex:23-26`, `7-Appendix.tex:2-37`):
  `unique_gradient_eq_zero_of_radial_pos`, `exists_unique_gradient_eq_zero_of_radial_pos`,
  `oscStrictMin1D`, `oscStrictMinHamiltonian`,
  `exists_ne_zero_gradient_eq_zero_in_closedBall_oscStrictMinHamiltonian`,
  `not_forall_unique_gradient_eq_zero_of_isStrictLocalMin`.
- Lemma 2 and Appendix B (`3-Data-drivenModelReduction.tex:34-41`, `7-Appendix.tex:39-60`):
  `sublevelBall`, `classKBall`, `sublevelBall_subset_classKBall`,
  `PortHamiltonianSystem.isLyapunovStable_of_isStrictLocalMin`,
  `PortHamiltonianSystem.tendsto_autonomousTrajectory_of_pos_dissipationRate`,
  `eventually_posDef_of_continuousAt_of_posDef`,
  `PortHamiltonianSystem.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef`,
  `not_isAsymptoticallyStable_of_discontinuous_R`,
  `not_isAsymptoticallyStable_of_nonisolated_critical_point`,
  `isAsymptoticallyStable_quadraticPHS_witness`.
-/

public section

namespace Papers.arxiv_2604_13297

open Matrix Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace Gradient

noncomputable section

/-! ### 1. Compact Annulus Helpers -/

section AnnulusHelpers

variable {n : Type*} [Fintype n]

private def closedAnnulus (x_eq : EuclideanSpace ℝ n) (r ρ : ℝ) : Set (EuclideanSpace ℝ n) :=
  Metric.closedBall x_eq r ∩ (Metric.ball x_eq ρ)ᶜ

private theorem isCompact_closedAnnulus (x_eq : EuclideanSpace ℝ n) (r ρ : ℝ) :
    IsCompact (closedAnnulus x_eq r ρ) :=
  (isCompact_closedBall x_eq r).inter_right Metric.isOpen_ball.isClosed_compl

private theorem closedAnnulus_nonempty [Nonempty n] (x_eq : EuclideanSpace ℝ n) {r ρ : ℝ}
    (hr : 0 ≤ r) (hρr : ρ ≤ r) :
    (closedAnnulus x_eq r ρ).Nonempty := by
  classical
  let i₀ : n := Classical.arbitrary n
  let v₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₀ 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  refine ⟨x_eq + r • v₀, ?_, ?_⟩
  · simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, hv₀, abs_of_nonneg hr]
  · simp [Metric.mem_ball, dist_eq_norm, norm_smul, hv₀, abs_of_nonneg hr, hρr]

private theorem closedAnnulus_subset_closedBall_diff (x_eq : EuclideanSpace ℝ n) {r ρ : ℝ}
    (hρ : 0 < ρ) :
    closedAnnulus x_eq r ρ ⊆ Metric.closedBall x_eq r \ {x_eq} := by
  rintro y ⟨hy_ball, hy_compl⟩
  refine ⟨hy_ball, ?_⟩
  simp only [mem_singleton_iff]
  rintro rfl
  exact hy_compl (Metric.mem_ball_self hρ)

private theorem exists_pos_lowerBound_on_closedAnnulus [Nonempty n]
    {x_eq : EuclideanSpace ℝ n} {r ρ : ℝ} {f : EuclideanSpace ℝ n → ℝ}
    (hr : 0 ≤ r) (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hf_cont : ContinuousOn f (Metric.closedBall x_eq r))
    (hf_pos : ∀ y ∈ Metric.closedBall x_eq r \ {x_eq}, 0 < f y) :
    ∃ c > 0, ∀ y ∈ closedAnnulus x_eq r ρ, c ≤ f y := by
  have hK_comp : IsCompact (closedAnnulus x_eq r ρ) := isCompact_closedAnnulus x_eq r ρ
  have hK_ne : (closedAnnulus x_eq r ρ).Nonempty := closedAnnulus_nonempty x_eq hr hρr
  have hfK : ContinuousOn f (closedAnnulus x_eq r ρ) :=
    hf_cont.mono inter_subset_left
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hK_comp.exists_isMinOn hK_ne hfK
  refine ⟨f y₀, hf_pos y₀ (closedAnnulus_subset_closedBall_diff x_eq hρ hy₀_mem), ?_⟩
  intro y hy
  exact hy₀_min hy

end AnnulusHelpers

/-! ### 2. Definition 3: Strict Local Minimum and Class-$\mathcal{K}$ Characterization -/

section StrictLocalMin

variable {n : Type*} [Fintype n]

/-- Definition 3: $\mathbf{x}_{\mathrm{eq}}$ is a strict local minimum of
$H : \mathbb{R}^n \to \mathbb{R}$ if there exists $\varepsilon > 0$ such that
$H(\mathbf{x}_{\mathrm{eq}}) < H(\mathbf{x})$ for all
$\mathbf{x} \in \mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon) \setminus
\{\mathbf{x}_{\mathrm{eq}}\}$. -/
@[expose]
def IsStrictLocalMin (H : EuclideanSpace ℝ n → ℝ) (x_eq : EuclideanSpace ℝ n) : Prop :=
  ∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε \ {x_eq}, H x_eq < H x

theorem isStrictLocalMin_def (H : EuclideanSpace ℝ n → ℝ) (x_eq : EuclideanSpace ℝ n) :
    IsStrictLocalMin H x_eq ↔
      ∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε \ {x_eq}, H x_eq < H x :=
  Iff.rfl

/-- A function $\alpha : \mathbb{R} \to \mathbb{R}$ is of class $\mathcal{K}$ on $[0, \infty)$
(Khalil, *Nonlinear Systems*, Chapter 3) if $\alpha(0) = 0$, $\alpha$ is strictly increasing on
$[0, \infty)$, and $\alpha$ is continuous on $[0, \infty)$. -/
@[expose]
def IsClassK (α : ℝ → ℝ) : Prop :=
  α 0 = 0 ∧ StrictMonoOn α (Set.Ici 0) ∧ ContinuousOn α (Set.Ici 0)

theorem isClassK_def (α : ℝ → ℝ) :
    IsClassK α ↔ α 0 = 0 ∧ StrictMonoOn α (Set.Ici 0) ∧ ContinuousOn α (Set.Ici 0) :=
  Iff.rfl

theorem IsClassK.apply_zero {α : ℝ → ℝ} (h : IsClassK α) : α 0 = 0 :=
  h.1

theorem IsClassK.strictMonoOn {α : ℝ → ℝ} (h : IsClassK α) : StrictMonoOn α (Set.Ici 0) :=
  h.2.1

theorem IsClassK.continuousOn {α : ℝ → ℝ} (h : IsClassK α) : ContinuousOn α (Set.Ici 0) :=
  h.2.2

theorem IsClassK.pos_of_pos {α : ℝ → ℝ} (h : IsClassK α) {r : ℝ} (hr : 0 < r) : 0 < α r := by
  have h0 : α 0 < α r := h.strictMonoOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hr) hr
  rwa [h.apply_zero] at h0

theorem IsClassK.nonneg_of_nonneg {α : ℝ → ℝ} (h : IsClassK α) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ α r := by
  have h0 : α 0 ≤ α r := h.strictMonoOn.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr hr
  rwa [h.apply_zero] at h0

/-- The quartic comparison function $r \mapsto r^4$ is of class $\mathcal{K}$. -/
theorem isClassK_pow_four : IsClassK (fun r : ℝ ↦ r ^ 4) := by
  refine ⟨by norm_num, ?_, (continuous_pow 4).continuousOn⟩
  intro a ha b _ hab
  exact pow_lt_pow_left₀ hab ha (by decide)

/-- If $H(\mathbf{x}) - H(\mathbf{x}_{\mathrm{eq}}) \ge
\alpha(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$ on a closed ball
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon')$ for a class-$\mathcal{K}$ function $\alpha$,
then $\mathbf{x}_{\mathrm{eq}}$ is a strict local minimum of $H$. -/
theorem isStrictLocalMin_of_classK_lowerBound {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} {ε' : ℝ} (hε' : 0 < ε') {α : ℝ → ℝ} (hα : IsClassK α)
    (hbound : ∀ x ∈ Metric.closedBall x_eq ε', α ‖x - x_eq‖ ≤ H x - H x_eq) :
    IsStrictLocalMin H x_eq := by
  refine ⟨ε', hε', fun x hx ↦ ?_⟩
  have hne : x ≠ x_eq := hx.2
  have hpos : 0 < α ‖x - x_eq‖ := hα.pos_of_pos (norm_sub_pos_iff.mpr hne)
  linarith [hbound x hx.1]

/-- For a continuous Hamiltonian $H$, if $\mathbf{x}_{\mathrm{eq}}$ is a strict local minimum, then
there exist $\varepsilon' > 0$ and a class-$\mathcal{K}$ function $\alpha$ satisfying Equation (5):
$H(\mathbf{x}) - H(\mathbf{x}_{\mathrm{eq}}) \ge
\alpha(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$ for all
$\mathbf{x} \in \mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon')$. -/
theorem exists_classK_lowerBound_of_isStrictLocalMin {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} (hcont : Continuous H) (hmin : IsStrictLocalMin H x_eq) :
    ∃ ε' > 0, ∃ α : ℝ → ℝ, IsClassK α ∧
      ∀ x ∈ Metric.closedBall x_eq ε', α ‖x - x_eq‖ ≤ H x - H x_eq := by
  obtain ⟨ε, hε, hstrict⟩ := hmin
  by_cases hn : Nonempty n
  · have : Nonempty n := hn
    let g : EuclideanSpace ℝ n → ℝ := fun x ↦ H x - H x_eq
    have hg_cont : Continuous g := hcont.sub continuous_const
    let clamp : ℝ → ℝ := fun r ↦ min (max r 0) ε
    have hclamp_le : ∀ r, clamp r ≤ ε := fun r ↦ min_le_right (max r 0) ε
    have hclamp_mono : Monotone clamp :=
      fun a b hab ↦ min_le_min_right ε (max_le_max_right 0 hab)
    let ψ : ℝ → ℝ := fun r ↦ sInf (g '' closedAnnulus x_eq ε (clamp r))
    have hK_comp : ∀ r, IsCompact (g '' closedAnnulus x_eq ε (clamp r)) := fun r ↦
      (isCompact_closedAnnulus x_eq ε (clamp r)).image hg_cont
    have hK_ne : ∀ r, (g '' closedAnnulus x_eq ε (clamp r)).Nonempty := fun r ↦
      (closedAnnulus_nonempty x_eq hε.le (hclamp_le r)).image g
    have hψ_mem : ∀ r, ψ r ∈ g '' closedAnnulus x_eq ε (clamp r) := fun r ↦
      (hK_comp r).sInf_mem (hK_ne r)
    have hψ_le : ∀ r, ∀ x ∈ closedAnnulus x_eq ε (clamp r), ψ r ≤ g x := fun r x hx ↦
      csInf_le (hK_comp r).bddBelow ⟨x, hx, rfl⟩
    have hψ_pos : ∀ {r : ℝ}, 0 < r → 0 < ψ r := by
      intro r hr
      have hcr : 0 < clamp r := lt_min (lt_of_lt_of_le hr (le_max_left r 0)) hε
      rcases hψ_mem r with ⟨y, hy, hy_eq⟩
      rw [← hy_eq]
      have hy' := closedAnnulus_subset_closedBall_diff x_eq hcr hy
      exact sub_pos.mpr (hstrict y hy')
    have hψ_nonneg : ∀ r, 0 ≤ ψ r := by
      intro r
      rcases hψ_mem r with ⟨y, hy, hy_eq⟩
      rw [← hy_eq]
      by_cases hyeq : y = x_eq
      · simp [g, hyeq]
      · exact sub_nonneg.mpr (le_of_lt (hstrict y ⟨hy.1, hyeq⟩))
    have hψ_mono : Monotone ψ := by
      intro r₁ r₂ hr
      refine csInf_le_csInf (hK_comp r₁).bddBelow (hK_ne r₂) (image_mono ?_)
      rintro y ⟨hy₁, hy₂⟩
      refine ⟨hy₁, fun hy_ball ↦ hy₂ ?_⟩
      exact Metric.ball_subset_ball (hclamp_mono hr) hy_ball
    let φ : ℝ → ℝ := fun s ↦ min (ψ s) s
    have hφ_mono : Monotone φ := hψ_mono.min monotone_id
    have hφ_int : ∀ a b, IntervalIntegrable φ volume a b :=
      fun _ _ ↦ hφ_mono.intervalIntegrable
    have hφ_pos : ∀ {s : ℝ}, 0 < s → 0 < φ s := fun hs ↦ lt_min (hψ_pos hs) hs
    let α : ℝ → ℝ := fun r ↦ (1 / ε) * ∫ s in (0 : ℝ)..max r 0, φ s
    refine ⟨ε, hε, α, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [α]
    · intro r₁ hr₁ r₂ hr₂ hr
      simp only [mem_Ici] at hr₁ hr₂
      dsimp [α]
      rw [max_eq_left hr₁, max_eq_left hr₂]
      refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hε)
      rw [← sub_pos,
        ← intervalIntegral.integral_add_adjacent_intervals (hφ_int 0 r₁) (hφ_int r₁ r₂),
        add_sub_cancel_left]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on (hφ_int r₁ r₂)
        (fun s hs ↦ hφ_pos (lt_of_le_of_lt hr₁ hs.1)) hr
    · have hprim : Continuous (fun b ↦ ∫ s in (0 : ℝ)..b, φ s) :=
        intervalIntegral.continuous_primitive hφ_int 0
      exact (continuous_const.mul (hprim.comp (continuous_id.max continuous_const))).continuousOn
    · intro x hx
      set r := ‖x - x_eq‖
      have hr0 : 0 ≤ r := norm_nonneg _
      have hrε : r ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm, r] using hx
      have hcr : clamp r = r := by
        simp [clamp, max_eq_left hr0, min_eq_left hrε]
      have hx_ann : x ∈ closedAnnulus x_eq ε (clamp r) := by
        refine ⟨hx, ?_⟩
        rw [hcr]
        simp [Metric.mem_ball, dist_eq_norm, r]
      have hψx : ψ r ≤ H x - H x_eq := hψ_le r x hx_ann
      have hint_le : ∫ s in (0 : ℝ)..r, φ s ≤ ∫ s in (0 : ℝ)..r, ψ r := by
        refine intervalIntegral.integral_mono_on hr0 (hφ_int 0 r) intervalIntegrable_const ?_
        intro s hs
        exact le_trans (min_le_left (ψ s) s) (hψ_mono hs.2)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      have hα_le : α r ≤ ψ r := by
        dsimp [α]
        rw [max_eq_left hr0]
        calc
          (1 / ε) * ∫ s in (0 : ℝ)..r, φ s ≤ (1 / ε) * (r * ψ r) :=
            mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hε.le)
          _ ≤ (1 / ε) * (ε * ψ r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrε (hψ_nonneg r))
              (one_div_nonneg.mpr hε.le)
          _ = ψ r := by
            rw [← mul_assoc, one_div_mul_cancel hε.ne', one_mul]
      exact le_trans hα_le hψx
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨ε, hε, fun r ↦ r ^ 4, isClassK_pow_four, fun x _ ↦ ?_⟩
    have hx : x = x_eq := Subsingleton.elim x x_eq
    simp [hx]

/-- Equivalence in Definition 3: for a continuous
Hamiltonian $H$, $\mathbf{x}_{\mathrm{eq}}$ is a strict local minimum if and only if there exist
$\varepsilon' > 0$ and a class-$\mathcal{K}$ function $\alpha$ such that
$H(\mathbf{x}) - H(\mathbf{x}_{\mathrm{eq}}) \ge
\alpha(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2)$ on
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon')$. -/
theorem isStrictLocalMin_iff_exists_classK {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} (hcont : Continuous H) :
    IsStrictLocalMin H x_eq ↔
      ∃ ε' > 0, ∃ α : ℝ → ℝ, IsClassK α ∧
        ∀ x ∈ Metric.closedBall x_eq ε', α ‖x - x_eq‖ ≤ H x - H x_eq :=
  ⟨exists_classK_lowerBound_of_isStrictLocalMin hcont,
    fun ⟨_, hε', _, hα, hbound⟩ ↦ isStrictLocalMin_of_classK_lowerBound hε' hα hbound⟩

/-- A strict local minimum of $H$ is in particular a local minimum (`IsLocalMin`). -/
theorem IsStrictLocalMin.isLocalMin {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} (h : IsStrictLocalMin H x_eq) :
    IsLocalMin H x_eq := by
  obtain ⟨ε, hε, hstrict⟩ := h
  refine Filter.eventually_of_mem (Metric.closedBall_mem_nhds x_eq hε) fun x hx ↦ ?_
  by_cases hxe : x = x_eq
  · simp [hxe]
  · exact le_of_lt (hstrict x ⟨hx, hxe⟩)

/-- First-order necessary condition (Fermat's theorem) for a strict local minimum:
$D H(\mathbf{x}_{\mathrm{eq}}) = 0$. -/
theorem IsStrictLocalMin.fderiv_eq_zero {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} (h : IsStrictLocalMin H x_eq) :
    fderiv ℝ H x_eq = 0 :=
  h.isLocalMin.fderiv_eq_zero

/-- First-order necessary condition for a strict local minimum:
$\nabla_{\mathbf{x}} H(\mathbf{x}_{\mathrm{eq}}) = \mathbf{0}$. -/
theorem IsStrictLocalMin.gradient_eq_zero {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} (h : IsStrictLocalMin H x_eq) :
    ∇ H x_eq = 0 := by
  rw [gradient, h.fderiv_eq_zero, map_zero]

/-- Any strict local minimum $\mathbf{x}_{\mathrm{eq}}$ of the Hamiltonian $H$ of a
port-Hamiltonian system is an equilibrium point of the autonomous dynamics (Equation (4)). -/
theorem PortHamiltonianSystem.isEquilibrium_of_isStrictLocalMin {m : Type*} [Fintype m]
    (S : PortHamiltonianSystem n m) {x_eq : EuclideanSpace ℝ n}
    (h : IsStrictLocalMin S.H x_eq) :
    S.IsEquilibrium x_eq :=
  S.isEquilibrium_of_gradient_eq_zero h.gradient_eq_zero

end StrictLocalMin

/-! ### 3. Lemma 1 and Appendix A: Radial Uniqueness and $C^1$ Oscillatory Counterexample -/

section Lemma1AndCounterexample

variable {n : Type*} [Fintype n]

/-- Repaired Lemma 1 (`3-Data-drivenModelReduction.tex:23-26`, Appendix A `7-Appendix.tex:2-37`): if
$\mathbf{x}_{\mathrm{eq}}$ is a strict local minimum of $H$ and the radial directional derivative
$\langle \nabla_{\mathbf{x}} H(\mathbf{x}), \mathbf{x} - \mathbf{x}_{\mathrm{eq}} \rangle$ is
strictly positive on $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon) \setminus
\{\mathbf{x}_{\mathrm{eq}}\}$, then $\mathbf{x}_{\mathrm{eq}}$ is the unique solution of
$\nabla_{\mathbf{x}} H(\mathbf{x}) = \mathbf{0}$ in
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$. -/
theorem unique_gradient_eq_zero_of_radial_pos {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} (hmin : IsStrictLocalMin H x_eq) {ε : ℝ} (hε : 0 < ε)
    (hrad : ∀ x ∈ Metric.closedBall x_eq ε \ {x_eq}, 0 < ⟪∇ H x, x - x_eq⟫) :
    ∀ x ∈ Metric.closedBall x_eq ε, ∇ H x = 0 ↔ x = x_eq := by
  intro x hx
  constructor
  · intro hgrad
    by_contra hne
    have hpos : 0 < ⟪∇ H x, x - x_eq⟫ := hrad x ⟨hx, hne⟩
    simp [hgrad] at hpos
  · rintro rfl
    obtain ⟨ε₀, hε₀, hstrict⟩ := hmin
    have hloc : IsLocalMin H x := by
      refine Filter.eventually_of_mem (Metric.closedBall_mem_nhds x (lt_min hε₀ hε)) fun y hy ↦ ?_
      by_cases hye : y = x
      · simp [hye]
      · exact le_of_lt (hstrict y ⟨Metric.closedBall_subset_closedBall (min_le_left ε₀ ε) hy, hye⟩)
    rw [gradient, hloc.fderiv_eq_zero, map_zero]

/-- Existential form of the repaired Lemma 1 under the strict radial directional-derivative
condition of Appendix A. -/
theorem exists_unique_gradient_eq_zero_of_radial_pos {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} (hmin : IsStrictLocalMin H x_eq)
    (hrad : ∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε \ {x_eq}, 0 < ⟪∇ H x, x - x_eq⟫) :
    ∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε, ∇ H x = 0 ↔ x = x_eq := by
  obtain ⟨ε, hε, hrad'⟩ := hrad
  exact ⟨ε, hε, unique_gradient_eq_zero_of_radial_pos hmin hε hrad'⟩

/-- One-dimensional oscillatory $C^1$ function $f(t) = t^4(2 + \sin(1/t))$ for $t \neq 0$ and
$f(0) = 0$, used to show that an unguarded $C^1$ strict local minimum satisfying Equation (5) with
$\alpha(r) = r^4$ need not have an isolated critical point. -/
@[expose]
def oscStrictMin1D (t : ℝ) : ℝ :=
  if t = 0 then 0 else t ^ 4 * (2 + Real.sin (1 / t))

theorem oscStrictMin1D_def (t : ℝ) :
    oscStrictMin1D t = if t = 0 then 0 else t ^ 4 * (2 + Real.sin (1 / t)) :=
  rfl

/-- Explicit derivative of `oscStrictMin1D`: $f'(0) = 0$ and
$f'(t) = 4t^3(2 + \sin(1/t)) - t^2 \cos(1/t)$ for $t \neq 0$. -/
private def oscStrictMin1DDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0 else 4 * t ^ 3 * (2 + Real.sin (1 / t)) - t ^ 2 * Real.cos (1 / t)

/-- One-dimensional oscillatory Hamiltonian on `EuclideanSpace ℝ (Fin 1)` defined by
$H(\mathbf{x}) = \mathrm{oscStrictMin1D}(x_0)$. -/
@[expose]
def oscStrictMinHamiltonian (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  oscStrictMin1D (x 0)

theorem oscStrictMinHamiltonian_def (x : EuclideanSpace ℝ (Fin 1)) :
    oscStrictMinHamiltonian x = oscStrictMin1D (x 0) :=
  rfl

@[simp]
theorem oscStrictMinHamiltonian_zero : oscStrictMinHamiltonian 0 = 0 := by
  simp [oscStrictMinHamiltonian, oscStrictMin1D]

private theorem norm_fin_one_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private theorem pow_four_le_oscStrictMin1D (t : ℝ) : t ^ 4 ≤ oscStrictMin1D t := by
  unfold oscStrictMin1D
  split_ifs with ht
  · simp [ht]
  · have hsin : -1 ≤ Real.sin (1 / t) := Real.neg_one_le_sin (1 / t)
    have ht4 : 0 ≤ t ^ 4 := by positivity
    nlinarith

/-- `oscStrictMinHamiltonian` satisfies the class-$\mathcal{K}$ lower bound
$\|\mathbf{x}\|_2^4 \le H(\mathbf{x})$ globally on $\mathbb{R}^1$. -/
theorem norm_pow_four_le_oscStrictMinHamiltonian (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ ^ 4 ≤ oscStrictMinHamiltonian x := by
  have h1 : ‖x‖ ^ 4 = (x 0) ^ 4 := by
    rw [norm_fin_one_eq_abs]
    have : |x 0| ^ 4 = (|x 0| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]
    ring
  rw [h1]
  exact pow_four_le_oscStrictMin1D (x 0)

/-- `oscStrictMinHamiltonian` takes nonnegative values everywhere on $\mathbb{R}^1$. -/
theorem oscStrictMinHamiltonian_nonneg (x : EuclideanSpace ℝ (Fin 1)) :
    0 ≤ oscStrictMinHamiltonian x :=
  le_trans (by positivity) (norm_pow_four_le_oscStrictMinHamiltonian x)

/-- The origin $\mathbf{0}$ is a strict local minimum of `oscStrictMinHamiltonian`. -/
theorem isStrictLocalMin_oscStrictMinHamiltonian :
    IsStrictLocalMin oscStrictMinHamiltonian 0 := by
  refine isStrictLocalMin_of_classK_lowerBound zero_lt_one isClassK_pow_four fun x _ ↦ ?_
  simpa [oscStrictMinHamiltonian_zero] using norm_pow_four_le_oscStrictMinHamiltonian x

private theorem hasDerivAt_oscStrictMin1D (t : ℝ) :
    HasDerivAt oscStrictMin1D (oscStrictMin1DDeriv t) t := by
  by_cases ht : t = 0
  · subst ht
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [oscStrictMin1D, oscStrictMin1DDeriv, ↓reduceIte, zero_add, sub_zero,
      smul_eq_mul]
    have hbound : ∀ s : ℝ, ‖s⁻¹ * (if s = 0 then 0 else s ^ 4 * (2 + Real.sin (1 / s)))‖ ≤
        3 * |s| ^ 3 := by
      intro s
      split_ifs with hs
      · simp [hs]
      · have heq : s⁻¹ * (s ^ 4 * (2 + Real.sin (1 / s))) = s ^ 3 * (2 + Real.sin (1 / s)) := by
          field_simp [hs]
        rw [heq, Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
        have hsin : |2 + Real.sin (1 / s)| ≤ 3 := by
          rw [abs_le]
          constructor <;> linarith [Real.neg_one_le_sin (1 / s), Real.sin_le_one (1 / s)]
        exact mul_le_mul_of_nonneg_right hsin (by positivity)
    have h0 : Tendsto (fun s : ℝ ↦ 3 * |s| ^ 3) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ 3 * |s| ^ 3) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm hbound h0
  · have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * t ^ 3) t := by
      simpa using hasDerivAt_pow 4 t
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := by
      simpa [one_div, neg_div] using hasDerivAt_inv ht
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 + Real.sin (1 / s))
        (Real.cos (1 / t) * (-1 / t ^ 2)) t := by
      simpa using (h2.sin).const_add 2
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 * (2 + Real.sin (1 / s)))
        (4 * t ^ 3 * (2 + Real.sin (1 / t)) - t ^ 2 * Real.cos (1 / t)) t := by
      convert h1.mul h3 using 1
      field_simp [ht]
      ring
    have hnhds : (fun s : ℝ ↦ s ^ 4 * (2 + Real.sin (1 / s))) =ᶠ[𝓝 t] oscStrictMin1D := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      simp [oscStrictMin1D, hs]
    simpa [oscStrictMin1DDeriv, ht] using h4.congr_of_eventuallyEq hnhds.symm

private theorem continuous_oscStrictMin1DDeriv : Continuous oscStrictMin1DDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hzero : oscStrictMin1DDeriv 0 = 0 := by simp [oscStrictMin1DDeriv]
    rw [ContinuousAt, hzero]
    have hbound : ∀ s : ℝ, ‖oscStrictMin1DDeriv s‖ ≤ 12 * |s| ^ 3 + |s| ^ 2 := by
      intro s
      unfold oscStrictMin1DDeriv
      split_ifs with hs
      · simp [hs]
      · rw [Real.norm_eq_abs]
        have hsin : |2 + Real.sin (1 / s)| ≤ 3 := by
          rw [abs_le]
          constructor <;> linarith [Real.neg_one_le_sin (1 / s), Real.sin_le_one (1 / s)]
        have hcos : |Real.cos (1 / s)| ≤ 1 := Real.abs_cos_le_one (1 / s)
        have hterm1 : |4 * s ^ 3 * (2 + Real.sin (1 / s))| ≤ 12 * |s| ^ 3 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
          nlinarith [pow_nonneg (abs_nonneg s) 3]
        have hterm2 : |s ^ 2 * Real.cos (1 / s)| ≤ |s| ^ 2 := by
          rw [abs_mul, abs_pow]
          nlinarith [pow_nonneg (abs_nonneg s) 2]
        exact le_trans (abs_sub _ _) (add_le_add hterm1 hterm2)
    have h0 : Tendsto (fun s : ℝ ↦ 12 * |s| ^ 3 + |s| ^ 2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ 12 * |s| ^ 3 + |s| ^ 2) := by fun_prop
      simpa using hc.tendsto 0
    exact squeeze_zero_norm hbound h0
  · have hc_on : ContinuousAt
        (fun s : ℝ ↦ 4 * s ^ 3 * (2 + Real.sin (1 / s)) - s ^ 2 * Real.cos (1 / s)) t := by
      refine ContinuousAt.sub ?_ ?_
      · refine ContinuousAt.mul (by fun_prop) (continuousAt_const.add ?_)
        exact Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id ht)
      · refine ContinuousAt.mul (by fun_prop) ?_
        exact Real.continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id ht)
    have hnhds : (fun s : ℝ ↦ 4 * s ^ 3 * (2 + Real.sin (1 / s)) - s ^ 2 * Real.cos (1 / s))
        =ᶠ[𝓝 t] oscStrictMin1DDeriv := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      simp [oscStrictMin1DDeriv, hs]
    exact hc_on.congr hnhds

private theorem contDiff_oscStrictMin1D : ContDiff ℝ 1 oscStrictMin1D := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_oscStrictMin1D t).differentiableAt, ?_⟩
  have hderiv : deriv oscStrictMin1D = oscStrictMin1DDeriv :=
    funext fun t ↦ (hasDerivAt_oscStrictMin1D t).deriv
  rw [hderiv]
  exact continuous_oscStrictMin1DDeriv

/-- `oscStrictMinHamiltonian` is continuously differentiable ($C^1$) on $\mathbb{R}^1$. -/
theorem contDiff_oscStrictMinHamiltonian : ContDiff ℝ 1 oscStrictMinHamiltonian := by
  change ContDiff ℝ 1 (oscStrictMin1D ∘ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))
  exact contDiff_oscStrictMin1D.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff

/-- In every closed ball $\mathcal{B}(\mathbf{0}, \varepsilon)$ of radius $\varepsilon > 0$,
`oscStrictMinHamiltonian` admits a nonzero critical point $\mathbf{x} \neq \mathbf{0}$ with
$\nabla_{\mathbf{x}} H(\mathbf{x}) = \mathbf{0}$. -/
theorem exists_ne_zero_gradient_eq_zero_in_closedBall_oscStrictMinHamiltonian
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) ε,
      x ≠ 0 ∧ ∇ oscStrictMinHamiltonian x = 0 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
  obtain ⟨k, hk⟩ := exists_nat_gt (max (9 / (2 * Real.pi)) (1 / (2 * Real.pi * ε)))
  have hk_gt_nine : 9 / (2 * Real.pi) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk_gt_inv : 1 / (2 * Real.pi * ε) < k := lt_of_le_of_lt (le_max_right _ _) hk
  let u₁ : ℝ := (k : ℝ) * (2 * Real.pi)
  let u₂ : ℝ := (k : ℝ) * (2 * Real.pi) + Real.pi
  have hu₁_gt : 9 < u₁ := (div_lt_iff₀ h2pi_pos).mp hk_gt_nine
  have hu₁_pos : 0 < u₁ := by linarith
  have hu₂_gt : u₁ < u₂ := by
    dsimp [u₁, u₂]
    linarith [Real.pi_pos]
  have hu₂_pos : 0 < u₂ := by linarith
  let t₁ : ℝ := 1 / u₁
  let t₂ : ℝ := 1 / u₂
  have ht₂_pos : 0 < t₂ := one_div_pos.mpr hu₂_pos
  have ht₁_pos : 0 < t₁ := one_div_pos.mpr hu₁_pos
  have ht₂_le_t₁ : t₂ ≤ t₁ := one_div_le_one_div_of_le hu₁_pos hu₂_gt.le
  have ht₁_le_ε : t₁ ≤ ε := by
    rw [div_le_iff₀ hu₁_pos]
    have h1 : 1 < (k : ℝ) * (2 * Real.pi * ε) :=
      (div_lt_iff₀ (mul_pos h2pi_pos hε)).mp hk_gt_inv
    dsimp [u₁]
    linarith
  have hderiv_t₁ : oscStrictMin1DDeriv t₁ < 0 := by
    have ht₁_ne : t₁ ≠ 0 := ht₁_pos.ne'
    have hinv₁ : 1 / t₁ = u₁ := one_div_one_div u₁
    have hsin₁ : Real.sin u₁ = 0 := by
      have : u₁ = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; dsimp [u₁]; ring
      rw [this, Real.sin_nat_mul_pi]
    have hcos₁ : Real.cos u₁ = 1 := Real.cos_nat_mul_two_pi k
    have hval : oscStrictMin1DDeriv t₁ = 4 * t₁ ^ 3 * (2 + Real.sin u₁) - t₁ ^ 2 * Real.cos u₁ := by
      simp [oscStrictMin1DDeriv, ht₁_ne, hinv₁]
    rw [hval, hsin₁, hcos₁]
    have ht₁_lt : t₁ < 1 / 9 := one_div_lt_one_div_of_lt (by norm_num) hu₁_gt
    have : 4 * t₁ ^ 3 * (2 + 0) - t₁ ^ 2 * 1 = t₁ ^ 2 * (8 * t₁ - 1) := by ring
    rw [this]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht₁_pos) (by linarith)
  have hderiv_t₂ : 0 < oscStrictMin1DDeriv t₂ := by
    have ht₂_ne : t₂ ≠ 0 := ht₂_pos.ne'
    have hinv₂ : 1 / t₂ = u₂ := one_div_one_div u₂
    have hsin₂ : Real.sin u₂ = 0 := by
      have : u₂ = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by push_cast; dsimp [u₂]; ring
      rw [this, Real.sin_nat_mul_pi]
    have hcos₂ : Real.cos u₂ = -1 := Real.cos_nat_mul_two_pi_add_pi k
    have hval : oscStrictMin1DDeriv t₂ = 4 * t₂ ^ 3 * (2 + Real.sin u₂) - t₂ ^ 2 * Real.cos u₂ := by
      simp [oscStrictMin1DDeriv, ht₂_ne, hinv₂]
    rw [hval, hsin₂, hcos₂]
    have : 4 * t₂ ^ 3 * (2 + 0) - t₂ ^ 2 * (-1) = t₂ ^ 2 * (8 * t₂ + 1) := by ring
    rw [this]
    positivity
  have h0_mem : (0 : ℝ) ∈ oscStrictMin1DDeriv '' Icc t₂ t₁ :=
    intermediate_value_Icc' ht₂_le_t₁ continuous_oscStrictMin1DDeriv.continuousOn
      ⟨hderiv_t₁.le, hderiv_t₂.le⟩
  rcases h0_mem with ⟨t, ⟨ht_lo, ht_hi⟩, ht_zero⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₂_pos ht_lo
  have ht_le_ε : t ≤ ε := le_trans ht_hi ht₁_le_ε
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one_eq_abs]
    simpa [x, abs_of_pos ht_pos] using ht_le_ε
  · intro hx0
    have : x 0 = 0 := by simp [hx0]
    exact ht_pos.ne' this
  · let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
    have hfd : HasFDerivAt oscStrictMinHamiltonian ((0 : ℝ) • π₀) x := by
      have hd : HasDerivAt oscStrictMin1D 0 (π₀ x) := by
        simpa [π₀, x, ht_zero] using hasDerivAt_oscStrictMin1D t
      exact HasDerivAt.comp_hasFDerivAt x hd π₀.hasFDerivAt
    rw [zero_smul] at hfd
    rw [gradient, hfd.fderiv, map_zero]

/-- Counterexample theorem to the literal unguarded statement of Lemma 1:
it is false that every $C^1$ nonnegative Hamiltonian $H$ on $\mathbb{R}^1$ with a strict local
minimum at $\mathbf{x}_{\mathrm{eq}}$ has an isolated critical point in some closed ball
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$. -/
theorem not_forall_unique_gradient_eq_zero_of_isStrictLocalMin :
    ¬ (∀ (H : EuclideanSpace ℝ (Fin 1) → ℝ) (x_eq : EuclideanSpace ℝ (Fin 1)),
        ContDiff ℝ 1 H → (∀ x, 0 ≤ H x) → IsStrictLocalMin H x_eq →
        ∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε, ∇ H x = 0 → x = x_eq) := by
  intro hall
  obtain ⟨ε, hε, huniq⟩ := hall oscStrictMinHamiltonian 0
    contDiff_oscStrictMinHamiltonian oscStrictMinHamiltonian_nonneg
    isStrictLocalMin_oscStrictMinHamiltonian
  obtain ⟨x, hx_ball, hx_ne, hx_grad⟩ :=
    exists_ne_zero_gradient_eq_zero_in_closedBall_oscStrictMinHamiltonian hε
  exact hx_ne (huniq x hx_ball hx_grad)

end Lemma1AndCounterexample

/-! ### 4. Lemma 2 and Appendix B: Local Lyapunov and Asymptotic Stability -/

section Lemma2AndAppendixB

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The Hamiltonian sublevel set inside $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$ from
Appendix B:
$\mathcal{S}_{H\delta} = \{\mathbf{x} \in \mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon) \mid
H(\mathbf{x}) \le \delta_\varepsilon + H(\mathbf{x}_{\mathrm{eq}})\}$. -/
@[expose]
def sublevelBall (H : EuclideanSpace ℝ n → ℝ) (x_eq : EuclideanSpace ℝ n) (ε δ_ε : ℝ) :
    Set (EuclideanSpace ℝ n) :=
  {x ∈ Metric.closedBall x_eq ε | H x ≤ δ_ε + H x_eq}

theorem sublevelBall_def (H : EuclideanSpace ℝ n → ℝ) (x_eq : EuclideanSpace ℝ n) (ε δ_ε : ℝ) :
    sublevelBall H x_eq ε δ_ε = {x ∈ Metric.closedBall x_eq ε | H x ≤ δ_ε + H x_eq} :=
  rfl

@[simp]
theorem mem_sublevelBall_iff {H : EuclideanSpace ℝ n → ℝ} {x_eq x : EuclideanSpace ℝ n}
    {ε δ_ε : ℝ} :
    x ∈ sublevelBall H x_eq ε δ_ε ↔ x ∈ Metric.closedBall x_eq ε ∧ H x ≤ δ_ε + H x_eq :=
  Iff.rfl

/-- The class-$\mathcal{K}$ comparison sublevel set inside
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$ from Appendix B:
$\mathcal{S}_{\alpha\delta} = \{\mathbf{x} \in \mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)
\mid \alpha(\|\mathbf{x} - \mathbf{x}_{\mathrm{eq}}\|_2) \le \delta_\varepsilon\}$. -/
@[expose]
def classKBall (α : ℝ → ℝ) (x_eq : EuclideanSpace ℝ n) (ε δ_ε : ℝ) :
    Set (EuclideanSpace ℝ n) :=
  {x ∈ Metric.closedBall x_eq ε | α ‖x - x_eq‖ ≤ δ_ε}

theorem classKBall_def (α : ℝ → ℝ) (x_eq : EuclideanSpace ℝ n) (ε δ_ε : ℝ) :
    classKBall α x_eq ε δ_ε = {x ∈ Metric.closedBall x_eq ε | α ‖x - x_eq‖ ≤ δ_ε} :=
  rfl

@[simp]
theorem mem_classKBall_iff {α : ℝ → ℝ} {x_eq x : EuclideanSpace ℝ n} {ε δ_ε : ℝ} :
    x ∈ classKBall α x_eq ε δ_ε ↔ x ∈ Metric.closedBall x_eq ε ∧ α ‖x - x_eq‖ ≤ δ_ε :=
  Iff.rfl

/-- Set inclusion $\mathcal{S}_{H\delta} \subseteq \mathcal{S}_{\alpha\delta}$ from Appendix B
whenever Equation (5) holds on
$\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$. -/
theorem sublevelBall_subset_classKBall {H : EuclideanSpace ℝ n → ℝ}
    {x_eq : EuclideanSpace ℝ n} {ε δ_ε : ℝ} {α : ℝ → ℝ}
    (hbound : ∀ x ∈ Metric.closedBall x_eq ε, α ‖x - x_eq‖ ≤ H x - H x_eq) :
    sublevelBall H x_eq ε δ_ε ⊆ classKBall α x_eq ε δ_ε := by
  rintro x ⟨hx_ball, hx_H⟩
  refine ⟨hx_ball, ?_⟩
  linarith [hbound x hx_ball]

/-- Lemma 2, Part 1 (`3-Data-drivenModelReduction.tex:34-41`, Appendix B `7-Appendix.tex:39-60`):
If the Hamiltonian $H$ of a port-Hamiltonian system is differentiable and $\mathbf{x}_{\mathrm{eq}}$
is a strict local minimum of $H$, then $\mathbf{x}_{\mathrm{eq}}$ is a Lyapunov-stable equilibrium
of the autonomous PHS (Equation (4)). -/
theorem PortHamiltonianSystem.isLyapunovStable_of_isStrictLocalMin
    (S : PortHamiltonianSystem n m) {x_eq : EuclideanSpace ℝ n}
    (hH : Differentiable ℝ S.H) (hmin : IsStrictLocalMin S.H x_eq) :
    S.IsLyapunovStable x_eq := by
  refine (S.isLyapunovStable_iff x_eq).mpr ⟨S.isEquilibrium_of_isStrictLocalMin hmin, fun ε hε ↦ ?_⟩
  obtain ⟨ε', hε', α, hα, hbound⟩ :=
    exists_classK_lowerBound_of_isStrictLocalMin hH.continuous hmin
  let r : ℝ := min ε ε'
  have hr_pos : 0 < r := lt_min hε hε'
  have hr_le_ε : r ≤ ε := min_le_left ε ε'
  have hr_le_ε' : r ≤ ε' := min_le_right ε ε'
  let δ_ε : ℝ := α r / 2
  have hαr_pos : 0 < α r := hα.pos_of_pos hr_pos
  have hδ_ε_pos : 0 < δ_ε := half_pos hαr_pos
  have hδ_ε_lt : δ_ε < α r := half_lt_self hαr_pos
  have hH_cont : ContinuousAt S.H x_eq := hH.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hH_cont
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hH_cont δ_ε hδ_ε_pos
  let δ : ℝ := min δ₁ r
  refine ⟨δ, lt_min hδ₁_pos hr_pos, fun t₀ T ht₀T x hx ht₀ t ht ↦ ?_⟩
  have hxt₀_lt_r : ‖x t₀ - x_eq‖ < r := lt_of_lt_of_le ht₀ (min_le_right δ₁ r)
  have hH_t₀ : S.H (x t₀) ≤ δ_ε + S.H x_eq := by
    have hd : dist (x t₀) x_eq < δ₁ := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le ht₀ (min_le_left δ₁ r)
    have hlt := hδ₁ hd
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hxt_le_r : ‖x t - x_eq‖ ≤ r := by
    by_contra! hgt
    have hcont_norm : ContinuousOn (fun s ↦ ‖x s - x_eq‖) (Icc t₀ t) :=
      ((hx.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
    have hr_mem : r ∈ (fun s ↦ ‖x s - x_eq‖) '' Icc t₀ t :=
      intermediate_value_Icc ht.1 hcont_norm ⟨hxt₀_lt_r.le, hgt.le⟩
    rcases hr_mem with ⟨s, hs_mem, hs_eq⟩
    dsimp only at hs_eq
    have hxs_ball : x s ∈ Metric.closedBall x_eq ε' := by
      rw [Metric.mem_closedBall, dist_eq_norm, hs_eq]
      exact hr_le_ε'
    have hs_Icc : s ∈ Icc t₀ T := Icc_subset_Icc_right ht.2 hs_mem
    have ht₀_Icc : t₀ ∈ Icc t₀ T := ⟨le_rfl, ht₀T⟩
    have hHs_le : S.H (x s) ≤ δ_ε + S.H x_eq :=
      le_trans (hx.antitoneOn_hamiltonian (convex_Icc t₀ T) hH ht₀_Icc hs_Icc hs_mem.1) hH_t₀
    have hxs_sub : x s ∈ sublevelBall S.H x_eq ε' δ_ε := ⟨hxs_ball, hHs_le⟩
    have hxs_classK : x s ∈ classKBall α x_eq ε' δ_ε :=
      sublevelBall_subset_classKBall hbound hxs_sub
    have hα_le : α ‖x s - x_eq‖ ≤ δ_ε := hxs_classK.2
    rw [hs_eq] at hα_le
    linarith
  exact le_trans hxt_le_r hr_le_ε

private theorem continuousOn_dissipationRate (S : PortHamiltonianSystem n m)
    {s : Set (EuclideanSpace ℝ n)} (hH : ContDiff ℝ 1 S.H) (hR : ContinuousOn S.R s) :
    ContinuousOn S.dissipationRate s := by
  have hgrad_cont : Continuous (∇ S.H) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm.continuous.comp
      (hH.continuous_fderiv one_ne_zero)
  rw [funext S.dissipationRate_def]
  dsimp only [dotProduct, mulVec]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  have hπi : Continuous (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  refine ContinuousOn.mul (hπi.comp hgrad_cont).continuousOn ?_
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  have hπj : Continuous (fun v : EuclideanSpace ℝ n ↦ v.ofLp j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  have hproj : Continuous (fun M : Matrix n n ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact ContinuousOn.mul (hproj.comp_continuousOn hR) (hπj.comp hgrad_cont).continuousOn

private theorem tendsto_autonomousTrajectory_of_lowerBound_dissipationRate
    (S : PortHamiltonianSystem n m) {x_eq : EuclideanSpace ℝ n} {r : ℝ} (hr : 0 < r)
    (hH : Differentiable ℝ S.H)
    (hmin : ∀ y ∈ Metric.closedBall x_eq r \ {x_eq}, S.H x_eq < S.H y)
    {d : EuclideanSpace ℝ n → ℝ} (hd_cont : ContinuousOn d (Metric.closedBall x_eq r))
    (hd_pos : ∀ y ∈ Metric.closedBall x_eq r \ {x_eq}, 0 < d y)
    (hd_le : ∀ y ∈ Metric.closedBall x_eq r, d y ≤ S.dissipationRate y)
    {x : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hx : S.IsAutonomousTrajectoryOn x (Set.Ici t₀))
    (hinv : ∀ t ≥ t₀, x t ∈ Metric.closedBall x_eq r) :
    Tendsto (fun t ↦ ‖x t - x_eq‖) atTop (𝓝 0) := by
  by_cases hn : Nonempty n
  · have : Nonempty n := hn
    have hH_ge : ∀ y ∈ Metric.closedBall x_eq r, S.H x_eq ≤ S.H y := by
      intro y hy
      by_cases hye : y = x_eq
      · simp [hye]
      · exact le_of_lt (hmin y ⟨hy, hye⟩)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ρ : ℝ := min (ε / 2) r
    have hρ_pos : 0 < ρ := lt_min (half_pos hε) hr
    have hρ_lt_ε : ρ < ε := lt_of_le_of_lt (min_le_left (ε / 2) r) (half_lt_self hε)
    have hρ_le_r : ρ ≤ r := min_le_right (ε / 2) r
    obtain ⟨δ, hδ_pos, hδ_bound⟩ :=
      exists_pos_lowerBound_on_closedAnnulus (f := fun y ↦ S.H y - S.H x_eq)
        hr.le hρ_pos hρ_le_r (hH.continuous.sub continuous_const).continuousOn
        (fun y hy ↦ sub_pos.mpr (hmin y hy))
    have hH_contAt : ContinuousAt S.H x_eq := hH.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hH_contAt
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := hH_contAt δ hδ_pos
    let ρ' : ℝ := min ρ₁ r
    have hρ'_pos : 0 < ρ' := lt_min hρ₁_pos hr
    have hρ'_le_r : ρ' ≤ r := min_le_right ρ₁ r
    obtain ⟨c, hc_pos, hc_bound⟩ :=
      exists_pos_lowerBound_on_closedAnnulus hr.le hρ'_pos hρ'_le_r hd_cont hd_pos
    let T₁ : ℝ := t₀ + (S.H (x t₀) - S.H x_eq) / c + 1
    have hHt₀_nonneg : 0 ≤ S.H (x t₀) - S.H x_eq :=
      sub_nonneg.mpr (hH_ge (x t₀) (hinv t₀ le_rfl))
    have hT₁_gt : t₀ < T₁ := by
      dsimp [T₁]
      have : 0 ≤ (S.H (x t₀) - S.H x_eq) / c := div_nonneg hHt₀_nonneg hc_pos.le
      linarith
    have hex_T : ∃ T ∈ Icc t₀ T₁, ‖x T - x_eq‖ < ρ' := by
      by_contra! hall
      obtain ⟨ξ, hξ_mem, hξ_slope⟩ :=
        exists_hasDerivAt_eq_slope (fun s ↦ S.H (x s))
          (fun t ↦ -S.dissipationRate (x t)) hT₁_gt
          (fun t ht ↦
            (hx.hasDerivWithinAt_hamiltonian ht.1 (hH (x t))).continuousWithinAt.mono
              Set.Icc_subset_Ici_self)
          (fun t ht ↦
            (hx.hasDerivWithinAt_hamiltonian ht.1.le (hH (x t))).hasDerivAt
              (Ici_mem_nhds ht.1))
      have hξ_Icc : ξ ∈ Icc t₀ T₁ := Ioo_subset_Icc_self hξ_mem
      have hξ_ann : x ξ ∈ closedAnnulus x_eq r ρ' := by
        refine ⟨hinv ξ hξ_Icc.1, ?_⟩
        simp [Metric.mem_ball, dist_eq_norm, hall ξ hξ_Icc]
      have hc_le : c ≤ S.dissipationRate (x ξ) :=
        le_trans (hc_bound (x ξ) hξ_ann) (hd_le (x ξ) (hinv ξ hξ_Icc.1))
      have hT₁_sub : T₁ - t₀ = (S.H (x t₀) - S.H x_eq) / c + 1 := by dsimp [T₁]; ring
      have hT₁_pos : 0 < T₁ - t₀ := sub_pos.mpr hT₁_gt
      have hmul : S.H (x T₁) - S.H (x t₀) ≤ -c * (T₁ - t₀) := by
        rw [← div_le_iff₀ hT₁_pos, ← hξ_slope]
        linarith
      have hcalc : -c * (T₁ - t₀) = -(S.H (x t₀) - S.H x_eq) - c := by
        rw [hT₁_sub, mul_add, mul_one, neg_mul, mul_div_cancel₀ _ hc_pos.ne']
        ring
      have hHT₁_ge : S.H x_eq ≤ S.H (x T₁) := hH_ge (x T₁) (hinv T₁ hT₁_gt.le)
      linarith
    rcases hex_T with ⟨T, ⟨hT_ge, _⟩, hT_lt⟩
    have hHT_lt : S.H (x T) - S.H x_eq < δ := by
      have hd : dist (x T) x_eq < ρ₁ := by
        rw [dist_eq_norm]
        exact lt_of_lt_of_le hT_lt (min_le_left ρ₁ r)
      have hlt := hρ₁ hd
      rw [Real.dist_eq, abs_lt] at hlt
      linarith
    refine ⟨T, fun t ht ↦ ?_⟩
    have hHt_lt : S.H (x t) - S.H x_eq < δ :=
      lt_of_le_of_lt
        (sub_le_sub_right
          (hx.antitoneOn_hamiltonian (convex_Ici t₀) hH hT_ge (le_trans hT_ge ht) ht) _)
        hHT_lt
    have hxt_lt_ρ : ‖x t - x_eq‖ < ρ := by
      by_contra! hge
      have hxt_ann : x t ∈ closedAnnulus x_eq r ρ := by
        refine ⟨hinv t (le_trans hT_ge ht), ?_⟩
        simp [Metric.mem_ball, dist_eq_norm, hge]
      linarith [hδ_bound (x t) hxt_ann]
    rw [Real.dist_eq, sub_zero, abs_norm]
    exact lt_trans hxt_lt_ρ hρ_lt_ε
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have h0 : (fun t ↦ ‖x t - x_eq‖) = fun _ ↦ (0 : ℝ) := by
      ext t
      rw [Subsingleton.elim (x t) x_eq, sub_self, norm_zero]
    rw [h0]
    exact tendsto_const_nhds

/-- Trajectory convergence on a bounded positively invariant closed ball: if a forward autonomous
PHS trajectory $\mathbf{x}(t)$ on $[t_0, \infty)$ remains in $\mathcal{B}(\mathbf{x}_{\mathrm{eq}},
r)$ for all $t \ge t_0$, where $H(\mathbf{x}) > H(\mathbf{x}_{\mathrm{eq}})$ and the resistive
dissipation rate $\nabla_{\mathbf{x}}^\top H(\mathbf{x}) R(\mathbf{x}) \nabla_{\mathbf{x}}
H(\mathbf{x}) > 0$ on $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, r) \setminus
\{\mathbf{x}_{\mathrm{eq}}\}$, then
$\lim_{t \to \infty} \|\mathbf{x}(t) - \mathbf{x}_{\mathrm{eq}}\|_2 = 0$. -/
theorem PortHamiltonianSystem.tendsto_autonomousTrajectory_of_pos_dissipationRate
    (S : PortHamiltonianSystem n m) {x_eq : EuclideanSpace ℝ n} {r : ℝ} (hr : 0 < r)
    (hH : ContDiff ℝ 1 S.H) (hR : ContinuousOn S.R (Metric.closedBall x_eq r))
    (hmin : ∀ y ∈ Metric.closedBall x_eq r \ {x_eq}, S.H x_eq < S.H y)
    (hdiss : ∀ y ∈ Metric.closedBall x_eq r \ {x_eq}, 0 < S.dissipationRate y)
    {x : ℝ → EuclideanSpace ℝ n} {t₀ : ℝ}
    (hx : S.IsAutonomousTrajectoryOn x (Set.Ici t₀))
    (hinv : ∀ t ≥ t₀, x t ∈ Metric.closedBall x_eq r) :
    Tendsto (fun t ↦ ‖x t - x_eq‖) atTop (𝓝 0) :=
  tendsto_autonomousTrajectory_of_lowerBound_dissipationRate S hr
    (hH.differentiable one_ne_zero) hmin (continuousOn_dissipationRate S hH hR)
    hdiss (fun _ _ ↦ le_rfl) hx hinv

private theorem exists_quadratic_lowerBound_of_continuousAt_of_posDef
    {R : EuclideanSpace ℝ n → Matrix n n ℝ} {x_eq : EuclideanSpace ℝ n}
    (hcont : ContinuousAt R x_eq) (hpos : (R x_eq).PosDef) :
    ∃ ε > 0, ∃ c > 0, ∀ x ∈ Metric.closedBall x_eq ε, ∀ v : EuclideanSpace ℝ n,
      c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (R x *ᵥ v.ofLp) := by
  by_cases hn : Nonempty n
  · have : Nonempty n := hn
    let q : Matrix n n ℝ → EuclideanSpace ℝ n → ℝ := fun M v ↦ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)
    have hq_cont : Continuous (q (R x_eq)) := by
      dsimp [q, dotProduct, mulVec]
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      refine Continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous ?_
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      exact continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    have hq_pos : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) 1 \ {0}, 0 < q (R x_eq) v := by
      intro v hv
      have hv_ne : v.ofLp ≠ 0 := by
        intro h0
        exact hv.2 ((WithLp.equiv 2 (n → ℝ)).injective h0)
      simpa [q] using hpos.dotProduct_mulVec_pos hv_ne
    obtain ⟨c₀, hc₀_pos, hc₀_sphere⟩ :=
      exists_pos_lowerBound_on_closedAnnulus (x_eq := (0 : EuclideanSpace ℝ n))
        (r := 1) (ρ := 1) zero_le_one zero_lt_one le_rfl hq_cont.continuousOn hq_pos
    have hc₀_quad : ∀ v : EuclideanSpace ℝ n, c₀ * ‖v‖ ^ 2 ≤ q (R x_eq) v := by
      intro v
      by_cases hv : v = 0
      · simp [hv, q]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let u : EuclideanSpace ℝ n := ‖v‖⁻¹ • v
        have hu_norm : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
        have hu_ann : u ∈ closedAnnulus (0 : EuclideanSpace ℝ n) 1 1 := by
          simp [closedAnnulus, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, hu_norm]
        have hqu : q (R x_eq) u = (‖v‖⁻¹) ^ 2 * q (R x_eq) v := by
          dsimp [q, u]
          rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        have hle := hc₀_sphere u hu_ann
        rw [hqu] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
        have hcancel : (‖v‖⁻¹) ^ 2 * q (R x_eq) v * ‖v‖ ^ 2 = q (R x_eq) v := by
          field_simp [hnv.ne']
        linarith
    let N : ℝ := (Fintype.card n : ℝ) * (Fintype.card n : ℝ) + 1
    have hN_pos : 0 < N := by positivity
    let η : ℝ := (c₀ / 2) / N
    have hη_pos : 0 < η := div_pos (half_pos hc₀_pos) hN_pos
    have hev : ∀ᶠ x in 𝓝 x_eq, ∀ p : n × n, |R x p.1 p.2 - R x_eq p.1 p.2| < η := by
      rw [eventually_all]
      intro p
      have hproj : Continuous (fun M : Matrix n n ℝ ↦ M p.1 p.2) :=
        (continuous_apply p.2).comp (continuous_apply p.1)
      have hc_entry : ContinuousAt (fun x ↦ R x p.1 p.2) x_eq :=
        hproj.continuousAt.comp hcont
      exact Metric.tendsto_nhds.mp hc_entry η hη_pos
    rw [Metric.eventually_nhds_iff_ball] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    refine ⟨δ / 2, half_pos hδ_pos, c₀ / 2, half_pos hc₀_pos, fun x hx v ↦ ?_⟩
    have hx_ball : x ∈ Metric.ball x_eq δ :=
      Metric.closedBall_subset_ball (half_lt_self hδ_pos) hx
    have hentry : ∀ i j : n, |R x i j - R x_eq i j| ≤ η :=
      fun i j ↦ le_of_lt (hδ x hx_ball (i, j))
    have hdiff_bound : |q (R x) v - q (R x_eq) v| ≤ (c₀ / 2) * ‖v‖ ^ 2 := by
      have hsub : q (R x) v - q (R x_eq) v =
          ∑ i : n, ∑ j : n, v.ofLp i * (R x i j - R x_eq i j) * v.ofLp j := by
        dsimp [q, dotProduct, mulVec]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsub]
      calc
        |∑ i : n, ∑ j : n, v.ofLp i * (R x i j - R x_eq i j) * v.ofLp j|
            ≤ ∑ i : n, ∑ j : n, |v.ofLp i * (R x i j - R x_eq i j) * v.ofLp j| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
          exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : n, ∑ _j : n, η * ‖v‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hi : |v.ofLp i| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
          have hj : |v.ofLp j| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
          have hij : |v.ofLp i| * |v.ofLp j| ≤ ‖v‖ ^ 2 := by
            rw [sq]
            exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
          calc
            |v.ofLp i| * |R x i j - R x_eq i j| * |v.ofLp j|
                = |R x i j - R x_eq i j| * (|v.ofLp i| * |v.ofLp j|) := by ring
            _ ≤ η * ‖v‖ ^ 2 :=
              mul_le_mul (hentry i j) hij (by positivity) hη_pos.le
        _ = ((Fintype.card n : ℝ) * (Fintype.card n : ℝ)) * (η * ‖v‖ ^ 2) := by
          simp [mul_assoc]
        _ ≤ N * (η * ‖v‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          dsimp [N]
          linarith
        _ = (c₀ / 2) * ‖v‖ ^ 2 := by
          dsimp [η]
          rw [← mul_assoc, mul_div_cancel₀ _ hN_pos.ne']
    have hlow : -(c₀ / 2 * ‖v‖ ^ 2) ≤ q (R x) v - q (R x_eq) v :=
      (abs_le.mp hdiff_bound).1
    linarith [hc₀_quad v]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨1, zero_lt_one, 1, zero_lt_one, fun x _ v ↦ ?_⟩
    have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]

/-- If $R(\mathbf{x})$ is symmetric everywhere, continuous at $\mathbf{x}_{\mathrm{eq}}$, and
positive definite at $\mathbf{x}_{\mathrm{eq}}$, then $R(\mathbf{x})$ remains positive definite on
some closed ball $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon)$ with $\varepsilon > 0$. -/
theorem eventually_posDef_of_continuousAt_of_posDef
    {R : EuclideanSpace ℝ n → Matrix n n ℝ} {x_eq : EuclideanSpace ℝ n}
    (hsymm : ∀ x, (R x).IsHermitian) (hcont : ContinuousAt R x_eq)
    (hpos : (R x_eq).PosDef) :
    ∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε, (R x).PosDef := by
  obtain ⟨ε, hε, c, hc, hquad⟩ :=
    exists_quadratic_lowerBound_of_continuousAt_of_posDef hcont hpos
  refine ⟨ε, hε, fun x hx ↦ PosDef.of_dotProduct_mulVec_pos (hsymm x) fun w hw ↦ ?_⟩
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 w
  have hv_ne : v ≠ 0 := fun h0 ↦ hw (congrArg WithLp.ofLp h0)
  have hv_pos : 0 < c * ‖v‖ ^ 2 := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
  simpa [v] using lt_of_lt_of_le hv_pos (hquad x hx v)

/-- Lemma 2, Part 2 (`3-Data-drivenModelReduction.tex:34-41`, Appendix B `7-Appendix.tex:39-60`):
If the Hamiltonian $H$ of a port-Hamiltonian system is $C^1$, $\mathbf{x}_{\mathrm{eq}}$ is a
strict local minimum of $H$ with isolated critical point ($\nabla_{\mathbf{x}} H(\mathbf{x}) \neq 0$
on $\mathcal{B}(\mathbf{x}_{\mathrm{eq}}, \varepsilon) \setminus \{\mathbf{x}_{\mathrm{eq}}\}$),
and the dissipation matrix $R$ is continuous at $\mathbf{x}_{\mathrm{eq}}$ with
$R(\mathbf{x}_{\mathrm{eq}}) \succ 0$, then $\mathbf{x}_{\mathrm{eq}}$ is locally asymptotically
stable for the autonomous PHS (Equation (4)). -/
theorem PortHamiltonianSystem.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef
    (S : PortHamiltonianSystem n m) {x_eq : EuclideanSpace ℝ n}
    (hH : ContDiff ℝ 1 S.H) (hmin : IsStrictLocalMin S.H x_eq)
    (hiso : ∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε \ {x_eq}, ∇ S.H x ≠ 0)
    (hR_cont : ContinuousAt S.R x_eq) (hR_pos : (S.R x_eq).PosDef) :
    S.IsAsymptoticallyStable x_eq := by
  have hH_diff : Differentiable ℝ S.H := hH.differentiable one_ne_zero
  have hlyap : S.IsLyapunovStable x_eq := S.isLyapunovStable_of_isStrictLocalMin hH_diff hmin
  obtain ⟨ε₁, hε₁, hstrict⟩ := hmin
  obtain ⟨ε₂, hε₂, hgrad_ne⟩ := hiso
  obtain ⟨ε₃, hε₃, c, hc, hquad⟩ :=
    exists_quadratic_lowerBound_of_continuousAt_of_posDef hR_cont hR_pos
  let r : ℝ := min (min ε₁ ε₂) ε₃
  have hr : 0 < r := lt_min (lt_min hε₁ hε₂) hε₃
  have hr₁ : r ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hr₂ : r ≤ ε₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hr₃ : r ≤ ε₃ := min_le_right _ _
  obtain ⟨δ₀, hδ₀, hinv⟩ := hlyap.forall_ge_of_lt hr
  have hgrad_cont : Continuous (∇ S.H) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm.continuous.comp
      (hH.continuous_fderiv one_ne_zero)
  let d : EuclideanSpace ℝ n → ℝ := fun y ↦ c * ‖∇ S.H y‖ ^ 2
  have hd_cont : ContinuousOn d (Metric.closedBall x_eq r) :=
    (continuous_const.mul (hgrad_cont.norm.pow 2)).continuousOn
  refine (S.isAsymptoticallyStable_iff x_eq).mpr ⟨hlyap, δ₀, hδ₀, fun t₀ x hx ht₀ ↦ ?_⟩
  refine tendsto_autonomousTrajectory_of_lowerBound_dissipationRate S hr hH_diff
    (fun y hy ↦ hstrict y ⟨Metric.closedBall_subset_closedBall hr₁ hy.1, hy.2⟩)
    hd_cont
    (fun y hy ↦ mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr
      (hgrad_ne y ⟨Metric.closedBall_subset_closedBall hr₂ hy.1, hy.2⟩))))
    (fun y hy ↦ hquad y (Metric.closedBall_subset_closedBall hr₃ hy) (∇ S.H y))
    hx fun t ht ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hinv t₀ x hx ht₀ t ht

end Lemma2AndAppendixB

/-! ### 5. Continuity Counterexample and Non-Degenerate 2D Witness -/

section CounterexampleAndWitness

private theorem contDiff_norm_sq {n : Type*} [Fintype n] :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ n ↦ ‖x‖ ^ 2) :=
  contDiff_id.norm_sq ℝ

private theorem isStrictLocalMin_norm_sq {n : Type*} [Fintype n] :
    IsStrictLocalMin (fun x : EuclideanSpace ℝ n ↦ ‖x‖ ^ 2) 0 := by
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact sq_pos_of_pos (norm_pos_iff.mpr hx.2)

private theorem hasGradientAt_norm_sq {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    HasGradientAt (fun y : EuclideanSpace ℝ n ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id x).norm_sq).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]

private theorem exists_puncturedBall_gradient_norm_sq_ne_zero {n : Type*} [Fintype n] :
    ∃ ε > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ n) ε \ {0},
      ∇ (fun y : EuclideanSpace ℝ n ↦ ‖y‖ ^ 2) x ≠ 0 := by
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  rw [(hasGradientAt_norm_sq x).gradient]
  exact smul_ne_zero two_ne_zero hx.2

private theorem posDef_one {n : Type*} [Finite n] [DecidableEq n] :
    (1 : Matrix n n ℝ).PosDef := by
  have := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos isHermitian_one fun w hw ↦ ?_
  rw [star_trivial, one_mulVec]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  calc
    (0 : ℝ) < w i * w i := mul_self_pos.mpr hi
    _ ≤ ∑ j : n, w j * w j :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)

/-- Counterexample showing that the continuity hypothesis `ContinuousAt S.R x_eq` in Lemma 2,
Part 2 (`PortHamiltonianSystem.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef`) is
essential: on $\mathbb{R}^1$ with $H(\mathbf{x}) = \|\mathbf{x}\|_2^2$, $J = 0$,
$R(\mathbf{0}) = 1 \succ 0$, and $R(\mathbf{x}) = 0$ for $\mathbf{x} \neq \mathbf{0}$, every
other hypothesis holds, yet stationary trajectories $\mathbf{x}(t) \equiv \mathbf{x}_0 \neq 0$
prevent local asymptotic stability at $\mathbf{0}$. -/
theorem not_isAsymptoticallyStable_of_discontinuous_R :
    ∃ (S : PortHamiltonianSystem (Fin 1) (Fin 1)) (x_eq : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 S.H ∧ IsStrictLocalMin S.H x_eq ∧
        (∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε \ {x_eq}, ∇ S.H x ≠ 0) ∧
        (S.R x_eq).PosDef ∧ ¬ S.IsAsymptoticallyStable x_eq := by
  classical
  have hpos1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := posDef_one
  let S : PortHamiltonianSystem (Fin 1) (Fin 1) :=
    { H := fun x ↦ ‖x‖ ^ 2
      J := fun _ ↦ 0
      R := fun x ↦ if x = 0 then 1 else 0
      G := fun _ ↦ 0
      hamiltonian_nonneg := fun x ↦ sq_nonneg ‖x‖
      skewSymmetric_J := fun _ ↦ by simp
      posSemidef_R := fun x ↦ by
        split_ifs
        · exact hpos1.posSemidef
        · exact PosSemidef.zero }
  refine ⟨S, 0, contDiff_norm_sq, isStrictLocalMin_norm_sq,
    exists_puncturedBall_gradient_norm_sq_ne_zero, ?_, ?_⟩
  · simpa [S] using hpos1
  · intro hstab
    obtain ⟨_, δ₀, hδ₀, hattr⟩ := (S.isAsymptoticallyStable_iff 0).mp hstab
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ δ₀ / 2)
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hval : x₀ 0 = 0 := by simp [h0]
      simp [x₀] at hval
      linarith
    have hx₀_norm : ‖x₀ - 0‖ = δ₀ / 2 := by
      rw [sub_zero, norm_fin_one_eq_abs]
      simp [x₀, abs_of_pos (half_pos hδ₀)]
    have hx₀_lt : ‖x₀ - 0‖ < δ₀ := by linarith
    have hfield : S.autonomousField x₀ = 0 := by
      ext i
      simp [S, hx₀_ne]
    have hx_traj : S.IsAutonomousTrajectoryOn (fun _ ↦ x₀) (Set.Ici 0) := by
      intro t _
      rw [hfield]
      exact hasDerivWithinAt_const t (Set.Ici 0) x₀
    have hlim : Tendsto (fun _ : ℝ ↦ ‖x₀ - 0‖) atTop (𝓝 0) :=
      hattr 0 (fun _ ↦ x₀) hx_traj hx₀_lt
    have hzero : ‖x₀ - 0‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith

/-- Counterexample showing that the isolated critical-point hypothesis in Lemma 2, Part 2
(`PortHamiltonianSystem.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef`) is essential even
when $R(\mathbf{x}) \equiv I_1 \succ 0$ is constant and continuous everywhere: with
$H(\mathbf{x}) = \mathrm{oscStrictMinHamiltonian}(\mathbf{x})$, $J = 0$, and $R \equiv 1$,
every other hypothesis holds, yet stationary trajectories at the accumulating nonzero critical
points prevent local asymptotic stability at $\mathbf{0}$. -/
theorem not_isAsymptoticallyStable_of_nonisolated_critical_point :
    ∃ (S : PortHamiltonianSystem (Fin 1) (Fin 1)) (x_eq : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 1 S.H ∧ IsStrictLocalMin S.H x_eq ∧
        ContinuousAt S.R x_eq ∧ (S.R x_eq).PosDef ∧ ¬ S.IsAsymptoticallyStable x_eq := by
  have hpos1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := posDef_one
  let S : PortHamiltonianSystem (Fin 1) (Fin 1) :=
    { H := oscStrictMinHamiltonian
      J := fun _ ↦ 0
      R := fun _ ↦ 1
      G := fun _ ↦ 0
      hamiltonian_nonneg := oscStrictMinHamiltonian_nonneg
      skewSymmetric_J := fun _ ↦ by simp
      posSemidef_R := fun _ ↦ hpos1.posSemidef }
  refine ⟨S, 0, contDiff_oscStrictMinHamiltonian, isStrictLocalMin_oscStrictMinHamiltonian,
    continuousAt_const, hpos1, ?_⟩
  intro hstab
  obtain ⟨_, δ₀, hδ₀, hattr⟩ := (S.isAsymptoticallyStable_iff 0).mp hstab
  obtain ⟨x₀, hx₀_ball, hx₀_ne, hx₀_grad⟩ :=
    exists_ne_zero_gradient_eq_zero_in_closedBall_oscStrictMinHamiltonian (half_pos hδ₀)
  have hx₀_lt : ‖x₀ - 0‖ < δ₀ := by
    have hle : ‖x₀‖ ≤ δ₀ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀_ball
    rw [sub_zero]
    linarith
  have hfield : S.autonomousField x₀ = 0 := by
    ext i
    simp [S, hx₀_grad]
  have hx_traj : S.IsAutonomousTrajectoryOn (fun _ ↦ x₀) (Set.Ici 0) := by
    intro t _
    rw [hfield]
    exact hasDerivWithinAt_const t (Set.Ici 0) x₀
  have hlim : Tendsto (fun _ : ℝ ↦ ‖x₀ - 0‖) atTop (𝓝 0) :=
    hattr 0 (fun _ ↦ x₀) hx_traj hx₀_lt
  have hzero : ‖x₀ - 0‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [sub_zero, norm_eq_zero] at hzero
  exact hx₀_ne hzero

/-- Non-degenerate 2D quadratic witness satisfying all hypotheses of Lemma 2, Part 2
(`PortHamiltonianSystem.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef`), with
$H(\mathbf{x}) = \|\mathbf{x}\|_2^2$, skew-symmetric $J = \begin{bmatrix} 0 & 1 \\ -1 & 0
\end{bmatrix}$, $R = I_2 \succ 0$, and $G = 0$. -/
theorem isAsymptoticallyStable_quadraticPHS_witness :
    ∃ (S : PortHamiltonianSystem (Fin 2) (Fin 2)) (x_eq : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 1 S.H ∧ IsStrictLocalMin S.H x_eq ∧
        (∃ ε > 0, ∀ x ∈ Metric.closedBall x_eq ε \ {x_eq}, ∇ S.H x ≠ 0) ∧
        ContinuousAt S.R x_eq ∧ (S.R x_eq).PosDef ∧
        S.IsAsymptoticallyStable x_eq := by
  let J₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  have hJ₀ : J₀ᵀ = -J₀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J₀]
  have hpos2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := posDef_one
  let S : PortHamiltonianSystem (Fin 2) (Fin 2) :=
    { H := fun x ↦ ‖x‖ ^ 2
      J := fun _ ↦ J₀
      R := fun _ ↦ 1
      G := fun _ ↦ 0
      hamiltonian_nonneg := fun x ↦ sq_nonneg ‖x‖
      skewSymmetric_J := fun _ ↦ hJ₀
      posSemidef_R := fun _ ↦ hpos2.posSemidef }
  have hH : ContDiff ℝ 1 S.H := contDiff_norm_sq
  have hmin : IsStrictLocalMin S.H 0 := isStrictLocalMin_norm_sq
  have hiso : ∃ ε > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε \ {0},
      ∇ S.H x ≠ 0 :=
    exists_puncturedBall_gradient_norm_sq_ne_zero
  have hR_cont : ContinuousAt S.R 0 := continuousAt_const
  exact ⟨S, 0, hH, hmin, hiso, hR_cont, hpos2,
    S.isAsymptoticallyStable_of_isStrictLocalMin_of_posDef hH hmin hiso hR_cont hpos2⟩

end CounterexampleAndWitness

end

end Papers.arxiv_2604_13297
