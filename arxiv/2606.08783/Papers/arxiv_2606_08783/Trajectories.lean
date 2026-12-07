module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_08783.Defs
public import Papers.arxiv_2606_08783.ParamSchedule
public import Papers.arxiv_2606_08783.PolarOrth

import Mathlib.Topology.Instances.Matrix

/-!
# Closed-Loop OptMuon-A and OptMuon-I Trajectories and Filtration Adaptedness

Formalization of Algorithm 1 (`alg:main`, Option A with $q = 1 / 2$ and Option I with $q = 2 / 3$),
the recurrence equations for iterates, stochastic gradients, momentum matrices, and adaptive
step-size schedules, and filtration predictability/adaptedness with respect to `sampleFiltration`
from Section 4 of Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for
Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1).

## Main declarations

* `Papers.arxiv_2606_08783.optMuonAX`, `Papers.arxiv_2606_08783.optMuonAM`,
  `Papers.arxiv_2606_08783.optMuonAG`, `Papers.arxiv_2606_08783.optMuonAAlpha`,
  `Papers.arxiv_2606_08783.optMuonAGamma`, `Papers.arxiv_2606_08783.optMuonAV`,
  `Papers.arxiv_2606_08783.optMuonAS`, `Papers.arxiv_2606_08783.optMuonAGammaBar`,
  `Papers.arxiv_2606_08783.optMuonAEps`: Option A trajectory, recurrence equations, and
  `sampleFiltration` adaptedness/predictability API.
* `Papers.arxiv_2606_08783.optMuonIX`, `Papers.arxiv_2606_08783.optMuonIM`,
  `Papers.arxiv_2606_08783.optMuonIG`, `Papers.arxiv_2606_08783.optMuonIGPrev`,
  `Papers.arxiv_2606_08783.optMuonIAlpha`, `Papers.arxiv_2606_08783.optMuonIGamma`,
  `Papers.arxiv_2606_08783.optMuonIS`, `Papers.arxiv_2606_08783.optMuonIEps`,
  `Papers.arxiv_2606_08783.optMuonIEpsPrev`: Option I trajectory, recurrence equations, and
  `sampleFiltration` adaptedness/predictability API.

## Source correspondence

* `alg:main` (`main.tex:478-598`): `optMuonAX`, `optMuonAM`, `optMuonAG`, `optMuonAAlpha`,
  `optMuonAGamma`, `optMuonIX`, `optMuonIM`, `optMuonIG`, `optMuonIGPrev`, `optMuonIAlpha`,
  `optMuonIGamma`, and their recurrence/adaptedness theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. OptMuon-A Trajectory and Adaptedness (`q = 1 / 2`) -/

private structure OptMuonAState (m n : ℕ) where
  XNext : Matrix (Fin m) (Fin n) ℝ
  M : Matrix (Fin m) (Fin n) ℝ
  G : Matrix (Fin m) (Fin n) ℝ
  gamma : ℝ
  cumVM : ℝ
  maxG2 : ℝ
  sumG2 : ℝ

private noncomputable def optMuonARec {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → OptMuonAState m n
  | 0, _ => ⟨X₁, 0, 0, 0, 0, 0, 0⟩
  | k + 1, ω =>
    let prev := optMuonARec sgrad orth θ X₁ ξ k ω
    let X_curr := prev.XNext
    let G_curr := sgrad X_curr (ξ (k + 1) ω)
    let α_curr := ((1 + prev.maxG2) / (1 + prev.sumG2)) ^ (1 / 2 : ℝ)
    let M_curr := G_curr + (1 - α_curr) • prev.M
    let cum_curr := prev.cumVM + α_curr * ‖M_curr‖ ^ 2
    let γ_curr := min (α_curr ^ 2) (α_curr * (1 + cum_curr) ^ (-(1 / 2 : ℝ)))
    let X_next := X_curr - (θ * γ_curr * ‖M_curr‖) • orth M_curr
    let maxG2_curr := max prev.maxG2 (‖G_curr‖ ^ 2)
    let sumG2_curr := prev.sumG2 + ‖G_curr‖ ^ 2
    ⟨X_next, M_curr, G_curr, γ_curr, cum_curr, maxG2_curr, sumG2_curr⟩

/-- Iterate $X_t$ of OptMuon-A (`q = 1 / 2`), with $X_0 = X_1$. -/
noncomputable def optMuonAX {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  match t with
  | 0 => X₁
  | k + 1 => (optMuonARec sgrad orth θ X₁ ξ k ω).XNext

/-- Stochastic gradient $G_t = \nabla f(X_t; \xi_t)$ of OptMuon-A for $t \ge 1$ ($G_0 = 0$). -/
noncomputable def optMuonAG {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  (optMuonARec sgrad orth θ X₁ ξ t ω).G

/-- Lagged scalar coefficient $\alpha_t = \rho_{t-1}$ of OptMuon-A (`q = 1 / 2`), with
$\alpha_0 = \alpha_1 = 1$. -/
noncomputable def optMuonAAlpha {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  rho (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) (1 / 2) (t - 1)

/-- Momentum matrix $M_t = G_t + (1 - \alpha_t) M_{t-1}$ of OptMuon-A, with $M_0 = 0$. -/
noncomputable def optMuonAM {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  (optMuonARec sgrad orth θ X₁ ξ t ω).M

/-- Step-size factor
$\gamma_t = \min\{\alpha_t^2, \alpha_t (1 + \sum_{j=1}^t \alpha_j \|M_j\|_F^2)^{-1/2}\}$
of OptMuon-A, with $\gamma_0 = 0$. -/
noncomputable def optMuonAGamma {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  (optMuonARec sgrad orth θ X₁ ξ t ω).gamma

/-- Scaled momentum $V_t := \alpha_t M_t$ of OptMuon-A. -/
noncomputable def optMuonAV {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  optMuonAAlpha sgrad orth θ X₁ ξ t ω • optMuonAM sgrad orth θ X₁ ξ t ω

/-- Tracking error $S_t := V_t - \nabla f(X_t)$ of OptMuon-A. -/
noncomputable def optMuonAS {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  optMuonAV sgrad orth θ X₁ ξ t ω - gradf (optMuonAX sgrad orth θ X₁ ξ t ω)

/-- Scaled step-size factor $\bar{\gamma}_t := \gamma_t / \alpha_t$ of OptMuon-A. -/
noncomputable def optMuonAGammaBar {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  optMuonAGamma sgrad orth θ X₁ ξ t ω / optMuonAAlpha sgrad orth θ X₁ ξ t ω

/-- Stochastic gradient noise $\varepsilon_t := G_t - \nabla f(X_t)$ of OptMuon-A. -/
noncomputable def optMuonAEps {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  optMuonAG sgrad orth θ X₁ ξ t ω - gradf (optMuonAX sgrad orth θ X₁ ξ t ω)

private lemma optMuonARec_maxG2_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    (optMuonARec sgrad orth θ X₁ ξ k ω).maxG2 =
      runningMaxSq (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) k := by
  induction k with
  | zero => simp [optMuonARec]
  | succ j ih =>
    simp only [optMuonARec, runningMaxSq_succ, ih, optMuonAG]

private lemma optMuonARec_sumG2_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    (optMuonARec sgrad orth θ X₁ ξ k ω).sumG2 =
      runningSumSq (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) k := by
  induction k with
  | zero => simp [optMuonARec]
  | succ j ih =>
    rw [runningSumSq_succ]
    simp only [optMuonARec, ih, optMuonAG]

private lemma optMuonARec_alpha_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    ((1 + (optMuonARec sgrad orth θ X₁ ξ k ω).maxG2) /
      (1 + (optMuonARec sgrad orth θ X₁ ξ k ω).sumG2)) ^ (1 / 2 : ℝ) =
      optMuonAAlpha sgrad orth θ X₁ ξ (k + 1) ω := by
  rw [optMuonARec_maxG2_eq, optMuonARec_sumG2_eq, optMuonAAlpha, Nat.add_sub_cancel, rho_def]

/-- Initial convention $X_0 = X_1$ for OptMuon-A. -/
@[simp, grind =]
theorem optMuonAX_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonAX sgrad orth θ X₁ ξ 0 ω = X₁ := by rfl

/-- Initial iterate $X_1$ of OptMuon-A. -/
@[simp, grind =]
theorem optMuonAX_one {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonAX sgrad orth θ X₁ ξ 1 ω = X₁ := by rfl

/-- Initial momentum $M_0 = 0$ of OptMuon-A. -/
@[simp, grind =]
theorem optMuonAM_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonAM sgrad orth θ X₁ ξ 0 ω = 0 := by rfl

/-- Dummy gradient $G_0 = 0$ at index `0` for OptMuon-A. -/
@[simp, grind =]
theorem optMuonAG_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonAG sgrad orth θ X₁ ξ 0 ω = 0 := by rfl

/-- Dummy step-size factor $\gamma_0 = 0$ at index `0` for OptMuon-A. -/
@[simp, grind =]
theorem optMuonAGamma_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonAGamma sgrad orth θ X₁ ξ 0 ω = 0 := by rfl

/-- Initial scalar coefficient $\alpha_0 = 1$ for OptMuon-A. -/
@[simp, grind =]
theorem optMuonAAlpha_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonAAlpha sgrad orth θ X₁ ξ 0 ω = 1 := by
  simp [optMuonAAlpha]

/-- First-step scalar coefficient $\alpha_1 = 1$ for OptMuon-A. -/
@[simp, grind =]
theorem optMuonAAlpha_one {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonAAlpha sgrad orth θ X₁ ξ 1 ω = 1 := by
  simp [optMuonAAlpha]

/-- Definition of `optMuonAAlpha` via `rho`. -/
theorem optMuonAAlpha_eq_rho {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAAlpha sgrad orth θ X₁ ξ t ω =
      rho (fun i ↦ ‖optMuonAG sgrad orth θ X₁ ξ i ω‖) (1 / 2) (t - 1) := by rfl

/-- Stochastic gradient equation $G_t = \nabla f(X_t; \xi_t)$ for $t \ge 1$ in OptMuon-A. -/
theorem optMuonAG_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonAG sgrad orth θ X₁ ξ t ω = sgrad (optMuonAX sgrad orth θ X₁ ξ t ω) (ξ t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Momentum update $M_t = G_t + (1 - \alpha_t) M_{t-1}$ for $t \ge 1$ in OptMuon-A. -/
theorem optMuonAM_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonAM sgrad orth θ X₁ ξ t ω =
      optMuonAG sgrad orth θ X₁ ξ t ω +
        (1 - optMuonAAlpha sgrad orth θ X₁ ξ t ω) • optMuonAM sgrad orth θ X₁ ξ (t - 1) ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel, optMuonAM, optMuonAG, optMuonARec]
  rw [optMuonARec_alpha_eq]

private lemma optMuonARec_cumVM_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    (optMuonARec sgrad orth θ X₁ ξ t ω).cumVM =
      ∑ j ∈ Icc 1 t,
        optMuonAAlpha sgrad orth θ X₁ ξ j ω * ‖optMuonAM sgrad orth θ X₁ ξ j ω‖ ^ 2 := by
  induction t with
  | zero => simp [optMuonARec]
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k)]
    change (optMuonARec sgrad orth θ X₁ ξ k ω).cumVM +
        ((1 + (optMuonARec sgrad orth θ X₁ ξ k ω).maxG2) /
          (1 + (optMuonARec sgrad orth θ X₁ ξ k ω).sumG2)) ^ (1 / 2 : ℝ) *
          ‖optMuonAM sgrad orth θ X₁ ξ (k + 1) ω‖ ^ 2 = _
    rw [ih, optMuonARec_alpha_eq]
    ring

/-- Step-size formula
$\gamma_t = \min\{\alpha_t^2, \alpha_t (1 + \sum_{j=1}^t \alpha_j \|M_j\|_F^2)^{-1/2}\}$
for $t \ge 1$ in OptMuon-A. -/
theorem optMuonAGamma_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonAGamma sgrad orth θ X₁ ξ t ω =
      min (optMuonAAlpha sgrad orth θ X₁ ξ t ω ^ 2)
        (optMuonAAlpha sgrad orth θ X₁ ξ t ω *
          (1 + ∑ j ∈ Icc 1 t,
            optMuonAAlpha sgrad orth θ X₁ ξ j ω * ‖optMuonAM sgrad orth θ X₁ ξ j ω‖ ^ 2) ^
            (-(1 / 2 : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hcum := optMuonARec_cumVM_eq sgrad orth θ X₁ ξ (k + 1) ω
  rw [← hcum]
  change min ((((1 + (optMuonARec sgrad orth θ X₁ ξ k ω).maxG2) /
        (1 + (optMuonARec sgrad orth θ X₁ ξ k ω).sumG2)) ^ (1 / 2 : ℝ)) ^ 2)
      (((1 + (optMuonARec sgrad orth θ X₁ ξ k ω).maxG2) /
        (1 + (optMuonARec sgrad orth θ X₁ ξ k ω).sumG2)) ^ (1 / 2 : ℝ) *
        (1 + (optMuonARec sgrad orth θ X₁ ξ (k + 1) ω).cumVM) ^ (-(1 / 2 : ℝ))) = _
  rw [optMuonARec_alpha_eq]

/-- Orthogonalized iterate update $X_{t+1} = X_t - \theta \gamma_t \|M_t\|_F \mathrm{Orth}(M_t)$
for all $t \in \mathbb{N}$ in OptMuon-A. -/
theorem optMuonAX_succ {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAX sgrad orth θ X₁ ξ (t + 1) ω =
      optMuonAX sgrad orth θ X₁ ξ t ω -
        (θ * optMuonAGamma sgrad orth θ X₁ ξ t ω * ‖optMuonAM sgrad orth θ X₁ ξ t ω‖) •
          orth (optMuonAM sgrad orth θ X₁ ξ t ω) := by
  cases t with
  | zero => simp [optMuonAX, optMuonAGamma, optMuonAM, optMuonARec]
  | succ k => rfl

/-- Evaluation of `optMuonAV`: $V_t = \alpha_t M_t$. -/
@[simp, grind =]
theorem optMuonAV_apply {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAV sgrad orth θ X₁ ξ t ω =
      optMuonAAlpha sgrad orth θ X₁ ξ t ω • optMuonAM sgrad orth θ X₁ ξ t ω := by rfl

/-- Evaluation of `optMuonAS`: $S_t = V_t - \nabla f(X_t)$. -/
@[simp, grind =]
theorem optMuonAS_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAS gradf sgrad orth θ X₁ ξ t ω =
      optMuonAV sgrad orth θ X₁ ξ t ω - gradf (optMuonAX sgrad orth θ X₁ ξ t ω) := by rfl

/-- Evaluation of `optMuonAGammaBar`: $\bar{\gamma}_t = \gamma_t / \alpha_t$. -/
@[simp, grind =]
theorem optMuonAGammaBar_apply {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAGammaBar sgrad orth θ X₁ ξ t ω =
      optMuonAGamma sgrad orth θ X₁ ξ t ω / optMuonAAlpha sgrad orth θ X₁ ξ t ω := by rfl

/-- Evaluation of `optMuonAEps`: $\varepsilon_t = G_t - \nabla f(X_t)$. -/
@[simp, grind =]
theorem optMuonAEps_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonAEps gradf sgrad orth θ X₁ ξ t ω =
      optMuonAG sgrad orth θ X₁ ξ t ω - gradf (optMuonAX sgrad orth θ X₁ ξ t ω) := by rfl

private lemma measurable_rho_at {Ω : Type*} {m' : MeasurableSpace Ω}
    {g : ℕ → Ω → ℝ} (q : ℝ) :
    ∀ k, (∀ i, 1 ≤ i → i ≤ k → Measurable[m'] (g i)) →
      Measurable[m'] (fun ω ↦ rho (fun i ↦ g i ω) q k) := by
  intro k hg
  have hmax : Measurable[m'] (fun ω ↦ runningMaxSq (fun i ↦ g i ω) k) := by
    induction k with
    | zero => simp [measurable_const]
    | succ j ih =>
      simp only [runningMaxSq_succ]
      exact (ih fun i hi1 hij ↦ hg i hi1 (hij.trans (Nat.le_succ j))).max
        ((hg (j + 1) (by omega) le_rfl).pow_const 2)
  have hsum : Measurable[m'] (fun ω ↦ runningSumSq (fun i ↦ g i ω) k) := by
    simp only [runningSumSq_def]
    exact Finset.measurable_sum (Icc 1 k) fun i hi ↦
      (hg i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2).pow_const 2
  simp only [rho_def]
  exact (((measurable_const.add hmax).div (measurable_const.add hsum)).pow_const q)

private lemma optMuonARec_adapted {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) :
    ∀ k,
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ k ω).XNext) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ k ω).M) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ k ω).G) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ k ω).gamma) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ k ω).cumVM) ∧
      Measurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ k ω).maxG2) ∧
      Measurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ k ω).sumG2) := by
  set ℱ := sampleFiltration ξ hξ
  intro k
  induction k with
  | zero =>
    exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const,
      stronglyMeasurable_const, stronglyMeasurable_const, measurable_const, measurable_const⟩
  | succ j hj =>
    have hle : ℱ j ≤ ℱ (j + 1) := ℱ.mono (Nat.le_succ j)
    have hX_curr : StronglyMeasurable[ℱ j]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ j ω).XNext) := hj.1
    have hM_prev : StronglyMeasurable[ℱ j]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ j ω).M) := hj.2.1
    have hcum_prev : StronglyMeasurable[ℱ j]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ j ω).cumVM) := hj.2.2.2.2.1
    have hmax_prev : Measurable[ℱ j]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ j ω).maxG2) := hj.2.2.2.2.2.1
    have hsum_prev : Measurable[ℱ j]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ j ω).sumG2) := hj.2.2.2.2.2.2
    have hα_meas : Measurable[ℱ j] (fun ω ↦
        ((1 + (optMuonARec sgrad orth θ X₁ ξ j ω).maxG2) /
          (1 + (optMuonARec sgrad orth θ X₁ ξ j ω).sumG2)) ^ (1 / 2 : ℝ)) :=
      (((measurable_const.add hmax_prev).div (measurable_const.add hsum_prev)).pow_const (1 / 2))
    have hα_sm : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦
        ((1 + (optMuonARec sgrad orth θ X₁ ξ j ω).maxG2) /
          (1 + (optMuonARec sgrad orth θ X₁ ξ j ω).sumG2)) ^ (1 / 2 : ℝ)) :=
      (hα_meas.mono hle le_rfl).stronglyMeasurable
    have hξ_next : Measurable[ℱ (j + 1)] (ξ (j + 1)) :=
      measurable_sampleFiltration_self ξ hξ (Nat.succ_le_succ (Nat.zero_le j))
    have hG_curr : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).G) :=
      stronglyMeasurable_of_measurable_matrix
        (hsgrad_meas.comp (((hX_curr.mono hle).measurable).prodMk hξ_next))
    have hM_curr : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).M) :=
      hG_curr.add ((stronglyMeasurable_const.sub hα_sm).smul (hM_prev.mono hle))
    have hnormM : Measurable[ℱ (j + 1)]
        (fun ω ↦ ‖(optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).M‖) :=
      measurable_frobenius_norm hM_curr.measurable
    have hcum_curr : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).cumVM) :=
      (hcum_prev.mono hle).add (hα_sm.mul (hnormM.pow_const 2).stronglyMeasurable)
    have hγ_curr : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).gamma) := by
      have hm : Measurable[ℱ (j + 1)]
          (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).gamma) :=
        ((hα_meas.mono hle le_rfl).pow_const 2).min
          ((hα_meas.mono hle le_rfl).mul
            ((measurable_const.add hcum_curr.measurable).pow_const (-(1 / 2 : ℝ))))
      exact hm.stronglyMeasurable
    have horthM : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ orth ((optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).M)) :=
      stronglyMeasurable_of_measurable_matrix (horth_meas.comp hM_curr.measurable)
    have hX_next : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).XNext) :=
      (hX_curr.mono hle).sub
        (((stronglyMeasurable_const.mul hγ_curr).mul hnormM.stronglyMeasurable).smul horthM)
    have hnormG : Measurable[ℱ (j + 1)]
        (fun ω ↦ ‖(optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).G‖) :=
      measurable_frobenius_norm hG_curr.measurable
    have hmax_curr : Measurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).maxG2) :=
      (hmax_prev.mono hle le_rfl).max (hnormG.pow_const 2)
    have hsum_curr : Measurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonARec sgrad orth θ X₁ ξ (j + 1) ω).sumG2) :=
      (hsum_prev.mono hle le_rfl).add (hnormG.pow_const 2)
    exact ⟨hX_next, hM_curr, hG_curr, hγ_curr, hcum_curr, hmax_curr, hsum_curr⟩

/-- Predictability of $X_t$ in OptMuon-A: $X_t$ is $\mathcal{F}_{t-1}$-strongly measurable. -/
theorem stronglyMeasurable_optMuonAX {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ (t - 1)] (optMuonAX sgrad orth θ X₁ ξ t) := by
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ k => exact (optMuonARec_adapted hsgrad_meas horth_meas θ X₁ hξ k).1

/-- Adaptedness of $G_t$ in OptMuon-A. -/
theorem stronglyMeasurable_optMuonAG {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonAG sgrad orth θ X₁ ξ t) :=
  (optMuonARec_adapted hsgrad_meas horth_meas θ X₁ hξ t).2.2.1

/-- Adaptedness of $M_t$ in OptMuon-A. -/
theorem stronglyMeasurable_optMuonAM {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonAM sgrad orth θ X₁ ξ t) :=
  (optMuonARec_adapted hsgrad_meas horth_meas θ X₁ hξ t).2.1

/-- Adaptedness of $\gamma_t$ in OptMuon-A. -/
theorem stronglyMeasurable_optMuonAGamma {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonAGamma sgrad orth θ X₁ ξ t) :=
  (optMuonARec_adapted hsgrad_meas horth_meas θ X₁ hξ t).2.2.2.1

/-- Predictability of $\alpha_t$ in OptMuon-A: $\alpha_t$ is $\mathcal{F}_{t-1}$-strongly
measurable. -/
theorem stronglyMeasurable_optMuonAAlpha {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ (t - 1)] (optMuonAAlpha sgrad orth θ X₁ ξ t) := by
  refine (measurable_rho_at (1 / 2) (t - 1) fun i _ hik ↦ ?_).stronglyMeasurable
  exact measurable_frobenius_norm
    (((stronglyMeasurable_optMuonAG hsgrad_meas horth_meas θ X₁ hξ i).mono
      ((sampleFiltration ξ hξ).mono hik)).measurable)

/-! ### 2. OptMuon-I Trajectory and Adaptedness (`q = 2 / 3`) -/

private structure OptMuonIState (m n : ℕ) where
  XPrev : Matrix (Fin m) (Fin n) ℝ
  XNext : Matrix (Fin m) (Fin n) ℝ
  M : Matrix (Fin m) (Fin n) ℝ
  G : Matrix (Fin m) (Fin n) ℝ
  GPrev : Matrix (Fin m) (Fin n) ℝ
  gamma : ℝ
  cumM : ℝ
  maxG2 : ℝ
  sumG2 : ℝ

private noncomputable def optMuonIRec {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → OptMuonIState m n
  | 0, _ => ⟨X₁, X₁, 0, 0, 0, 0, 0, 0, 0⟩
  | k + 1, ω =>
    let prev := optMuonIRec sgrad orth θ X₁ ξ k ω
    let X_prev := prev.XPrev
    let X_curr := prev.XNext
    let G_curr := sgrad X_curr (ξ (k + 1) ω)
    let G_prev := sgrad X_prev (ξ (k + 1) ω)
    let α_curr := ((1 + prev.maxG2) / (1 + prev.sumG2)) ^ (2 / 3 : ℝ)
    let M_curr := (1 - α_curr) • (prev.M - G_prev) + G_curr
    let cum_curr := prev.cumM + (Real.sqrt α_curr)⁻¹ * ‖M_curr‖ ^ 2
    let γ_curr := min (Real.sqrt α_curr) ((1 + cum_curr) ^ (-(1 / 2 : ℝ)))
    let X_next := X_curr - (θ * γ_curr * ‖M_curr‖) • orth M_curr
    let maxG2_curr := max prev.maxG2 (‖G_curr‖ ^ 2)
    let sumG2_curr := prev.sumG2 + ‖G_curr‖ ^ 2
    ⟨X_curr, X_next, M_curr, G_curr, G_prev, γ_curr, cum_curr, maxG2_curr, sumG2_curr⟩

/-- Iterate $X_t$ of OptMuon-I (`q = 2 / 3`), with $X_0 = X_1$. -/
noncomputable def optMuonIX {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  match t with
  | 0 => X₁
  | k + 1 => (optMuonIRec sgrad orth θ X₁ ξ k ω).XNext

/-- Current stochastic gradient $G_t = \nabla f(X_t; \xi_t)$ of OptMuon-I ($G_0 = 0$). -/
noncomputable def optMuonIG {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  (optMuonIRec sgrad orth θ X₁ ξ t ω).G

/-- Anchor stochastic gradient $G'_t = \nabla f(X_{t-1}; \xi_t)$ of OptMuon-I ($G'_0 = 0$). -/
noncomputable def optMuonIGPrev {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  (optMuonIRec sgrad orth θ X₁ ξ t ω).GPrev

/-- Lagged scalar coefficient $\alpha_t = \rho_{t-1}$ of OptMuon-I (`q = 2 / 3`), with
$\alpha_0 = \alpha_1 = 1$. -/
noncomputable def optMuonIAlpha {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  rho (fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖) (2 / 3) (t - 1)

/-- STORM-type recursive momentum $M_t = (1 - \alpha_t)(M_{t-1} - \nabla f(X_{t-1}; \xi_t)) + G_t$
of OptMuon-I, with $M_0 = 0$. -/
noncomputable def optMuonIM {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  (optMuonIRec sgrad orth θ X₁ ξ t ω).M

/-- Step-size factor
$\gamma_t = \min\{\sqrt{\alpha_t}, (1 + \sum_{j=1}^t \alpha_j^{-1/2} \|M_j\|_F^2)^{-1/2}\}$
of OptMuon-I, with $\gamma_0 = 0$. -/
noncomputable def optMuonIGamma {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) : ℝ :=
  (optMuonIRec sgrad orth θ X₁ ξ t ω).gamma

/-- Tracking error $S_t := M_t - \nabla f(X_t)$ of OptMuon-I. -/
noncomputable def optMuonIS {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  optMuonIM sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ t ω)

/-- Current stochastic gradient noise $\varepsilon_t := G_t - \nabla f(X_t)$ of OptMuon-I. -/
noncomputable def optMuonIEps {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  optMuonIG sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ t ω)

/-- Anchor stochastic gradient noise
$\varepsilon'_t := \nabla f(X_{t-1}; \xi_t) - \nabla f(X_{t-1})$ of OptMuon-I. -/
noncomputable def optMuonIEpsPrev {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  optMuonIGPrev sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω)

private lemma optMuonIRec_maxG2_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    (optMuonIRec sgrad orth θ X₁ ξ k ω).maxG2 =
      runningMaxSq (fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖) k := by
  induction k with
  | zero => simp [optMuonIRec]
  | succ j ih =>
    simp only [optMuonIRec, runningMaxSq_succ, ih, optMuonIG]

private lemma optMuonIRec_sumG2_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    (optMuonIRec sgrad orth θ X₁ ξ k ω).sumG2 =
      runningSumSq (fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖) k := by
  induction k with
  | zero => simp [optMuonIRec]
  | succ j ih =>
    rw [runningSumSq_succ]
    simp only [optMuonIRec, ih, optMuonIG]

private lemma optMuonIRec_alpha_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    ((1 + (optMuonIRec sgrad orth θ X₁ ξ k ω).maxG2) /
      (1 + (optMuonIRec sgrad orth θ X₁ ξ k ω).sumG2)) ^ (2 / 3 : ℝ) =
      optMuonIAlpha sgrad orth θ X₁ ξ (k + 1) ω := by
  rw [optMuonIRec_maxG2_eq, optMuonIRec_sumG2_eq, optMuonIAlpha, Nat.add_sub_cancel, rho_def]

/-- Initial convention $X_0 = X_1$ for OptMuon-I. -/
@[simp, grind =]
theorem optMuonIX_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonIX sgrad orth θ X₁ ξ 0 ω = X₁ := by rfl

/-- Initial iterate $X_1$ of OptMuon-I. -/
@[simp, grind =]
theorem optMuonIX_one {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonIX sgrad orth θ X₁ ξ 1 ω = X₁ := by rfl

/-- Initial momentum $M_0 = 0$ of OptMuon-I. -/
@[simp, grind =]
theorem optMuonIM_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonIM sgrad orth θ X₁ ξ 0 ω = 0 := by rfl

/-- Dummy gradient $G_0 = 0$ at index `0` for OptMuon-I. -/
@[simp, grind =]
theorem optMuonIG_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonIG sgrad orth θ X₁ ξ 0 ω = 0 := by rfl

/-- Dummy anchor gradient $G'_0 = 0$ at index `0` for OptMuon-I. -/
@[simp, grind =]
theorem optMuonIGPrev_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonIGPrev sgrad orth θ X₁ ξ 0 ω = 0 := by rfl

/-- Dummy step-size factor $\gamma_0 = 0$ at index `0` for OptMuon-I. -/
@[simp, grind =]
theorem optMuonIGamma_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonIGamma sgrad orth θ X₁ ξ 0 ω = 0 := by rfl

/-- Initial scalar coefficient $\alpha_0 = 1$ for OptMuon-I. -/
@[simp, grind =]
theorem optMuonIAlpha_zero {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonIAlpha sgrad orth θ X₁ ξ 0 ω = 1 := by
  simp [optMuonIAlpha]

/-- First-step scalar coefficient $\alpha_1 = 1$ for OptMuon-I. -/
@[simp, grind =]
theorem optMuonIAlpha_one {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    optMuonIAlpha sgrad orth θ X₁ ξ 1 ω = 1 := by
  simp [optMuonIAlpha]

/-- Definition of `optMuonIAlpha` via `rho`. -/
theorem optMuonIAlpha_eq_rho {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIAlpha sgrad orth θ X₁ ξ t ω =
      rho (fun i ↦ ‖optMuonIG sgrad orth θ X₁ ξ i ω‖) (2 / 3) (t - 1) := by rfl

private lemma optMuonIRec_XPrev_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    (optMuonIRec sgrad orth θ X₁ ξ k ω).XPrev = optMuonIX sgrad orth θ X₁ ξ k ω := by
  cases k <;> rfl

/-- Current stochastic gradient $G_t = \nabla f(X_t; \xi_t)$ for $t \ge 1$ in OptMuon-I. -/
theorem optMuonIG_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonIG sgrad orth θ X₁ ξ t ω = sgrad (optMuonIX sgrad orth θ X₁ ξ t ω) (ξ t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Anchor stochastic gradient $G'_t = \nabla f(X_{t-1}; \xi_t)$ for $t \ge 1$ in OptMuon-I. -/
theorem optMuonIGPrev_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonIGPrev sgrad orth θ X₁ ξ t ω =
      sgrad (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω) (ξ t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [optMuonIGPrev, optMuonIRec, Nat.add_sub_cancel, optMuonIRec_XPrev_eq]

/-- STORM momentum update $M_t = (1 - \alpha_t)(M_{t-1} - G'_t) + G_t$ for $t \ge 1$ in
OptMuon-I. -/
theorem optMuonIM_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonIM sgrad orth θ X₁ ξ t ω =
      (1 - optMuonIAlpha sgrad orth θ X₁ ξ t ω) •
        (optMuonIM sgrad orth θ X₁ ξ (t - 1) ω - optMuonIGPrev sgrad orth θ X₁ ξ t ω) +
        optMuonIG sgrad orth θ X₁ ξ t ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel, optMuonIM, optMuonIG, optMuonIGPrev, optMuonIRec]
  rw [optMuonIRec_alpha_eq]

private lemma optMuonIRec_cumM_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    (optMuonIRec sgrad orth θ X₁ ξ t ω).cumM =
      ∑ j ∈ Icc 1 t,
        (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ *
          ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2 := by
  induction t with
  | zero => simp [optMuonIRec]
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k)]
    change (optMuonIRec sgrad orth θ X₁ ξ k ω).cumM +
        (Real.sqrt (((1 + (optMuonIRec sgrad orth θ X₁ ξ k ω).maxG2) /
          (1 + (optMuonIRec sgrad orth θ X₁ ξ k ω).sumG2)) ^ (2 / 3 : ℝ)))⁻¹ *
          ‖optMuonIM sgrad orth θ X₁ ξ (k + 1) ω‖ ^ 2 = _
    rw [ih, optMuonIRec_alpha_eq]
    ring

/-- Step-size formula
$\gamma_t = \min\{\sqrt{\alpha_t}, (1 + \sum_{j=1}^t \alpha_j^{-1/2} \|M_j\|_F^2)^{-1/2}\}$
for $t \ge 1$ in OptMuon-I. -/
theorem optMuonIGamma_eq {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optMuonIGamma sgrad orth θ X₁ ξ t ω =
      min (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ t ω))
        ((1 + ∑ j ∈ Icc 1 t,
          (Real.sqrt (optMuonIAlpha sgrad orth θ X₁ ξ j ω))⁻¹ *
            ‖optMuonIM sgrad orth θ X₁ ξ j ω‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hcum := optMuonIRec_cumM_eq sgrad orth θ X₁ ξ (k + 1) ω
  rw [← hcum]
  change min (Real.sqrt (((1 + (optMuonIRec sgrad orth θ X₁ ξ k ω).maxG2) /
        (1 + (optMuonIRec sgrad orth θ X₁ ξ k ω).sumG2)) ^ (2 / 3 : ℝ)))
      ((1 + (optMuonIRec sgrad orth θ X₁ ξ (k + 1) ω).cumM) ^ (-(1 / 2 : ℝ))) = _
  rw [optMuonIRec_alpha_eq]

/-- Orthogonalized iterate update $X_{t+1} = X_t - \theta \gamma_t \|M_t\|_F \mathrm{Orth}(M_t)$
for all $t \in \mathbb{N}$ in OptMuon-I. -/
theorem optMuonIX_succ {m n : ℕ} {Ξ Ω : Type*}
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIX sgrad orth θ X₁ ξ (t + 1) ω =
      optMuonIX sgrad orth θ X₁ ξ t ω -
        (θ * optMuonIGamma sgrad orth θ X₁ ξ t ω * ‖optMuonIM sgrad orth θ X₁ ξ t ω‖) •
          orth (optMuonIM sgrad orth θ X₁ ξ t ω) := by
  cases t with
  | zero => simp [optMuonIX, optMuonIGamma, optMuonIM, optMuonIRec]
  | succ k => rfl

/-- Evaluation of `optMuonIS`: $S_t = M_t - \nabla f(X_t)$. -/
@[simp, grind =]
theorem optMuonIS_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIS gradf sgrad orth θ X₁ ξ t ω =
      optMuonIM sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ t ω) := by rfl

/-- Evaluation of `optMuonIEps`: $\varepsilon_t = G_t - \nabla f(X_t)$. -/
@[simp, grind =]
theorem optMuonIEps_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIEps gradf sgrad orth θ X₁ ξ t ω =
      optMuonIG sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ t ω) := by rfl

/-- Evaluation of `optMuonIEpsPrev`: $\varepsilon'_t = G'_t - \nabla f(X_{t-1})$. -/
@[simp, grind =]
theorem optMuonIEpsPrev_apply {m n : ℕ} {Ξ Ω : Type*}
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ)
    (orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    optMuonIEpsPrev gradf sgrad orth θ X₁ ξ t ω =
      optMuonIGPrev sgrad orth θ X₁ ξ t ω - gradf (optMuonIX sgrad orth θ X₁ ξ (t - 1) ω) := by
  rfl

private lemma optMuonIRec_adapted {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) :
    ∀ k,
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).XPrev) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).XNext) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).M) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).G) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).GPrev) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).gamma) ∧
      StronglyMeasurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).cumM) ∧
      Measurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).maxG2) ∧
      Measurable[sampleFiltration ξ hξ k]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ k ω).sumG2) := by
  set ℱ := sampleFiltration ξ hξ
  intro k
  induction k with
  | zero =>
    exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const,
      stronglyMeasurable_const, stronglyMeasurable_const, stronglyMeasurable_const,
      stronglyMeasurable_const, measurable_const, measurable_const⟩
  | succ j hj =>
    have hle : ℱ j ≤ ℱ (j + 1) := ℱ.mono (Nat.le_succ j)
    have hX_prev : StronglyMeasurable[ℱ j]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ j ω).XPrev) := hj.1
    have hX_curr : StronglyMeasurable[ℱ j]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ j ω).XNext) := hj.2.1
    have hM_prev : StronglyMeasurable[ℱ j]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ j ω).M) := hj.2.2.1
    have hcum_prev : StronglyMeasurable[ℱ j]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ j ω).cumM) := hj.2.2.2.2.2.2.1
    have hmax_prev : Measurable[ℱ j]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ j ω).maxG2) := hj.2.2.2.2.2.2.2.1
    have hsum_prev : Measurable[ℱ j]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ j ω).sumG2) := hj.2.2.2.2.2.2.2.2
    have hα_meas : Measurable[ℱ j] (fun ω ↦
        ((1 + (optMuonIRec sgrad orth θ X₁ ξ j ω).maxG2) /
          (1 + (optMuonIRec sgrad orth θ X₁ ξ j ω).sumG2)) ^ (2 / 3 : ℝ)) :=
      (((measurable_const.add hmax_prev).div (measurable_const.add hsum_prev)).pow_const (2 / 3))
    have hα_sm : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦
        ((1 + (optMuonIRec sgrad orth θ X₁ ξ j ω).maxG2) /
          (1 + (optMuonIRec sgrad orth θ X₁ ξ j ω).sumG2)) ^ (2 / 3 : ℝ)) :=
      (hα_meas.mono hle le_rfl).stronglyMeasurable
    have hξ_next : Measurable[ℱ (j + 1)] (ξ (j + 1)) :=
      measurable_sampleFiltration_self ξ hξ (Nat.succ_le_succ (Nat.zero_le j))
    have hG_curr : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).G) :=
      stronglyMeasurable_of_measurable_matrix
        (hsgrad_meas.comp (((hX_curr.mono hle).measurable).prodMk hξ_next))
    have hG_prev : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).GPrev) :=
      stronglyMeasurable_of_measurable_matrix
        (hsgrad_meas.comp (((hX_prev.mono hle).measurable).prodMk hξ_next))
    have hM_curr : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).M) :=
      (((stronglyMeasurable_const.sub hα_sm)).smul
        ((hM_prev.mono hle).sub hG_prev)).add hG_curr
    have hnormM : Measurable[ℱ (j + 1)]
        (fun ω ↦ ‖(optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).M‖) :=
      measurable_frobenius_norm hM_curr.measurable
    have hcum_curr : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).cumM) := by
      have hsqinv : Measurable[ℱ (j + 1)] (fun ω ↦
          (Real.sqrt (((1 + (optMuonIRec sgrad orth θ X₁ ξ j ω).maxG2) /
            (1 + (optMuonIRec sgrad orth θ X₁ ξ j ω).sumG2)) ^ (2 / 3 : ℝ)))⁻¹) :=
        ((hα_meas.mono hle le_rfl).sqrt).inv
      exact (hcum_prev.mono hle).add
        (hsqinv.stronglyMeasurable.mul (hnormM.pow_const 2).stronglyMeasurable)
    have hγ_curr : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).gamma) :=
      (((hα_meas.mono hle le_rfl).sqrt).min
        ((measurable_const.add hcum_curr.measurable).pow_const (-(1 / 2 : ℝ)))).stronglyMeasurable
    have horthM : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ orth ((optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).M)) :=
      stronglyMeasurable_of_measurable_matrix (horth_meas.comp hM_curr.measurable)
    have hX_next : StronglyMeasurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).XNext) :=
      (hX_curr.mono hle).sub
        (((stronglyMeasurable_const.mul hγ_curr).mul hnormM.stronglyMeasurable).smul horthM)
    have hnormG : Measurable[ℱ (j + 1)]
        (fun ω ↦ ‖(optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).G‖) :=
      measurable_frobenius_norm hG_curr.measurable
    have hmax_curr : Measurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).maxG2) :=
      (hmax_prev.mono hle le_rfl).max (hnormG.pow_const 2)
    have hsum_curr : Measurable[ℱ (j + 1)]
        (fun ω ↦ (optMuonIRec sgrad orth θ X₁ ξ (j + 1) ω).sumG2) :=
      (hsum_prev.mono hle le_rfl).add (hnormG.pow_const 2)
    exact ⟨hX_curr.mono hle, hX_next, hM_curr, hG_curr, hG_prev, hγ_curr, hcum_curr,
      hmax_curr, hsum_curr⟩

/-- Predictability of $X_t$ in OptMuon-I: $X_t$ is $\mathcal{F}_{t-1}$-strongly measurable. -/
theorem stronglyMeasurable_optMuonIX {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ (t - 1)] (optMuonIX sgrad orth θ X₁ ξ t) := by
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ k => exact (optMuonIRec_adapted hsgrad_meas horth_meas θ X₁ hξ k).2.1

/-- Adaptedness of $G_t$ in OptMuon-I. -/
theorem stronglyMeasurable_optMuonIG {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIG sgrad orth θ X₁ ξ t) :=
  (optMuonIRec_adapted hsgrad_meas horth_meas θ X₁ hξ t).2.2.2.1

/-- Adaptedness of $G'_t$ in OptMuon-I. -/
theorem stronglyMeasurable_optMuonIGPrev {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIGPrev sgrad orth θ X₁ ξ t) :=
  (optMuonIRec_adapted hsgrad_meas horth_meas θ X₁ hξ t).2.2.2.2.1

/-- Adaptedness of $M_t$ in OptMuon-I. -/
theorem stronglyMeasurable_optMuonIM {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIM sgrad orth θ X₁ ξ t) :=
  (optMuonIRec_adapted hsgrad_meas horth_meas θ X₁ hξ t).2.2.1

/-- Adaptedness of $\gamma_t$ in OptMuon-I. -/
theorem stronglyMeasurable_optMuonIGamma {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ t] (optMuonIGamma sgrad orth θ X₁ ξ t) :=
  (optMuonIRec_adapted hsgrad_meas horth_meas θ X₁ hξ t).2.2.2.2.2.1

/-- Predictability of $\alpha_t$ in OptMuon-I: $\alpha_t$ is $\mathcal{F}_{t-1}$-strongly
measurable. -/
theorem stronglyMeasurable_optMuonIAlpha {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {m n : ℕ} {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad)) (horth_meas : Measurable orth)
    (θ : ℝ) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ (t - 1)] (optMuonIAlpha sgrad orth θ X₁ ξ t) := by
  refine (measurable_rho_at (2 / 3) (t - 1) fun i _ hik ↦ ?_).stronglyMeasurable
  exact measurable_frobenius_norm
    (((stronglyMeasurable_optMuonIG hsgrad_meas horth_meas θ X₁ hξ i).mono
      ((sampleFiltration ξ hξ).mono hik)).measurable)

end Papers.arxiv_2606_08783
