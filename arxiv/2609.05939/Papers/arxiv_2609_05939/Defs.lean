module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Rahuldev Ghorai, "A
   structure-preserving implicit-explicit method for a hyperbolic approximation of fourth-order
   PDEs", arXiv:2609.05939, https://arxiv.org/abs/2609.05939. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicGridExt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Basic.Real.Basic

/-!
# Definitions for the Structure-Preserving IMEX Relaxation Scheme (`arXiv:2609.05939`)

This module formalizes the mathematical setup, standing structural assumptions, IMEX numerical
scheme, stability parameter choices, discrete energy, CFL conditions, and well-prepared initial
data definitions from Barthwal and Ghorai, *"A structure-preserving implicit-explicit method for a
hyperbolic approximation of fourth-order PDEs"* (`arXiv:2609.05939`).

## Main declarations

* `Papers.arxiv_2609_05939.ModelParams`, `Papers.arxiv_2609_05939.AssumptionA`:
  physical/potential parameters `M`, `pressure`, `W`, `γ` (`W' = pressure`) and structural bounds
  $(\mathcal{A}.1)$–$(\mathcal{A}.2)$.
* `Papers.arxiv_2609_05939.GridState`: periodic $d$-dimensional grid state
  $\mathbf{U} = (u, \psi, \mathbf{q}, w, \mathbf{p})$ on `(Fin d → ZMod N)`.
* `Papers.arxiv_2609_05939.SchemeParams`, `Papers.arxiv_2609_05939.SchemeParams.canonical`,
  `Papers.arxiv_2609_05939.PredictorStep`, `Papers.arxiv_2609_05939.CorrectorStep`,
  `Papers.arxiv_2609_05939.ImexStep`: the semi-implicit predictor (`eq:semi-imp`) and explicit
  corrector (`eq:expl`) updates.
* `Papers.arxiv_2609_05939.localEnergy`, `Papers.arxiv_2609_05939.discreteEnergy`,
  `Papers.arxiv_2609_05939.continuousEnergy`: per-cell/total discrete and continuous energies
  (`eq:eng_id`, `convex-energy`).
* `Papers.arxiv_2609_05939.CflCondition`, `Papers.arxiv_2609_05939.RepairedCflCondition`:
  stated (`eq:cfl_stability`) and dimension-repaired CFL stability conditions.
* `Papers.arxiv_2609_05939.WellPreparedDiscreteFamily`,
  `Papers.arxiv_2609_05939.WellPreparedFamily`: discrete and continuous well-prepared initial
  data (`def:well-prepared_init`).

## Source correspondence

* `main.tex` (`arXiv:2609.05939`):
  * Assumption 1 (`main.tex:584-591`): `AssumptionA`
  * Eq. (1.6) (`main.tex:563-565`): `continuousEnergy`
  * Eq. (3.1a)–(3.1e) (`main.tex:778-806`): `PredictorStep`
  * Eq. (3.2a)–(3.2e) (`main.tex:812-821`): `CorrectorStep`
  * Definition 3.1 (`main.tex:829-847`):
    `WellPreparedDiscreteFamily`, `WellPreparedFamily`
  * Eq. (3.21) (`main.tex:1044-1049`): `localEnergy`, `discreteEnergy`
  * Eq. (3.22) (`main.tex:1056-1067`): `CflCondition`

## Formalization Notes

None in definitions; see `README.md#formalization-notes` for discrepancies in
Theorem 3.4 (`RepairedCflCondition`) and Lemma 3.6.
-/

public section

open scoped BigOperators ContDiff RealInnerProductSpace
open NumericalAnalysis

namespace Papers.arxiv_2609_05939

/-! ### 1. PDE Coefficients, Potential $W$, and Standing Assumptions $(\mathcal{A})$ -/

/-- Mobility $\mathcal{M}$, pressure $\Pi$, free-energy density $W$ ($W' = \Pi$), and
capillarity coefficient $\gamma > 0$. -/
@[ext]
structure ModelParams where
  /-- Nonlinear mobility $\mathcal{M} : \mathbb{R} \to \mathbb{R}$. -/
  M : ℝ → ℝ
  /-- Lower-order pressure / potential derivative $\Pi : \mathbb{R} \to \mathbb{R}$. -/
  pressure : ℝ → ℝ
  /-- Free-energy potential $W : \mathbb{R} \to \mathbb{R}$ satisfying $W' = \Pi$. -/
  W : ℝ → ℝ
  /-- Capillarity coefficient $\gamma$. -/
  gamma : ℝ
  /-- Positivity of capillarity $\gamma > 0$. -/
  gamma_pos : 0 < gamma
  /-- Antiderivative relation $W'(u) = \Pi(u)$ for all $u \in \mathbb{R}$. -/
  W_deriv : ∀ u : ℝ, HasDerivAt W (pressure u) u

lemma ModelParams.deriv_W (P : ModelParams) (u : ℝ) : deriv P.W u = P.pressure u :=
  (P.W_deriv u).deriv

/-- Standing Assumptions $(\mathcal{A})$ with constants
`L, m0, delta > 0`: $C^\infty(\mathbb{R})$ regularity, bounded derivatives of $\mathcal{M}$ and
$\Pi$, strict positivity $\mathcal{M}(v) > 1/m_0$ on $[0,\infty)$, and convexity lower bound
$\Pi'(v) \ge \delta$ on $[0,\infty)$. -/
structure AssumptionA (P : ModelParams) (L m0 delta : ℝ) : Prop where
  /-- Constant positivity `0 < L`. -/
  L_pos : 0 < L
  /-- Constant positivity `0 < m0`. -/
  m0_pos : 0 < m0
  /-- Constant positivity `0 < delta`. -/
  delta_pos : 0 < delta
  /-- $(\mathcal{A}.1)$ Smoothness $\mathcal{M} \in C^\infty(\mathbb{R})$. -/
  M_smooth : ContDiff ℝ (⊤ : ℕ∞) P.M
  /-- $(\mathcal{A}.1)$ Derivative bound $|\mathcal{M}'(v)| < L$ for $v \in \mathbb{R}$. -/
  M_deriv_lt : ∀ v : ℝ, |deriv P.M v| < L
  /-- $(\mathcal{A}.1)$ Uniform positivity $\mathcal{M}(v) > 1/m_0$ on $[0,\infty)$. -/
  M_pos_on : ∀ v : ℝ, 0 ≤ v → (1 / m0 : ℝ) < P.M v
  /-- $(\mathcal{A}.2)$ Smoothness $\Pi \in C^\infty(\mathbb{R})$. -/
  pressure_smooth : ContDiff ℝ (⊤ : ℕ∞) P.pressure
  /-- $(\mathcal{A}.2)$ First derivative bound $|\Pi'(v)| < L$ for $v \in \mathbb{R}$. -/
  pressure_deriv_lt : ∀ v : ℝ, |deriv P.pressure v| < L
  /-- $(\mathcal{A}.2)$ Second derivative bound $|\Pi''(v)| < L$ for $v \in \mathbb{R}$. -/
  pressure_secondDeriv_lt : ∀ v : ℝ, |deriv (deriv P.pressure) v| < L
  /-- $(\mathcal{A}.2)$ Convexity lower bound $\Pi'(v) \ge \delta$ on $[0,\infty)$. -/
  pressure_deriv_ge : ∀ v : ℝ, 0 ≤ v → delta ≤ deriv P.pressure v

lemma AssumptionA.M_pos {P : ModelParams} {L m0 delta : ℝ}
    (hA : AssumptionA P L m0 delta) {v : ℝ} (hv : 0 ≤ v) : 0 < P.M v :=
  lt_trans (one_div_pos.mpr hA.m0_pos) (hA.M_pos_on v hv)

/-! ### 2. Grid State and IMEX Predictor--Corrector Scheme -/

/-- Discrete state $\mathbf{U} = (u, \psi, \mathbf{q}, w, \mathbf{p})$ on the $d$-dimensional
$N$-cell periodic Cartesian torus `(Fin d → ZMod N)`. -/
@[ext]
structure GridState (d N : ℕ) where
  /-- Conserved film height $u_{\mathbf{j}}$. -/
  u : (Fin d → ZMod N) → ℝ
  /-- Auxiliary Laplacian variable $\psi_{\mathbf{j}}$ approximating $-\gamma \Delta u$. -/
  ψ : (Fin d → ZMod N) → ℝ
  /-- Auxiliary vector flux $\mathbf{q}_{\mathbf{j}}$. -/
  q : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)
  /-- Auxiliary time-derivative variable $w_{\mathbf{j}}$ approximating $u_t$. -/
  w : (Fin d → ZMod N) → ℝ
  /-- Auxiliary vector gradient variable $\mathbf{p}_{\mathbf{j}}$ approximating $\nabla u$. -/
  p : (Fin d → ZMod N) → EuclideanSpace ℝ (Fin d)

/-- Numerical discretization and artificial-viscosity parameters for a single IMEX step:
grid `(G : PeriodicDiffGrid d N)`, timestep `dt > 0`, relaxation `eps ∈ (0, 1]`, and
stabilization constants `cq, cw > 0`, `cu, cψ, cp > 1` generating `r, s, r1, r2, r3`. -/
@[ext]
structure SchemeParams (d N : ℕ) where
  /-- Spatial periodic Cartesian grid of dimension `d ≥ 1` and `N ≥ 1` cells per axis. -/
  G : PeriodicDiffGrid d N
  /-- Capillarity coefficient $\gamma > 0$ matching `ModelParams.gamma`. -/
  gamma : ℝ
  /-- Positivity $\gamma > 0$. -/
  gamma_pos : 0 < gamma
  /-- Timestep $\Delta t > 0$. -/
  dt : ℝ
  /-- Positivity $\Delta t > 0$. -/
  dt_pos : 0 < dt
  /-- Hyperbolic relaxation parameter $\epsilon \in (0, 1]$. -/
  eps : ℝ
  /-- Positivity $0 < \epsilon$. -/
  eps_pos : 0 < eps
  /-- Upper bound $\epsilon \le 1$. -/
  eps_le_one : eps ≤ 1
  /-- Artificial-viscosity coefficient $c_{\mathbf{q}} > 0$ (`r = cq * dx`). -/
  cq : ℝ
  /-- Positivity $c_{\mathbf{q}} > 0$. -/
  cq_pos : 0 < cq
  /-- Artificial-viscosity coefficient $c_w > 0$ (`s = cw * dx`). -/
  cw : ℝ
  /-- Positivity $c_w > 0$. -/
  cw_pos : 0 < cw
  /-- Artificial-viscosity coefficient $c_u > 1$ (`r1 = cu * eps * dt`). -/
  cu : ℝ
  /-- Lower bound $c_u > 1$. -/
  cu_gt_one : 1 < cu
  /-- Artificial-viscosity coefficient $c_\psi > 1$ (`r2 = cψ * dt`). -/
  cψ : ℝ
  /-- Lower bound $c_\psi > 1$. -/
  cψ_gt_one : 1 < cψ
  /-- Artificial-viscosity coefficient $c_{\mathbf{p}} > 1$ (`r3 = cp * eps * d * gamma * dt`). -/
  cp : ℝ
  /-- Lower bound $c_{\mathbf{p}} > 1$. -/
  cp_gt_one : 1 < cp

namespace SchemeParams

/-- Grid spacing $\Delta x$. -/
@[expose] def dx {d N : ℕ} (S : SchemeParams d N) : ℝ := S.G.dx

lemma dx_def {d N : ℕ} (S : SchemeParams d N) : S.dx = S.G.dx := rfl

lemma dx_pos {d N : ℕ} (S : SchemeParams d N) : 0 < S.dx := S.G.dx_pos

lemma dim_pos {d N : ℕ} (S : SchemeParams d N) : 0 < d := S.G.dim_pos

lemma npts_pos {d N : ℕ} (S : SchemeParams d N) : 0 < N := S.G.npts_pos

/-- Canonical `NeZero N` evidence carried by `S : SchemeParams d N`. -/
theorem neZeroN {d N : ℕ} (S : SchemeParams d N) : NeZero N := S.G.neZeroN

/-- $r = c_{\mathbf{q}} \Delta x$. -/
@[expose] def r {d N : ℕ} (S : SchemeParams d N) : ℝ := S.cq * S.dx

lemma r_def {d N : ℕ} (S : SchemeParams d N) : S.r = S.cq * S.dx := rfl

lemma r_pos {d N : ℕ} (S : SchemeParams d N) : 0 < S.r := mul_pos S.cq_pos S.dx_pos

/-- $s = c_w \Delta x$. -/
@[expose] def s {d N : ℕ} (S : SchemeParams d N) : ℝ := S.cw * S.dx

lemma s_def {d N : ℕ} (S : SchemeParams d N) : S.s = S.cw * S.dx := rfl

lemma s_pos {d N : ℕ} (S : SchemeParams d N) : 0 < S.s := mul_pos S.cw_pos S.dx_pos

/-- $r_1 = c_u \epsilon \Delta t$. -/
@[expose] def r1 {d N : ℕ} (S : SchemeParams d N) : ℝ := S.cu * S.eps * S.dt

lemma r1_def {d N : ℕ} (S : SchemeParams d N) : S.r1 = S.cu * S.eps * S.dt := rfl

lemma r1_pos {d N : ℕ} (S : SchemeParams d N) : 0 < S.r1 :=
  mul_pos (mul_pos (lt_trans zero_lt_one S.cu_gt_one) S.eps_pos) S.dt_pos

/-- $r_2 = c_\psi \Delta t$. -/
@[expose] def r2 {d N : ℕ} (S : SchemeParams d N) : ℝ := S.cψ * S.dt

lemma r2_def {d N : ℕ} (S : SchemeParams d N) : S.r2 = S.cψ * S.dt := rfl

lemma r2_pos {d N : ℕ} (S : SchemeParams d N) : 0 < S.r2 :=
  mul_pos (lt_trans zero_lt_one S.cψ_gt_one) S.dt_pos

/-- $r_3 = c_{\mathbf{p}} \epsilon d \gamma \Delta t$. -/
@[expose] def r3 {d N : ℕ} (S : SchemeParams d N) : ℝ :=
  S.cp * S.eps * (d : ℝ) * S.gamma * S.dt

lemma r3_def {d N : ℕ} (S : SchemeParams d N) :
    S.r3 = S.cp * S.eps * (d : ℝ) * S.gamma * S.dt := rfl

lemma r3_pos {d N : ℕ} (S : SchemeParams d N) : 0 < S.r3 := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr S.dim_pos
  have hcp : 0 < S.cp := lt_trans zero_lt_one S.cp_gt_one
  exact mul_pos (mul_pos (mul_pos (mul_pos hcp S.eps_pos) hd) S.gamma_pos) S.dt_pos

/-- Canonical specialization `cq = cw = 1`, `cu = cψ = cp = 2` used in the stability
theorem proof (`main.tex` L826). -/
@[expose] def canonical {d N : ℕ} (G : PeriodicDiffGrid d N) (gamma dt eps : ℝ)
    (hgamma : 0 < gamma) (hdt : 0 < dt) (heps : 0 < eps) (heps1 : eps ≤ 1) :
    SchemeParams d N where
  G := G
  gamma := gamma
  gamma_pos := hgamma
  dt := dt
  dt_pos := hdt
  eps := eps
  eps_pos := heps
  eps_le_one := heps1
  cq := 1
  cq_pos := zero_lt_one
  cw := 1
  cw_pos := zero_lt_one
  cu := 2
  cu_gt_one := by norm_num
  cψ := 2
  cψ_gt_one := by norm_num
  cp := 2
  cp_gt_one := by norm_num

lemma canonical_r {d N : ℕ} {G : PeriodicDiffGrid d N} {gamma dt eps : ℝ} (hg : 0 < gamma)
    (hdt : 0 < dt) (he : 0 < eps) (he1 : eps ≤ 1) :
    (canonical G gamma dt eps hg hdt he he1).r = G.dx := by
  simp [r_def, canonical, dx_def]

lemma canonical_s {d N : ℕ} {G : PeriodicDiffGrid d N} {gamma dt eps : ℝ} (hg : 0 < gamma)
    (hdt : 0 < dt) (he : 0 < eps) (he1 : eps ≤ 1) :
    (canonical G gamma dt eps hg hdt he he1).s = G.dx := by
  simp [s_def, canonical, dx_def]

lemma canonical_r1 {d N : ℕ} {G : PeriodicDiffGrid d N} {gamma dt eps : ℝ} (hg : 0 < gamma)
    (hdt : 0 < dt) (he : 0 < eps) (he1 : eps ≤ 1) :
    (canonical G gamma dt eps hg hdt he he1).r1 = 2 * eps * dt := by
  simp [r1_def, canonical]

lemma canonical_r2 {d N : ℕ} {G : PeriodicDiffGrid d N} {gamma dt eps : ℝ} (hg : 0 < gamma)
    (hdt : 0 < dt) (he : 0 < eps) (he1 : eps ≤ 1) :
    (canonical G gamma dt eps hg hdt he he1).r2 = 2 * dt := by
  simp [r2_def, canonical]

lemma canonical_r3 {d N : ℕ} {G : PeriodicDiffGrid d N} {gamma dt eps : ℝ} (hg : 0 < gamma)
    (hdt : 0 < dt) (he : 0 < eps) (he1 : eps ≤ 1) :
    (canonical G gamma dt eps hg hdt he he1).r3 = 2 * eps * (d : ℝ) * gamma * dt := by
  simp [r3_def, canonical]

end SchemeParams

/-- Implicit predictor stage (Eq. (3.1), `main.tex` L778–806) mapping `Un` to `Ustar`. -/
structure PredictorStep {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar : GridState d N) : Prop where
  /-- Capillarity consistency $\gamma_{\mathrm{scheme}} = \gamma_{\mathrm{model}}$. -/
  gamma_eq : S.gamma = P.gamma
  /-- Eq. (3.1a): `(u^* - u^n) / Δt = 0`. -/
  h_eq : ∀ j : Fin d → ZMod N, (Ustar.u j - Un.u j) / S.dt = 0
  /-- Eq. (3.1b):
  `(ψ^* - ψ^n) / Δt = -(1/ε) (w^* + (1 - ε) ∇_h^- · q^*)`. -/
  ψ_eq : ∀ j : Fin d → ZMod N,
    (Ustar.ψ j - Un.ψ j) / S.dt =
      -(1 / S.eps) * (Ustar.w j + (1 - S.eps) * divBwd S.dx Ustar.q j)
  /-- Eq. (3.1c):
  `(q^* - q^n) / Δt = -(1/ε) (q^*/M(u^n) + (1 - ε) ∇_h^+(Π(u^*) + ψ^*) - r Δ_h q^*)`. -/
  q_eq : ∀ j : Fin d → ZMod N,
    (1 / S.dt) • (Ustar.q j - Un.q j) =
      -(1 / S.eps) •
        ((1 / P.M (Un.u j)) • Ustar.q j +
          (1 - S.eps) • gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j -
          S.r • vecLaplacian S.dx Ustar.q j)
  /-- Eq. (3.1d):
  `(w^* - w^n) / Δt = (1/ε) (ψ^* + γ (1 - ε) ∇_h^- · p^* + s Δ_h w^*)`. -/
  w_eq : ∀ j : Fin d → ZMod N,
    (Ustar.w j - Un.w j) / S.dt =
      (1 / S.eps) *
        (Ustar.ψ j + S.gamma * (1 - S.eps) * divBwd S.dx Ustar.p j +
          S.s * laplacian S.dx Ustar.w j)
  /-- Eq. (3.1e): `(p^* - p^n) / Δt = 0`. -/
  p_eq : ∀ j : Fin d → ZMod N, (1 / S.dt) • (Ustar.p j - Un.p j) = 0

lemma PredictorStep.u_eq {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar : GridState d N} (h : PredictorStep P S Un Ustar) (j : Fin d → ZMod N) :
    Ustar.u j = Un.u j := by
  have hj := h.h_eq j
  rw [div_eq_zero_iff] at hj
  rcases hj with hsub | hdt
  · exact sub_eq_zero.mp hsub
  · exact absurd hdt S.dt_pos.ne'

lemma PredictorStep.p_eq_vec {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar : GridState d N} (h : PredictorStep P S Un Ustar) (j : Fin d → ZMod N) :
    Ustar.p j = Un.p j := by
  have hj := h.p_eq j
  rcases smul_eq_zero.mp hj with hdt | hsub
  · exact absurd hdt (one_div_ne_zero S.dt_pos.ne')
  · exact sub_eq_zero.mp hsub

/-- Explicit corrector stage (Eq. (3.2), `main.tex` L812–821) mapping `Ustar` to `Unext`. -/
structure CorrectorStep {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar Unext : GridState d N) : Prop where
  /-- Capillarity consistency $\gamma_{\mathrm{scheme}} = \gamma_{\mathrm{model}}$. -/
  gamma_eq : S.gamma = P.gamma
  /-- Eq. (3.2a): `(u^{n+1} - u^*) / Δt + ∇_h^- · q^* = r1 Δ_h Π(u^*)`. -/
  h_eq : ∀ j : Fin d → ZMod N,
    (Unext.u j - Ustar.u j) / S.dt + divBwd S.dx Ustar.q j =
      S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j
  /-- Eq. (3.2b): `(ψ^{n+1} - ψ^*) / Δt + ∇_h^- · q^* = r2 Δ_h ψ^*`. -/
  ψ_eq : ∀ j : Fin d → ZMod N,
    (Unext.ψ j - Ustar.ψ j) / S.dt + divBwd S.dx Ustar.q j =
      S.r2 * laplacian S.dx Ustar.ψ j
  /-- Eq. (3.2c): `(q^{n+1} - q^*) / Δt + ∇_h^+ (Π(u^*) + ψ^*) = 0`. -/
  q_eq : ∀ j : Fin d → ZMod N,
    (1 / S.dt) • (Unext.q j - Ustar.q j) +
      gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j = 0
  /-- Eq. (3.2d): `(w^{n+1} - w^*) / Δt - γ ∇_h^- · p^* = 0`. -/
  w_eq : ∀ j : Fin d → ZMod N,
    (Unext.w j - Ustar.w j) / S.dt - S.gamma * divBwd S.dx Ustar.p j = 0
  /-- Eq. (3.2e): `(p^{n+1} - p^*) / Δt - ∇_h^+ w^* = r3 Δ_h p^*`. -/
  p_eq : ∀ j : Fin d → ZMod N,
    (1 / S.dt) • (Unext.p j - Ustar.p j) - gradFwd S.dx Ustar.w j =
      S.r3 • vecLaplacian S.dx Ustar.p j

/-- Explicit evaluation of `Unext` from `Ustar` solving `CorrectorStep`. -/
@[expose] noncomputable def correctorEval {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) : GridState d N where
  u j := Ustar.u j + S.dt * (S.r1 * laplacian S.dx (fun k ↦ P.pressure (Ustar.u k)) j -
    divBwd S.dx Ustar.q j)
  ψ j := Ustar.ψ j + S.dt * (S.r2 * laplacian S.dx Ustar.ψ j - divBwd S.dx Ustar.q j)
  q j := Ustar.q j - S.dt • gradFwd S.dx (fun k ↦ P.pressure (Ustar.u k) + Ustar.ψ k) j
  w j := Ustar.w j + S.dt * (S.gamma * divBwd S.dx Ustar.p j)
  p j := Ustar.p j + S.dt • (gradFwd S.dx Ustar.w j + S.r3 • vecLaplacian S.dx Ustar.p j)

lemma correctorEval_spec {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Ustar : GridState d N) (hgamma : S.gamma = P.gamma) :
    CorrectorStep P S Ustar (correctorEval P S Ustar) := by
  have hdt : S.dt ≠ 0 := S.dt_pos.ne'
  refine ⟨hgamma, ?_, ?_, ?_, ?_, ?_⟩ <;> intro j
  · simp only [correctorEval, add_sub_cancel_left]
    rw [mul_comm S.dt _, mul_div_cancel_right₀ _ hdt]
    ring
  · simp only [correctorEval, add_sub_cancel_left]
    rw [mul_comm S.dt _, mul_div_cancel_right₀ _ hdt]
    ring
  · simp only [correctorEval, sub_sub_cancel_left, smul_neg, ← mul_smul, one_div,
      inv_mul_cancel₀ hdt, one_smul, neg_add_cancel]
  · simp only [correctorEval, add_sub_cancel_left]
    rw [mul_comm S.dt _, mul_div_cancel_right₀ _ hdt, sub_self]
  · simp only [correctorEval, add_sub_cancel_left, ← mul_smul, one_div, inv_mul_cancel₀ hdt,
      one_smul, add_sub_cancel_left]

lemma correctorStep_unique {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Ustar Unext : GridState d N} (h : CorrectorStep P S Ustar Unext) :
    Unext = correctorEval P S Ustar := by
  have hdt : S.dt ≠ 0 := S.dt_pos.ne'
  ext j α
  · have hu := h.h_eq j
    simp only [correctorEval]
    field_simp [hdt] at hu ⊢
    linarith
  · have hψ := h.ψ_eq j
    simp only [correctorEval]
    field_simp [hdt] at hψ ⊢
    linarith
  · have hq := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (h.q_eq j)
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.zero_apply] at hq
    simp only [correctorEval, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hdt] at hq ⊢
    linarith
  · have hw := h.w_eq j
    simp only [correctorEval]
    field_simp [hdt] at hw ⊢
    linarith
  · have hp := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v α) (h.p_eq j)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hp
    simp only [correctorEval, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hdt] at hp ⊢
    linarith

/-- Full one-step IMEX update from `Un` to `Unext` with intermediate state `Ustar`. -/
structure ImexStep {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Ustar Unext : GridState d N) : Prop where
  /-- Implicit predictor equation (Eq. (3.1)). -/
  predictor : PredictorStep P S Un Ustar
  /-- Explicit corrector equation (Eq. (3.2)). -/
  corrector : CorrectorStep P S Ustar Unext

lemma ImexStep.gamma_eq {d N : ℕ} {P : ModelParams} {S : SchemeParams d N}
    {Un Ustar Unext : GridState d N} (h : ImexStep P S Un Ustar Unext) :
    S.gamma = P.gamma :=
  h.predictor.gamma_eq

/-! ### 3. Discrete Energy and CFL Conditions -/

/-- Local cell energy $E_{\mathbf{j}}(\mathbf{U})$:
$W(u_{\mathbf{j}}) + \frac{\epsilon}{2}\psi_{\mathbf{j}}^2
+ \frac{\epsilon}{2}|\mathbf{q}_{\mathbf{j}}|^2
+ \frac{\epsilon}{2} w_{\mathbf{j}}^2 + \frac{\gamma}{2}|\mathbf{p}_{\mathbf{j}}|^2$. -/
@[expose] noncomputable def localEnergy {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (U : GridState d N) (j : Fin d → ZMod N) : ℝ :=
  P.W (U.u j) +
    (S.eps * (U.ψ j) ^ 2) / 2 +
    (S.eps * ‖U.q j‖ ^ 2) / 2 +
    (S.eps * (U.w j) ^ 2) / 2 +
    (P.gamma * ‖U.p j‖ ^ 2) / 2

lemma localEnergy_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (U : GridState d N) (j : Fin d → ZMod N) :
    localEnergy P S U j =
      P.W (U.u j) + (S.eps * (U.ψ j) ^ 2) / 2 + (S.eps * ‖U.q j‖ ^ 2) / 2 +
        (S.eps * (U.w j) ^ 2) / 2 + (P.gamma * ‖U.p j‖ ^ 2) / 2 := rfl

/-- Total discrete energy $E(\mathbf{U}) = \Delta x^d \sum_{\mathbf{j}}
E_{\mathbf{j}}(\mathbf{U})$. -/
@[expose] noncomputable def discreteEnergy {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (U : GridState d N) : ℝ :=
  let _ := S.neZeroN
  S.dx ^ d * ∑ j : Fin d → ZMod N, localEnergy P S U j

lemma discreteEnergy_def {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (U : GridState d N) :
    discreteEnergy P S U =
      let _ := S.neZeroN
      S.dx ^ d * ∑ j : Fin d → ZMod N, localEnergy P S U j := rfl

/-- Stated CFL stability condition (Eq. (3.22), `main.tex` L1057–1067) with
parameter `0 < θ < 1` and intermediate states `uMid j ∈ Set.uIcc (Un.u j) (Unext.u j)`. -/
structure CflCondition {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Unext : GridState d N) (theta : ℝ) (uMid : (Fin d → ZMod N) → ℝ) : Prop where
  /-- Lower bound `0 < θ`. -/
  theta_pos : 0 < theta
  /-- Upper bound `θ < 1`. -/
  theta_lt_one : theta < 1
  /-- Intermediate Taylor points `u^{n+1/2}_j ∈ ⟦u^n_j, u^{n+1}_j⟧`. -/
  uMid_mem : ∀ j : Fin d → ZMod N, uMid j ∈ Set.uIcc (Un.u j) (Unext.u j)
  /-- `W''(u^{n+1/2}_j) ≥ 0` (convexity of $W$ along the step). -/
  w''_nonneg : ∀ j : Fin d → ZMod N, 0 ≤ deriv P.pressure (uMid j)
  /-- Branch 1: $4\sqrt{d}\sqrt{W''(u^{n+1/2}_{\mathbf{j}})}
  \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_u : ∀ j : Fin d → ZMod N,
    4 * Real.sqrt (d : ℝ) * Real.sqrt (deriv P.pressure (uMid j)) * (S.dt / S.dx) ≤ 1 - theta
  /-- Branch 2: $4 d \sqrt{d} \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_ψ : 4 * (d : ℝ) * Real.sqrt (d : ℝ) * (S.dt / S.dx) ≤ 1 - theta
  /-- Branch 3: $d (\epsilon + W''(u^{n+1/2}_{\mathbf{j}}))
  \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_q : ∀ j : Fin d → ZMod N,
    (d : ℝ) * (S.eps + deriv P.pressure (uMid j)) * (S.dt / S.dx) ≤ 1 - theta
  /-- Branch 4: $\gamma \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_w : P.gamma * (S.dt / S.dx) ≤ 1 - theta
  /-- Branch 5 (as printed in L1063): $4\sqrt{d\gamma} \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_p : 4 * Real.sqrt ((d : ℝ) * P.gamma) * (S.dt / S.dx) ≤ 1 - theta

/-- Repaired CFL stability condition replacing the printed fifth branch $4\sqrt{d\gamma}$
with $4 d \sqrt{\gamma}$ (`4 * d * √γ * (Δt / Δx) ≤ 1 - θ`), closing the energy dissipation
estimate for all dimensions $d \ge 1$ and $\gamma > 0$. -/
structure RepairedCflCondition {d N : ℕ} (P : ModelParams) (S : SchemeParams d N)
    (Un Unext : GridState d N) (theta : ℝ) (uMid : (Fin d → ZMod N) → ℝ) : Prop where
  /-- Lower bound `0 < θ`. -/
  theta_pos : 0 < theta
  /-- Upper bound `θ < 1`. -/
  theta_lt_one : theta < 1
  /-- Intermediate Taylor points `u^{n+1/2}_j ∈ ⟦u^n_j, u^{n+1}_j⟧`. -/
  uMid_mem : ∀ j : Fin d → ZMod N, uMid j ∈ Set.uIcc (Un.u j) (Unext.u j)
  /-- `W''(u^{n+1/2}_j) ≥ 0` (convexity of $W$). -/
  w''_nonneg : ∀ j : Fin d → ZMod N, 0 ≤ deriv P.pressure (uMid j)
  /-- Branch 1: $4\sqrt{d}\sqrt{W''(u^{n+1/2}_{\mathbf{j}})}
  \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_u : ∀ j : Fin d → ZMod N,
    4 * Real.sqrt (d : ℝ) * Real.sqrt (deriv P.pressure (uMid j)) * (S.dt / S.dx) ≤ 1 - theta
  /-- Branch 2: $4 d \sqrt{d} \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_ψ : 4 * (d : ℝ) * Real.sqrt (d : ℝ) * (S.dt / S.dx) ≤ 1 - theta
  /-- Branch 3: $d (\epsilon + W''(u^{n+1/2}_{\mathbf{j}}))
  \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_q : ∀ j : Fin d → ZMod N,
    (d : ℝ) * (S.eps + deriv P.pressure (uMid j)) * (S.dt / S.dx) ≤ 1 - theta
  /-- Branch 4: $\gamma \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_w : P.gamma * (S.dt / S.dx) ≤ 1 - theta
  /-- Repaired Branch 5: $4 d \sqrt{\gamma} \frac{\Delta t}{\Delta x} \le 1 - \theta$. -/
  bound_p_repaired : 4 * (d : ℝ) * Real.sqrt P.gamma * (S.dt / S.dx) ≤ 1 - theta

/-! ### 4. Well-Prepared Initial Data -/

/-- Discrete well-prepared family (Definition 3.1, `main.tex` L829–847) indexed by
`eps ∈ (0, eps0]` on a fixed grid `G : PeriodicDiffGrid d N`: relaxation residuals are
$\mathcal{O}(\epsilon)$ and total discrete energy is uniformly bounded by `C`. -/
structure WellPreparedDiscreteFamily {d N : ℕ} (P : ModelParams) (G : PeriodicDiffGrid d N)
    (U : ℝ → GridState d N) (C eps0 : ℝ) : Prop where
  /-- Uniform residual and energy bound constant `C ≥ 0`. -/
  C_nonneg : 0 ≤ C
  /-- Threshold positivity `0 < eps0`. -/
  eps0_pos : 0 < eps0
  /-- $\nabla_h^- \cdot \mathbf{q}_0^\epsilon + w_0^\epsilon = \mathcal{O}(\epsilon)$. -/
  div_q_add_w : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ j : Fin d → ZMod N, |divBwd G.dx (U eps).q j + (U eps).w j| ≤ C * eps
  /-- $\mathbf{q}_0^\epsilon + \mathcal{M}(u_0^\epsilon) \nabla_h^+ (\Pi(u_0^\epsilon) +
  \psi_0^\epsilon) = \mathcal{O}(\epsilon)$. -/
  q_add_M_grad : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ j : Fin d → ZMod N,
      ‖(U eps).q j + P.M ((U eps).u j) •
        gradFwd G.dx (fun k ↦ P.pressure ((U eps).u k) + (U eps).ψ k) j‖ ≤ C * eps
  /-- $\psi_0^\epsilon + \gamma \nabla_h^- \cdot \mathbf{p}_0^\epsilon = \mathcal{O}(\epsilon)$. -/
  ψ_add_gamma_div_p : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ j : Fin d → ZMod N, |(U eps).ψ j + P.gamma * divBwd G.dx (U eps).p j| ≤ C * eps
  /-- $\mathbf{p}_0^\epsilon - \nabla_h^+ u_0^\epsilon = \mathcal{O}(\epsilon)$. -/
  p_sub_grad_u : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ j : Fin d → ZMod N, ‖(U eps).p j - gradFwd G.dx (U eps).u j‖ ≤ C * eps
  /-- Uniform energy bound $E^\epsilon(0) \le C$. -/
  energy_bdd : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    let _ := G.neZeroN
    G.dx ^ d * ∑ j : Fin d → ZMod N,
      (P.W ((U eps).u j) + (eps * ((U eps).ψ j) ^ 2) / 2 + (eps * ‖(U eps).q j‖ ^ 2) / 2 +
        (eps * ((U eps).w j) ^ 2) / 2 + (P.gamma * ‖(U eps).p j‖ ^ 2) / 2) ≤ C

/-- Continuous hyperbolic relaxation energy $E^\epsilon$ on
$\Omega = (a, b)^d$. -/
@[expose] noncomputable def continuousEnergy {d : ℕ} (P : ModelParams) (a b eps : ℝ)
    (u ψ w : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (q p : (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ α : Fin d, a < x α ∧ x α < b},
    (P.W (u x) + (eps * (ψ x) ^ 2) / 2 + (eps * ‖q x‖ ^ 2) / 2 +
      (eps * (w x) ^ 2) / 2 + (P.gamma * ‖p x‖ ^ 2) / 2)

lemma continuousEnergy_def {d : ℕ} (P : ModelParams) (a b eps : ℝ)
    (u ψ w : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (q p : (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    continuousEnergy P a b eps u ψ w q p =
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ α : Fin d, a < x α ∧ x α < b},
        (P.W (u x) + (eps * (ψ x) ^ 2) / 2 + (eps * ‖q x‖ ^ 2) / 2 +
          (eps * (w x) ^ 2) / 2 + (P.gamma * ‖p x‖ ^ 2) / 2) := rfl

/-- Continuous well-prepared initial data on
$\mathbb{T}^d \simeq [a, b]^d$ for $\epsilon$-dependent families $U_0^\epsilon =
(u_0^\epsilon, \psi_0^\epsilon, \mathbf{q}_0^\epsilon, w_0^\epsilon, \mathbf{p}_0^\epsilon)$:
$(b - a)$-periodic fields on $\mathbb{R}^d$ with $\mathcal{O}(\epsilon)$ relaxation residuals
and uniformly bounded initial energy $E^\epsilon(0) \le C$. -/
structure WellPreparedFamily {d : ℕ} (P : ModelParams) (a b : ℝ)
    (u0 ψ0 w0 : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ)
    (q0 p0 : ℝ → (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (C eps0 : ℝ) : Prop where
  /-- Nondegenerate periodic domain `a < b`. -/
  domain_lt : a < b
  /-- Uniform constant $C \ge 0$. -/
  C_nonneg : 0 ≤ C
  /-- Threshold positivity `0 < eps0`. -/
  eps0_pos : 0 < eps0
  /-- `(b - a)`-periodicity of $u_0^\epsilon$ in each coordinate direction. -/
  u_periodic : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    u0 eps (x + (b - a) • EuclideanSpace.single α (1 : ℝ)) = u0 eps x
  /-- `(b - a)`-periodicity of $\psi_0^\epsilon$ in each coordinate direction. -/
  ψ_periodic : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    ψ0 eps (x + (b - a) • EuclideanSpace.single α (1 : ℝ)) = ψ0 eps x
  /-- `(b - a)`-periodicity of $\mathbf{q}_0^\epsilon$ in each coordinate direction. -/
  q_periodic : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    q0 eps (x + (b - a) • EuclideanSpace.single α (1 : ℝ)) = q0 eps x
  /-- `(b - a)`-periodicity of $w_0^\epsilon$ in each coordinate direction. -/
  w_periodic : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    w0 eps (x + (b - a) • EuclideanSpace.single α (1 : ℝ)) = w0 eps x
  /-- `(b - a)`-periodicity of $\mathbf{p}_0^\epsilon$ in each coordinate direction. -/
  p_periodic : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    p0 eps (x + (b - a) • EuclideanSpace.single α (1 : ℝ)) = p0 eps x
  /-- Directional differentiability of $u_0^\epsilon$ along every coordinate axis. -/
  u_diff : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    DifferentiableAt ℝ (fun t : ℝ ↦ u0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) 0
  /-- Directional differentiability of $\psi_0^\epsilon$ along every coordinate axis. -/
  ψ_diff : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    DifferentiableAt ℝ (fun t : ℝ ↦ ψ0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) 0
  /-- Directional differentiability of $\Pi(u_0^\epsilon) + \psi_0^\epsilon$ along every axis. -/
  pressure_add_ψ_diff : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
      DifferentiableAt ℝ (fun t : ℝ ↦
        P.pressure (u0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) +
          ψ0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) 0
  /-- Directional differentiability of the $\alpha$-component of $\mathbf{q}_0^\epsilon$. -/
  q_diff : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    DifferentiableAt ℝ (fun t : ℝ ↦ q0 eps (x + t • EuclideanSpace.single α (1 : ℝ)) α) 0
  /-- Directional differentiability of the $\alpha$-component of $\mathbf{p}_0^\epsilon$. -/
  p_diff : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 → ∀ (x : EuclideanSpace ℝ (Fin d)) (α : Fin d),
    DifferentiableAt ℝ (fun t : ℝ ↦ p0 eps (x + t • EuclideanSpace.single α (1 : ℝ)) α) 0
  /-- $(\nabla \cdot \mathbf{q}_0^\epsilon)(x) + w_0^\epsilon(x) = \mathcal{O}(\epsilon)$. -/
  div_q_add_w : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ x : EuclideanSpace ℝ (Fin d),
      |(∑ α : Fin d,
          deriv (fun t : ℝ ↦ q0 eps (x + t • EuclideanSpace.single α (1 : ℝ)) α) 0) +
        w0 eps x| ≤ C * eps
  /-- $\mathbf{q}_0^\epsilon + \mathcal{M}(u_0^\epsilon)
  \nabla(\Pi(u_0^\epsilon)+\psi_0^\epsilon) = \mathcal{O}(\epsilon)$. -/
  q_add_M_grad : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ x : EuclideanSpace ℝ (Fin d),
      ‖q0 eps x + P.M (u0 eps x) • WithLp.toLp 2 (fun α : Fin d ↦
        deriv (fun t : ℝ ↦ P.pressure (u0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) +
          ψ0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) 0)‖ ≤ C * eps
  /-- $\psi_0^\epsilon(x) + \gamma (\nabla \cdot \mathbf{p}_0^\epsilon)(x)
  = \mathcal{O}(\epsilon)$. -/
  ψ_add_gamma_div_p : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ x : EuclideanSpace ℝ (Fin d),
      |ψ0 eps x + P.gamma * (∑ α : Fin d,
        deriv (fun t : ℝ ↦ p0 eps (x + t • EuclideanSpace.single α (1 : ℝ)) α) 0)| ≤ C * eps
  /-- $\mathbf{p}_0^\epsilon(x) - \nabla u_0^\epsilon(x) = \mathcal{O}(\epsilon)$. -/
  p_sub_grad_u : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    ∀ x : EuclideanSpace ℝ (Fin d),
      ‖p0 eps x - WithLp.toLp 2 (fun α : Fin d ↦
        deriv (fun t : ℝ ↦ u0 eps (x + t • EuclideanSpace.single α (1 : ℝ))) 0)‖ ≤ C * eps
  /-- Integrability of the initial energy density on $\Omega = (a, b)^d$. -/
  energy_integrable : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    MeasureTheory.IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      P.W (u0 eps x) + (eps * (ψ0 eps x) ^ 2) / 2 + (eps * ‖q0 eps x‖ ^ 2) / 2 +
        (eps * (w0 eps x) ^ 2) / 2 + (P.gamma * ‖p0 eps x‖ ^ 2) / 2)
      {x : EuclideanSpace ℝ (Fin d) | ∀ α : Fin d, a < x α ∧ x α < b}
  /-- Uniform initial energy bound $E^\epsilon(0) \le C$. -/
  energy_bdd : ∀ {eps : ℝ}, 0 < eps → eps ≤ eps0 →
    continuousEnergy P a b eps (u0 eps) (ψ0 eps) (w0 eps) (q0 eps) (p0 eps) ≤ C

end Papers.arxiv_2609_05939
