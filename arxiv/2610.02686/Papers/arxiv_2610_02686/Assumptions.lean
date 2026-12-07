
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Newey, Jared P. Whitehead,
   "Asymptotic approximation of sensitivities in finite dimensional continuous data assimilation
   with application to parameter estimation", arXiv:2610.02686,
   https://arxiv.org/abs/2610.02686. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Continuous Data Assimilation Setup, Assumptions, and Unobserved Dissipation Criterion

Formulates the coupled drive–response continuous data assimilation ODE system, the terminal
observable $L^2$ error functional, the parameter sensitivity ODE, the large-$\mu$ asymptotic
sensitivity approximation, and the standing assumptions from Sections 1–2 of
Newey and Whitehead (`arXiv:2610.02686`).

## Main declarations

- `IsDriveSolution`, `IsNudgedSolution`, `assimilationLoss`, `hasFDerivAt_assimilationLoss`:
  reference ODE, nudged response ODE, terminal observable $L^2$ loss, and its Fréchet gradient.
- `IsSensitivitySolution`, `asympObsSensitivity`, `asympLossGrad`: forward sensitivity ODE and
  its large-$\mu$ asymptotic approximation.
- `IsOrthogonalObsProj`: orthogonal projection property of the observation operator $I_h$ and
  complement $J_h = I - I_h$, with Pythagorean and operator-norm consequences.
- `IsObservableParam`: restriction of unknown parameters to the observable subspace
  ($J_h D_b F = 0$).
- `HasAbsorbingBall`: uniform forward-invariant ball containing drive and nudged trajectories.
- `HasTechnicalBounds`: uniform $C^1$ regularity and Lipschitz/second-derivative bounds on $F$.
- `HasJacobianDissipation`: quadratic Lyapunov dissipation condition for $D_v F + \mu I_h$.
- `hasJacobianDissipation_of_unobserved`: sufficiency of dissipation on the unobserved subspace
  $\mathrm{range}(J_h)$ for sufficiently large nudging parameter $\mu$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.02686`, Sections 1–2):
- Setup (`eq:truth`, `eq:nudge`, `eq:error_func`, `eq:sensitivity`, `eq:asymptotic`):
  `IsDriveSolution`, `IsNudgedSolution`, `assimilationLoss`, `IsSensitivitySolution`,
  `asympObsSensitivity`, `asympLossGrad`.
- Assumption 2.1 (`assumption:projection_obs`): `IsOrthogonalObsProj`.
- Assumption 2.2 (`assumption:observable_parameters`): `IsObservableParam`.
- Assumption 2.3 (`assumption:absorbing_ball`): `HasAbsorbingBall`.
- Assumption 2.4 (`assumption:technical`): `HasTechnicalBounds`.
- Assumption 2.5 (`assumption:jacobian_dissipation`): `HasJacobianDissipation`.
- Lemma 2.1 (`lem:jacobian_dissipation`): `hasJacobianDissipation_of_unobserved`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_02686

open scoped RealInnerProductSpace

section SystemSetup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A trajectory `u : ℝ → E` solves the reference (drive) system `u'(t) + F(u(t); a) = 0` for
all `t ≥ 0`. -/
@[expose] def IsDriveSolution {Θ : Type*} (F : E → Θ → E) (a : Θ) (u : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt u (-F (u t) a) t

/-- A trajectory `v : ℝ → E` solves the nudged (response) system
`v'(t) + F(v(t); b) + μ I_h (v(t) - u(t)) = 0` for all `t ≥ 0`. -/
@[expose] def IsNudgedSolution {Θ : Type*} (F : E → Θ → E) (I_h : E →L[ℝ] E) (μ : ℝ)
    (u : ℝ → E) (b : Θ) (v : ℝ → E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt v (-F (v t) b - μ • I_h (v t - u t)) t

/-- Terminal observable $L^2$ error functional `E(b) = (1 / 2) ‖I_h (v(b, T) - u(T))‖²`. -/
@[expose] noncomputable def assimilationLoss {Θ : Type*} (I_h : E →L[ℝ] E) (u : ℝ → E)
    (v : Θ → ℝ → E) (T : ℝ) (b : Θ) : ℝ :=
  (1 / 2 : ℝ) * ‖I_h (v b T - u T)‖ ^ 2

/-- Definitional unfolding of `assimilationLoss`. -/
theorem assimilationLoss_def {Θ : Type*} (I_h : E →L[ℝ] E) (u : ℝ → E)
    (v : Θ → ℝ → E) (T : ℝ) (b : Θ) :
    assimilationLoss I_h u v T b = (1 / 2 : ℝ) * ‖I_h (v b T - u T)‖ ^ 2 :=
  rfl

/-- Nonnegativity of the terminal observable $L^2$ error functional. -/
theorem assimilationLoss_nonneg {Θ : Type*} (I_h : E →L[ℝ] E) (u : ℝ → E)
    (v : Θ → ℝ → E) (T : ℝ) (b : Θ) :
    0 ≤ assimilationLoss I_h u v T b := by
  unfold assimilationLoss
  positivity

/-- Fréchet differentiability and exact Riesz gradient of `assimilationLoss` with respect to the
parameter `b`, assuming `b ↦ v b T` has Fréchet derivative `W_T` at `b`. -/
theorem hasFDerivAt_assimilationLoss [CompleteSpace E]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (I_h : E →L[ℝ] E) (u : ℝ → E) (v : Θ → ℝ → E)
    (T : ℝ) (b : Θ) {W_T : Θ →L[ℝ] E} (hv : HasFDerivAt (fun c ↦ v c T) W_T b) :
    HasFDerivAt (assimilationLoss I_h u v T)
      (innerSL ℝ ((I_h.comp W_T).adjoint (I_h (v b T - u T)))) b := by
  have hdiff : HasFDerivAt (fun c ↦ I_h (v c T - u T)) (I_h.comp W_T) b := by
    simpa [Function.comp_def] using I_h.hasFDerivAt.comp b (hv.sub_const (u T))
  have hnorm : HasFDerivAt (fun c ↦ ‖I_h (v c T - u T)‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (I_h (v b T - u T)) ∘L (I_h.comp W_T)) b :=
    hdiff.norm_sq
  have hscaled : HasFDerivAt (assimilationLoss I_h u v T)
      ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ (I_h (v b T - u T)) ∘L (I_h.comp W_T))) b :=
    hnorm.const_mul (1 / 2 : ℝ)
  convert hscaled using 1
  ext δb
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- A matrix/operator trajectory `W : ℝ → Θ →L[ℝ] E` solves the forward sensitivity ODE
`W'(t) + D_v F(v(t); b) W(t) + D_b F(v(t); b) + μ I_h W(t) = 0` for all `t ≥ 0`. -/
@[expose] def IsSensitivitySolution {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (D_vF : E → Θ → E →L[ℝ] E) (D_bF : E → Θ → Θ →L[ℝ] E)
    (I_h : E →L[ℝ] E) (μ : ℝ) (v : ℝ → E) (b : Θ) (W : ℝ → Θ →L[ℝ] E) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivAt W (-((D_vF (v t) b).comp (W t) + D_bF (v t) b + μ • I_h.comp (W t))) t

/-- Large-$\mu$ asymptotic approximation `I_h W_asymp = -(1 / μ) I_h D_b F(v; b)` to the
observable sensitivity operator. -/
@[expose] noncomputable def asympObsSensitivity {Θ : Type*} [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] (I_h : E →L[ℝ] E) (D_bF : E → Θ → Θ →L[ℝ] E)
    (μ : ℝ) (v : E) (b : Θ) : Θ →L[ℝ] E :=
  -(1 / μ) • I_h.comp (D_bF v b)

/-- Definitional unfolding of `asympObsSensitivity`. -/
theorem asympObsSensitivity_def {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (I_h : E →L[ℝ] E) (D_bF : E → Θ → Θ →L[ℝ] E)
    (μ : ℝ) (v : E) (b : Θ) :
    asympObsSensitivity I_h D_bF μ v b = -(1 / μ) • I_h.comp (D_bF v b) :=
  rfl

/-- Approximate loss gradient induced by replacing `I_h W` with `asympObsSensitivity`. -/
@[expose] noncomputable def asympLossGrad [CompleteSpace E]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (I_h : E →L[ℝ] E) (D_bF : E → Θ → Θ →L[ℝ] E)
    (μ : ℝ) (u : ℝ → E) (v : Θ → ℝ → E) (T : ℝ) (b : Θ) : Θ :=
  (asympObsSensitivity I_h D_bF μ (v b T) b).adjoint (I_h (v b T - u T))

/-- Definitional unfolding of `asympLossGrad`. -/
theorem asympLossGrad_def [CompleteSpace E]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (I_h : E →L[ℝ] E) (D_bF : E → Θ → Θ →L[ℝ] E)
    (μ : ℝ) (u : ℝ → E) (v : Θ → ℝ → E) (T : ℝ) (b : Θ) :
    asympLossGrad I_h D_bF μ u v T b =
      (asympObsSensitivity I_h D_bF μ (v b T) b).adjoint (I_h (v b T - u T)) :=
  rfl

end SystemSetup

section ProjectionAndBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Orthogonal projection observation operator**: `I_h` is an idempotent self-adjoint
continuous linear operator with orthogonal complement `J_h = I - I_h`. -/
structure IsOrthogonalObsProj [CompleteSpace E] (I_h J_h : E →L[ℝ] E) : Prop where
  /-- Idempotence `I_h ∘ I_h = I_h`. -/
  idempotent : I_h.comp I_h = I_h
  /-- Self-adjointness `I_h† = I_h`. -/
  selfAdjoint : IsSelfAdjoint I_h
  /-- Orthogonal complement relation `J_h = I - I_h`. -/
  comp_eq : J_h = ContinuousLinearMap.id ℝ E - I_h

namespace IsOrthogonalObsProj

variable [CompleteSpace E] {I_h J_h : E →L[ℝ] E}

/-- Pointwise idempotence `I_h (I_h x) = I_h x`. -/
theorem apply_apply (h : IsOrthogonalObsProj I_h J_h) (x : E) : I_h (I_h x) = I_h x :=
  DFunLike.congr_fun h.idempotent x

/-- Inner-product symmetry `⟪I_h x, y⟫ = ⟪x, I_h y⟫`. -/
theorem inner_apply_left (h : IsOrthogonalObsProj I_h J_h) (x y : E) :
    ⟪I_h x, y⟫ = ⟪x, I_h y⟫ :=
  h.selfAdjoint.isSymmetric x y

/-- Composition `I_h ∘ J_h = 0`. -/
theorem comp_self (h : IsOrthogonalObsProj I_h J_h) : I_h.comp J_h = 0 := by
  ext x
  simp [h.comp_eq, h.apply_apply]

/-- Composition `J_h ∘ I_h = 0`. -/
theorem self_comp (h : IsOrthogonalObsProj I_h J_h) : J_h.comp I_h = 0 := by
  ext x
  simp [h.comp_eq, h.apply_apply]

/-- Pointwise orthogonality `I_h (J_h x) = 0`. -/
theorem apply_comp_apply (h : IsOrthogonalObsProj I_h J_h) (x : E) : I_h (J_h x) = 0 :=
  DFunLike.congr_fun h.comp_self x

/-- Pointwise orthogonality `J_h (I_h x) = 0`. -/
theorem comp_apply_apply (h : IsOrthogonalObsProj I_h J_h) (x : E) : J_h (I_h x) = 0 :=
  DFunLike.congr_fun h.self_comp x

/-- Pointwise idempotence of the complement `J_h (J_h x) = J_h x`. -/
theorem comp_apply_comp_apply (h : IsOrthogonalObsProj I_h J_h) (x : E) :
    J_h (J_h x) = J_h x := by
  simp [h.comp_eq, h.apply_apply]

/-- Inner-product symmetry of the complement `⟪J_h x, y⟫ = ⟪x, J_h y⟫`. -/
theorem inner_comp_left (h : IsOrthogonalObsProj I_h J_h) (x y : E) :
    ⟪J_h x, y⟫ = ⟪x, J_h y⟫ := by
  simp only [h.comp_eq, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_sub_right, h.inner_apply_left]

/-- Orthogonal decomposition `I_h x + J_h x = x`. -/
theorem add_comp_apply (h : IsOrthogonalObsProj I_h J_h) (x : E) : I_h x + J_h x = x := by
  simp [h.comp_eq]

/-- Orthogonality of `I_h x` and `J_h y`. -/
theorem inner_apply_comp_apply (h : IsOrthogonalObsProj I_h J_h) (x y : E) :
    ⟪I_h x, J_h y⟫ = 0 := by
  rw [h.inner_apply_left, h.apply_comp_apply, inner_zero_right]

/-- Pythagorean decomposition `‖I_h x‖² + ‖J_h x‖² = ‖x‖²`. -/
theorem norm_sq_add_norm_sq (h : IsOrthogonalObsProj I_h J_h) (x : E) :
    ‖I_h x‖ ^ 2 + ‖J_h x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsum : I_h x + J_h x = x := h.add_comp_apply x
  have horth1 : ⟪I_h x, J_h x⟫ = 0 := h.inner_apply_comp_apply x x
  have horth2 : ⟪J_h x, I_h x⟫ = 0 := by rw [real_inner_comm, horth1]
  calc
    ‖I_h x‖ ^ 2 + ‖J_h x‖ ^ 2
      = ⟪I_h x, I_h x⟫ + ⟪J_h x, J_h x⟫ := by simp
    _ = ⟪I_h x + J_h x, I_h x + J_h x⟫ := by
        rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2]
        ring
    _ = ‖x‖ ^ 2 := by rw [hsum, real_inner_self_eq_norm_sq]

/-- Non-expansiveness `‖I_h x‖ ≤ ‖x‖` of the orthogonal projection `I_h`. -/
theorem norm_obs_le (h : IsOrthogonalObsProj I_h J_h) (x : E) : ‖I_h x‖ ≤ ‖x‖ := by
  have hsq : ‖I_h x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have := h.norm_sq_add_norm_sq x
    nlinarith [sq_nonneg ‖J_h x‖]
  nlinarith [norm_nonneg (I_h x), norm_nonneg x]

/-- Non-expansiveness `‖J_h x‖ ≤ ‖x‖` of the orthogonal complement `J_h`. -/
theorem norm_comp_le (h : IsOrthogonalObsProj I_h J_h) (x : E) : ‖J_h x‖ ≤ ‖x‖ := by
  have hsq : ‖J_h x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have := h.norm_sq_add_norm_sq x
    nlinarith [sq_nonneg ‖I_h x‖]
  nlinarith [norm_nonneg (J_h x), norm_nonneg x]

/-- Operator norm bound `‖I_h‖ ≤ 1`. -/
theorem opNorm_obs_le_one (h : IsOrthogonalObsProj I_h J_h) : ‖I_h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound I_h zero_le_one fun x ↦ by
    simpa using h.norm_obs_le x

/-- Operator norm bound `‖J_h‖ ≤ 1`. -/
theorem opNorm_comp_le_one (h : IsOrthogonalObsProj I_h J_h) : ‖J_h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound J_h zero_le_one fun x ↦ by
    simpa using h.norm_comp_le x

end IsOrthogonalObsProj

/-- **Uniform absorbing ball**: trajectories `u(t)` and `v(b, t)` remain inside the closed ball
`Metric.closedBall 0 R` for all `t ≥ 0`, `b ∈ B`, and `μ ≥ μ₀`. -/
structure HasAbsorbingBall {Θ : Type*} (u : ℝ → E) (v : Θ → ℝ → E)
    (B : Set Θ) (μ₀ R : ℝ) : Prop where
  /-- Positive absorbing radius `R > 0`. -/
  radius_pos : 0 < R
  /-- Reference trajectory stays inside `Metric.closedBall 0 R`. -/
  drive_mem : ∀ t : ℝ, 0 ≤ t → u t ∈ Metric.closedBall (0 : E) R
  /-- Nudged trajectories stay inside `Metric.closedBall 0 R` uniformly for `b ∈ B`, `μ ≥ μ₀`. -/
  nudged_mem : ∀ b ∈ B, ∀ μ : ℝ, μ₀ ≤ μ → ∀ t : ℝ, 0 ≤ t → v b t ∈ Metric.closedBall (0 : E) R

/-- Any convex combination `u(t) + θ • (v(b, t) - u(t))` (`θ ∈ [0, 1]`) lies in the absorbing
closed ball `Metric.closedBall 0 R`. -/
theorem HasAbsorbingBall.segment_mem {Θ : Type*} {u : ℝ → E} {v : Θ → ℝ → E}
    {B : Set Θ} {μ₀ R : ℝ}
    (hball : HasAbsorbingBall u v B μ₀ R) {b : Θ} (hb : b ∈ B) {μ : ℝ} (hμ : μ₀ ≤ μ)
    {t : ℝ} (ht : 0 ≤ t) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    u t + θ • (v b t - u t) ∈ Metric.closedBall (0 : E) R := by
  have hu : u t ∈ Metric.closedBall (0 : E) R := hball.drive_mem t ht
  have hv : v b t ∈ Metric.closedBall (0 : E) R := hball.nudged_mem b hb μ hμ t ht
  have hconv : (1 - θ) • u t + θ • v b t ∈ Metric.closedBall (0 : E) R :=
    (convex_closedBall (0 : E) R) hu hv (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  convert hconv using 1
  module

end ProjectionAndBall

section TechnicalAndObservable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]

/-- **Observable parameter restriction**: unknown parameters affect only the observed subspace,
expressed by `J_h ∘ D_b F(v; b) = 0` on `B_v × B`. -/
@[expose] def IsObservableParam (D_bF : E → Θ → Θ →L[ℝ] E) (J_h : E →L[ℝ] E)
    (B_v : Set E) (B : Set Θ) : Prop :=
  ∀ v ∈ B_v, ∀ b ∈ B, J_h.comp (D_bF v b) = 0

/-- Under `IsOrthogonalObsProj I_h J_h` and `IsObservableParam`,
`I_h ∘ D_b F(v; b) = D_b F(v; b)`. -/
theorem IsObservableParam.obs_comp_eq [CompleteSpace E] {I_h J_h : E →L[ℝ] E}
    (hproj : IsOrthogonalObsProj I_h J_h) {D_bF : E → Θ → Θ →L[ℝ] E}
    {B_v : Set E} {B : Set Θ} (hobs : IsObservableParam D_bF J_h B_v B)
    {v : E} (hv : v ∈ B_v) {b : Θ} (hb : b ∈ B) :
    I_h.comp (D_bF v b) = D_bF v b := by
  ext θ
  have h1 : I_h (D_bF v b θ) + J_h (D_bF v b θ) = D_bF v b θ := hproj.add_comp_apply _
  have h2 : J_h (D_bF v b θ) = 0 := DFunLike.congr_fun (hobs v hv b hb) θ
  simpa [h2] using h1

/-- **Technical regularity and Lipschitz bounds**: uniform bounds `L_F` on `‖D_v F‖`, `C_F` on
parameter Lipschitz / `‖D_b F‖`, and `L_Fb` on the mixed second derivative `‖D_b D_v F‖`. -/
structure HasTechnicalBounds (F : E → Θ → E) (D_vF : E → Θ → E →L[ℝ] E)
    (D_bF : E → Θ → Θ →L[ℝ] E) (D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E))
    (B_v : Set E) (B : Set Θ) (L_F C_F L_Fb : ℝ) : Prop where
  /-- Nonnegativity of state-Jacobian bound `L_F`. -/
  L_F_nonneg : 0 ≤ L_F
  /-- Nonnegativity of parameter Lipschitz bound `C_F`. -/
  C_F_nonneg : 0 ≤ C_F
  /-- Nonnegativity of mixed second-derivative bound `L_Fb`. -/
  L_Fb_nonneg : 0 ≤ L_Fb
  /-- Fréchet differentiability of `v ↦ F(v; b)` on `B_v × B`. -/
  hasFDerivAt_state : ∀ v ∈ B_v, ∀ b ∈ B, HasFDerivAt (fun w ↦ F w b) (D_vF v b) v
  /-- Continuity of the state Jacobian `v ↦ D_v F(v; b)` on `B_v` (`C^1` in `v`). -/
  continuousOn_D_vF : ∀ b ∈ B, ContinuousOn (fun v ↦ D_vF v b) B_v
  /-- Uniform operator-norm bound `‖D_v F(v; b)‖ ≤ L_F`. -/
  opNorm_D_vF_le : ∀ v ∈ B_v, ∀ b ∈ B, ‖D_vF v b‖ ≤ L_F
  /-- Uniform parameter Lipschitz bound `‖F(v; b) - F(v; a)‖ ≤ C_F ‖b - a‖`. -/
  lipschitz_param : ∀ v ∈ B_v, ∀ a ∈ B, ∀ b ∈ B, ‖F v b - F v a‖ ≤ C_F * ‖b - a‖
  /-- Uniform operator-norm bound `‖D_b F(v; b)‖ ≤ C_F`. -/
  opNorm_D_bF_le : ∀ v ∈ B_v, ∀ b ∈ B, ‖D_bF v b‖ ≤ C_F
  /-- Chain rule along trajectories `(d/dt) D_b F(v(t); b) = D_bv F(v(t); b)(v'(t))`. -/
  hasDerivAt_D_bF_comp : ∀ (b : Θ), b ∈ B → ∀ (v : ℝ → E) (v' : ℝ → E) (t : ℝ),
    v t ∈ B_v → HasDerivAt v (v' t) t →
      HasDerivAt (fun s ↦ D_bF (v s) b) (D_bvF (v t) b (v' t)) t
  /-- Uniform operator-norm bound `‖D_bv F(v; b)‖ ≤ L_Fb`. -/
  opNorm_D_bvF_le : ∀ v ∈ B_v, ∀ b ∈ B, ‖D_bvF v b‖ ≤ L_Fb

/-- Uniform state Lipschitz bound `‖F(v₁; b) - F(v₂; b)‖ ≤ L_F ‖v₁ - v₂‖` on any convex set
`B_v` implied by `HasTechnicalBounds`. -/
theorem HasTechnicalBounds.lipschitz_state {F : E → Θ → E} {D_vF : E → Θ → E →L[ℝ] E}
    {D_bF : E → Θ → Θ →L[ℝ] E} {D_bvF : E → Θ → E →L[ℝ] (Θ →L[ℝ] E)}
    {B_v : Set E} {B : Set Θ} {L_F C_F L_Fb : ℝ}
    (htech : HasTechnicalBounds F D_vF D_bF D_bvF B_v B L_F C_F L_Fb)
    (hconv : Convex ℝ B_v) {v₁ v₂ : E} (hv₁ : v₁ ∈ B_v) (hv₂ : v₂ ∈ B_v)
    {b : Θ} (hb : b ∈ B) :
    ‖F v₁ b - F v₂ b‖ ≤ L_F * ‖v₁ - v₂‖ :=
  hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (htech.hasFDerivAt_state x hx b hb).hasFDerivWithinAt)
    (fun x hx ↦ htech.opNorm_D_vF_le x hx b hb) hv₂ hv₁

end TechnicalAndObservable

section Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Jacobian dissipation condition**: existence of a symmetric positive definite operator `P`
(with eigenvalue bounds `0 < lamMin ≤ lamMax`) and threshold `μ₀` such that for all `μ ≥ μ₀`,
`v ∈ B_v`, and `b ∈ B`, `⟪P (D_v F(v; b) + μ I_h) x, x⟫ ≥ (α / 2) ‖x‖²`. -/
structure HasJacobianDissipation {Θ : Type*} (D_vF : E → Θ → E →L[ℝ] E) (I_h : E →L[ℝ] E)
    (B_v : Set E) (B : Set Θ) (μ₀ α : ℝ) (P : E →L[ℝ] E) (lamMin lamMax : ℝ) : Prop where
  /-- Coercivity constant `α > 0`. -/
  alpha_pos : 0 < α
  /-- Lower spectral bound `lamMin > 0` on `P`. -/
  lamMin_pos : 0 < lamMin
  /-- Ordering `lamMin ≤ lamMax`. -/
  lamMin_le_lamMax : lamMin ≤ lamMax
  /-- Self-adjointness of `P`. -/
  selfAdjoint_P : IsSelfAdjoint P
  /-- Lower quadratic bound `lamMin ‖x‖² ≤ ⟪P x, x⟫`. -/
  lower_bound_P : ∀ x : E, lamMin * ‖x‖ ^ 2 ≤ ⟪P x, x⟫
  /-- Upper quadratic bound `⟪P x, x⟫ ≤ lamMax ‖x‖²`. -/
  upper_bound_P : ∀ x : E, ⟪P x, x⟫ ≤ lamMax * ‖x‖ ^ 2
  /-- Quadratic dissipation of `D_v F(v; b) + μ I_h` in the `P`-inner product for `μ ≥ μ₀`. -/
  dissipative : ∀ μ : ℝ, μ₀ ≤ μ → ∀ v ∈ B_v, ∀ b ∈ B, ∀ x : E,
    (α / 2) * ‖x‖ ^ 2 ≤ ⟪P ((D_vF v b + μ • I_h) x), x⟫

namespace HasJacobianDissipation

variable {Θ : Type*} {D_vF : E → Θ → E →L[ℝ] E} {I_h : E →L[ℝ] E}
variable {B_v : Set E} {B : Set Θ} {μ₀ α : ℝ} {P : E →L[ℝ] E} {lamMin lamMax : ℝ}

/-- Symmetry of the `P`-inner product `⟪P x, y⟫ = ⟪x, P y⟫`. -/
theorem inner_P_left (hdiss : HasJacobianDissipation D_vF I_h B_v B μ₀ α P lamMin lamMax)
    (x y : E) : ⟪P x, y⟫ = ⟪x, P y⟫ :=
  hdiss.selfAdjoint_P.isSymmetric x y

/-- Symmetrized operator inequality
`⟪(P ∘ (D_v F + μ I_h) + (D_v F + μ I_h)† ∘ P) x, x⟫ ≥ α ‖x‖²`. -/
theorem symm_dissipative (hdiss : HasJacobianDissipation D_vF I_h B_v B μ₀ α P lamMin lamMax)
    {μ : ℝ} (hμ : μ₀ ≤ μ) {v : E} (hv : v ∈ B_v) {b : Θ} (hb : b ∈ B) (x : E) :
    α * ‖x‖ ^ 2 ≤
      ⟪(P.comp (D_vF v b + μ • I_h) + (D_vF v b + μ • I_h).adjoint.comp P) x, x⟫ := by
  have h1 := hdiss.dissipative μ hμ v hv b hb x
  have h2 : ⟪(D_vF v b + μ • I_h).adjoint (P x), x⟫ =
      ⟪P ((D_vF v b + μ • I_h) x), x⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hdiss.inner_P_left, real_inner_comm]
  rw [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, h2]
  linarith

/-- Nonnegativity of the quadratic form `⟪P x, x⟫ ≥ 0`. -/
theorem inner_P_self_nonneg (hdiss : HasJacobianDissipation D_vF I_h B_v B μ₀ α P lamMin lamMax)
    (x : E) : 0 ≤ ⟪P x, x⟫ :=
  le_trans (by positivity [hdiss.lamMin_pos]) (hdiss.lower_bound_P x)

/-- Weighted Cauchy–Schwarz bound `⟪P y, x⟫ ≤ √lamMax * ‖y‖ * √⟪P x, x⟫`. -/
theorem inner_P_le (hdiss : HasJacobianDissipation D_vF I_h B_v B μ₀ α P lamMin lamMax)
    (y x : E) :
    ⟪P y, x⟫ ≤ Real.sqrt lamMax * ‖y‖ * Real.sqrt ⟪P x, x⟫ := by
  have hA : 0 ≤ ⟪P y, y⟫ := hdiss.inner_P_self_nonneg y
  have hC : 0 ≤ ⟪P x, x⟫ := hdiss.inner_P_self_nonneg x
  have hdisc : ⟪P y, x⟫ ^ 2 ≤ ⟪P y, y⟫ * ⟪P x, x⟫ := by
    have hquad : ∀ t : ℝ, 0 ≤ ⟪P y, y⟫ * t ^ 2 + 2 * ⟪P y, x⟫ * t + ⟪P x, x⟫ := by
      intro t
      have hnn := hdiss.inner_P_self_nonneg (t • y + x)
      have hexp : ⟪P (t • y + x), t • y + x⟫ =
          ⟪P y, y⟫ * t ^ 2 + 2 * ⟪P y, x⟫ * t + ⟪P x, x⟫ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real]
        rw [hdiss.inner_P_left x y, real_inner_comm x (P y)]
        ring
      linarith
    by_cases hA0 : ⟪P y, y⟫ = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * ⟪P y, x⟫ * t + ⟪P x, x⟫ := by
        intro t
        have := hquad t
        rw [hA0] at this
        linarith
      have hB0 : ⟪P y, x⟫ = 0 := by
        by_contra hne
        have := hlin (-(⟪P x, x⟫ + 1) / (2 * ⟪P y, x⟫))
        have h2 : 2 * ⟪P y, x⟫ ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp at this
        linarith
      simp [hA0, hB0]
    · have hApos : 0 < ⟪P y, y⟫ := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hquad (-⟪P y, x⟫ / ⟪P y, y⟫)
      have hne := hApos.ne'
      have hval : ⟪P y, y⟫ * (-⟪P y, x⟫ / ⟪P y, y⟫) ^ 2 +
          2 * ⟪P y, x⟫ * (-⟪P y, x⟫ / ⟪P y, y⟫) + ⟪P x, x⟫ =
          (⟪P y, y⟫ * ⟪P x, x⟫ - ⟪P y, x⟫ ^ 2) / ⟪P y, y⟫ := by
        field_simp
        ring
      rw [hval] at this
      have hnum : 0 ≤ ⟪P y, y⟫ * ⟪P x, x⟫ - ⟪P y, x⟫ ^ 2 :=
        (div_nonneg_iff.1 this).resolve_right (fun h ↦ by linarith [h.1]) |>.1
      linarith
  have hsqrt : ⟪P y, x⟫ ≤ Real.sqrt ⟪P y, y⟫ * Real.sqrt ⟪P x, x⟫ := by
    calc
      ⟪P y, x⟫ ≤ Real.sqrt (⟪P y, x⟫ ^ 2) := Real.le_sqrt_of_sq_le le_rfl
      _ ≤ Real.sqrt (⟪P y, y⟫ * ⟪P x, x⟫) := Real.sqrt_le_sqrt hdisc
      _ = Real.sqrt ⟪P y, y⟫ * Real.sqrt ⟪P x, x⟫ := Real.sqrt_mul hA _
  have hPy : Real.sqrt ⟪P y, y⟫ ≤ Real.sqrt lamMax * ‖y‖ := by
    have hlamMax : 0 ≤ lamMax := le_trans hdiss.lamMin_pos.le hdiss.lamMin_le_lamMax
    calc
      Real.sqrt ⟪P y, y⟫ ≤ Real.sqrt (lamMax * ‖y‖ ^ 2) :=
        Real.sqrt_le_sqrt (hdiss.upper_bound_P y)
      _ = Real.sqrt lamMax * Real.sqrt (‖y‖ ^ 2) := Real.sqrt_mul hlamMax _
      _ = Real.sqrt lamMax * ‖y‖ := by rw [Real.sqrt_sq (norm_nonneg y)]
  exact hsqrt.trans (mul_le_mul_of_nonneg_right hPy (Real.sqrt_nonneg _))

end HasJacobianDissipation

/-- **Sufficient condition for Jacobian dissipation**: if `F` has `‖D_v F(v; b)‖ ≤ L_F` and
there exists a symmetric positive definite operator `P_J` supported on `range J_h` satisfying
`⟪P_J J_h D_v F(v; b) J_h x, J_h x⟫ ≥ (γ / 2) ‖J_h x‖²` (`γ > 0`), then `P = I_h + P_J` satisfies
`HasJacobianDissipation` with coercivity `α = γ / 2` for all `μ ≥ μ₀`. -/
theorem hasJacobianDissipation_of_unobserved
    {Θ : Type*} {D_vF : E → Θ → E →L[ℝ] E} {I_h J_h P_J : E →L[ℝ] E}
    {B_v : Set E} {B : Set Θ} {L_F γ lamMinJ lamMaxJ : ℝ}
    (hproj : IsOrthogonalObsProj I_h J_h)
    (hDvF : ∀ v ∈ B_v, ∀ b ∈ B, ‖D_vF v b‖ ≤ L_F)
    (hγ : 0 < γ)
    (hlamMinJ : 0 < lamMinJ)
    (hlamJ_le : lamMinJ ≤ lamMaxJ)
    (hPJ_symm : IsSelfAdjoint P_J)
    (hPJ_obs : P_J.comp I_h = 0)
    (hobs_PJ : I_h.comp P_J = 0)
    (hPJ_lower : ∀ x : E, lamMinJ * ‖J_h x‖ ^ 2 ≤ ⟪P_J (J_h x), J_h x⟫)
    (hPJ_upper : ∀ x : E, ⟪P_J (J_h x), J_h x⟫ ≤ lamMaxJ * ‖J_h x‖ ^ 2)
    (hPJ_norm : ∀ x : E, ‖P_J (J_h x)‖ ≤ lamMaxJ * ‖J_h x‖)
    (hPJ_coercive : ∀ v ∈ B_v, ∀ b ∈ B, ∀ x : E,
      (γ / 2) * ‖J_h x‖ ^ 2 ≤ ⟪P_J (J_h (D_vF v b (J_h x))), J_h x⟫) :
    HasJacobianDissipation D_vF I_h B_v B
      (L_F + 4 * L_F ^ 2 * lamMaxJ ^ 2 / γ + 4 * L_F ^ 2 / γ + γ / 4)
      (γ / 2) (I_h + P_J) (min 1 lamMinJ) (max 1 lamMaxJ) := by
  have hPJ_I : ∀ x : E, P_J (I_h x) = 0 := DFunLike.congr_fun hPJ_obs
  have hI_PJ : ∀ x : E, I_h (P_J x) = 0 := DFunLike.congr_fun hobs_PJ
  have hPJ_J : ∀ x : E, P_J (J_h x) = P_J x := by
    intro x
    have hsplit : P_J (I_h x + J_h x) = P_J x := by rw [hproj.add_comp_apply]
    simpa [map_add, hPJ_I] using hsplit
  have hJ_PJ : ∀ x : E, J_h (P_J x) = P_J x := by
    intro x
    simp [hproj.comp_eq, hI_PJ]
  refine
    { alpha_pos := half_pos hγ
      lamMin_pos := lt_min zero_lt_one hlamMinJ
      lamMin_le_lamMax := (min_le_left 1 lamMinJ).trans (le_max_left 1 lamMaxJ)
      selfAdjoint_P := hproj.selfAdjoint.add hPJ_symm
      lower_bound_P := fun x ↦ ?_
      upper_bound_P := fun x ↦ ?_
      dissipative := fun μ hμ v hv b hb x ↦ ?_ }
  · have hquad : ⟪(I_h + P_J) x, x⟫ = ‖I_h x‖ ^ 2 + ⟪P_J (J_h x), J_h x⟫ := by
      have h1 : ⟪I_h x, x⟫ = ‖I_h x‖ ^ 2 := by
        calc
          ⟪I_h x, x⟫ = ⟪I_h (I_h x), x⟫ := by rw [hproj.apply_apply]
          _ = ⟪I_h x, I_h x⟫ := hproj.inner_apply_left (I_h x) x
          _ = ‖I_h x‖ ^ 2 := real_inner_self_eq_norm_sq _
      have h2 : ⟪P_J x, x⟫ = ⟪P_J (J_h x), J_h x⟫ := by
        calc
          ⟪P_J x, x⟫ = ⟪J_h (P_J x), x⟫ := by rw [hJ_PJ]
          _ = ⟪P_J x, J_h x⟫ := hproj.inner_comp_left (P_J x) x
          _ = ⟪P_J (J_h x), J_h x⟫ := by rw [hPJ_J]
      simp only [FunLike.coe_add, Pi.add_apply, inner_add_left, h1, h2]
    rw [hquad, ← hproj.norm_sq_add_norm_sq x]
    have hmin1 : min 1 lamMinJ ≤ 1 := min_le_left _ _
    have hmin2 : min 1 lamMinJ ≤ lamMinJ := min_le_right _ _
    nlinarith [sq_nonneg ‖I_h x‖, sq_nonneg ‖J_h x‖, hPJ_lower x]
  · have hquad : ⟪(I_h + P_J) x, x⟫ = ‖I_h x‖ ^ 2 + ⟪P_J (J_h x), J_h x⟫ := by
      have h1 : ⟪I_h x, x⟫ = ‖I_h x‖ ^ 2 := by
        calc
          ⟪I_h x, x⟫ = ⟪I_h (I_h x), x⟫ := by rw [hproj.apply_apply]
          _ = ⟪I_h x, I_h x⟫ := hproj.inner_apply_left (I_h x) x
          _ = ‖I_h x‖ ^ 2 := real_inner_self_eq_norm_sq _
      have h2 : ⟪P_J x, x⟫ = ⟪P_J (J_h x), J_h x⟫ := by
        calc
          ⟪P_J x, x⟫ = ⟪J_h (P_J x), x⟫ := by rw [hJ_PJ]
          _ = ⟪P_J x, J_h x⟫ := hproj.inner_comp_left (P_J x) x
          _ = ⟪P_J (J_h x), J_h x⟫ := by rw [hPJ_J]
      simp only [FunLike.coe_add, Pi.add_apply, inner_add_left, h1, h2]
    rw [hquad, ← hproj.norm_sq_add_norm_sq x]
    have hmax1 : (1 : ℝ) ≤ max 1 lamMaxJ := le_max_left _ _
    have hmax2 : lamMaxJ ≤ max 1 lamMaxJ := le_max_right _ _
    nlinarith [sq_nonneg ‖I_h x‖, sq_nonneg ‖J_h x‖, hPJ_upper x]
  · set A : E →L[ℝ] E := D_vF v b
    have hA : ‖A‖ ≤ L_F := hDvF v hv b hb
    have hlamMaxJ_nonneg : 0 ≤ lamMaxJ := le_trans hlamMinJ.le hlamJ_le
    have hP_symm : ∀ y z : E, ⟪(I_h + P_J) y, z⟫ = ⟪y, (I_h + P_J) z⟫ :=
      fun y z ↦ (hproj.selfAdjoint.add hPJ_symm).isSymmetric y z
    have hPJ_symm' : ∀ y z : E, ⟪P_J y, z⟫ = ⟪y, P_J z⟫ :=
      fun y z ↦ hPJ_symm.isSymmetric y z
    have hPI : ∀ y : E, (I_h + P_J) (I_h y) = I_h y := fun y ↦ by
      simp [hproj.apply_apply, hPJ_I]
    have hPJ_eq : ∀ y : E, (I_h + P_J) (J_h y) = P_J (J_h y) := fun y ↦ by
      simp [hproj.apply_comp_apply]
    have hdecomp : ⟪(I_h + P_J) (A x), x⟫ =
        ⟪P_J (J_h (A (J_h x))), J_h x⟫ + ⟪A (J_h x), I_h x⟫ +
          ⟪A (I_h x), P_J (J_h x)⟫ + ⟪A (I_h x), I_h x⟫ := by
      have hx : I_h x + J_h x = x := hproj.add_comp_apply x
      have hAx : A x = A (I_h x) + A (J_h x) := by
        calc
          A x = A (I_h x + J_h x) := by rw [hx]
          _ = A (I_h x) + A (J_h x) := map_add A _ _
      have h1 : ⟪(I_h + P_J) (A (J_h x)), J_h x⟫ = ⟪P_J (J_h (A (J_h x))), J_h x⟫ := by
        rw [hP_symm (A (J_h x)) (J_h x), hPJ_eq, ← hPJ_symm' (A (J_h x)) (J_h x),
          hPJ_J, hPJ_symm']
      have h2 : ⟪(I_h + P_J) (A (J_h x)), I_h x⟫ = ⟪A (J_h x), I_h x⟫ := by
        rw [hP_symm (A (J_h x)) (I_h x), hPI]
      have h3 : ⟪(I_h + P_J) (A (I_h x)), J_h x⟫ = ⟪A (I_h x), P_J (J_h x)⟫ := by
        rw [hP_symm (A (I_h x)) (J_h x), hPJ_eq]
      have h4 : ⟪(I_h + P_J) (A (I_h x)), I_h x⟫ = ⟪A (I_h x), I_h x⟫ := by
        rw [hP_symm (A (I_h x)) (I_h x), hPI]
      calc
        ⟪(I_h + P_J) (A x), x⟫
          = ⟪(I_h + P_J) (A (I_h x) + A (J_h x)), I_h x + J_h x⟫ := by rw [hAx, hx]
        _ = ⟪(I_h + P_J) (A (I_h x)), I_h x⟫ + ⟪(I_h + P_J) (A (I_h x)), J_h x⟫ +
              ⟪(I_h + P_J) (A (J_h x)), I_h x⟫ + ⟪(I_h + P_J) (A (J_h x)), J_h x⟫ := by
            simp only [map_add, inner_add_left, inner_add_right]
            ring
        _ = ⟪P_J (J_h (A (J_h x))), J_h x⟫ + ⟪A (J_h x), I_h x⟫ +
              ⟪A (I_h x), P_J (J_h x)⟫ + ⟪A (I_h x), I_h x⟫ := by
            rw [h1, h2, h3, h4]
            ring
    have ht1 : (γ / 2) * ‖J_h x‖ ^ 2 ≤ ⟪P_J (J_h (A (J_h x))), J_h x⟫ :=
      hPJ_coercive v hv b hb x
    have ht4 : -L_F * ‖I_h x‖ ^ 2 ≤ ⟪A (I_h x), I_h x⟫ := by
      have hcs : |⟪A (I_h x), I_h x⟫| ≤ L_F * ‖I_h x‖ ^ 2 := by
        calc
          |⟪A (I_h x), I_h x⟫| ≤ ‖A (I_h x)‖ * ‖I_h x‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖I_h x‖) * ‖I_h x‖ := by gcongr; exact A.le_opNorm _
          _ ≤ (L_F * ‖I_h x‖) * ‖I_h x‖ := by gcongr
          _ = L_F * ‖I_h x‖ ^ 2 := by ring
      linarith [neg_abs_le ⟪A (I_h x), I_h x⟫]
    have ht2 : -(γ / 8) * ‖J_h x‖ ^ 2 - (4 * L_F ^ 2 / γ) * ‖I_h x‖ ^ 2 ≤
        ⟪A (J_h x), I_h x⟫ := by
      have hcs : |⟪A (J_h x), I_h x⟫| ≤ L_F * ‖J_h x‖ * ‖I_h x‖ := by
        calc
          |⟪A (J_h x), I_h x⟫| ≤ ‖A (J_h x)‖ * ‖I_h x‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖J_h x‖) * ‖I_h x‖ := by gcongr; exact A.le_opNorm _
          _ ≤ L_F * ‖J_h x‖ * ‖I_h x‖ := by gcongr
      have hyoung : L_F * ‖J_h x‖ * ‖I_h x‖ ≤
          (γ / 8) * ‖J_h x‖ ^ 2 + (4 * L_F ^ 2 / γ) * ‖I_h x‖ ^ 2 := by
        have hsq : 0 ≤ (γ * ‖J_h x‖ - 4 * L_F * ‖I_h x‖) ^ 2 := sq_nonneg _
        have hdiv : 0 ≤ (γ * ‖J_h x‖ - 4 * L_F * ‖I_h x‖) ^ 2 / (8 * γ) := by positivity
        have hid : (γ / 8) * ‖J_h x‖ ^ 2 + (4 * L_F ^ 2 / γ) * ‖I_h x‖ ^ 2 -
            L_F * ‖J_h x‖ * ‖I_h x‖ =
            (γ * ‖J_h x‖ - 4 * L_F * ‖I_h x‖) ^ 2 / (8 * γ) +
              (2 * L_F ^ 2 / γ) * ‖I_h x‖ ^ 2 := by
          have hγne : γ ≠ 0 := hγ.ne'
          field_simp
          ring
        have hnonneg2 : 0 ≤ (2 * L_F ^ 2 / γ) * ‖I_h x‖ ^ 2 := by positivity
        linarith
      linarith [neg_abs_le ⟪A (J_h x), I_h x⟫]
    have ht3 : -(γ / 8) * ‖J_h x‖ ^ 2 - (4 * L_F ^ 2 * lamMaxJ ^ 2 / γ) * ‖I_h x‖ ^ 2 ≤
        ⟪A (I_h x), P_J (J_h x)⟫ := by
      have hcs : |⟪A (I_h x), P_J (J_h x)⟫| ≤ L_F * lamMaxJ * ‖J_h x‖ * ‖I_h x‖ := by
        calc
          |⟪A (I_h x), P_J (J_h x)⟫|
            ≤ ‖A (I_h x)‖ * ‖P_J (J_h x)‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖A‖ * ‖I_h x‖) * (lamMaxJ * ‖J_h x‖) := by
              gcongr
              · exact A.le_opNorm _
              · exact hPJ_norm x
          _ ≤ (L_F * ‖I_h x‖) * (lamMaxJ * ‖J_h x‖) := by gcongr
          _ = L_F * lamMaxJ * ‖J_h x‖ * ‖I_h x‖ := by ring
      have hyoung : L_F * lamMaxJ * ‖J_h x‖ * ‖I_h x‖ ≤
          (γ / 8) * ‖J_h x‖ ^ 2 + (4 * L_F ^ 2 * lamMaxJ ^ 2 / γ) * ‖I_h x‖ ^ 2 := by
        have hsq : 0 ≤ (γ * ‖J_h x‖ - 4 * L_F * lamMaxJ * ‖I_h x‖) ^ 2 := sq_nonneg _
        have hdiv : 0 ≤ (γ * ‖J_h x‖ - 4 * L_F * lamMaxJ * ‖I_h x‖) ^ 2 / (8 * γ) := by positivity
        have hid : (γ / 8) * ‖J_h x‖ ^ 2 + (4 * L_F ^ 2 * lamMaxJ ^ 2 / γ) * ‖I_h x‖ ^ 2 -
            L_F * lamMaxJ * ‖J_h x‖ * ‖I_h x‖ =
            (γ * ‖J_h x‖ - 4 * L_F * lamMaxJ * ‖I_h x‖) ^ 2 / (8 * γ) +
              (2 * L_F ^ 2 * lamMaxJ ^ 2 / γ) * ‖I_h x‖ ^ 2 := by
          have hγne : γ ≠ 0 := hγ.ne'
          field_simp
          ring
        have hnonneg2 : 0 ≤ (2 * L_F ^ 2 * lamMaxJ ^ 2 / γ) * ‖I_h x‖ ^ 2 := by positivity
        linarith
      linarith [neg_abs_le ⟪A (I_h x), P_J (J_h x)⟫]
    have hnudging : ⟪(I_h + P_J) (I_h x), x⟫ = ‖I_h x‖ ^ 2 := by
      rw [hPI, ← hproj.apply_apply x, hproj.inner_apply_left (I_h x) x,
        real_inner_self_eq_norm_sq, hproj.apply_apply]
    have hfull : ⟪(I_h + P_J) ((A + μ • I_h) x), x⟫ =
        ⟪(I_h + P_J) (A x), x⟫ + μ * ‖I_h x‖ ^ 2 := by
      have harg : (A + μ • I_h) x = A x + μ • I_h x := by
        rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply]
      rw [harg, map_add, inner_add_left, map_smul, inner_smul_left, RCLike.conj_to_real, hnudging]
    have hμ_bound : (L_F + 4 * L_F ^ 2 * lamMaxJ ^ 2 / γ + 4 * L_F ^ 2 / γ + γ / 4) *
        ‖I_h x‖ ^ 2 ≤ μ * ‖I_h x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hμ (sq_nonneg _)
    have hnorm_split : ‖I_h x‖ ^ 2 + ‖J_h x‖ ^ 2 = ‖x‖ ^ 2 := hproj.norm_sq_add_norm_sq x
    rw [hfull, hdecomp]
    nlinarith

end Dissipation

end Papers.arxiv_2610_02686
