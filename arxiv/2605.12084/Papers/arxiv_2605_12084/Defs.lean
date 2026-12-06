module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youwei Yu, Jionghao Wang, Zhengming Yu,
   Wenping Wang, Lantao Liu, "Learning What Matters: Adaptive Information-Theoretic Objectives
   for Robot Exploration", arXiv:2605.12084 (v1), https://arxiv.org/abs/2605.12084v1, DOI:
   https://doi.org/10.15607/RSS.2026.XXII.137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions for Adaptive Information-Theoretic Objectives in Robot Exploration

This module defines the shared mathematical carriers and baseline objectives for the
formalization of Youwei Yu, Jionghao Wang, Zhengming Yu, Wenping Wang, and Lantao Liu,
*Learning What Matters: Adaptive Information-Theoretic Objectives for Robot Exploration*,
`arXiv:2605.12084v1` (DOI: `10.15607/RSS.2026.XXII.137`), under standard Lean axioms:

* Euclidean state, action, parameter, and finite-horizon trajectory-prefix spaces;
* Hidden-parameter Markov decision processes, induced trajectory densities and measures,
  exploration-augmented policy objectives, least-squares rollout matching, and extended-Kalman
  precision updates;
* Trajectory log-likelihoods, score vectors, Fisher information matrices (FIM), sorted
  orthonormal eigendecompositions, estimator covariance matrices, block submatrices, and the full
  BOED and coordinate-restricted agnostic QOED trace objectives.

## Main declarations

* `Papers.arxiv_2605_12084.HiddenParamMDP`
* `Papers.arxiv_2605_12084.HiddenParamMDP.trajDensity`,
  `Papers.arxiv_2605_12084.HiddenParamMDP.trajMeasure`
* `Papers.arxiv_2605_12084.HiddenParamMDP.trajScore`,
  `Papers.arxiv_2605_12084.HiddenParamMDP.trajFIM`
* `Papers.arxiv_2605_12084.IsSortedEigenDecomp`
* `Papers.arxiv_2605_12084.estimatorCovMatrix`
* `Papers.arxiv_2605_12084.boedObjective`, `Papers.arxiv_2605_12084.agnosticObjective`

## Source correspondence

* `main.tex` (`arXiv:2605.12084v1`):
  Eq. (1)–(5) and Eq. (9).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide formalization notes.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_12084

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

/-! ### Euclidean State, Action, Parameter, and Trajectory Spaces -/

/-- Euclidean state space $\mathbb{R}^{d_s}$ equipped with the standard $\ell_2$ inner product. -/
abbrev StateSpace (d_s : ℕ) : Type := EuclideanSpace ℝ (Fin d_s)

/-- Euclidean action space $\mathbb{R}^{d_a}$ equipped with the standard $\ell_2$ inner product. -/
abbrev ActionSpace (d_a : ℕ) : Type := EuclideanSpace ℝ (Fin d_a)

/-- Euclidean physical-parameter space $\mathbb{R}^m$ equipped with the $\ell_2$ inner product. -/
abbrev ParamSpace (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- Single action-next-state transition pair $(a_k, s_{k+1})$ with $\ell_2$ product norm. -/
abbrev TrajStep (d_s d_a : ℕ) : Type := WithLp 2 (ActionSpace d_a × StateSpace d_s)

/-- Length-$t$ trajectory prefix $\tau_t = [s_0, a_0, s_1, \dots, a_{t-1}, s_t]$ modeled as an
initial state $s_0$ together with $t$ action-next-state steps under the $\ell_2$ product norm. -/
abbrev TrajPrefix (d_s d_a t : ℕ) : Type :=
  WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ TrajStep d_s d_a))

/-- Stochastic Markov policy density $\pi(a \mid s)$ with respect to the action reference
measure. -/
abbrev StochasticPolicy (d_s d_a : ℕ) : Type := StateSpace d_s → ActionSpace d_a → ℝ

/-- Initial state $s_0$ of a trajectory prefix $\tau_t$. -/
def initState {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) : StateSpace d_s :=
  (WithLp.equiv 2 _ τ).1

theorem initState_def {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) :
    initState τ = (WithLp.equiv 2 _ τ).1 := by rfl

@[simp]
theorem initState_toLp {d_s d_a t : ℕ}
    (s₀ : StateSpace d_s) (steps : PiLp 2 fun _ : Fin t ↦ TrajStep d_s d_a) :
    initState (WithLp.toLp 2 (s₀, steps)) = s₀ := by rfl

/-- Action $a_k$ at step $k < t$ along a trajectory prefix $\tau_t$. -/
def actionAt {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) (k : Fin t) : ActionSpace d_a :=
  (WithLp.equiv 2 _ ((WithLp.equiv 2 _ (WithLp.equiv 2 _ τ).2) k)).1

theorem actionAt_def {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) (k : Fin t) :
    actionAt τ k = (WithLp.equiv 2 _ ((WithLp.equiv 2 _ (WithLp.equiv 2 _ τ).2) k)).1 := by rfl

/-- Next state $s_{k+1}$ produced at step $k < t$ along a trajectory prefix $\tau_t$. -/
def nextStateAt {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) (k : Fin t) : StateSpace d_s :=
  (WithLp.equiv 2 _ ((WithLp.equiv 2 _ (WithLp.equiv 2 _ τ).2) k)).2

theorem nextStateAt_def {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) (k : Fin t) :
    nextStateAt τ k = (WithLp.equiv 2 _ ((WithLp.equiv 2 _ (WithLp.equiv 2 _ τ).2) k)).2 := by rfl

/-- State $s_i$ for $0 \le i \le t$ along a trajectory prefix $\tau_t$: $s_0$ at $i = 0$ and
$s_{k+1}$ at $i = k + 1$. -/
def stateAt {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) (i : Fin (t + 1)) : StateSpace d_s :=
  Fin.cases (initState τ) (fun k ↦ nextStateAt τ k) i

theorem stateAt_def {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) (i : Fin (t + 1)) :
    stateAt τ i = Fin.cases (initState τ) (fun k ↦ nextStateAt τ k) i := by rfl

@[simp]
theorem stateAt_zero {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) :
    stateAt τ 0 = initState τ := by rfl

@[simp]
theorem stateAt_succ {d_s d_a t : ℕ} (τ : TrajPrefix d_s d_a t) (k : Fin t) :
    stateAt τ k.succ = nextStateAt τ k := by rfl

/-- Truncation of a length-$T$ trajectory $\tau_T$ to its length-$t$ prefix $\tau_t$ for
$t \le T$. -/
def trajTrunc {d_s d_a t T : ℕ} (ht : t ≤ T) (τ : TrajPrefix d_s d_a T) : TrajPrefix d_s d_a t :=
  WithLp.toLp 2
    (initState τ, WithLp.toLp 2 fun k : Fin t ↦
      (WithLp.equiv 2 _ (WithLp.equiv 2 _ τ).2) (Fin.castLE ht k))

theorem trajTrunc_def {d_s d_a t T : ℕ} (ht : t ≤ T) (τ : TrajPrefix d_s d_a T) :
    trajTrunc ht τ = WithLp.toLp 2
      (initState τ, WithLp.toLp 2 fun k : Fin t ↦
        (WithLp.equiv 2 _ (WithLp.equiv 2 _ τ).2) (Fin.castLE ht k)) := by rfl

@[simp]
theorem initState_trajTrunc {d_s d_a t T : ℕ} (ht : t ≤ T) (τ : TrajPrefix d_s d_a T) :
    initState (trajTrunc ht τ) = initState τ := by rfl

@[simp]
theorem actionAt_trajTrunc {d_s d_a t T : ℕ} (ht : t ≤ T) (τ : TrajPrefix d_s d_a T) (k : Fin t) :
    actionAt (trajTrunc ht τ) k = actionAt τ (Fin.castLE ht k) := by rfl

@[simp]
theorem nextStateAt_trajTrunc {d_s d_a t T : ℕ} (ht : t ≤ T) (τ : TrajPrefix d_s d_a T)
    (k : Fin t) :
    nextStateAt (trajTrunc ht τ) k = nextStateAt τ (Fin.castLE ht k) := by rfl

/-! ### Hidden-Parameter Markov Decision Process and Trajectory Distributions -/

/-- Hidden-parameter Markov decision process
$\langle \mathcal{S}, \mathcal{A}, \Phi, p_0, P, p(\phi), R, T, \gamma \rangle$ over Euclidean
state, action, and physical-parameter spaces with reference measures `stateRef` and
`actionRef`. -/
structure HiddenParamMDP (d_s d_a m : ℕ) where
  /-- Admissible state subset $\mathcal{S} \subseteq \mathbb{R}^{d_s}$. -/
  stateSet : Set (StateSpace d_s)
  /-- Admissible action subset $\mathcal{A} \subseteq \mathbb{R}^{d_a}$. -/
  actionSet : Set (ActionSpace d_a)
  /-- Admissible hidden-parameter subset $\Phi \subseteq \mathbb{R}^m$. -/
  paramSet : Set (ParamSpace m)
  /-- Reference measure on $\mathbb{R}^{d_s}$ for initial and transition densities. -/
  stateRef : Measure (StateSpace d_s)
  /-- Reference measure on $\mathbb{R}^{d_a}$ for stochastic policy densities. -/
  actionRef : Measure (ActionSpace d_a)
  /-- Initial-state density $p_0(s_0)$ with respect to `stateRef`. -/
  initDensity : StateSpace d_s → ℝ
  /-- Conditional transition density $p(s_{k+1} \mid s_k, a_k, \phi)$ with respect to
  `stateRef`. -/
  transDensity : StateSpace d_s → ActionSpace d_a → ParamSpace m → StateSpace d_s → ℝ
  /-- Prior probability distribution $p(\phi)$ over hidden physical parameters. -/
  paramPrior : Measure (ParamSpace m)
  /-- Per-step task reward $R : \mathbb{R}^{d_s} \times \mathbb{R}^{d_a} \to \mathbb{R}$. -/
  reward : StateSpace d_s → ActionSpace d_a → ℝ
  /-- Finite planning horizon $T \in \mathbb{N}^+$. -/
  horizon : ℕ
  /-- Positivity of the planning horizon $T > 0$. -/
  horizon_pos : 0 < horizon
  /-- Discount factor $\gamma \in (0, 1]$. -/
  discount : ℝ
  /-- Strict positivity $\gamma > 0$ of the discount factor. -/
  discount_pos : 0 < discount
  /-- Upper bound $\gamma \le 1$ on the discount factor. -/
  discount_le_one : discount ≤ 1

namespace HiddenParamMDP

/-- Reference product measure on length-$t$ trajectory prefixes induced by `stateRef` and
`actionRef`. -/
def trajRef {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ) :
    Measure (TrajPrefix d_s d_a t) :=
  let stepRef : Measure (TrajStep d_s d_a) :=
    (M.actionRef.prod M.stateRef).map (WithLp.toLp 2)
  let stepsRef : Measure (PiLp 2 fun _ : Fin t ↦ TrajStep d_s d_a) :=
    (Measure.pi fun _ : Fin t ↦ stepRef).map (WithLp.toLp 2)
  (M.stateRef.prod stepsRef).map (WithLp.toLp 2)

theorem trajRef_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ) :
    M.trajRef t =
      (M.stateRef.prod
        ((Measure.pi fun _ : Fin t ↦
          (M.actionRef.prod M.stateRef).map (WithLp.toLp 2)).map (WithLp.toLp 2))).map
        (WithLp.toLp 2) := by rfl

/-- Reference product measure on fixed-action state rollouts $(s_0, (s_1, \dots, s_t))$. -/
def stateRolloutRef {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ) :
    Measure (WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) :=
  (M.stateRef.prod ((Measure.pi fun _ : Fin t ↦ M.stateRef).map (WithLp.toLp 2))).map
    (WithLp.toLp 2)

theorem stateRolloutRef_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ) :
    M.stateRolloutRef t =
      (M.stateRef.prod ((Measure.pi fun _ : Fin t ↦ M.stateRef).map (WithLp.toLp 2))).map
        (WithLp.toLp 2) := by rfl

/-- Induced trajectory-prefix density
$p(\tau_t \mid \phi, \pi) = p_0(s_0) \prod_{k=0}^{t-1} \pi(a_k \mid s_k)
  p(s_{k+1} \mid s_k, a_k, \phi)$. -/
def trajDensity {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) (τ : TrajPrefix d_s d_a t) : ℝ :=
  M.initDensity (initState τ) *
    ∏ k : Fin t,
      π (stateAt τ k.castSucc) (actionAt τ k) *
        M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k)

theorem trajDensity_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) (τ : TrajPrefix d_s d_a t) :
    M.trajDensity t π φ τ =
      M.initDensity (initState τ) *
        ∏ k : Fin t,
          π (stateAt τ k.castSucc) (actionAt τ k) *
            M.transDensity (stateAt τ k.castSucc) (actionAt τ k) φ (nextStateAt τ k) := by rfl

@[simp]
theorem trajDensity_zero {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) (τ : TrajPrefix d_s d_a 0) :
    M.trajDensity 0 π φ τ = M.initDensity (initState τ) := by
  simp [M.trajDensity_def]

/-- Induced trajectory-prefix measure $p(\tau_t \mid \phi, \pi)\,d\nu_t(\tau_t)$. -/
def trajMeasure {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) : Measure (TrajPrefix d_s d_a t) :=
  (M.trajRef t).withDensity fun τ ↦ ENNReal.ofReal (M.trajDensity t π φ τ)

theorem trajMeasure_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) :
    M.trajMeasure t π φ =
      (M.trajRef t).withDensity fun τ ↦ ENNReal.ofReal (M.trajDensity t π φ τ) := by rfl

/-- Fixed-action trajectory rollout density
$p(\tau_t \mid \phi, A_t) = p_0(s_0) \prod_{k=0}^{t-1} p(s_{k+1} \mid s_k, a_k, \phi)$ for a
prescribed open-loop action sequence $A_t : \mathrm{Fin}\;t \to \mathbb{R}^{d_a}$. -/
def fixedActionRolloutDensity {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) {t : ℕ}
    (A_seq : Fin t → ActionSpace d_a) (φ : ParamSpace m)
    (s : WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) : ℝ :=
  let s₀ := (WithLp.equiv 2 _ s).1
  let s_next := WithLp.equiv 2 _ (WithLp.equiv 2 _ s).2
  let stateSeq : Fin (t + 1) → StateSpace d_s := Fin.cases s₀ s_next
  M.initDensity s₀ *
    ∏ k : Fin t, M.transDensity (stateSeq k.castSucc) (A_seq k) φ (s_next k)

theorem fixedActionRolloutDensity_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) {t : ℕ}
    (A_seq : Fin t → ActionSpace d_a) (φ : ParamSpace m)
    (s : WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) :
    M.fixedActionRolloutDensity A_seq φ s =
      M.initDensity (WithLp.equiv 2 _ s).1 *
        ∏ k : Fin t,
          M.transDensity
            (Fin.cases (WithLp.equiv 2 _ s).1 (WithLp.equiv 2 _ (WithLp.equiv 2 _ s).2) k.castSucc)
            (A_seq k) φ ((WithLp.equiv 2 _ (WithLp.equiv 2 _ s).2) k) := by rfl

/-- Fixed-action rollout measure induced by `fixedActionRolloutDensity`. -/
def fixedActionRolloutMeasure {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) {t : ℕ}
    (A_seq : Fin t → ActionSpace d_a) (φ : ParamSpace m) :
    Measure (WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) :=
  (M.stateRolloutRef t).withDensity fun s ↦
    ENNReal.ofReal (M.fixedActionRolloutDensity A_seq φ s)

theorem fixedActionRolloutMeasure_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) {t : ℕ}
    (A_seq : Fin t → ActionSpace d_a) (φ : ParamSpace m) :
    M.fixedActionRolloutMeasure A_seq φ =
      (M.stateRolloutRef t).withDensity fun s ↦
        ENNReal.ofReal (M.fixedActionRolloutDensity A_seq φ s) := by rfl

end HiddenParamMDP

/-- Embed a state rollout together with a fixed action sequence $A_t$ as a full trajectory
prefix $\tau_t$. -/
def embedFixedActionRollout {d_s d_a t : ℕ} (A_seq : Fin t → ActionSpace d_a)
    (s : WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) :
    TrajPrefix d_s d_a t :=
  WithLp.toLp 2
    ((WithLp.equiv 2 _ s).1,
      WithLp.toLp 2 fun k : Fin t ↦
        WithLp.toLp 2 (A_seq k, (WithLp.equiv 2 _ (WithLp.equiv 2 _ s).2) k))

theorem embedFixedActionRollout_def {d_s d_a t : ℕ} (A_seq : Fin t → ActionSpace d_a)
    (s : WithLp 2 (StateSpace d_s × (PiLp 2 fun _ : Fin t ↦ StateSpace d_s))) :
    embedFixedActionRollout A_seq s =
      WithLp.toLp 2
        ((WithLp.equiv 2 _ s).1,
          WithLp.toLp 2 fun k : Fin t ↦
            WithLp.toLp 2 (A_seq k, (WithLp.equiv 2 _ (WithLp.equiv 2 _ s).2) k)) := by rfl

namespace HiddenParamMDP

/-- Least-squares parameter-estimation objective
$\mathbb{E}_{\tau_t \sim p(\tau_t \mid \phi, A_t)}[\|\tau_t^{\mathrm{obs}} - \tau_t\|_2^2]$
matching simulated fixed-action rollouts to an observed trajectory prefix
$\tau_t^{\mathrm{obs}}$. -/
def lseParamObjective {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) {t : ℕ}
    (τ_obs : TrajPrefix d_s d_a t) (φ : ParamSpace m) : ℝ :=
  ∫ s, ‖τ_obs - embedFixedActionRollout (actionAt τ_obs) s‖ ^ 2
    ∂(M.fixedActionRolloutMeasure (actionAt τ_obs) φ)

theorem lseParamObjective_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) {t : ℕ}
    (τ_obs : TrajPrefix d_s d_a t) (φ : ParamSpace m) :
    M.lseParamObjective τ_obs φ =
      ∫ s, ‖τ_obs - embedFixedActionRollout (actionAt τ_obs) s‖ ^ 2
        ∂(M.fixedActionRolloutMeasure (actionAt τ_obs) φ) := by rfl

end HiddenParamMDP

/-- Extended-Kalman-style Gaussian belief covariance update
$\Sigma_\phi^{+} = (\mathcal{F}_{\hat\phi} + \Sigma_\phi^{-1})^{-1}$. -/
def ekfCovUpdate {m : ℕ} (F S_cov : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (F + S_cov⁻¹)⁻¹

theorem ekfCovUpdate_def {m : ℕ} (F S_cov : Matrix (Fin m) (Fin m) ℝ) :
    ekfCovUpdate F S_cov = (F + S_cov⁻¹)⁻¹ := by rfl

namespace HiddenParamMDP

/-- Discounted exploration-augmented cumulative return along a horizon-$T$ trajectory $\tau_T$
for parameter $\phi$, trade-off weight $\alpha \ge 0$, and prefix bonus family
$B_t(\phi, \tau_t)$. -/
def trajExplorationReturn {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (α : ℝ)
    (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (φ : ParamSpace m) (τ : TrajPrefix d_s d_a M.horizon) : ℝ :=
  ∑ t : Fin M.horizon,
    M.discount ^ (t : ℕ) *
      (M.reward (stateAt τ t.castSucc) (actionAt τ t) +
        α * bonus (t : ℕ) φ (trajTrunc (Nat.le_of_lt t.isLt) τ))

theorem trajExplorationReturn_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (α : ℝ)
    (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (φ : ParamSpace m) (τ : TrajPrefix d_s d_a M.horizon) :
    M.trajExplorationReturn α bonus φ τ =
      ∑ t : Fin M.horizon,
        M.discount ^ (t : ℕ) *
          (M.reward (stateAt τ t.castSucc) (actionAt τ t) +
            α * bonus (t : ℕ) φ (trajTrunc (Nat.le_of_lt t.isLt) τ)) := by rfl

/-- Policy-learning objective with exploration bonus:
$\mathbb{E}_{\phi \sim p(\phi),\, \tau_T \sim p(\tau_T \mid \phi, \pi)}
  [\sum_{t=0}^{T-1} \gamma^t (R(s_t, a_t) + \alpha \mathcal{B}(\phi \mid \tau_t))]$. -/
def policyExplorationObjective {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (α : ℝ)
    (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (π : StochasticPolicy d_s d_a) : ℝ :=
  ∫ φ, (∫ τ, M.trajExplorationReturn α bonus φ τ ∂(M.trajMeasure M.horizon π φ)) ∂M.paramPrior

theorem policyExplorationObjective_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (α : ℝ)
    (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (π : StochasticPolicy d_s d_a) :
    M.policyExplorationObjective α bonus π =
      ∫ φ, (∫ τ, M.trajExplorationReturn α bonus φ τ ∂(M.trajMeasure M.horizon π φ))
        ∂M.paramPrior := by rfl

/-- Optimality predicate $\pi^\star \in \arg\max_{\pi \in \Pi} J(\pi)$ for policy learning with an
exploration objective over a policy class $\Pi$. -/
def IsOptimalExplorationPolicy {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (α : ℝ)
    (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (polSet : Set (StochasticPolicy d_s d_a)) (π_star : StochasticPolicy d_s d_a) : Prop :=
  π_star ∈ polSet ∧ ∀ π ∈ polSet,
    M.policyExplorationObjective α bonus π ≤ M.policyExplorationObjective α bonus π_star

@[simp]
theorem isOptimalExplorationPolicy_iff {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (α : ℝ)
    (bonus : ∀ t : ℕ, ParamSpace m → TrajPrefix d_s d_a t → ℝ)
    (polSet : Set (StochasticPolicy d_s d_a)) (π_star : StochasticPolicy d_s d_a) :
    M.IsOptimalExplorationPolicy α bonus polSet π_star ↔
      π_star ∈ polSet ∧ ∀ π ∈ polSet,
        M.policyExplorationObjective α bonus π ≤
          M.policyExplorationObjective α bonus π_star := by rfl

/-! ### Score Vectors, Fisher Information Matrices, and Eigendecompositions -/

/-- Trajectory log-likelihood $\log p(\tau_t \mid \phi, \pi)$. -/
def trajLogLikelihood {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (τ : TrajPrefix d_s d_a t) (φ : ParamSpace m) : ℝ :=
  Real.log (M.trajDensity t π φ τ)

theorem trajLogLikelihood_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (τ : TrajPrefix d_s d_a t) (φ : ParamSpace m) :
    M.trajLogLikelihood t π τ φ = Real.log (M.trajDensity t π φ τ) := by rfl

/-- Single-transition log-likelihood $\log p(s' \mid s, a, \phi)$. -/
def stepLogLikelihood {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (s : StateSpace d_s) (a : ActionSpace d_a) (s' : StateSpace d_s) (φ : ParamSpace m) : ℝ :=
  Real.log (M.transDensity s a φ s')

theorem stepLogLikelihood_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (s : StateSpace d_s) (a : ActionSpace d_a) (s' : StateSpace d_s) (φ : ParamSpace m) :
    M.stepLogLikelihood s a s' φ = Real.log (M.transDensity s a φ s') := by rfl

/-- Trajectory score vector $g(\tau_t, \phi) = \nabla_\phi \log p(\tau_t \mid \phi, \pi)$ in
$\mathbb{R}^m$. -/
def trajScore {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (τ : TrajPrefix d_s d_a t) (φ : ParamSpace m) : ParamSpace m :=
  gradient (M.trajLogLikelihood t π τ) φ

theorem trajScore_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (τ : TrajPrefix d_s d_a t) (φ : ParamSpace m) :
    M.trajScore t π τ φ = gradient (M.trajLogLikelihood t π τ) φ := by rfl

/-- Per-transition score vector $\nabla_\phi \log p(s' \mid s, a, \phi)$ in $\mathbb{R}^m$. -/
def stepScore {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (s : StateSpace d_s) (a : ActionSpace d_a) (s' : StateSpace d_s) (φ : ParamSpace m) :
    ParamSpace m :=
  gradient (M.stepLogLikelihood s a s') φ

theorem stepScore_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m)
    (s : StateSpace d_s) (a : ActionSpace d_a) (s' : StateSpace d_s) (φ : ParamSpace m) :
    M.stepScore s a s' φ = gradient (M.stepLogLikelihood s a s') φ := by rfl

end HiddenParamMDP

/-- Second-moment outer-product matrix $\mathbb{E}_{\omega \sim \mu}[g(\omega) g(\omega)^\top]$
in $\mathbb{R}^{m \times m}$ for a random vector $g : \Omega \to \mathbb{R}^m$. -/
def scoreOuterMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω)
    (g : Ω → ParamSpace m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, g ω i * g ω j ∂μ

theorem scoreOuterMatrix_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω)
    (g : Ω → ParamSpace m) :
    scoreOuterMatrix μ g = Matrix.of fun i j ↦ ∫ ω, g ω i * g ω j ∂μ := by rfl

@[simp]
theorem scoreOuterMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (μ : Measure Ω)
    (g : Ω → ParamSpace m) (i j : Fin m) :
    scoreOuterMatrix μ g i j = ∫ ω, g ω i * g ω j ∂μ := by rfl

namespace HiddenParamMDP

/-- Fisher information matrix $\mathcal{F}_\phi(\pi) =
\mathbb{E}_{\tau_t \sim p(\tau_t \mid \phi, \pi)}[g(\tau_t, \phi) g(\tau_t, \phi)^\top]$ of a
hidden-parameter MDP at horizon $t$, policy $\pi$, and parameter $\phi$. -/
def trajFIM {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) : Matrix (Fin m) (Fin m) ℝ :=
  scoreOuterMatrix (M.trajMeasure t π φ) (fun τ ↦ M.trajScore t π τ φ)

theorem trajFIM_def {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) :
    M.trajFIM t π φ = scoreOuterMatrix (M.trajMeasure t π φ) (fun τ ↦ M.trajScore t π τ φ) := by
  exact Eq.refl (M.trajFIM t π φ)

@[simp]
theorem trajFIM_apply {d_s d_a m : ℕ} (M : HiddenParamMDP d_s d_a m) (t : ℕ)
    (π : StochasticPolicy d_s d_a) (φ : ParamSpace m) (i j : Fin m) :
    M.trajFIM t π φ i j = ∫ τ, M.trajScore t π τ φ i * M.trajScore t π τ φ j
      ∂(M.trajMeasure t π φ) := by rfl

end HiddenParamMDP

/-- Full T-optimal Bayesian optimal experimental design (BOED) objective
$\mathcal{B}_{\mathrm{BOED}} = \mathrm{tr}(\mathcal{F})$. -/
def boedObjective {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  F.trace

theorem boedObjective_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) :
    boedObjective F = F.trace := by rfl

@[simp]
theorem boedObjective_eq_trace {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) :
    boedObjective F = F.trace := by rfl

/-- Sorted orthonormal eigendecomposition $F = W \mathrm{diag}(\lambda_1, \dots, \lambda_m) W^\top$
with $W^\top W = I_m$ and $\lambda_1 \ge \dots \ge \lambda_m$. -/
def IsSortedEigenDecomp {m : ℕ} (F W : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) : Prop :=
  Wᵀ * W = 1 ∧ Antitone lam ∧ F = W * Matrix.diagonal lam * Wᵀ

@[simp]
theorem isSortedEigenDecomp_iff {m : ℕ} (F W : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    IsSortedEigenDecomp F W lam ↔
      Wᵀ * W = 1 ∧ Antitone lam ∧ F = W * Matrix.diagonal lam * Wᵀ := by rfl

/-- $i$-th column vector $w_i \in \mathbb{R}^m$ of a matrix $W \in \mathbb{R}^{m \times m}$. -/
def eigenCol {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : ParamSpace m :=
  WithLp.toLp 2 fun j ↦ W j i

theorem eigenCol_def {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    eigenCol W i = WithLp.toLp 2 fun j ↦ W j i := by rfl

@[simp]
theorem eigenCol_apply {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    eigenCol W i j = W j i := by rfl

/-- Covariance matrix $\Sigma_{\hat\phi} =
\mathbb{E}[(\hat\phi - \mathbb{E}[\hat\phi])(\hat\phi - \mathbb{E}[\hat\phi])^\top]$ of an
estimator $\hat\phi : \Omega \to \mathbb{R}^m$ under measure $\mu$. -/
def estimatorCovMatrix {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (φ_hat : Ω → ParamSpace m) (μ : Measure Ω) : Matrix (Fin m) (Fin m) ℝ :=
  let mean : Fin m → ℝ := fun i ↦ ∫ ω, φ_hat ω i ∂μ
  Matrix.of fun i j ↦ ∫ ω, (φ_hat ω i - mean i) * (φ_hat ω j - mean j) ∂μ

theorem estimatorCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (φ_hat : Ω → ParamSpace m) (μ : Measure Ω) :
    estimatorCovMatrix φ_hat μ =
      Matrix.of fun i j ↦
        ∫ ω, (φ_hat ω i - ∫ ω', φ_hat ω' i ∂μ) * (φ_hat ω j - ∫ ω', φ_hat ω' j ∂μ) ∂μ := by rfl

@[simp]
theorem estimatorCovMatrix_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (φ_hat : Ω → ParamSpace m) (μ : Measure Ω) (i j : Fin m) :
    estimatorCovMatrix φ_hat μ i j =
      ∫ ω, (φ_hat ω i - ∫ ω', φ_hat ω' i ∂μ) * (φ_hat ω j - ∫ ω', φ_hat ω' j ∂μ) ∂μ := by rfl

/-! ### Block Submatrices and Agnostic Trace Objective -/

/-- Block submatrix $F_{\mathbf{k}\mathbf{l}} = F[\mathbf{k}, \mathbf{l}] \in
\mathbb{R}^{|\mathbf{k}| \times |\mathbf{l}|}$. -/
def fimBlock {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k l : Finset (Fin m)) : Matrix k l ℝ :=
  F.submatrix Subtype.val Subtype.val

theorem fimBlock_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k l : Finset (Fin m)) :
    fimBlock F k l = F.submatrix Subtype.val Subtype.val := by rfl

@[simp]
theorem fimBlock_apply {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k l : Finset (Fin m))
    (i : k) (j : l) :
    fimBlock F k l i j = F i.1 j.1 := by rfl

/-- Principal submatrix $F_{\mathbf{k}\mathbf{k}} = F[\mathbf{k}, \mathbf{k}]$. -/
def principalBlock {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) : Matrix k k ℝ :=
  fimBlock F k k

theorem principalBlock_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    principalBlock F k = fimBlock F k k := by rfl

@[simp]
theorem principalBlock_apply {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m))
    (i j : k) :
    principalBlock F k i j = F i.1 j.1 := by rfl

/-- Agnostic QOED exploration objective
$\mathcal{B}_{\mathrm{Agnostic}} = \mathrm{tr}(\mathcal{F}_{\mathbf{k}\mathbf{k}})$. -/
def agnosticObjective {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) : ℝ :=
  (principalBlock F k).trace

theorem agnosticObjective_def {m : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (k : Finset (Fin m)) :
    agnosticObjective F k = (principalBlock F k).trace := by rfl

end Papers.arxiv_2605_12084

end
