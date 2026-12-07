module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Stochastic Barrier Certificates in the Presence of Dynamic Obstacles",
   arXiv:2604.20208 (v2), https://arxiv.org/abs/2604.20208. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.StochasticBarrier
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

/-!
# Problem Formulation for Stochastic Barrier Certificates with Dynamic Obstacles

This module formalizes Section 2 (`CDC26/sections/2_problem.tex`) of Mazouz, Laurenti, and
Lahijanian, *"Stochastic Barrier Certificates in the Presence of Dynamic Obstacles"*
(`arXiv:2604.20208v2`):

* Discrete-time stochastic difference system (`\eqref{eq:system}`),
* Pushforward Markov transition kernel (`\eqref{eq:transition_kernel}`),
* Deterministic dynamic obstacles (`\eqref{eq:obstacle}`),
* Finite-horizon probabilistic safety (`Definition 1`, `def: probabilistic safety`),
* Polynomial dynamics, basic closed semi-algebraic sets, and MGF assumption (`Assumption 1`,
  `asp:1`), and
* The finite-horizon safety verification problem (`Problem 1`, `Prob:Verification`).
-/

public section

namespace Papers.arxiv_2604_20208

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Stochastic difference system and pushforward transition kernel -/

/-- A discrete-time continuous-space stochastic system `x_{k+1} = f(x_k, w_k)` with Lipschitz
continuous vector field `f : ℝ^n × ℝ^w → ℝ^n` and i.i.d. disturbance distribution `p_w`
(`\eqref{eq:system}`). -/
structure StochasticSystem (n w : ℕ) where
  /-- State transition vector field `f : ℝ^n × ℝ^w → ℝ^n`. -/
  f : (Fin n → ℝ) × (Fin w → ℝ) → (Fin n → ℝ)
  /-- `f` is Lipschitz continuous. -/
  hf_lipschitz : ∃ K : NNReal, LipschitzWith K f
  /-- Distribution `p_w` of the i.i.d. disturbance `w_k`. -/
  p_w : Measure (Fin w → ℝ)
  /-- `p_w` is a probability measure. -/
  hp_w : IsProbabilityMeasure p_w

namespace StochasticSystem

variable {n w : ℕ}

scoped instance instIsProbabilityMeasureNoise (sys : StochasticSystem n w) :
    IsProbabilityMeasure sys.p_w :=
  sys.hp_w

/-- The vector field `sys.f` is continuous. -/
theorem hf_continuous (sys : StochasticSystem n w) : Continuous sys.f := by
  obtain ⟨K, hK⟩ := sys.hf_lipschitz
  exact hK.continuous

/-- The vector field `sys.f` is Borel measurable. -/
theorem hf_measurable (sys : StochasticSystem n w) : Measurable sys.f :=
  sys.hf_continuous.measurable

/-- For each fixed state `x`, `u ↦ sys.f (x, u)` is Borel measurable. -/
theorem hf_measurable_right (sys : StochasticSystem n w) (x : Fin n → ℝ) :
    Measurable (fun u ↦ sys.f (x, u)) :=
  sys.hf_measurable.comp (measurable_const.prodMk measurable_id)

/-- Transition kernel `T(X | x) = ∫ 1_X(f(x, w)) p_w(dw)` of System `\eqref{eq:system}`
(`\eqref{eq:transition_kernel}`). -/
noncomputable def transitionKernel (sys : StochasticSystem n w) :
    Kernel (Fin n → ℝ) (Fin n → ℝ) :=
  (Kernel.id.prod (Kernel.const (Fin n → ℝ) sys.p_w)).map sys.f

/-- At state `x`, `sys.transitionKernel x` is the pushforward of `sys.p_w` by `u ↦ sys.f (x, u)`. -/
theorem transitionKernel_apply (sys : StochasticSystem n w) (x : Fin n → ℝ) :
    sys.transitionKernel x = sys.p_w.map (fun u ↦ sys.f (x, u)) := by
  have : IsProbabilityMeasure sys.p_w := sys.hp_w
  rw [transitionKernel, Kernel.map_apply _ sys.hf_measurable, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply]
  have hprod : (Measure.dirac x).prod sys.p_w = sys.p_w.map (Prod.mk x) := by
    ext s hs
    rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  rw [hprod, Measure.map_map sys.hf_measurable measurable_prodMk_left]
  rfl

scoped instance instIsMarkovKernelTransition (sys : StochasticSystem n w) :
    IsMarkovKernel sys.transitionKernel := by
  have : IsProbabilityMeasure sys.p_w := sys.hp_w
  refine ⟨fun x ↦ ?_⟩
  rw [sys.transitionKernel_apply x]
  exact ⟨by rw [Measure.map_apply (sys.hf_measurable_right x) .univ]; simp⟩

/-- Exact integral formula `\eqref{eq:transition_kernel}` for `sys.transitionKernel`:
`(sys.transitionKernel x).real X = ∫ u, X.indicator 1 (sys.f (x, u)) ∂sys.p_w`. -/
theorem transitionKernel_apply_real (sys : StochasticSystem n w)
    {X : Set (Fin n → ℝ)} (hX : MeasurableSet X) (x : Fin n → ℝ) :
    (sys.transitionKernel x).real X =
      ∫ u, X.indicator (fun _ ↦ (1 : ℝ)) (sys.f (x, u)) ∂sys.p_w := by
  have : IsProbabilityMeasure sys.p_w := sys.hp_w
  rw [sys.transitionKernel_apply x, measureReal_def,
    Measure.map_apply (sys.hf_measurable_right x) hX]
  have hind : (fun u ↦ X.indicator (fun _ ↦ (1 : ℝ)) (sys.f (x, u))) =
      ((fun u ↦ sys.f (x, u)) ⁻¹' X).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    by_cases hu : sys.f (x, u) ∈ X <;> simp [hu]
  rw [hind, integral_indicator_const _ (hX.preimage (sys.hf_measurable_right x)),
    Measure.real_def, smul_eq_mul, mul_one]

/-- Expectation against the transition kernel equals expectation over the noise distribution:
`∫ y, B y ∂(sys.transitionKernel x) = ∫ u, B (sys.f (x, u)) ∂sys.p_w`. -/
theorem integral_transitionKernel (sys : StochasticSystem n w) (x : Fin n → ℝ)
    {B : (Fin n → ℝ) → ℝ} (hB : AEStronglyMeasurable B (sys.transitionKernel x)) :
    ∫ y, B y ∂(sys.transitionKernel x) = ∫ u, B (sys.f (x, u)) ∂sys.p_w := by
  rw [sys.transitionKernel_apply x] at hB ⊢
  exact integral_map (sys.hf_measurable_right x).aemeasurable hB

/-- Integrability against `sys.transitionKernel x` is equivalent to integrability of
`u ↦ B (sys.f (x, u))` against `sys.p_w`. -/
theorem integrable_transitionKernel_iff (sys : StochasticSystem n w) (x : Fin n → ℝ)
    {B : (Fin n → ℝ) → ℝ} (hB : AEStronglyMeasurable B (sys.transitionKernel x)) :
    Integrable B (sys.transitionKernel x) ↔
      Integrable (fun u ↦ B (sys.f (x, u))) sys.p_w := by
  rw [sys.transitionKernel_apply x] at hB ⊢
  exact integrable_map_measure hB (sys.hf_measurable_right x).aemeasurable

end StochasticSystem

/-! ### Deterministic dynamic obstacles (`\eqref{eq:obstacle}`) -/

/-- A dynamic obstacle `j` with configuration space `ℝ^p`, Lipschitz evolution `o_{k+1} = g(o_k)`
(`\eqref{eq:obstacle}`), and compact state-space footprint `X_o(o) ⊂ ℝ^n`. -/
structure DynamicObstacle (n p : ℕ) where
  /-- Deterministic obstacle evolution map `g : ℝ^p → ℝ^p`. -/
  g : (Fin p → ℝ) → (Fin p → ℝ)
  /-- `g` is Lipschitz continuous. -/
  hg_lipschitz : ∃ K : NNReal, LipschitzWith K g
  /-- Map sending configuration `o ∈ ℝ^p` to the occupied obstacle set `X_o(o) ⊂ ℝ^n`. -/
  region : (Fin p → ℝ) → Set (Fin n → ℝ)
  /-- Each occupied obstacle region `X_o(o)` is compact. -/
  hregion_compact : ∀ o, IsCompact (region o)

namespace DynamicObstacle

variable {n p : ℕ}

/-- Obstacle configuration `o_k = g^[k](o₀)` at time step `k` (`\eqref{eq:obstacle}`). -/
def configAt (obs : DynamicObstacle n p) (o₀ : Fin p → ℝ) (k : ℕ) : Fin p → ℝ :=
  obs.g^[k] o₀

@[simp]
theorem configAt_zero (obs : DynamicObstacle n p) (o₀ : Fin p → ℝ) :
    obs.configAt o₀ 0 = o₀ := by
  rfl

@[simp]
theorem configAt_succ (obs : DynamicObstacle n p) (o₀ : Fin p → ℝ) (k : ℕ) :
    obs.configAt o₀ (k + 1) = obs.g (obs.configAt o₀ k) := by
  exact Function.iterate_succ_apply' obs.g k o₀

/-- Occupied state-space region `X_o(o_k)` of the obstacle at time step `k`. -/
def regionAt (obs : DynamicObstacle n p) (o₀ : Fin p → ℝ) (k : ℕ) : Set (Fin n → ℝ) :=
  obs.region (obs.configAt o₀ k)

/-- Definitional formula for `DynamicObstacle.configAt`. -/
theorem configAt_def (obs : DynamicObstacle n p) (o₀ : Fin p → ℝ) (k : ℕ) :
    obs.configAt o₀ k = obs.g^[k] o₀ := by
  rfl

/-- Definitional formula for `DynamicObstacle.regionAt`. -/
@[simp]
theorem regionAt_def (obs : DynamicObstacle n p) (o₀ : Fin p → ℝ) (k : ℕ) :
    obs.regionAt o₀ k = obs.region (obs.configAt o₀ k) := by
  rfl

/-- `obs.g` is continuous. -/
theorem hg_continuous (obs : DynamicObstacle n p) : Continuous obs.g := by
  obtain ⟨K, hK⟩ := obs.hg_lipschitz
  exact hK.continuous

/-- `obs.g` is Borel measurable. -/
theorem hg_measurable (obs : DynamicObstacle n p) : Measurable obs.g :=
  obs.hg_continuous.measurable

/-- Each occupied obstacle set `obs.region o` is Borel measurable (as a compact set in `ℝ^n`). -/
theorem measurableSet_region (obs : DynamicObstacle n p) (o : Fin p → ℝ) :
    MeasurableSet (obs.region o) :=
  (obs.hregion_compact o).isClosed.measurableSet

end DynamicObstacle

/-- A family of `N_o` dynamic obstacles together with their initial configurations
`o₀^j ∈ ℝ^{p_j}`. -/
structure DynamicObstacleFamily (n N_o : ℕ) (p : Fin N_o → ℕ) where
  /-- Obstacle `j` for each `j : Fin N_o`. -/
  obs : ∀ j : Fin N_o, DynamicObstacle n (p j)
  /-- Initial configuration `o₀^j` for each `j : Fin N_o`. -/
  o₀ : ∀ j : Fin N_o, Fin (p j) → ℝ

namespace DynamicObstacleFamily

variable {n N_o : ℕ} {p : Fin N_o → ℕ}

/-- Combined obstacle union `X_o(k) = ⋃_{j=1}^{N_o} X_o^j(o_k^j)` at time step `k`. -/
def obstacleUnionAt (fam : DynamicObstacleFamily n N_o p) (k : ℕ) : Set (Fin n → ℝ) :=
  ⋃ j : Fin N_o, (fam.obs j).regionAt (fam.o₀ j) k

/-- Definitional formula for `DynamicObstacleFamily.obstacleUnionAt`. -/
theorem obstacleUnionAt_def (fam : DynamicObstacleFamily n N_o p) (k : ℕ) :
    fam.obstacleUnionAt k = ⋃ j : Fin N_o, (fam.obs j).regionAt (fam.o₀ j) k := by
  rfl

/-- Membership characterization for `DynamicObstacleFamily.obstacleUnionAt`. -/
@[simp]
theorem mem_obstacleUnionAt (fam : DynamicObstacleFamily n N_o p) (k : ℕ) (x : Fin n → ℝ) :
    x ∈ fam.obstacleUnionAt k ↔ ∃ j : Fin N_o, x ∈ (fam.obs j).regionAt (fam.o₀ j) k := by
  simp [obstacleUnionAt]

/-- Time-indexed safe region `X_s \ X_o(k)` at time step `k`. -/
def safeSetAt (fam : DynamicObstacleFamily n N_o p) (X_s : Set (Fin n → ℝ)) (k : ℕ) :
    Set (Fin n → ℝ) :=
  X_s \ fam.obstacleUnionAt k

/-- Definitional formula for `DynamicObstacleFamily.safeSetAt`. -/
theorem safeSetAt_def (fam : DynamicObstacleFamily n N_o p) (X_s : Set (Fin n → ℝ)) (k : ℕ) :
    fam.safeSetAt X_s k = X_s \ fam.obstacleUnionAt k := by
  rfl

/-- Membership characterization for `DynamicObstacleFamily.safeSetAt`. -/
@[simp]
theorem mem_safeSetAt (fam : DynamicObstacleFamily n N_o p) (X_s : Set (Fin n → ℝ)) (k : ℕ)
    (x : Fin n → ℝ) :
    x ∈ fam.safeSetAt X_s k ↔ x ∈ X_s ∧ x ∉ fam.obstacleUnionAt k := by
  rfl

/-- Time-indexed unsafe region `X_u(k) = (ℝ^n \ X_s) ∪ X_o(k)` at time step `k`. -/
def unsafeSetAt (fam : DynamicObstacleFamily n N_o p) (X_s : Set (Fin n → ℝ)) (k : ℕ) :
    Set (Fin n → ℝ) :=
  X_sᶜ ∪ fam.obstacleUnionAt k

/-- Definitional formula for `DynamicObstacleFamily.unsafeSetAt`. -/
theorem unsafeSetAt_def (fam : DynamicObstacleFamily n N_o p) (X_s : Set (Fin n → ℝ)) (k : ℕ) :
    fam.unsafeSetAt X_s k = X_sᶜ ∪ fam.obstacleUnionAt k := by
  rfl

/-- Membership characterization for `DynamicObstacleFamily.unsafeSetAt`. -/
@[simp]
theorem mem_unsafeSetAt (fam : DynamicObstacleFamily n N_o p) (X_s : Set (Fin n → ℝ)) (k : ℕ)
    (x : Fin n → ℝ) :
    x ∈ fam.unsafeSetAt X_s k ↔ x ∉ X_s ∨ x ∈ fam.obstacleUnionAt k := by
  rfl

/-- Complement duality `(X_s \ X_o(k))ᶜ = (ℝ^n \ X_s) ∪ X_o(k)`. -/
@[simp]
theorem compl_safeSetAt (fam : DynamicObstacleFamily n N_o p) (X_s : Set (Fin n → ℝ)) (k : ℕ) :
    (fam.safeSetAt X_s k)ᶜ = fam.unsafeSetAt X_s k := by
  ext x
  simp [safeSetAt, unsafeSetAt, imp_iff_not_or]

/-- `fam.obstacleUnionAt k` is Borel measurable for every `k`. -/
theorem measurableSet_obstacleUnionAt (fam : DynamicObstacleFamily n N_o p) (k : ℕ) :
    MeasurableSet (fam.obstacleUnionAt k) :=
  MeasurableSet.iUnion fun j ↦ (fam.obs j).measurableSet_region _

/-- `fam.safeSetAt X_s k` is Borel measurable whenever `X_s` is Borel measurable. -/
theorem measurableSet_safeSetAt (fam : DynamicObstacleFamily n N_o p)
    {X_s : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s) (k : ℕ) :
    MeasurableSet (fam.safeSetAt X_s k) :=
  hX_s.diff (fam.measurableSet_obstacleUnionAt k)

end DynamicObstacleFamily

/-! ### Probabilistic safety (`Definition 1`, `def: probabilistic safety`) -/

section ProbabilisticSafety

variable {n w : ℕ}

/-- Finite-horizon probabilistic safety in the presence of dynamic obstacles
(`Definition 1`, `def: probabilistic safety`):
`P_s(X_s, X₀, {X_o(k)}_{k=0}^H, H) = inf_{x₀ ∈ X₀} Pr^{x₀}[∀ k ≤ H, x_k ∈ X_s \ X_o(k)]`. -/
noncomputable def probabilisticSafety (sys : StochasticSystem n w)
    (X_s X₀ : Set (Fin n → ℝ)) (X_o : ℕ → Set (Fin n → ℝ)) (H : ℕ) : ℝ :=
  let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
  sInf ((fun x₀ ↦ sys.transitionKernel.finiteHorizonSafetyProb
    (fun k ↦ X_s \ X_o k) H x₀) '' X₀)

/-- Definitional formula for `probabilisticSafety`. -/
theorem probabilisticSafety_def (sys : StochasticSystem n w)
    (X_s X₀ : Set (Fin n → ℝ)) (X_o : ℕ → Set (Fin n → ℝ)) (H : ℕ) :
    let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
    probabilisticSafety sys X_s X₀ X_o H =
      sInf ((fun x₀ ↦ sys.transitionKernel.finiteHorizonSafetyProb
        (fun k ↦ X_s \ X_o k) H x₀) '' X₀) := by
  rfl

/-- Static finite-horizon probabilistic safety `P_s(X_s, X₀, H)` in the absence of dynamic
obstacles (`Definition 1`, `def: probabilistic safety`). -/
noncomputable def probabilisticSafetyStatic (sys : StochasticSystem n w)
    (X_s X₀ : Set (Fin n → ℝ)) (H : ℕ) : ℝ :=
  probabilisticSafety sys X_s X₀ (fun _ ↦ ∅) H

/-- Static probabilistic safety agrees with `finiteHorizonSafetyProb` for the constant safe set
`X_s`. -/
theorem probabilisticSafetyStatic_def (sys : StochasticSystem n w)
    (X_s X₀ : Set (Fin n → ℝ)) (H : ℕ) :
    let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
    probabilisticSafetyStatic sys X_s X₀ H =
      sInf ((fun x₀ ↦ sys.transitionKernel.finiteHorizonSafetyProb (fun _ ↦ X_s) H x₀) '' X₀) := by
  simp [probabilisticSafetyStatic, probabilisticSafety]

/-- Lower bound criterion for `probabilisticSafety` over a nonempty initial set `X₀`. -/
theorem le_probabilisticSafety_of_forall (sys : StochasticSystem n w)
    {X_s X₀ : Set (Fin n → ℝ)} (hX₀ : X₀.Nonempty) (X_o : ℕ → Set (Fin n → ℝ))
    (H : ℕ) {b : ℝ}
    (hb : ∀ x₀ ∈ X₀,
      let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
      b ≤ sys.transitionKernel.finiteHorizonSafetyProb (fun k ↦ X_s \ X_o k) H x₀) :
    b ≤ probabilisticSafety sys X_s X₀ X_o H := by
  let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
  rw [probabilisticSafety_def]
  refine le_csInf (hX₀.image _) ?_
  rintro _ ⟨x₀, hx₀, rfl⟩
  exact hb x₀ hx₀

/-- Upper bound on `probabilisticSafety` from any witness initial state `x₀ ∈ X₀`. -/
theorem probabilisticSafety_le_of_mem (sys : StochasticSystem n w)
    {X_s X₀ : Set (Fin n → ℝ)} (X_o : ℕ → Set (Fin n → ℝ)) (H : ℕ) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ X₀) :
    let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
    probabilisticSafety sys X_s X₀ X_o H ≤
      sys.transitionKernel.finiteHorizonSafetyProb (fun k ↦ X_s \ X_o k) H x₀ := by
  let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
  rw [probabilisticSafety_def]
  refine csInf_le ⟨0, ?_⟩ ⟨x₀, hx₀, rfl⟩
  rintro _ ⟨x, -, rfl⟩
  exact sys.transitionKernel.finiteHorizonSafetyProb_nonneg _ H x

/-- `probabilisticSafety` is always nonnegative. -/
theorem probabilisticSafety_nonneg (sys : StochasticSystem n w)
    (X_s X₀ : Set (Fin n → ℝ)) (X_o : ℕ → Set (Fin n → ℝ)) (H : ℕ) :
    0 ≤ probabilisticSafety sys X_s X₀ X_o H := by
  rcases X₀.eq_empty_or_nonempty with rfl | hX₀
  · simp [probabilisticSafety]
  · exact le_probabilisticSafety_of_forall sys hX₀ X_o H fun x₀ _ ↦
      let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
      sys.transitionKernel.finiteHorizonSafetyProb_nonneg _ H x₀

/-- `probabilisticSafety` is at most `1` whenever `X₀` is nonempty. -/
theorem probabilisticSafety_le_one (sys : StochasticSystem n w)
    {X_s X₀ : Set (Fin n → ℝ)} (hX₀ : X₀.Nonempty) (X_o : ℕ → Set (Fin n → ℝ)) (H : ℕ) :
    probabilisticSafety sys X_s X₀ X_o H ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hX₀
  let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
  exact (probabilisticSafety_le_of_mem sys X_o H hx₀).trans
    (sys.transitionKernel.finiteHorizonSafetyProb_le_one _ H x₀)

end ProbabilisticSafety

/-! ### Assumption 1 (`asp:1`) and Problem 1 (`Prob:Verification`) -/

/-- A basic closed semi-algebraic set `X = {x ∈ ℝ^n | ∀ l, h_l(x) ≥ 0}` cut out by finitely many
polynomial inequalities (`Assumption 1`, `asp:1`). -/
def IsBasicClosedSemialgebraic {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  ∃ (L : ℕ) (h : Fin L → MvPolynomial (Fin n) ℝ),
    X = {x : Fin n → ℝ | ∀ l : Fin L, 0 ≤ MvPolynomial.eval x (h l)}

/-- Definitional characterization of `IsBasicClosedSemialgebraic`. -/
theorem isBasicClosedSemialgebraic_iff {n : ℕ} {X : Set (Fin n → ℝ)} :
    IsBasicClosedSemialgebraic X ↔
      ∃ (L : ℕ) (h : Fin L → MvPolynomial (Fin n) ℝ),
        X = {x : Fin n → ℝ | ∀ l : Fin L, 0 ≤ MvPolynomial.eval x (h l)} := by
  rfl

/-- Every basic closed semi-algebraic set is semi-algebraic in the sense of
`TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_of_basicClosed {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsBasicClosedSemialgebraic X) : TauCeti.IsSemialgebraic X := by
  obtain ⟨L, h, rfl⟩ := hX
  have heq : {x : Fin n → ℝ | ∀ l : Fin L, 0 ≤ MvPolynomial.eval x (h l)} =
      ⋂ l : Fin L, {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (h l)} := by
    ext x
    simp
  rw [heq]
  exact TauCeti.IsSemialgebraic.iInter fun l ↦ TauCeti.isSemialgebraic_eval_nonneg (h l)

/-- A map `F : ℝ^m → ℝ^n` is polynomial if every coordinate is given by evaluating an
`MvPolynomial`. -/
def IsPolynomialMap {m n : ℕ} (F : (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ P : Fin n → MvPolynomial (Fin m) ℝ, ∀ x i, F x i = MvPolynomial.eval x (P i)

/-- Definitional characterization of `IsPolynomialMap`. -/
theorem isPolynomialMap_iff {m n : ℕ} {F : (Fin m → ℝ) → (Fin n → ℝ)} :
    IsPolynomialMap F ↔
      ∃ P : Fin n → MvPolynomial (Fin m) ℝ, ∀ x i, F x i = MvPolynomial.eval x (P i) := by
  rfl

/-- A probability measure `μ` on `ℝ^w` admits a finite moment generating function on a
neighborhood of the origin (`Assumption 1`, `asp:1`), expressed using `ProbabilityTheory.mgf`. -/
def HasFiniteMGFInNhds {w : ℕ} (μ : Measure (Fin w → ℝ)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ t : Fin w → ℝ, (∀ i, |t i| < r) →
    Integrable (fun u ↦ Real.exp (∑ i : Fin w, t i * u i)) μ

/-- Definitional characterization of `HasFiniteMGFInNhds`. -/
theorem hasFiniteMGFInNhds_iff {w : ℕ} {μ : Measure (Fin w → ℝ)} :
    HasFiniteMGFInNhds μ ↔
      ∃ r : ℝ, 0 < r ∧ ∀ t : Fin w → ℝ, (∀ i, |t i| < r) →
        Integrable (fun u ↦ Real.exp (∑ i : Fin w, t i * u i)) μ := by
  rfl

/-- Under `HasFiniteMGFInNhds`, the scalar moment generating function `ProbabilityTheory.mgf` of
every linear functional `u ↦ ∑ i, t i * u i` is positive at `1`. -/
theorem mgf_pos_of_hasFiniteMGFInNhds {w : ℕ} {μ : Measure (Fin w → ℝ)}
    [IsProbabilityMeasure μ] (hMGF : HasFiniteMGFInNhds μ) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : Fin w → ℝ, (∀ i, |t i| < r) →
      0 < ProbabilityTheory.mgf (fun u ↦ ∑ i : Fin w, t i * u i) μ 1 := by
  obtain ⟨r, hr, h⟩ := hMGF
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  exact ProbabilityTheory.mgf_pos (by simpa using h t ht)

/-- Standing computational assumption (`Assumption 1`, `asp:1`): polynomial dynamics `f` and `g^j`,
basic closed semi-algebraic sets `X_s`, `X₀`, and joint obstacle relations, and a disturbance law
admitting a finite moment generating function near the origin. -/
structure SatisfiesAssumption1 {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (X_s X₀ : Set (Fin n → ℝ))
    (fam : DynamicObstacleFamily n N_o p) : Prop where
  /-- System dynamics `f` is polynomial in `(x, w)`. -/
  hf_poly : IsPolynomialMap (fun z : Fin (n + w) → ℝ ↦
    sys.f (fun i ↦ z (Fin.castAdd w i), fun j ↦ z (Fin.natAdd n j)))
  /-- Each obstacle evolution map `g^j` is polynomial. -/
  hg_poly : ∀ j : Fin N_o, IsPolynomialMap (fam.obs j).g
  /-- Safe set `X_s` is basic closed semi-algebraic. -/
  hXs_semi : IsBasicClosedSemialgebraic X_s
  /-- Initial set `X₀` is basic closed semi-algebraic. -/
  hX0_semi : IsBasicClosedSemialgebraic X₀
  /-- Each obstacle relation `{(x, o^j) | x ∈ X_o^j(o^j)}` is basic closed semi-algebraic. -/
  hXo_semi : ∀ j : Fin N_o, IsBasicClosedSemialgebraic
    {z : Fin (n + p j) → ℝ |
      (fun i ↦ z (Fin.castAdd (p j) i)) ∈
        (fam.obs j).region (fun l ↦ z (Fin.natAdd n l))}
  /-- The disturbance distribution `p_w` admits a finite MGF near the origin. -/
  hMGF : HasFiniteMGFInNhds sys.p_w

/-- The Safety Verification Problem (`Problem 1`, `Prob:Verification`): given a stochastic system
on a compact safe set `X_s`, dynamic obstacles `fam`, `Assumption 1`, initial set `X₀ ⊆ X_s`,
horizon `H`, and threshold `p_s ∈ [0, 1]`, verify `P_s(X_s, X₀, {X_o(k)}_{k=0}^H, H) ≥ p_s`. -/
def SafetyVerificationProblem {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (X_s X₀ : Set (Fin n → ℝ))
    (fam : DynamicObstacleFamily n N_o p) (H : ℕ) (p_s : ℝ) : Prop :=
  IsCompact X_s ∧ X₀ ⊆ X_s ∧ 0 ≤ p_s ∧ p_s ≤ 1 ∧
    SatisfiesAssumption1 sys X_s X₀ fam ∧
    p_s ≤ probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H

/-- Definitional characterization of `SafetyVerificationProblem`. -/
theorem safetyVerificationProblem_iff {n w N_o : ℕ} {p : Fin N_o → ℕ}
    {sys : StochasticSystem n w} {X_s X₀ : Set (Fin n → ℝ)}
    {fam : DynamicObstacleFamily n N_o p} {H : ℕ} {p_s : ℝ} :
    SafetyVerificationProblem sys X_s X₀ fam H p_s ↔
      IsCompact X_s ∧ X₀ ⊆ X_s ∧ 0 ≤ p_s ∧ p_s ≤ 1 ∧
        SatisfiesAssumption1 sys X_s X₀ fam ∧
        p_s ≤ probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  rfl

end Papers.arxiv_2604_20208
