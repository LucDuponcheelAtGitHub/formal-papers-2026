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

public import Papers.arxiv_2604_20208.Problem

/-!
# Centralized Approach: Time-Invariant Stochastic Barrier Functions

This module formalizes Section 4 (`CDC26/sections/4_centralized.tex`) of Mazouz, Laurenti, and
Lahijanian, *"Stochastic Barrier Certificates in the Presence of Dynamic Obstacles"*
(`arXiv:2604.20208v2`):

* Composed meta-state space `Z = ℝ^n × ∏_{j=1}^{N_o} ℝ^{p_j}`, composed dynamics
  `f_z(z, w) = (f(x, w), g^1(o^1), ..., g^{N_o}(o^{N_o}))` (`\eqref{eq:joint_dynamics}`), and
  composed Markov transition kernel,
* Obstacle set `Z_o`, safe set `Z_s`, and initial set `Z_0` in the composed space
  (`Definition 3`, `def:sets`),
* Static equivalence of the dynamic obstacle union (`Lemma 1`, `lemma: obstacle set in Z`) and
  exact equality of finite-horizon safety probabilities in `Z` and `ℝ^n`,
* Explicit counterexample showing that the literal statement of `Theorem 2` (`th:time-invariant`,
  which only requires `B(z) ≥ 1` on `Z_o` rather than on `Z \ Z_s`) is false, together with its
  sharp repaired version (`theorem_timeInvariant_repaired`) and non-degenerate witness,
* Extension to stochastic dynamic obstacles (`Remark 1`), and
* Semialgebraicity of `Z_o`, `Z_s`, and `Z_0`
  (`Remark 2`, `remark: SOS optimal for time-invariant`).
-/

public section

namespace Papers.arxiv_2604_20208

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

/-! ### Composed meta-space and joint dynamics (`\eqref{eq:joint_dynamics}`) -/

/-- Augmented (meta) state space `Z = ℝ^n × ∏_{j=1}^{N_o} ℝ^{p_j}` stacking the system state
`x ∈ ℝ^n` with all obstacle configurations `(o^1, ..., o^{N_o})`. -/
abbrev ComposedState (n N_o : ℕ) (p : Fin N_o → ℕ) :=
  (Fin n → ℝ) × (∀ j : Fin N_o, Fin (p j) → ℝ)

/-- Joint dynamics `f_z((x, o), w) = (f(x, w), (g^j(o^j))_j)` on the composed state space
(`\eqref{eq:joint_dynamics}`). -/
def composedDynamics {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p)
    (z : ComposedState n N_o p) (u : Fin w → ℝ) : ComposedState n N_o p :=
  (sys.f (z.1, u), fun j ↦ (fam.obs j).g (z.2 j))

private lemma continuous_composedDynamics {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p) :
    Continuous (fun q : ComposedState n N_o p × (Fin w → ℝ) ↦
      composedDynamics sys fam q.1 q.2) :=
  (sys.hf_continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
    (continuous_pi fun j ↦ (fam.obs j).hg_continuous.comp
      ((continuous_apply j).comp (continuous_snd.comp continuous_fst)))

private lemma measurable_composedDynamics {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p) :
    Measurable (fun q : ComposedState n N_o p × (Fin w → ℝ) ↦
      composedDynamics sys fam q.1 q.2) :=
  (continuous_composedDynamics sys fam).measurable

private lemma measurable_composedDynamics_right {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p)
    (z : ComposedState n N_o p) :
    Measurable (fun u ↦ composedDynamics sys fam z u) :=
  (measurable_composedDynamics sys fam).comp (measurable_const.prodMk measurable_id)

/-- One-step Markov transition kernel on the composed state space `Z` induced by
`z_{k+1} = f_z(z_k, w_k)` with `w_k ~ p_w`. -/
noncomputable def composedTransitionKernel {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p) :
    Kernel (ComposedState n N_o p) (ComposedState n N_o p) :=
  (Kernel.id.prod (Kernel.const (ComposedState n N_o p) sys.p_w)).map
    (fun q ↦ composedDynamics sys fam q.1 q.2)

/-- At composed state `z`, `composedTransitionKernel sys fam z` is the pushforward of `sys.p_w`
by `u ↦ composedDynamics sys fam z u`. -/
theorem composedTransitionKernel_apply {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p)
    (z : ComposedState n N_o p) :
    composedTransitionKernel sys fam z = sys.p_w.map (fun u ↦ composedDynamics sys fam z u) := by
  have : IsProbabilityMeasure sys.p_w := sys.hp_w
  rw [composedTransitionKernel, Kernel.map_apply _ (measurable_composedDynamics sys fam),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  have hprod : (Measure.dirac z).prod sys.p_w = sys.p_w.map (Prod.mk z) := by
    ext s hs
    rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  rw [hprod, Measure.map_map (measurable_composedDynamics sys fam) measurable_prodMk_left]
  rfl

scoped instance instIsMarkovKernelComposedTransition {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p) :
    IsMarkovKernel (composedTransitionKernel sys fam) := by
  have : IsProbabilityMeasure sys.p_w := sys.hp_w
  refine ⟨fun z ↦ ?_⟩
  rw [composedTransitionKernel_apply sys fam z]
  exact ⟨by rw [Measure.map_apply (measurable_composedDynamics_right sys fam z) .univ]; simp⟩

/-- Expectation against `composedTransitionKernel sys fam z` equals expectation over `sys.p_w`. -/
theorem integral_composedTransitionKernel {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p)
    (z : ComposedState n N_o p) {B : ComposedState n N_o p → ℝ}
    (hB : AEStronglyMeasurable B (composedTransitionKernel sys fam z)) :
    ∫ y, B y ∂(composedTransitionKernel sys fam z) =
      ∫ u, B (composedDynamics sys fam z u) ∂sys.p_w := by
  rw [composedTransitionKernel_apply sys fam z] at hB ⊢
  exact integral_map (measurable_composedDynamics_right sys fam z).aemeasurable hB

/-- Integrability against `composedTransitionKernel sys fam z` is equivalent to integrability of
`u ↦ B (composedDynamics sys fam z u)` against `sys.p_w`. -/
theorem integrable_composedTransitionKernel_iff {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : DynamicObstacleFamily n N_o p)
    (z : ComposedState n N_o p) {B : ComposedState n N_o p → ℝ}
    (hB : AEStronglyMeasurable B (composedTransitionKernel sys fam z)) :
    Integrable B (composedTransitionKernel sys fam z) ↔
      Integrable (fun u ↦ B (composedDynamics sys fam z u)) sys.p_w := by
  rw [composedTransitionKernel_apply sys fam z] at hB ⊢
  exact integrable_map_measure hB (measurable_composedDynamics_right sys fam z).aemeasurable

/-! ### Sets in composed space (`Definition 3`, `def:sets`) -/

/-- Static obstacle set `Z_o = {(x, o^1, ..., o^{N_o}) ∈ Z | ∃ j, x ∈ X_o^j(o^j)}` in the
composed space (`Definition 3`, `def:sets`). -/
def composedObstacleSet {n N_o : ℕ} {p : Fin N_o → ℕ}
    (fam : DynamicObstacleFamily n N_o p) : Set (ComposedState n N_o p) :=
  {z | ∃ j : Fin N_o, z.1 ∈ (fam.obs j).region (z.2 j)}

/-- Static safe set `Z_s = {(x, o^1, ..., o^{N_o}) ∈ Z \ Z_o | x ∈ X_s}` in the composed space
(`Definition 3`, `def:sets`). -/
def composedSafeSet {n N_o : ℕ} {p : Fin N_o → ℕ}
    (X_s : Set (Fin n → ℝ)) (fam : DynamicObstacleFamily n N_o p) :
    Set (ComposedState n N_o p) :=
  {z | z ∉ composedObstacleSet fam ∧ z.1 ∈ X_s}

/-- Initial set `Z_0 = {(x, o_0^1, ..., o_0^{N_o}) ∈ Z | x ∈ X_0}` in the composed space
(`Definition 3`, `def:sets`). -/
def composedInitialSet {n N_o : ℕ} {p : Fin N_o → ℕ}
    (X₀ : Set (Fin n → ℝ)) (fam : DynamicObstacleFamily n N_o p) :
    Set (ComposedState n N_o p) :=
  {z | z.1 ∈ X₀ ∧ z.2 = fam.o₀}

@[simp]
theorem mem_composedObstacleSet {n N_o : ℕ} {p : Fin N_o → ℕ}
    (fam : DynamicObstacleFamily n N_o p) (z : ComposedState n N_o p) :
    z ∈ composedObstacleSet fam ↔ ∃ j : Fin N_o, z.1 ∈ (fam.obs j).region (z.2 j) :=
  Iff.rfl

@[simp]
theorem mem_composedSafeSet {n N_o : ℕ} {p : Fin N_o → ℕ}
    (X_s : Set (Fin n → ℝ)) (fam : DynamicObstacleFamily n N_o p)
    (z : ComposedState n N_o p) :
    z ∈ composedSafeSet X_s fam ↔ z ∉ composedObstacleSet fam ∧ z.1 ∈ X_s :=
  Iff.rfl

@[simp]
theorem mem_composedInitialSet {n N_o : ℕ} {p : Fin N_o → ℕ}
    (X₀ : Set (Fin n → ℝ)) (fam : DynamicObstacleFamily n N_o p)
    (z : ComposedState n N_o p) :
    z ∈ composedInitialSet X₀ fam ↔ z.1 ∈ X₀ ∧ z.2 = fam.o₀ :=
  Iff.rfl

/-- `composedSafeSet X_s fam` is Borel measurable whenever `X_s` and `composedObstacleSet fam`
are Borel measurable. -/
theorem measurableSet_composedSafeSet {n N_o : ℕ} {p : Fin N_o → ℕ}
    {X_s : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s)
    {fam : DynamicObstacleFamily n N_o p} (hZo : MeasurableSet (composedObstacleSet fam)) :
    MeasurableSet (composedSafeSet X_s fam) :=
  hZo.compl.inter (hX_s.preimage measurable_fst)

/-! ### Equivalence of dynamic and composed safety (`Lemma 1`, `lemma: obstacle set in Z`) -/

/-- Dynamic obstacle collision at time step `k` is equivalent to membership of the augmented
state `(x_k, o_k^1, ..., o_k^{N_o})` in the static set `Z_o` (`Lemma 1`,
  `lemma: obstacle set in Z`). -/
theorem lemma_obstacleSetInZ {n N_o : ℕ} {p : Fin N_o → ℕ}
    (fam : DynamicObstacleFamily n N_o p) (x_k : Fin n → ℝ) (k : ℕ) :
    x_k ∈ fam.obstacleUnionAt k ↔
      (x_k, fun j ↦ (fam.obs j).configAt (fam.o₀ j) k) ∈ composedObstacleSet fam := by
  simp [DynamicObstacleFamily.mem_obstacleUnionAt]

private lemma mem_composedSafeSet_iff_safeSetAt {n N_o : ℕ} {p : Fin N_o → ℕ}
    (X_s : Set (Fin n → ℝ)) (fam : DynamicObstacleFamily n N_o p)
    (x_k : Fin n → ℝ) (k : ℕ) :
    (x_k, fun j ↦ (fam.obs j).configAt (fam.o₀ j) k) ∈ composedSafeSet X_s fam ↔
      x_k ∈ fam.safeSetAt X_s k := by
  rw [mem_composedSafeSet, ← lemma_obstacleSetInZ, DynamicObstacleFamily.mem_safeSetAt, and_comm]

private def stepObstacleFamily {n N_o : ℕ} {p : Fin N_o → ℕ}
    (fam : DynamicObstacleFamily n N_o p) : DynamicObstacleFamily n N_o p where
  obs := fam.obs
  o₀ := fun j ↦ (fam.obs j).g (fam.o₀ j)

private lemma stepObstacleFamily_safeSetAt {n N_o : ℕ} {p : Fin N_o → ℕ}
    (fam : DynamicObstacleFamily n N_o p) (X_s : Set (Fin n → ℝ)) (k : ℕ) :
    (stepObstacleFamily fam).safeSetAt X_s k = fam.safeSetAt X_s (k + 1) := by
  ext x
  simp [DynamicObstacleFamily.mem_safeSetAt, DynamicObstacleFamily.mem_obstacleUnionAt,
    stepObstacleFamily, DynamicObstacle.configAt_def, ← Function.iterate_succ_apply']

private lemma finiteHorizonFailureProb_eq_one_of_not_mem {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {X_safe : ℕ → Set S} {H : ℕ}
    (hX0 : MeasurableSet (X_safe 0)) {x : S} (hx : x ∉ X_safe 0) :
    κ.finiteHorizonFailureProb X_safe H x = 1 := by
  have h0 : κ.finiteHorizonFailureProb X_safe 0 x = 1 := by
    rw [κ.finiteHorizonFailureProb_zero hX0 x]; simp [hx]
  have hge : κ.finiteHorizonFailureProb X_safe 0 x ≤ κ.finiteHorizonFailureProb X_safe H x := by
    rw [κ.finiteHorizonFailureProb_def, κ.finiteHorizonFailureProb_def]
    exact measureReal_mono (fun ω ⟨k, hk, hnot⟩ ↦ ⟨k, hk.trans (Nat.zero_le H), hnot⟩)
      (measure_ne_top _ _)
  have hle : κ.finiteHorizonFailureProb X_safe H x ≤ 1 := by
    rw [κ.finiteHorizonFailureProb_def, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  linarith

private lemma composed_failureProb_eq_dynamic {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s)
    (H : ℕ) :
    ∀ (fam : DynamicObstacleFamily n N_o p)
      (_ : MeasurableSet (composedObstacleSet fam)) (x₀ : Fin n → ℝ),
      let _ : IsMarkovKernel (composedTransitionKernel sys fam) :=
        instIsMarkovKernelComposedTransition sys fam
      let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
      (composedTransitionKernel sys fam).finiteHorizonFailureProb
        (fun _ ↦ composedSafeSet X_s fam) H (x₀, fam.o₀) =
        sys.transitionKernel.finiteHorizonFailureProb (fun k ↦ fam.safeSetAt X_s k) H x₀ := by
  induction H with
  | zero =>
    intro fam hZo x₀
    dsimp only
    let _ : IsMarkovKernel (composedTransitionKernel sys fam) :=
      instIsMarkovKernelComposedTransition sys fam
    let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
    rw [(composedTransitionKernel sys fam).finiteHorizonFailureProb_zero
          (measurableSet_composedSafeSet hX_s hZo) (x₀, fam.o₀),
        sys.transitionKernel.finiteHorizonFailureProb_zero
          (fam.measurableSet_safeSetAt hX_s 0) x₀]
    have hiff : (x₀, fam.o₀) ∈ composedSafeSet X_s fam ↔ x₀ ∈ fam.safeSetAt X_s 0 := by
      simpa using mem_composedSafeSet_iff_safeSetAt X_s fam x₀ 0
    by_cases hx : x₀ ∈ fam.safeSetAt X_s 0
    · simp [hx, hiff.mpr hx]
    · have hz : (x₀, fam.o₀) ∉ composedSafeSet X_s fam := fun h ↦ hx (hiff.mp h)
      simp [hx, hz]
  | succ H ih =>
    intro fam hZo x₀
    dsimp only
    let _ : IsMarkovKernel (composedTransitionKernel sys fam) :=
      instIsMarkovKernelComposedTransition sys fam
    let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
    have hiff : (x₀, fam.o₀) ∈ composedSafeSet X_s fam ↔ x₀ ∈ fam.safeSetAt X_s 0 := by
      simpa using mem_composedSafeSet_iff_safeSetAt X_s fam x₀ 0
    by_cases hx : x₀ ∈ fam.safeSetAt X_s 0
    · have hz : (x₀, fam.o₀) ∈ composedSafeSet X_s fam := hiff.mpr hx
      rw [(composedTransitionKernel sys fam).finiteHorizonFailureProb_succ
            (fun _ _ ↦ measurableSet_composedSafeSet hX_s hZo) hz,
          sys.transitionKernel.finiteHorizonFailureProb_succ
            (fun k _ ↦ fam.measurableSet_safeSetAt hX_s k) hx]
      have hmeas_z : AEStronglyMeasurable
          ((composedTransitionKernel sys fam).finiteHorizonFailureProb
            (fun _ ↦ composedSafeSet X_s fam) H)
          (composedTransitionKernel sys fam (x₀, fam.o₀)) :=
        ((composedTransitionKernel sys fam).measurable_finiteHorizonFailureProb
          fun _ _ ↦ measurableSet_composedSafeSet hX_s hZo).aestronglyMeasurable
      have hmeas_x : AEStronglyMeasurable
          (sys.transitionKernel.finiteHorizonFailureProb (fun k ↦ fam.safeSetAt X_s (k + 1)) H)
          (sys.transitionKernel x₀) :=
        (sys.transitionKernel.measurable_finiteHorizonFailureProb
          fun k _ ↦ fam.measurableSet_safeSetAt hX_s (k + 1)).aestronglyMeasurable
      rw [integral_composedTransitionKernel sys fam (x₀, fam.o₀) hmeas_z,
          sys.integral_transitionKernel x₀ hmeas_x]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      have hih := ih (stepObstacleFamily fam) hZo (sys.f (x₀, u))
      have hshift : (fun k ↦ (stepObstacleFamily fam).safeSetAt X_s k) =
          (fun k ↦ fam.safeSetAt X_s (k + 1)) :=
        funext fun k ↦ stepObstacleFamily_safeSetAt fam X_s k
      rwa [hshift] at hih
    · have hz : (x₀, fam.o₀) ∉ composedSafeSet X_s fam := fun h ↦ hx (hiff.mp h)
      rw [finiteHorizonFailureProb_eq_one_of_not_mem (composedTransitionKernel sys fam)
            (measurableSet_composedSafeSet hX_s hZo) hz,
          finiteHorizonFailureProb_eq_one_of_not_mem sys.transitionKernel
            (fam.measurableSet_safeSetAt hX_s 0) hx]

/-- Finite-horizon safety probability starting from `(x₀, o₀)` in the composed space `Z` equals
the dynamic finite-horizon safety probability starting from `x₀` in `ℝ^n`. -/
theorem composed_safetyProb_eq_dynamic {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s)
    {fam : DynamicObstacleFamily n N_o p} (hZo : MeasurableSet (composedObstacleSet fam))
    (H : ℕ) (x₀ : Fin n → ℝ) :
    let _ : IsMarkovKernel (composedTransitionKernel sys fam) :=
      instIsMarkovKernelComposedTransition sys fam
    let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
    (composedTransitionKernel sys fam).finiteHorizonSafetyProb
      (fun _ ↦ composedSafeSet X_s fam) H (x₀, fam.o₀) =
      sys.transitionKernel.finiteHorizonSafetyProb (fun k ↦ fam.safeSetAt X_s k) H x₀ := by
  let _ : IsMarkovKernel (composedTransitionKernel sys fam) :=
    instIsMarkovKernelComposedTransition sys fam
  let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
  have h1 :=
    (composedTransitionKernel sys fam).finiteHorizonSafetyProb_add_finiteHorizonFailureProb_eq_one
      (H := H) (fun _ _ ↦ measurableSet_composedSafeSet hX_s hZo) (x₀, fam.o₀)
  have h2 := sys.transitionKernel.finiteHorizonSafetyProb_add_finiteHorizonFailureProb_eq_one
    (H := H) (fun k _ ↦ fam.measurableSet_safeSetAt hX_s k) x₀
  have hfail := composed_failureProb_eq_dynamic sys hX_s H fam hZo x₀
  linarith

/-- Worst-case probabilistic safety over `Z₀` in the composed system equals
`P_s(X_s, X₀, {X_o(k)}_{k=0}^H, H)` (`Definition 1`, `def: probabilistic safety`). -/
theorem probabilisticSafety_composed_eq_dynamic {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s)
    (X₀ : Set (Fin n → ℝ))
    {fam : DynamicObstacleFamily n N_o p} (hZo : MeasurableSet (composedObstacleSet fam))
    (H : ℕ) :
    let _ : IsMarkovKernel (composedTransitionKernel sys fam) :=
      instIsMarkovKernelComposedTransition sys fam
    sInf ((fun z₀ ↦ (composedTransitionKernel sys fam).finiteHorizonSafetyProb
      (fun _ ↦ composedSafeSet X_s fam) H z₀) '' composedInitialSet X₀ fam) =
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  let _ : IsMarkovKernel (composedTransitionKernel sys fam) :=
    instIsMarkovKernelComposedTransition sys fam
  rw [probabilisticSafety_def]
  simp only [← DynamicObstacleFamily.safeSetAt_def]
  congr 1; ext r
  simp only [Set.mem_image, mem_composedInitialSet]
  exact ⟨by rintro ⟨⟨x₀, o₀⟩, ⟨hx₀, rfl⟩, rfl⟩; exact ⟨x₀, hx₀,
      (composed_safetyProb_eq_dynamic sys hX_s hZo H x₀).symm⟩,
    by rintro ⟨x₀, hx₀, rfl⟩; exact ⟨(x₀, fam.o₀), ⟨hx₀, rfl⟩,
      composed_safetyProb_eq_dynamic sys hX_s hZo H x₀⟩⟩

/-! ### Counterexample and sharp repair for `Theorem 2` (`th:time-invariant`) -/

private lemma isCompact_fin1_Icc (a b : ℝ) :
    IsCompact {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} := by
  have heq : {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} =
      (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) '' Icc a b := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨x 0, hx, funext fun i ↦ by fin_cases i; rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ht⟩
  rw [heq]; exact isCompact_Icc.image (continuous_pi fun _ ↦ continuous_id)

private lemma isBasicClosedSemialgebraic_fin1_Icc (a b : ℝ) :
    IsBasicClosedSemialgebraic {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} := by
  refine isBasicClosedSemialgebraic_iff.mpr
    ⟨2, ![MvPolynomial.X 0 - MvPolynomial.C a, MvPolynomial.C b - MvPolynomial.X 0], ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Counterexample showing that the literal statement of `Theorem 2` (`th:time-invariant`,
`4_centralized.tex:140-165`) — which only requires `B(z) ≥ 1` on `Z_o` rather than on `Z \ Z_s`
— fails even when all standing assumptions (`IsCompact X_s`, `X₀ ⊆ X_s`, `X₀.Nonempty`,
`SatisfiesAssumption1`, continuous nonnegative polynomial `B`, `α ≥ 0`, `β ≥ 0`) hold. -/
theorem counterexample_timeInvariant_literal :
    ∃ (sys : StochasticSystem 1 1) (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1))
      (B : ComposedState 1 1 (fun _ ↦ 1) → ℝ) (α β : ℝ) (H : ℕ),
      IsCompact X_s ∧ X₀ ⊆ X_s ∧ X₀.Nonempty ∧ SatisfiesAssumption1 sys X_s X₀ fam ∧
      Continuous B ∧ 0 ≤ α ∧ 0 ≤ β ∧ (∀ z, 0 ≤ B z) ∧
      (∀ z ∈ composedObstacleSet fam, 1 ≤ B z) ∧
      (∀ z ∈ composedInitialSet X₀ fam, B z ≤ α) ∧
      (∀ z ∈ composedSafeSet X_s fam,
        Integrable (fun u ↦ B (composedDynamics sys fam z u)) sys.p_w ∧
          ∫ u, B (composedDynamics sys fam z u) ∂sys.p_w ≤ B z + β) ∧
      probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H < 1 - (α + β * H) := by
  let sys : StochasticSystem 1 1 :=
    { f := fun _ ↦ fun _ ↦ (2 : ℝ), hf_lipschitz := ⟨0, LipschitzWith.const _⟩
      p_w := Measure.dirac 0, hp_w := Measure.dirac.isProbabilityMeasure }
  let X_s : Set (Fin 1 → ℝ) := {x | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1}
  let X₀ : Set (Fin 1 → ℝ) := {0}
  let fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1) :=
    { obs := fun _ ↦
        { g := id, hg_lipschitz := ⟨1, LipschitzWith.id⟩
          region := fun _ ↦ {x : Fin 1 → ℝ | (9 : ℝ) ≤ x 0 ∧ x 0 ≤ 11}
          hregion_compact := fun _ ↦ isCompact_fin1_Icc 9 11 }
      o₀ := fun _ _ ↦ (10 : ℝ) }
  let B : ComposedState 1 1 (fun _ ↦ 1) → ℝ := fun z ↦ (z.1 0 / 9) ^ 2
  refine ⟨sys, X_s, X₀, fam, B, 0, 4 / 81, 1, isCompact_fin1_Icc (-1) 1, ?_, ⟨0, rfl⟩,
    ?_, ?_, le_rfl, by norm_num, fun _ ↦ sq_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro x hx; simp only [X₀, Set.mem_singleton_iff] at hx; subst hx; simp [X_s]
  · refine
      { hf_poly := isPolynomialMap_iff.mpr ⟨fun _ ↦ MvPolynomial.C 2, fun _ _ ↦ by simp [sys]⟩
        hg_poly := fun _ ↦ isPolynomialMap_iff.mpr ⟨fun _ ↦ MvPolynomial.X 0, fun x i ↦ by
          fin_cases i; simp [fam]⟩
        hXs_semi := isBasicClosedSemialgebraic_fin1_Icc (-1) 1
        hX0_semi := isBasicClosedSemialgebraic_iff.mpr
          ⟨2, ![MvPolynomial.X 0, -MvPolynomial.X 0], by
            ext x; simp only [X₀, Set.mem_singleton_iff, Fin.forall_fin_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, MvPolynomial.eval_X]
            refine ⟨by rintro rfl; simp, fun ⟨h1, h2⟩ ↦ ?_⟩
            ext i; fin_cases i; simp; linarith⟩
        hXo_semi := fun _ ↦ isBasicClosedSemialgebraic_iff.mpr
          ⟨2, ![MvPolynomial.X (Fin.castAdd 1 0) - 9, 11 - MvPolynomial.X (Fin.castAdd 1 0)], by
            ext z; simp only [fam, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, map_sub, map_ofNat, MvPolynomial.eval_X]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩⟩
        hMGF := hasFiniteMGFInNhds_iff.mpr ⟨1, zero_lt_one, fun t _ ↦ integrable_dirac (by simp)⟩ }
  · exact ((continuous_apply 0).comp continuous_fst).div_const 9 |>.pow 2
  · intro z hz
    obtain ⟨j, hj⟩ := hz; fin_cases j; dsimp [fam] at hj
    have hsq : (1 : ℝ) ^ 2 ≤ (z.1 0 / 9) ^ 2 := by
      have : (1 : ℝ) ≤ z.1 0 / 9 := by linarith [hj.1]
      nlinarith
    simpa [B] using hsq
  · rintro z ⟨hx0, -⟩; simp only [X₀, Set.mem_singleton_iff] at hx0; simp [B, hx0]
  · intro z _
    have hval : ∀ u, B (composedDynamics sys fam z u) = (4 / 81 : ℝ) := fun u ↦ by
      simp only [B, composedDynamics, sys]; norm_num
    simp only [hval]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, Measure.real_def]
    simp only [B, sys, measure_univ, ENNReal.toReal_one, one_smul]
    linarith [sq_nonneg (z.1 0 / 9)]
  · let _ : IsMarkovKernel sys.transitionKernel := sys.instIsMarkovKernelTransition
    have hXs_meas : MeasurableSet X_s := (isCompact_fin1_Icc (-1) 1).isClosed.measurableSet
    have hps : probabilisticSafety sys X_s X₀ fam.obstacleUnionAt 1 =
        sys.transitionKernel.finiteHorizonSafetyProb (fun k ↦ fam.safeSetAt X_s k) 1 0 := by
      simp [probabilisticSafety_def, ← DynamicObstacleFamily.safeSetAt_def, X₀]
    have h0_mem : (0 : Fin 1 → ℝ) ∈ fam.safeSetAt X_s 0 := by
      simp [DynamicObstacleFamily.mem_safeSetAt, DynamicObstacleFamily.mem_obstacleUnionAt,
        X_s, fam]
    have h2_not_mem : (fun _ : Fin 1 ↦ (2 : ℝ)) ∉ fam.safeSetAt X_s 1 := by
      simp [DynamicObstacleFamily.mem_safeSetAt, X_s]
    have hfail : sys.transitionKernel.finiteHorizonFailureProb
        (fun k ↦ fam.safeSetAt X_s k) 1 0 = 1 := by
      rw [sys.transitionKernel.finiteHorizonFailureProb_succ
            (fun k _ ↦ fam.measurableSet_safeSetAt hXs_meas k) h0_mem]
      have hmeas : AEStronglyMeasurable
          (sys.transitionKernel.finiteHorizonFailureProb (fun k ↦ fam.safeSetAt X_s (k + 1)) 0)
          (sys.transitionKernel 0) :=
        (sys.transitionKernel.measurable_finiteHorizonFailureProb fun k _ ↦
          fam.measurableSet_safeSetAt hXs_meas (k + 1)).aestronglyMeasurable
      rw [sys.integral_transitionKernel 0 hmeas]
      have h2 : sys.transitionKernel.finiteHorizonFailureProb
          (fun k ↦ fam.safeSetAt X_s (k + 1)) 0 (fun _ : Fin 1 ↦ (2 : ℝ)) = 1 := by
        rw [sys.transitionKernel.finiteHorizonFailureProb_zero
          (fam.measurableSet_safeSetAt hXs_meas 1)]
        simp [h2_not_mem]
      simpa [sys] using h2
    have hsum := sys.transitionKernel.finiteHorizonSafetyProb_add_finiteHorizonFailureProb_eq_one
      (H := 1) (fun k _ ↦ fam.measurableSet_safeSetAt hXs_meas k) 0
    rw [hps]; norm_num; linarith

/-- Sharp repaired version of `Theorem 2` (`th:time-invariant`): replacing the boundary condition
`B(z) ≥ 1` on `Z_o` with `B(z) ≥ 1` on `Z \ Z_s` certifies
`P_s(X_s, X₀, {X_o(k)}_{k=0}^H, H) ≥ 1 - min (α + β H) 1`. -/
theorem theorem_timeInvariant_repaired {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s X₀ : Set (Fin n → ℝ)}
    (hX_s : MeasurableSet X_s) (hX₀ : X₀.Nonempty)
    {fam : DynamicObstacleFamily n N_o p} (hZo : MeasurableSet (composedObstacleSet fam))
    {B : ComposedState n N_o p → ℝ} (hB_cont : Continuous B) (hB_nonneg : ∀ z, 0 ≤ B z)
    (hB_unsafe : ∀ z, z ∉ composedSafeSet X_s fam → 1 ≤ B z)
    {α β : ℝ} (hB_init : ∀ z ∈ composedInitialSet X₀ fam, B z ≤ α) (hβ_nonneg : 0 ≤ β)
    (hB_drift : ∀ z ∈ composedSafeSet X_s fam,
      Integrable (fun u ↦ B (composedDynamics sys fam z u)) sys.p_w ∧
        ∫ u, B (composedDynamics sys fam z u) ∂sys.p_w ≤ B z + β)
    (H : ℕ) :
    1 - min (α + β * H) 1 ≤ probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  let _ : IsMarkovKernel (composedTransitionKernel sys fam) :=
    instIsMarkovKernelComposedTransition sys fam
  refine le_probabilisticSafety_of_forall sys hX₀ fam.obstacleUnionAt H fun x₀ hx₀ ↦ ?_
  simp only [← DynamicObstacleFamily.safeSetAt_def]
  rw [← composed_safetyProb_eq_dynamic sys hX_s hZo H x₀]
  have hdrift_k : ∀ z ∈ composedSafeSet X_s fam,
      Integrable B (composedTransitionKernel sys fam z) ∧
        ∫ y, B y ∂(composedTransitionKernel sys fam z) ≤ B z + β := by
    intro z hz
    obtain ⟨hint, hdr⟩ := hB_drift z hz
    have hmeas : AEStronglyMeasurable B (composedTransitionKernel sys fam z) :=
      hB_cont.measurable.aestronglyMeasurable
    exact ⟨(integrable_composedTransitionKernel_iff sys fam z hmeas).mpr hint,
      by rwa [integral_composedTransitionKernel sys fam z hmeas]⟩
  have hbar := (composedTransitionKernel sys fam).finiteHorizonSafetyProb_const_ge_of_barrier
    (measurableSet_composedSafeSet hX_s hZo) hB_nonneg hB_unsafe hβ_nonneg hdrift_k H (x₀, fam.o₀)
  have hinit : B (x₀, fam.o₀) ≤ α := hB_init (x₀, fam.o₀) ⟨hx₀, rfl⟩
  have hmin : min (B (x₀, fam.o₀) + β * H) 1 ≤ min (α + β * H) 1 :=
    min_le_min_right 1 (by linarith)
  linarith

/-- Unclipped form of `theorem_timeInvariant_repaired`:
`1 - (α + β * H) ≤ P_s(X_s, X₀, {X_o(k)}_{k=0}^H, H)`. -/
theorem theorem_timeInvariant_repaired_sub {n w N_o : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) {X_s X₀ : Set (Fin n → ℝ)}
    (hX_s : MeasurableSet X_s) (hX₀ : X₀.Nonempty)
    {fam : DynamicObstacleFamily n N_o p} (hZo : MeasurableSet (composedObstacleSet fam))
    {B : ComposedState n N_o p → ℝ} (hB_cont : Continuous B) (hB_nonneg : ∀ z, 0 ≤ B z)
    (hB_unsafe : ∀ z, z ∉ composedSafeSet X_s fam → 1 ≤ B z)
    {α β : ℝ} (hB_init : ∀ z ∈ composedInitialSet X₀ fam, B z ≤ α) (hβ_nonneg : 0 ≤ β)
    (hB_drift : ∀ z ∈ composedSafeSet X_s fam,
      Integrable (fun u ↦ B (composedDynamics sys fam z u)) sys.p_w ∧
        ∫ u, B (composedDynamics sys fam z u) ∂sys.p_w ≤ B z + β)
    (H : ℕ) :
    1 - (α + β * H) ≤ probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  have h := theorem_timeInvariant_repaired sys hX_s hX₀ hZo hB_cont hB_nonneg hB_unsafe
    hB_init hβ_nonneg hB_drift H
  linarith [min_le_left (α + β * H) (1 : ℝ)]

/-- Non-degenerate joint-hypothesis witness for `theorem_timeInvariant_repaired`: a system
satisfying `Assumption 1` (`SatisfiesAssumption1`), compact `X_s`, nonempty `X₀ ⊆ X_s`, and a
time-invariant barrier certificate certifying `P_s ≥ 15 / 16` for every horizon `H`. -/
theorem witness_theorem_timeInvariant_repaired :
    ∃ (sys : StochasticSystem 1 1) (X_s X₀ : Set (Fin 1 → ℝ))
      (fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1))
      (B : ComposedState 1 1 (fun _ ↦ 1) → ℝ) (α β : ℝ),
      IsCompact X_s ∧ MeasurableSet X_s ∧
      MeasurableSet (composedObstacleSet fam) ∧
      X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      SatisfiesAssumption1 sys X_s X₀ fam ∧
      Continuous B ∧ 0 ≤ α ∧ 0 ≤ β ∧
      (∀ z, 0 ≤ B z) ∧
      (∀ z, z ∉ composedSafeSet X_s fam → 1 ≤ B z) ∧
      (∀ z ∈ composedInitialSet X₀ fam, B z ≤ α) ∧
      (∀ z ∈ composedSafeSet X_s fam,
        Integrable (fun u ↦ B (composedDynamics sys fam z u)) sys.p_w ∧
          ∫ u, B (composedDynamics sys fam z u) ∂sys.p_w ≤ B z + β) ∧
      ∀ H : ℕ, (15 / 16 : ℝ) ≤ probabilisticSafety sys X_s X₀ fam.obstacleUnionAt H := by
  let sys : StochasticSystem 1 1 :=
    { f := fun q ↦ q.1
      hf_lipschitz := ⟨1, fun x y ↦ by simp [Prod.edist_eq]⟩
      p_w := Measure.dirac 0
      hp_w := Measure.dirac.isProbabilityMeasure }
  let X_s : Set (Fin 1 → ℝ) := {x | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1}
  let X₀ : Set (Fin 1 → ℝ) := {x | (-(1 / 4 : ℝ)) ≤ x 0 ∧ x 0 ≤ 1 / 4}
  let fam : DynamicObstacleFamily 1 1 (fun _ ↦ 1) :=
    { obs := fun _ ↦
        { g := id
          hg_lipschitz := ⟨1, LipschitzWith.id⟩
          region := fun o ↦ {x : Fin 1 → ℝ | o 0 - 1 / 4 ≤ x 0 ∧ x 0 ≤ o 0 + 1 / 4}
          hregion_compact := fun o ↦ isCompact_fin1_Icc (o 0 - 1 / 4) (o 0 + 1 / 4) }
      o₀ := fun _ _ ↦ (3 : ℝ) }
  let B : ComposedState 1 1 (fun _ ↦ 1) → ℝ :=
    fun z ↦ max ((z.1 0) ^ 2) (max 0 (5 / 4 - |z.1 0 - z.2 0 0|))
  have hXs_comp : IsCompact X_s := isCompact_fin1_Icc (-1) 1
  have hXs_meas : MeasurableSet X_s := hXs_comp.isClosed.measurableSet
  have hZo_meas : MeasurableSet (composedObstacleSet fam) := by
    have heq : composedObstacleSet fam =
        {z : ComposedState 1 1 (fun _ ↦ 1) | |z.1 0 - z.2 0 0| ≤ 1 / 4} := by
      ext z
      simp only [mem_composedObstacleSet, Fin.exists_fin_one, fam, Set.mem_ofPred_eq, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [heq]
    have hcont : Continuous (fun z : ComposedState 1 1 (fun _ ↦ 1) ↦ |z.1 0 - z.2 0 0|) :=
      (((continuous_apply 0).comp continuous_fst).sub
        ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_snd))).abs
    exact (isClosed_le hcont continuous_const).measurableSet
  have hB_cont : Continuous B :=
    (((continuous_apply 0).comp continuous_fst).pow 2).max
      (continuous_const.max (continuous_const.sub
        (((continuous_apply 0).comp continuous_fst).sub
          ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_snd))).abs))
  have hB_nn : ∀ z, 0 ≤ B z := fun z ↦ le_trans (sq_nonneg _) (le_max_left _ _)
  have hB_uns : ∀ z, z ∉ composedSafeSet X_s fam → 1 ≤ B z := by
    intro z hz
    simp only [mem_composedSafeSet, not_and_or, Classical.not_not] at hz
    rcases hz with hobs | hxs
    · obtain ⟨j, hj⟩ := hobs
      fin_cases j
      dsimp [fam] at hj
      have habs : |z.1 0 - z.2 0 0| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
      exact (by linarith : (1 : ℝ) ≤ 5 / 4 - |z.1 0 - z.2 0 0|).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · simp only [X_s, Set.mem_ofPred_eq, not_and_or, not_le] at hxs
      have hsq : 1 ≤ (z.1 0) ^ 2 := by rcases hxs with hlt | hgt <;> nlinarith
      exact hsq.trans (le_max_left _ _)
  have hB_in : ∀ z ∈ composedInitialSet X₀ fam, B z ≤ 1 / 16 := by
    rintro z ⟨hx0, ho0⟩
    simp only [X₀, Set.mem_ofPred_eq] at hx0
    have ho : z.2 0 0 = 3 := by simpa [fam] using congrFun (congrFun ho0 0) 0
    have hsq : (z.1 0) ^ 2 ≤ 1 / 16 := by nlinarith
    have habs : (5 / 4 : ℝ) ≤ |z.1 0 - z.2 0 0| := by
      rw [ho]
      have : z.1 0 - 3 ≤ -(5 / 4 : ℝ) := by linarith [hx0.2]
      linarith [neg_le_abs (z.1 0 - 3)]
    exact max_le hsq (max_le (by norm_num) (by linarith))
  have hB_dr : ∀ z ∈ composedSafeSet X_s fam,
      Integrable (fun u ↦ B (composedDynamics sys fam z u)) sys.p_w ∧
        ∫ u, B (composedDynamics sys fam z u) ∂sys.p_w ≤ B z + 0 := by
    intro z _
    have hfix : ∀ u, composedDynamics sys fam z u = z := fun _ ↦ by ext i <;> rfl
    simp only [hfix]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, Measure.real_def]
    simp only [sys, measure_univ, ENNReal.toReal_one, one_smul, add_zero, le_refl]
  refine ⟨sys, X_s, X₀, fam, B, 1 / 16, 0, hXs_comp, hXs_meas, hZo_meas,
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    ⟨0, by simp [X₀]⟩, ?_, hB_cont, by norm_num, le_rfl, hB_nn, hB_uns, hB_in, hB_dr, ?_⟩
  · refine
      { hf_poly := isPolynomialMap_iff.mpr
          ⟨fun i ↦ MvPolynomial.X (Fin.castAdd 1 i), fun x i ↦ by simp [sys]⟩
        hg_poly := fun _ ↦ isPolynomialMap_iff.mpr
          ⟨fun i ↦ MvPolynomial.X i, fun x i ↦ by simp [fam]⟩
        hXs_semi := isBasicClosedSemialgebraic_fin1_Icc (-1) 1
        hX0_semi := isBasicClosedSemialgebraic_fin1_Icc (-(1 / 4)) (1 / 4)
        hXo_semi := fun _ ↦ isBasicClosedSemialgebraic_iff.mpr
          ⟨2, ![MvPolynomial.X (Fin.castAdd 1 0) - MvPolynomial.X (Fin.natAdd 1 0) +
                MvPolynomial.C (1 / 4),
              MvPolynomial.X (Fin.natAdd 1 0) + MvPolynomial.C (1 / 4) -
                MvPolynomial.X (Fin.castAdd 1 0)], by
            ext z
            simp only [fam, Set.mem_ofPred_eq, Fin.forall_fin_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, map_add, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩⟩
        hMGF := hasFiniteMGFInNhds_iff.mpr ⟨1, zero_lt_one, fun t _ ↦ integrable_dirac (by simp)⟩ }
  · intro H
    have hrep := theorem_timeInvariant_repaired sys hXs_meas ⟨0, by simp [X₀]⟩ hZo_meas
      hB_cont hB_nn hB_uns hB_in le_rfl hB_dr H
    have hval : (15 / 16 : ℝ) = 1 - min ((1 / 16 : ℝ) + 0 * H) 1 := by norm_num
    rwa [hval]

/-! ### Semialgebraicity of composed sets (`Remark 2`, `remark: SOS optimal for time-invariant`) -/

/-- Canonical coordinate-flattening equivalence between `(Fin n ⊕ Σ j, Fin (p j)) → ℝ` and
`ComposedState n N_o p`. -/
def composedFlatEquiv (n N_o : ℕ) (p : Fin N_o → ℕ) :
    ((Fin n ⊕ Σ j : Fin N_o, Fin (p j)) → ℝ) ≃ ComposedState n N_o p where
  toFun ξ := (fun i ↦ ξ (Sum.inl i), fun j l ↦ ξ (Sum.inr ⟨j, l⟩))
  invFun z := Sum.elim z.1 (fun jl ↦ z.2 jl.1 jl.2)
  left_inv ξ := by ext x; cases x <;> rfl
  right_inv z := by ext <;> rfl

private def obstacleFlatCoord (n N_o : ℕ) (p : Fin N_o → ℕ) (j : Fin N_o) :
    Fin (n + p j) → Fin n ⊕ Σ i : Fin N_o, Fin (p i) :=
  Fin.addCases Sum.inl (fun l ↦ Sum.inr ⟨j, l⟩)

/-- If `X_s`, `X₀`, and every obstacle relation `{(x, o^j) | x ∈ X_o^j(o^j)}` are semialgebraic,
then `Z_o`, `Z_s`, and `Z_0` are semialgebraic in the flattened coordinate space
(`Remark 2`, `remark: SOS optimal for time-invariant`). -/
theorem remark_composedSets_isSemialgebraic {n N_o : ℕ} {p : Fin N_o → ℕ}
    {X_s X₀ : Set (Fin n → ℝ)} (fam : DynamicObstacleFamily n N_o p)
    (hXs : TauCeti.IsSemialgebraic X_s) (hX0 : TauCeti.IsSemialgebraic X₀)
    (hXo : ∀ j : Fin N_o, TauCeti.IsSemialgebraic
      {y : Fin (n + p j) → ℝ |
        (fun i ↦ y (Fin.castAdd (p j) i)) ∈
          (fam.obs j).region (fun l ↦ y (Fin.natAdd n l))}) :
    TauCeti.IsSemialgebraic (composedFlatEquiv n N_o p ⁻¹' composedObstacleSet fam) ∧
      TauCeti.IsSemialgebraic (composedFlatEquiv n N_o p ⁻¹' composedSafeSet X_s fam) ∧
      TauCeti.IsSemialgebraic (composedFlatEquiv n N_o p ⁻¹' composedInitialSet X₀ fam) := by
  have hZo_eq : composedFlatEquiv n N_o p ⁻¹' composedObstacleSet fam =
      ⋃ j : Fin N_o, (fun ξ : (Fin n ⊕ Σ i : Fin N_o, Fin (p i)) → ℝ ↦
        ξ ∘ obstacleFlatCoord n N_o p j) ⁻¹'
          {y : Fin (n + p j) → ℝ | (fun i ↦ y (Fin.castAdd (p j) i)) ∈
            (fam.obs j).region (fun l ↦ y (Fin.natAdd n l))} := by
    ext ξ
    simp only [Set.mem_preimage, mem_composedObstacleSet, composedFlatEquiv, Equiv.coe_fn_mk,
      Set.mem_iUnion, Set.mem_ofPred_eq, Function.comp_apply, obstacleFlatCoord,
      Fin.addCases_left, Fin.addCases_right]
  have hZo_semi :
      TauCeti.IsSemialgebraic (composedFlatEquiv n N_o p ⁻¹' composedObstacleSet fam) := by
    rw [hZo_eq]
    exact TauCeti.IsSemialgebraic.iUnion fun j ↦ (hXo j).preimage_comp (obstacleFlatCoord n N_o p j)
  have hZs_eq : composedFlatEquiv n N_o p ⁻¹' composedSafeSet X_s fam =
      ((fun ξ : (Fin n ⊕ Σ i : Fin N_o, Fin (p i)) → ℝ ↦ ξ ∘ Sum.inl) ⁻¹' X_s) \
        (composedFlatEquiv n N_o p ⁻¹' composedObstacleSet fam) := by
    ext ξ
    simp only [Set.mem_preimage, mem_composedSafeSet, Set.mem_sdiff, composedFlatEquiv,
      Equiv.coe_fn_mk, Function.comp_def, and_comm]
  have hZs_semi :
      TauCeti.IsSemialgebraic (composedFlatEquiv n N_o p ⁻¹' composedSafeSet X_s fam) := by
    rw [hZs_eq]; exact (hXs.preimage_comp Sum.inl).sdiff hZo_semi
  have hZ0_eq : composedFlatEquiv n N_o p ⁻¹' composedInitialSet X₀ fam =
      ((fun ξ : (Fin n ⊕ Σ i : Fin N_o, Fin (p i)) → ℝ ↦ ξ ∘ Sum.inl) ⁻¹' X₀) ∩
        (⋂ jl : Σ j : Fin N_o, Fin (p j),
          {ξ : (Fin n ⊕ Σ i : Fin N_o, Fin (p i)) → ℝ | MvPolynomial.eval ξ
            (MvPolynomial.X (Sum.inr jl) - MvPolynomial.C (fam.o₀ jl.1 jl.2)) = 0}) := by
    ext ξ
    simp only [Set.mem_preimage, mem_composedInitialSet, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, composedFlatEquiv, Equiv.coe_fn_mk, Function.comp_def,
      map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero, funext_iff, Sigma.forall]
  have hZ0_semi :
      TauCeti.IsSemialgebraic (composedFlatEquiv n N_o p ⁻¹' composedInitialSet X₀ fam) := by
    rw [hZ0_eq]
    exact (hX0.preimage_comp Sum.inl).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦ TauCeti.isSemialgebraic_eval_eq_zero _)
  exact ⟨hZo_semi, hZs_semi, hZ0_semi⟩

/-! ### Extension to stochastic dynamic obstacles (`Remark 1`, `4_centralized.tex:177-179`) -/

/-- A dynamic obstacle `j` with stochastic evolution `o_{k+1}^j = g^j(o_k^j, v_k)`
(`Remark 1`, `4_centralized.tex:177-179`). -/
structure StochasticDynamicObstacle (n p v : ℕ) where
  /-- Stochastic obstacle evolution map `g^j : ℝ^p × ℝ^v → ℝ^p`. -/
  g : (Fin p → ℝ) × (Fin v → ℝ) → (Fin p → ℝ)
  /-- `g^j` is Lipschitz continuous. -/
  hg_lipschitz : ∃ K : NNReal, LipschitzWith K g
  /-- Occupied obstacle set `X_o^j(o^j) ⊂ ℝ^n`. -/
  region : (Fin p → ℝ) → Set (Fin n → ℝ)
  /-- Each occupied obstacle region `X_o^j(o^j)` is compact. -/
  hregion_compact : ∀ o, IsCompact (region o)

/-- A family of `N_o` stochastic dynamic obstacles with initial configurations `o_0^j`. -/
structure StochasticDynamicObstacleFamily (n N_o v : ℕ) (p : Fin N_o → ℕ) where
  /-- Stochastic obstacle `j` for each `j : Fin N_o`. -/
  obs : ∀ j : Fin N_o, StochasticDynamicObstacle n (p j) v
  /-- Initial configuration `o_0^j` for each `j : Fin N_o`. -/
  o₀ : ∀ j : Fin N_o, Fin (p j) → ℝ

/-- Geometric footprint layout of a `StochasticDynamicObstacleFamily`, allowing reuse of
`composedObstacleSet`, `composedSafeSet`, and `composedInitialSet`. -/
def StochasticDynamicObstacleFamily.toObstacleLayout {n N_o v : ℕ} {p : Fin N_o → ℕ}
    (fam : StochasticDynamicObstacleFamily n N_o v p) : DynamicObstacleFamily n N_o p where
  obs := fun j ↦
    { g := id, hg_lipschitz := ⟨1, LipschitzWith.id⟩
      region := (fam.obs j).region, hregion_compact := (fam.obs j).hregion_compact }
  o₀ := fam.o₀

/-- Joint dynamics `f_z((x, o), (w, v)) = (f(x, w), (g^j(o^j, v))_j)` for stochastic dynamic
obstacles (`Remark 1`). -/
def composedStochasticDynamics {n w N_o v : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : StochasticDynamicObstacleFamily n N_o v p)
    (z : ComposedState n N_o p) (uv : (Fin w → ℝ) × (Fin v → ℝ)) : ComposedState n N_o p :=
  (sys.f (z.1, uv.1), fun j ↦ (fam.obs j).g (z.2 j, uv.2))

private lemma continuous_composedStochasticDynamics {n w N_o v : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : StochasticDynamicObstacleFamily n N_o v p) :
    Continuous (fun q : ComposedState n N_o p × ((Fin w → ℝ) × (Fin v → ℝ)) ↦
      composedStochasticDynamics sys fam q.1 q.2) := by
  refine Continuous.prodMk
    (sys.hf_continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
    (continuous_pi fun j ↦ ?_)
  obtain ⟨K, hK⟩ := (fam.obs j).hg_lipschitz
  exact hK.continuous.comp
    (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd))

/-- Joint Markov transition kernel `κ_z` for a stochastic system coupled with stochastic dynamic
obstacles under a joint disturbance probability measure `p_wv` (`Remark 1`). -/
noncomputable def composedStochasticTransitionKernel {n w N_o v : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : StochasticDynamicObstacleFamily n N_o v p)
    (p_wv : Measure ((Fin w → ℝ) × (Fin v → ℝ))) :
    Kernel (ComposedState n N_o p) (ComposedState n N_o p) :=
  (Kernel.id.prod (Kernel.const (ComposedState n N_o p) p_wv)).map
    (fun q ↦ composedStochasticDynamics sys fam q.1 q.2)

/-- Pushforward characterization of `composedStochasticTransitionKernel`. -/
theorem composedStochasticTransitionKernel_apply {n w N_o v : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : StochasticDynamicObstacleFamily n N_o v p)
    (p_wv : Measure ((Fin w → ℝ) × (Fin v → ℝ))) [IsProbabilityMeasure p_wv]
    (z : ComposedState n N_o p) :
    composedStochasticTransitionKernel sys fam p_wv z =
      p_wv.map (fun uv ↦ composedStochasticDynamics sys fam z uv) := by
  have hmeas := (continuous_composedStochasticDynamics sys fam).measurable
  rw [composedStochasticTransitionKernel, Kernel.map_apply _ hmeas,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  have hprod : (Measure.dirac z).prod p_wv = p_wv.map (Prod.mk z) := by
    ext s hs
    rw [Measure.prod_apply hs, Measure.map_apply measurable_prodMk_left hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
  rw [hprod, Measure.map_map hmeas measurable_prodMk_left]; rfl

scoped instance instIsMarkovKernelComposedStochasticTransition {n w N_o v : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : StochasticDynamicObstacleFamily n N_o v p)
    (p_wv : Measure ((Fin w → ℝ) × (Fin v → ℝ))) [IsProbabilityMeasure p_wv] :
    IsMarkovKernel (composedStochasticTransitionKernel sys fam p_wv) := by
  have hmeas_r : ∀ z, Measurable (fun uv ↦ composedStochasticDynamics sys fam z uv) := fun z ↦
    (continuous_composedStochasticDynamics sys fam).measurable.comp
      (measurable_const.prodMk measurable_id)
  refine ⟨fun z ↦ ?_⟩
  rw [composedStochasticTransitionKernel_apply sys fam p_wv z]
  exact ⟨by rw [Measure.map_apply (hmeas_r z) .univ]; simp⟩

/-- Time-invariant stochastic barrier certificate bound for stochastic dynamic obstacles
`o_{k+1}^j = g^j(o_k^j, v_k)` (`Remark 1`, `4_centralized.tex:177-179`). -/
theorem theorem_timeInvariant_stochasticObstacles {n w N_o v : ℕ} {p : Fin N_o → ℕ}
    (sys : StochasticSystem n w) (fam : StochasticDynamicObstacleFamily n N_o v p)
    (p_wv : Measure ((Fin w → ℝ) × (Fin v → ℝ))) [IsProbabilityMeasure p_wv]
    {X_s X₀ : Set (Fin n → ℝ)} (hX_s : MeasurableSet X_s) (hX₀ : X₀.Nonempty)
    (hZo : MeasurableSet (composedObstacleSet fam.toObstacleLayout))
    {B : ComposedState n N_o p → ℝ} (hB_cont : Continuous B) (hB_nonneg : ∀ z, 0 ≤ B z)
    (hB_unsafe : ∀ z, z ∉ composedSafeSet X_s fam.toObstacleLayout → 1 ≤ B z)
    {α β : ℝ} (hB_init : ∀ z ∈ composedInitialSet X₀ fam.toObstacleLayout, B z ≤ α)
    (hβ_nonneg : 0 ≤ β)
    (hB_drift : ∀ z ∈ composedSafeSet X_s fam.toObstacleLayout,
      Integrable (fun uv ↦ B (composedStochasticDynamics sys fam z uv)) p_wv ∧
        ∫ uv, B (composedStochasticDynamics sys fam z uv) ∂p_wv ≤ B z + β)
    (H : ℕ) :
    let _ : IsMarkovKernel (composedStochasticTransitionKernel sys fam p_wv) :=
      instIsMarkovKernelComposedStochasticTransition sys fam p_wv
    1 - min (α + β * H) 1 ≤
      sInf ((fun z₀ ↦ (composedStochasticTransitionKernel sys fam p_wv).finiteHorizonSafetyProb
        (fun _ ↦ composedSafeSet X_s fam.toObstacleLayout) H z₀) ''
          composedInitialSet X₀ fam.toObstacleLayout) := by
  let _ : IsMarkovKernel (composedStochasticTransitionKernel sys fam p_wv) :=
    instIsMarkovKernelComposedStochasticTransition sys fam p_wv
  have hZ₀_ne : (composedInitialSet X₀ fam.toObstacleLayout).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hX₀; exact ⟨(x₀, fam.o₀), hx₀, rfl⟩
  refine le_csInf (hZ₀_ne.image _) ?_
  rintro _ ⟨z₀, hz₀, rfl⟩
  have hmeas_r : ∀ z, Measurable (fun uv ↦ composedStochasticDynamics sys fam z uv) := fun z ↦
    (continuous_composedStochasticDynamics sys fam).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hdrift_k : ∀ z ∈ composedSafeSet X_s fam.toObstacleLayout,
      Integrable B (composedStochasticTransitionKernel sys fam p_wv z) ∧
        ∫ y, B y ∂(composedStochasticTransitionKernel sys fam p_wv z) ≤ B z + β := by
    intro z hz
    obtain ⟨hint, hdr⟩ := hB_drift z hz
    have hmeas : AEStronglyMeasurable B (composedStochasticTransitionKernel sys fam p_wv z) :=
      hB_cont.measurable.aestronglyMeasurable
    rw [composedStochasticTransitionKernel_apply sys fam p_wv z] at hmeas ⊢
    exact ⟨(integrable_map_measure hmeas (hmeas_r z).aemeasurable).mpr hint,
      by rwa [integral_map (hmeas_r z).aemeasurable hmeas]⟩
  have hbar :=
    (composedStochasticTransitionKernel sys fam p_wv).finiteHorizonSafetyProb_const_ge_of_barrier
      (measurableSet_composedSafeSet hX_s hZo) hB_nonneg hB_unsafe hβ_nonneg hdrift_k H z₀
  have hinit : B z₀ ≤ α := hB_init z₀ hz₀
  have hmin : min (B z₀ + β * H) 1 ≤ min (α + β * H) 1 :=
    min_le_min_right 1 (by linarith)
  linarith

/-- Non-degenerate joint-hypothesis witness for `theorem_timeInvariant_stochasticObstacles`:
a stochastic system and stochastic dynamic obstacle family whose dynamics genuinely depend on
the disturbances, with compact `X_s`, nonempty `X₀ ⊆ X_s`, and a time-invariant barrier
certificate certifying safety probability at least `15 / 16` for every horizon `H`. -/
theorem witness_theorem_timeInvariant_stochasticObstacles :
    ∃ (sys : StochasticSystem 1 1) (fam : StochasticDynamicObstacleFamily 1 1 1 (fun _ ↦ 1))
      (p_wv : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ))) (_ : IsProbabilityMeasure p_wv)
      (X_s X₀ : Set (Fin 1 → ℝ)) (B : ComposedState 1 1 (fun _ ↦ 1) → ℝ) (α β : ℝ),
      IsCompact X_s ∧ MeasurableSet X_s ∧
      MeasurableSet (composedObstacleSet fam.toObstacleLayout) ∧
      X₀ ⊆ X_s ∧ X₀.Nonempty ∧
      Continuous B ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧ α + β < 1 ∧
      (∀ z, 0 ≤ B z) ∧
      (∀ z, z ∉ composedSafeSet X_s fam.toObstacleLayout → 1 ≤ B z) ∧
      (∀ z ∈ composedInitialSet X₀ fam.toObstacleLayout, B z ≤ α) ∧
      (∀ z ∈ composedSafeSet X_s fam.toObstacleLayout,
        Integrable (fun uv ↦ B (composedStochasticDynamics sys fam z uv)) p_wv ∧
          ∫ uv, B (composedStochasticDynamics sys fam z uv) ∂p_wv ≤ B z + β) ∧
      ∀ H : ℕ,
        let _ : IsMarkovKernel (composedStochasticTransitionKernel sys fam p_wv) :=
          instIsMarkovKernelComposedStochasticTransition sys fam p_wv
        (15 / 16 : ℝ) ≤
          sInf ((fun z₀ ↦ (composedStochasticTransitionKernel sys fam p_wv).finiteHorizonSafetyProb
            (fun _ ↦ composedSafeSet X_s fam.toObstacleLayout) H z₀) ''
              composedInitialSet X₀ fam.toObstacleLayout) := by
  have hadd_lip : ∃ K : NNReal,
      LipschitzWith K (fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fun i ↦ q.1 i + q.2 i) :=
    ⟨2, LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 : dist x.1 y.1 ≤ dist x y := le_max_left _ _
      have h2 : dist x.2 y.2 ≤ dist x y := le_max_right _ _
      have htri : dist (x.1 + x.2) (y.1 + y.2) ≤
          dist (x.1 + x.2) (y.1 + x.2) + dist (y.1 + x.2) (y.1 + y.2) :=
        dist_triangle _ _ _
      rw [dist_add_right, dist_add_left] at htri
      change dist (x.1 + x.2) (y.1 + y.2) ≤ (2 : ℝ) * dist x y
      linarith⟩
  let sys : StochasticSystem 1 1 :=
    { f := fun q i ↦ q.1 i + q.2 i
      hf_lipschitz := hadd_lip
      p_w := Measure.dirac 0
      hp_w := Measure.dirac.isProbabilityMeasure }
  let fam : StochasticDynamicObstacleFamily 1 1 1 (fun _ ↦ 1) :=
    { obs := fun _ ↦
        { g := fun q i ↦ q.1 i + q.2 i
          hg_lipschitz := hadd_lip
          region := fun o ↦ {x : Fin 1 → ℝ | o 0 - 1 / 4 ≤ x 0 ∧ x 0 ≤ o 0 + 1 / 4}
          hregion_compact := fun o ↦ isCompact_fin1_Icc (o 0 - 1 / 4) (o 0 + 1 / 4) }
      o₀ := fun _ _ ↦ (3 : ℝ) }
  let p_wv : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := Measure.dirac (0, 0)
  have hp_wv : IsProbabilityMeasure p_wv := Measure.dirac.isProbabilityMeasure
  let X_s : Set (Fin 1 → ℝ) := {x | (-1 : ℝ) ≤ x 0 ∧ x 0 ≤ 1}
  let X₀ : Set (Fin 1 → ℝ) := {x | (-(1 / 4 : ℝ)) ≤ x 0 ∧ x 0 ≤ 1 / 4}
  let B : ComposedState 1 1 (fun _ ↦ 1) → ℝ :=
    fun z ↦ max ((z.1 0) ^ 2) (max 0 (5 / 4 - |z.1 0 - z.2 0 0|))
  have hXs_comp : IsCompact X_s := isCompact_fin1_Icc (-1) 1
  have hXs_meas : MeasurableSet X_s := hXs_comp.isClosed.measurableSet
  have hZo_meas : MeasurableSet (composedObstacleSet fam.toObstacleLayout) := by
    have heq : composedObstacleSet fam.toObstacleLayout =
        {z : ComposedState 1 1 (fun _ ↦ 1) | |z.1 0 - z.2 0 0| ≤ 1 / 4} := by
      ext z
      simp only [mem_composedObstacleSet, StochasticDynamicObstacleFamily.toObstacleLayout,
        Fin.exists_fin_one, fam, Set.mem_ofPred_eq, abs_le]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [heq]
    have hcont : Continuous (fun z : ComposedState 1 1 (fun _ ↦ 1) ↦ |z.1 0 - z.2 0 0|) :=
      (((continuous_apply 0).comp continuous_fst).sub
        ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_snd))).abs
    exact (isClosed_le hcont continuous_const).measurableSet
  have hB_cont : Continuous B :=
    (((continuous_apply 0).comp continuous_fst).pow 2).max
      (continuous_const.max (continuous_const.sub
        (((continuous_apply 0).comp continuous_fst).sub
          ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_snd))).abs))
  have hB_nn : ∀ z, 0 ≤ B z := fun z ↦ le_trans (sq_nonneg _) (le_max_left _ _)
  have hB_uns : ∀ z, z ∉ composedSafeSet X_s fam.toObstacleLayout → 1 ≤ B z := by
    intro z hz
    simp only [mem_composedSafeSet, not_and_or, Classical.not_not] at hz
    rcases hz with hobs | hxs
    · obtain ⟨j, hj⟩ := hobs
      fin_cases j
      dsimp [fam, StochasticDynamicObstacleFamily.toObstacleLayout] at hj
      have habs : |z.1 0 - z.2 0 0| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hj.1], by linarith [hj.2]⟩
      exact (by linarith : (1 : ℝ) ≤ 5 / 4 - |z.1 0 - z.2 0 0|).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · simp only [X_s, Set.mem_ofPred_eq, not_and_or, not_le] at hxs
      have hsq : 1 ≤ (z.1 0) ^ 2 := by rcases hxs with hlt | hgt <;> nlinarith
      exact hsq.trans (le_max_left _ _)
  have hB_in : ∀ z ∈ composedInitialSet X₀ fam.toObstacleLayout, B z ≤ 1 / 16 := by
    rintro z ⟨hx0, ho0⟩
    simp only [X₀, Set.mem_ofPred_eq] at hx0
    have ho : z.2 0 0 = 3 := by
      simpa [fam, StochasticDynamicObstacleFamily.toObstacleLayout] using
        congrFun (congrFun ho0 0) 0
    have hsq : (z.1 0) ^ 2 ≤ 1 / 16 := by nlinarith
    have habs : (5 / 4 : ℝ) ≤ |z.1 0 - z.2 0 0| := by
      rw [ho]
      have : z.1 0 - 3 ≤ -(5 / 4 : ℝ) := by linarith [hx0.2]
      linarith [neg_le_abs (z.1 0 - 3)]
    exact max_le hsq (max_le (by norm_num) (by linarith))
  have hB_dr : ∀ z ∈ composedSafeSet X_s fam.toObstacleLayout,
      Integrable (fun uv ↦ B (composedStochasticDynamics sys fam z uv)) p_wv ∧
        ∫ uv, B (composedStochasticDynamics sys fam z uv) ∂p_wv ≤ B z + 0 := by
    intro z _
    have hzero : composedStochasticDynamics sys fam z (0, 0) = z := by
      ext i
      · simp [composedStochasticDynamics, sys]
      · simp [composedStochasticDynamics, fam]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, hzero, add_zero]
  refine ⟨sys, fam, p_wv, hp_wv, X_s, X₀, B, 1 / 16, 0, hXs_comp, hXs_meas, hZo_meas,
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    ⟨0, by simp [X₀]⟩, hB_cont, by norm_num, le_rfl, by norm_num, by norm_num,
    hB_nn, hB_uns, hB_in, hB_dr, ?_⟩
  intro H
  have hrep := theorem_timeInvariant_stochasticObstacles sys fam p_wv hXs_meas ⟨0, by simp [X₀]⟩
    hZo_meas hB_cont hB_nn hB_uns hB_in le_rfl hB_dr H
  have hval : (15 / 16 : ℝ) = 1 - min ((1 / 16 : ℝ) + 0 * H) 1 := by norm_num
  rwa [hval]

end Papers.arxiv_2604_20208
