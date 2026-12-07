module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Sub-optimality bounds for certainty equivalent policies in partially
   observed systems", arXiv:2602.02814, https://arxiv.org/abs/2602.02814. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.KernelMixtureConvexity
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# POMDP and MDP Models, Measurable Selection, and Policy-Independent Beliefs

This module formalizes the finite-horizon discrete-time POMDP and MDP setup of Section 2 and the
policy-independent belief construction of Section 4.1 of Bozkurt, Mahajan, Nayyar, and Ouyang
(`arXiv:2602.02814`):

- **Histories and policies**: inductive observation-action histories `History Y A t` (`h_t`),
  measurable history-dependent policies `HistoryPolicy Y A`, and Markov policies
  `MarkovPolicy S A`.
- **Finite-horizon MDPs and measurable selection**: `MDPModel S A`, policy value functions
  `mdpPolicyValue`, Definition 1 (`SatisfiesMeasurableSelection`), and constructive backward-
  induction existence and optimality of `mdpOptimalValue` and `mdpOptimalPolicy`.
- **Finite-horizon POMDPs and policy-independent beliefs**: `POMDPModel S Y A`, induced full-state
  MDP `POMDPModel.toMDP`, regular conditional posterior belief states `beliefState P t`
  (`b_{t|t}(· | h_t)`) and one-step predictive beliefs `predBelief P t` (`b_{t+1|t}(· | h_t, a_t)`)
  via standard Borel kernel disintegration (`Measure.condKernel` and `Kernel.condKernel`), proof
  that `beliefState P t` disintegrates the trajectory law of `(H_t, S_t)` under every
  measurable history-dependent policy `μ` (Remark 2 / Section 4.1), and POMDP policy and optimal
  value functions `pomdpPolicyValue` (`W^{P, μ}_t`) and `pomdpOptimalValue` (`W^P_t`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_02814

universe u₁ u₂ u₃

/-! ### 1. Histories and policies -/

/-- Observation-action history `h_t = (y_0, a_0, y_1, ..., a_{t-1}, y_t)` at time `t : ℕ`
(corresponding to paper index `t + 1`). -/
inductive History (Y : Type u₁) (A : Type u₂) : ℕ → Type (max u₁ u₂)
  | init (y : Y) : History Y A 0
  | step {t : ℕ} (h : History Y A t) (a : A) (y : Y) : History Y A (t + 1)

/-- Current observation `y_t` extracted from history `h_t`. -/
def historyObs {Y : Type u₁} {A : Type u₂} : ∀ {t : ℕ}, History Y A t → Y
  | 0, History.init y => y
  | _ + 1, History.step _ _ y => y

@[simp]
theorem historyObs_init {Y : Type u₁} {A : Type u₂} (y : Y) :
    historyObs (Y := Y) (A := A) (History.init y) = y := by
  rw [historyObs]

@[simp]
theorem historyObs_step {Y : Type u₁} {A : Type u₂} {t : ℕ} (h : History Y A t) (a : A)
    (y : Y) :
    historyObs (History.step h a y) = y := by
  rw [historyObs]

/-- Equivalence between `History Y A 0` and `Y`. -/
def historyZeroEquiv (Y : Type u₁) (A : Type u₂) : History Y A 0 ≃ Y where
  toFun := fun | History.init y => y
  invFun y := History.init y
  left_inv := fun | History.init _ => rfl
  right_inv _ := rfl

/-- Equivalence between `History Y A (t + 1)` and `History Y A t × A × Y`. -/
def historySuccEquiv (Y : Type u₁) (A : Type u₂) (t : ℕ) :
    History Y A (t + 1) ≃ History Y A t × A × Y where
  toFun := fun | History.step h a y => (h, a, y)
  invFun p := History.step p.1 p.2.1 p.2.2
  left_inv := fun | History.step _ _ _ => rfl
  right_inv := fun | (_, _, _) => rfl

instance instMeasurableSpaceHistory (Y : Type u₁) (A : Type u₂) [MeasurableSpace Y]
    [MeasurableSpace A] : ∀ t : ℕ, MeasurableSpace (History Y A t)
  | 0 => MeasurableSpace.comap (historyZeroEquiv Y A) inferInstance
  | t + 1 =>
    let _ := instMeasurableSpaceHistory Y A t
    MeasurableSpace.comap (historySuccEquiv Y A t) inferInstance

/-- Measurable equivalence between `History Y A 0` and `Y`. -/
def historyZeroMeasurableEquiv (Y : Type u₁) (A : Type u₂) [MeasurableSpace Y]
    [MeasurableSpace A] : History Y A 0 ≃ᵐ Y where
  toEquiv := historyZeroEquiv Y A
  measurable_toFun := comap_measurable (historyZeroEquiv Y A)
  measurable_invFun := Measurable.of_comap_le (by
    change MeasurableSpace.comap (historyZeroEquiv Y A).symm
      (MeasurableSpace.comap (historyZeroEquiv Y A) ‹MeasurableSpace Y›) ≤ ‹MeasurableSpace Y›
    rw [MeasurableSpace.comap_comp]
    have hid : (historyZeroEquiv Y A) ∘ (historyZeroEquiv Y A).symm = id :=
      funext (historyZeroEquiv Y A).right_inv
    rw [hid, MeasurableSpace.comap_id])

/-- Measurable equivalence between `History Y A (t + 1)` and `History Y A t × A × Y`. -/
def historySuccMeasurableEquiv (Y : Type u₁) (A : Type u₂) [MeasurableSpace Y]
    [MeasurableSpace A] (t : ℕ) : History Y A (t + 1) ≃ᵐ History Y A t × A × Y where
  toEquiv := historySuccEquiv Y A t
  measurable_toFun := comap_measurable (historySuccEquiv Y A t)
  measurable_invFun := Measurable.of_comap_le (by
    change MeasurableSpace.comap (historySuccEquiv Y A t).symm
      (MeasurableSpace.comap (historySuccEquiv Y A t) inferInstance) ≤
      (inferInstance : MeasurableSpace (History Y A t × A × Y))
    rw [MeasurableSpace.comap_comp]
    have hid : (historySuccEquiv Y A t) ∘ (historySuccEquiv Y A t).symm = id :=
      funext (historySuccEquiv Y A t).right_inv
    rw [hid, MeasurableSpace.comap_id])

/-- Measurability of `History.init`. -/
theorem measurable_historyInit {Y : Type u₁} {A : Type u₂} [MeasurableSpace Y] [MeasurableSpace A] :
    Measurable (History.init (Y := Y) (A := A)) :=
  (historyZeroMeasurableEquiv Y A).symm.measurable

/-- Measurability of `History.step` in `(h, a, y)`. -/
theorem measurable_historyStep {Y : Type u₁} {A : Type u₂} [MeasurableSpace Y] [MeasurableSpace A]
    (t : ℕ) :
    Measurable (fun p : History Y A t × A × Y ↦ History.step p.1 p.2.1 p.2.2) :=
  (historySuccMeasurableEquiv Y A t).symm.measurable

/-- Measurability of `historyObs` at every time step. -/
theorem measurable_historyObs {Y : Type u₁} {A : Type u₂} [MeasurableSpace Y] [MeasurableSpace A] :
    ∀ {t : ℕ}, Measurable (historyObs (Y := Y) (A := A) (t := t))
  | 0 => by
    convert (historyZeroMeasurableEquiv Y A).measurable using 1
    ext h; cases h; rfl
  | t + 1 => by
    convert measurable_snd.comp (measurable_snd.comp (historySuccMeasurableEquiv Y A t).measurable)
      using 1
    ext h; cases h; rfl

/-- Left-associated decomposition `History Y A (t + 1) → (History Y A t × A) × Y` for kernel
disintegration. -/
def historySuccProj (Y : Type u₁) (A : Type u₂) (t : ℕ) (h : History Y A (t + 1)) :
    (History Y A t × A) × Y :=
  let p := historySuccEquiv Y A t h
  ((p.1, p.2.1), p.2.2)

@[simp]
theorem historySuccProj_step {Y : Type u₁} {A : Type u₂} (t : ℕ) (h : History Y A t) (a : A)
    (y : Y) :
    historySuccProj Y A t (History.step h a y) = ((h, a), y) := by
  simp [historySuccProj, historySuccEquiv]

theorem measurable_historySuccProj (Y : Type u₁) (A : Type u₂) [MeasurableSpace Y]
    [MeasurableSpace A] (t : ℕ) :
    Measurable (historySuccProj Y A t) :=
  ((historySuccMeasurableEquiv Y A t).measurable.fst.prodMk
    (historySuccMeasurableEquiv Y A t).measurable.snd.fst).prodMk
    (historySuccMeasurableEquiv Y A t).measurable.snd.snd

/-- A deterministic history-dependent policy `μ = (μ_0, μ_1, ...)` for a POMDP. -/
abbrev HistoryPolicy (Y : Type u₁) (A : Type u₂) : Type (max u₁ u₂) :=
  (t : ℕ) → History Y A t → A

/-- Measurability of a deterministic history-dependent policy at every time step. -/
abbrev MeasurableHistoryPolicy {Y : Type u₁} {A : Type u₂} [MeasurableSpace Y] [MeasurableSpace A]
    (μ : HistoryPolicy Y A) : Prop :=
  ∀ t : ℕ, Measurable (μ t)

/-- A deterministic Markov policy `π = (π_0, π_1, ...)` for an MDP. -/
abbrev MarkovPolicy (S : Type u₁) (A : Type u₂) : Type (max u₁ u₂) :=
  ℕ → S → A

/-- Measurability of a deterministic Markov policy at every time step. -/
abbrev MeasurableMarkovPolicy {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    (π : MarkovPolicy S A) : Prop :=
  ∀ t : ℕ, Measurable (π t)

/-! ### 2. Finite-horizon MDPs, measurable selection (Definition 1), and dynamic programming -/

/-- A finite-horizon discrete-time Markov decision process `⟨S, A, {P_t}, {c_t}, T⟩` with
jointly measurable, uniformly bounded per-step costs. -/
structure MDPModel (S : Type u₁) (A : Type u₂) [MeasurableSpace S] [MeasurableSpace A] where
  /-- Time horizon `T : ℕ` (steps `0, ..., T - 1`). -/
  horizon : ℕ
  /-- Controlled state transition Markov kernels `P_t : S × A → Δ(S)`. -/
  kernel : ℕ → Kernel (S × A) S
  /-- Each transition kernel is a Markov kernel. -/
  isMarkovKernel : ∀ t : ℕ, IsMarkovKernel (kernel t)
  /-- Per-step cost functions `c_t : S × A → ℝ`. -/
  cost : ℕ → S → A → ℝ
  /-- Joint measurability of `c_t` in `(s, a)`. -/
  costMeasurable : ∀ t : ℕ, Measurable (fun p : S × A ↦ cost t p.1 p.2)
  /-- Uniform upper bound `c_max ≥ 0` on `|c_t(s, a)|`. -/
  costBound : ℝ
  /-- Non-negativity of `costBound`. -/
  costBound_nonneg : 0 ≤ costBound
  /-- Uniform boundedness `|c_t(s, a)| ≤ c_max` for `t < T`. -/
  cost_abs_le : ∀ t < horizon, ∀ s a, |cost t s a| ≤ costBound

instance instIsMarkovKernelMDPModel {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] (M : MDPModel S A) (t : ℕ) : IsMarkovKernel (M.kernel t) :=
  M.isMarkovKernel t

/-- Auxiliary backward recursion for MDP value functions with `k` steps remaining. -/
def mdpValueAux {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDPModel S A) (π : MarkovPolicy S A) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s =>
    let t := M.horizon - (k + 1)
    M.cost t s (π t s) + ∫ s', mdpValueAux M π k s' ∂M.kernel t (s, π t s)

/-- Value function `V^{M, π}_t(s)` of a Markov policy `π` at time `t` (with `V^{M, π}_T ≡ 0`). -/
def mdpPolicyValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDPModel S A) (π : MarkovPolicy S A) (t : ℕ) (s : S) : ℝ :=
  mdpValueAux M π (M.horizon - t) s

/-- Terminal boundary condition `V^{M, π}_T(s) = 0`. -/
@[simp]
theorem mdpPolicyValue_horizon {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDPModel S A) (π : MarkovPolicy S A) (s : S) :
    mdpPolicyValue M π M.horizon s = 0 := by
  rw [mdpPolicyValue, Nat.sub_self M.horizon, mdpValueAux]

/-- One-step Bellman policy-evaluation equation for `t < M.horizon`. -/
theorem mdpPolicyValue_eq {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDPModel S A) (π : MarkovPolicy S A) {t : ℕ} (ht : t < M.horizon) (s : S) :
    mdpPolicyValue M π t s =
      M.cost t s (π t s) + ∫ s', mdpPolicyValue M π (t + 1) s' ∂M.kernel t (s, π t s) := by
  have hk : M.horizon - t = (M.horizon - (t + 1)) + 1 := by omega
  have ht' : M.horizon - ((M.horizon - (t + 1)) + 1) = t := by omega
  simp only [mdpPolicyValue, hk, mdpValueAux, ht']

/-- Measurability and uniform bound of `mdpValueAux M π k` for measurable Markov policies. -/
theorem measurable_and_bound_mdpValueAux {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] (M : MDPModel S A) {π : MarkovPolicy S A} (hπ : MeasurableMarkovPolicy π) :
    ∀ k : ℕ, k ≤ M.horizon →
      Measurable (mdpValueAux M π k) ∧
        ∀ s : S, |mdpValueAux M π k s| ≤ (k : ℝ) * M.costBound
  | 0, _ => ⟨measurable_const, fun _ ↦ by simp [mdpValueAux]⟩
  | k + 1, hk => by
    obtain ⟨hV_meas, hV_bdd⟩ := measurable_and_bound_mdpValueAux M hπ k (Nat.le_of_succ_le hk)
    set t := M.horizon - (k + 1)
    have ht : t < M.horizon := by omega
    have hact : Measurable (fun s : S ↦ (s, π t s)) := measurable_id.prodMk (hπ t)
    have hcost_meas : Measurable (fun s : S ↦ M.cost t s (π t s)) :=
      (M.costMeasurable t).comp hact
    have hV_kern : StronglyMeasurable (Function.uncurry fun (_ : S × A) (s' : S) ↦
        mdpValueAux M π k s') :=
      (hV_meas.comp measurable_snd).stronglyMeasurable
    have hint_meas : Measurable (fun s : S ↦ ∫ s', mdpValueAux M π k s' ∂M.kernel t (s, π t s)) :=
      hV_kern.integral_kernel_prod_right.measurable.comp hact
    refine ⟨hcost_meas.add hint_meas, fun s ↦ ?_⟩
    have hint_int : Integrable (mdpValueAux M π k) (M.kernel t (s, π t s)) :=
      Integrable.of_bound hV_meas.aestronglyMeasurable ((k : ℝ) * M.costBound)
        (.of_forall fun s' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd s')
    have hint_abs : |∫ s', mdpValueAux M π k s' ∂M.kernel t (s, π t s)| ≤
        (k : ℝ) * M.costBound := by
      calc |∫ s', mdpValueAux M π k s' ∂M.kernel t (s, π t s)|
          ≤ ∫ s', |mdpValueAux M π k s'| ∂M.kernel t (s, π t s) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : S, (k : ℝ) * M.costBound ∂M.kernel t (s, π t s) :=
            integral_mono hint_int.abs (integrable_const _) fun s' ↦ hV_bdd s'
        _ = (k : ℝ) * M.costBound := by simp
    calc |mdpValueAux M π (k + 1) s|
        ≤ |M.cost t s (π t s)| + |∫ s', mdpValueAux M π k s' ∂M.kernel t (s, π t s)| :=
          abs_add_le _ _
      _ ≤ M.costBound + (k : ℝ) * M.costBound :=
          add_le_add (M.cost_abs_le t ht s (π t s)) hint_abs
      _ = ((k + 1 : ℕ) : ℝ) * M.costBound := by push_cast; ring

/-- Measurability of `mdpPolicyValue M π t` for any measurable Markov policy `π`. -/
theorem measurable_mdpPolicyValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] (M : MDPModel S A) {π : MarkovPolicy S A} (hπ : MeasurableMarkovPolicy π)
    (t : ℕ) :
    Measurable (mdpPolicyValue M π t) :=
  (measurable_and_bound_mdpValueAux M hπ (M.horizon - t) (Nat.sub_le _ _)).1

/-- Uniform bound `|V^{M, π}_t(s)| ≤ (T - t) * c_max`. -/
theorem abs_mdpPolicyValue_le {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDPModel S A) {π : MarkovPolicy S A} (hπ : MeasurableMarkovPolicy π) (t : ℕ) (s : S) :
    |mdpPolicyValue M π t s| ≤ ((M.horizon - t : ℕ) : ℝ) * M.costBound :=
  (measurable_and_bound_mdpValueAux M hπ (M.horizon - t) (Nat.sub_le _ _)).2 s

/-- **Definition 1 (Measurable selection, Section 2.1).**
An MDP `M` satisfies measurable selection if for every bounded measurable value function
`V : S → ℝ` and every stage `t < M.horizon`, there exists a measurable selector `π : S → A`
attaining the pointwise Bellman infimum with measurable Bellman backup `V_+`. -/
abbrev SatisfiesMeasurableSelection {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] (M : MDPModel S A) : Prop :=
  ∀ (t : ℕ), t < M.horizon → ∀ (V : S → ℝ), Measurable V → (∃ B : ℝ, ∀ s, |V s| ≤ B) →
    ∃ (π : S → A), Measurable π ∧
      let Vplus : S → ℝ := fun s ↦ M.cost t s (π s) + ∫ s', V s' ∂M.kernel t (s, π s)
      Measurable Vplus ∧
      ∀ s : S, IsGLB (Set.range fun a ↦ M.cost t s a + ∫ s', V s' ∂M.kernel t (s, a)) (Vplus s)

private def optimalStepAux {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M) :
    (k : ℕ) → { p : (S → ℝ) × (S → A) //
      (k ≤ M.horizon → Measurable p.1 ∧ Measurable p.2 ∧
        ∀ s : S, |p.1 s| ≤ (k : ℝ) * M.costBound) }
  | 0 => ⟨(fun _ ↦ 0, fun _ ↦ Classical.arbitrary A),
      fun _ ↦ ⟨measurable_const, measurable_const, fun _ ↦ by simp⟩⟩
  | k + 1 =>
    if hk : k + 1 ≤ M.horizon then
      let prev := optimalStepAux M hSel k
      let hprev := prev.2 (Nat.le_of_succ_le hk)
      let t := M.horizon - (k + 1)
      have ht : t < M.horizon := by omega
      have hex : ∃ (π : S → A), Measurable π ∧
          let Vplus : S → ℝ :=
            fun s ↦ M.cost t s (π s) + ∫ s', prev.1.1 s' ∂M.kernel t (s, π s)
          Measurable Vplus ∧
          ∀ s : S, IsGLB (Set.range fun a ↦
            M.cost t s a + ∫ s', prev.1.1 s' ∂M.kernel t (s, a)) (Vplus s) :=
        hSel t ht prev.1.1 hprev.1 ⟨(k : ℝ) * M.costBound, hprev.2.2⟩
      let π := Classical.choose hex
      have hπ := Classical.choose_spec hex
      let Vplus : S → ℝ :=
        fun s ↦ M.cost t s (π s) + ∫ s', prev.1.1 s' ∂M.kernel t (s, π s)
      ⟨(Vplus, π), fun _ ↦ by
        refine ⟨hπ.2.1, hπ.1, fun s ↦ ?_⟩
        have hint_int : Integrable prev.1.1 (M.kernel t (s, π s)) :=
          Integrable.of_bound hprev.1.aestronglyMeasurable ((k : ℝ) * M.costBound)
            (.of_forall fun s' ↦ by rw [Real.norm_eq_abs]; exact hprev.2.2 s')
        have hint_abs : |∫ s', prev.1.1 s' ∂M.kernel t (s, π s)| ≤ (k : ℝ) * M.costBound := by
          calc |∫ s', prev.1.1 s' ∂M.kernel t (s, π s)|
              ≤ ∫ s', |prev.1.1 s'| ∂M.kernel t (s, π s) := abs_integral_le_integral_abs
            _ ≤ ∫ _ : S, (k : ℝ) * M.costBound ∂M.kernel t (s, π s) :=
                integral_mono hint_int.abs (integrable_const _) fun s' ↦ hprev.2.2 s'
            _ = (k : ℝ) * M.costBound := by simp
        calc |Vplus s|
            ≤ |M.cost t s (π s)| + |∫ s', prev.1.1 s' ∂M.kernel t (s, π s)| := abs_add_le _ _
          _ ≤ M.costBound + (k : ℝ) * M.costBound :=
              add_le_add (M.cost_abs_le t ht s (π s)) hint_abs
          _ = ((k + 1 : ℕ) : ℝ) * M.costBound := by push_cast; ring⟩
    else
      ⟨(fun _ ↦ 0, fun _ ↦ Classical.arbitrary A), fun hbad ↦ (hk hbad).elim⟩

private theorem optimalStepAux_zero {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M) :
    (optimalStepAux M hSel 0).1 = (fun _ ↦ 0, fun _ ↦ Classical.arbitrary A) :=
  rfl

private theorem optimalStepAux_succ_of_le {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    {k : ℕ} (hk : k + 1 ≤ M.horizon) :
    let prev := (optimalStepAux M hSel k).1.1
    let π := (optimalStepAux M hSel (k + 1)).1.2
    let t := M.horizon - (k + 1)
    (optimalStepAux M hSel (k + 1)).1.1 =
      (fun s ↦ M.cost t s (π s) + ∫ s', prev s' ∂M.kernel t (s, π s)) ∧
    ∀ s : S, IsGLB (Set.range fun a ↦ M.cost t s a + ∫ s', prev s' ∂M.kernel t (s, a))
      ((optimalStepAux M hSel (k + 1)).1.1 s) := by
  dsimp only [optimalStepAux]
  split_ifs
  refine ⟨rfl, fun s ↦ ?_⟩
  exact (Classical.choose_spec
    (hSel (M.horizon - (k + 1)) (by omega) (optimalStepAux M hSel k).1.1
      ((optimalStepAux M hSel k).2 (Nat.le_of_succ_le hk)).1
      ⟨(k : ℝ) * M.costBound, ((optimalStepAux M hSel k).2 (Nat.le_of_succ_le hk)).2.2⟩)).2.2 s

/-- Optimal MDP value function `V^M_t : S → ℝ` constructed via backward dynamic programming
under measurable selection (`V^M_T ≡ 0`). -/
def mdpOptimalValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M) (t : ℕ) (s : S) : ℝ :=
  (optimalStepAux M hSel (M.horizon - t)).1.1 s

/-- Optimal measurable Markov policy `π^M_t : S → A` constructed via backward dynamic
programming under measurable selection. -/
def mdpOptimalPolicy {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M) (t : ℕ) (s : S) : A :=
  (optimalStepAux M hSel (M.horizon - t)).1.2 s

@[simp]
theorem mdpOptimalValue_horizon {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    (s : S) :
    mdpOptimalValue M hSel M.horizon s = 0 := by
  rw [mdpOptimalValue, Nat.sub_self M.horizon, optimalStepAux_zero]

theorem measurable_mdpOptimalValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    (t : ℕ) :
    Measurable (mdpOptimalValue M hSel t) :=
  ((optimalStepAux M hSel (M.horizon - t)).2 (Nat.sub_le _ _)).1

theorem measurable_mdpOptimalPolicy {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M) :
    MeasurableMarkovPolicy (mdpOptimalPolicy M hSel) := fun t ↦
  ((optimalStepAux M hSel (M.horizon - t)).2 (Nat.sub_le _ _)).2.1

theorem abs_mdpOptimalValue_le {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M) (t : ℕ) (s : S) :
    |mdpOptimalValue M hSel t s| ≤ ((M.horizon - t : ℕ) : ℝ) * M.costBound :=
  ((optimalStepAux M hSel (M.horizon - t)).2 (Nat.sub_le _ _)).2.2 s

/-- Bellman optimality attainment equation for `V^M_t` and `π^M_t` at `t < M.horizon`. -/
theorem mdpOptimalValue_eq_bellman {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    {t : ℕ} (ht : t < M.horizon) (s : S) :
    mdpOptimalValue M hSel t s =
      M.cost t s (mdpOptimalPolicy M hSel t s) +
        ∫ s', mdpOptimalValue M hSel (t + 1) s' ∂M.kernel t (s, mdpOptimalPolicy M hSel t s) := by
  have hk : M.horizon - t = (M.horizon - (t + 1)) + 1 := by omega
  have hle : (M.horizon - (t + 1)) + 1 ≤ M.horizon := by omega
  have ht' : M.horizon - ((M.horizon - (t + 1)) + 1) = t := by omega
  have hstep := (optimalStepAux_succ_of_le M hSel hle).1
  rw [ht'] at hstep
  rw [mdpOptimalValue, mdpOptimalPolicy, hk]
  exact congrFun hstep s

/-- Bellman optimality inequality `V^M_t(s) ≤ c_t(s, a) + ∫ V^M_{t+1}(s') P_t(ds' | s, a)`. -/
theorem mdpOptimalValue_le_bellman {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    {t : ℕ} (ht : t < M.horizon) (s : S) (a : A) :
    mdpOptimalValue M hSel t s ≤
      M.cost t s a + ∫ s', mdpOptimalValue M hSel (t + 1) s' ∂M.kernel t (s, a) := by
  have hk : M.horizon - t = (M.horizon - (t + 1)) + 1 := by omega
  have hle : (M.horizon - (t + 1)) + 1 ≤ M.horizon := by omega
  have ht' : M.horizon - ((M.horizon - (t + 1)) + 1) = t := by omega
  have hglb := (optimalStepAux_succ_of_le M hSel hle).2 s
  rw [ht'] at hglb
  have hmem : M.cost t s a + ∫ s', mdpOptimalValue M hSel (t + 1) s' ∂M.kernel t (s, a) ∈
      Set.range (fun a' ↦ M.cost t s a' +
        ∫ s', (optimalStepAux M hSel (M.horizon - (t + 1))).1.1 s' ∂M.kernel t (s, a')) :=
    ⟨a, rfl⟩
  have hle_glb := hglb.1 hmem
  rw [mdpOptimalValue, hk]
  exact hle_glb

/-- `mdpOptimalPolicy` attains `mdpOptimalValue` (`V^{M, π^M}_t = V^M_t`). -/
theorem mdpPolicyValue_mdpOptimalPolicy {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M) :
    ∀ (k : ℕ) (t : ℕ), M.horizon - t = k → ∀ s : S,
      mdpPolicyValue M (mdpOptimalPolicy M hSel) t s = mdpOptimalValue M hSel t s
  | 0, t, hkt, s => by
    rw [mdpPolicyValue, mdpOptimalValue, hkt, mdpValueAux, optimalStepAux_zero]
  | k + 1, t, hkt, s => by
    have ht : t < M.horizon := by omega
    have hkt1 : M.horizon - (t + 1) = k := by omega
    rw [mdpPolicyValue_eq M (mdpOptimalPolicy M hSel) ht s,
      mdpOptimalValue_eq_bellman M hSel ht s]
    congr 1
    refine integral_congr_ae (.of_forall fun s' ↦ ?_)
    exact mdpPolicyValue_mdpOptimalPolicy M hSel k (t + 1) hkt1 s'

/-- Optimality of `V^M_t` over all measurable Markov policies (`V^M_t ≤ V^{M, π}_t`). -/
theorem mdpOptimalValue_le_mdpPolicyValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    {π : MarkovPolicy S A} (hπ : MeasurableMarkovPolicy π) :
    ∀ (k : ℕ) (t : ℕ), M.horizon - t = k → ∀ s : S,
      mdpOptimalValue M hSel t s ≤ mdpPolicyValue M π t s
  | 0, t, hkt, s => by
    rw [mdpPolicyValue, mdpOptimalValue, hkt, mdpValueAux, optimalStepAux_zero]
  | k + 1, t, hkt, s => by
    have ht : t < M.horizon := by omega
    have hkt1 : M.horizon - (t + 1) = k := by omega
    have hbell := mdpOptimalValue_le_bellman M hSel ht s (π t s)
    rw [mdpPolicyValue_eq M π ht s]
    have hmeas_opt := measurable_mdpOptimalValue M hSel (t + 1)
    have hmeas_pi := measurable_mdpPolicyValue M hπ (t + 1)
    have hint_opt : Integrable (mdpOptimalValue M hSel (t + 1)) (M.kernel t (s, π t s)) :=
      Integrable.of_bound hmeas_opt.aestronglyMeasurable
        (((M.horizon - (t + 1) : ℕ) : ℝ) * M.costBound)
        (.of_forall fun s' ↦ by
          rw [Real.norm_eq_abs]; exact abs_mdpOptimalValue_le M hSel (t + 1) s')
    have hint_pi : Integrable (mdpPolicyValue M π (t + 1)) (M.kernel t (s, π t s)) :=
      Integrable.of_bound hmeas_pi.aestronglyMeasurable
        (((M.horizon - (t + 1) : ℕ) : ℝ) * M.costBound)
        (.of_forall fun s' ↦ by
          rw [Real.norm_eq_abs]; exact abs_mdpPolicyValue_le M hπ (t + 1) s')
    have hint_le := integral_mono hint_opt hint_pi fun s' ↦
      mdpOptimalValue_le_mdpPolicyValue M hSel hπ k (t + 1) hkt1 s'
    linarith

/-- Optimal MDP value function `V^M_t(s) = inf_π V^{M, π}_t(s)` taken over all measurable Markov
policies `π`, without assuming measurable selection. -/
def mdpInfOptimalValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    (M : MDPModel S A) (t : ℕ) (s : S) : ℝ :=
  sInf { v : ℝ | ∃ (π : MarkovPolicy S A) (_ : MeasurableMarkovPolicy π),
    mdpPolicyValue M π t s = v }

/-- Any measurable Markov policy `π` upper-bounds `mdpInfOptimalValue M t s`. -/
theorem mdpInfOptimalValue_le_mdpPolicyValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] (M : MDPModel S A) {π : MarkovPolicy S A} (hπ : MeasurableMarkovPolicy π)
    (t : ℕ) (s : S) :
    mdpInfOptimalValue M t s ≤ mdpPolicyValue M π t s := by
  refine csInf_le ⟨-((M.horizon - t : ℕ) : ℝ) * M.costBound, ?_⟩ ⟨π, hπ, rfl⟩
  rintro _ ⟨π', hπ', rfl⟩
  have hbdd := abs_mdpPolicyValue_le M hπ' t s
  linarith [(abs_le.1 hbdd).1]

/-- Lower bound characterization of `mdpInfOptimalValue M t s` from uniform lower bounds over
measurable Markov policies. -/
theorem le_mdpInfOptimalValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : MDPModel S A) (t : ℕ) (s : S)
    {L : ℝ} (hL : ∀ (π : MarkovPolicy S A) (_ : MeasurableMarkovPolicy π),
      L ≤ mdpPolicyValue M π t s) :
    L ≤ mdpInfOptimalValue M t s := by
  refine le_csInf ⟨mdpPolicyValue M (fun _ _ ↦ Classical.arbitrary A) t s,
    ⟨fun _ _ ↦ Classical.arbitrary A, fun _ ↦ measurable_const, rfl⟩⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact hL π hπ

/-- When `M` satisfies measurable selection, `mdpInfOptimalValue` equals `mdpOptimalValue`. -/
theorem mdpInfOptimalValue_eq_mdpOptimalValue {S : Type u₁} {A : Type u₂} [MeasurableSpace S]
    [MeasurableSpace A] [Nonempty A] (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    (t : ℕ) (s : S) :
    mdpInfOptimalValue M t s = mdpOptimalValue M hSel t s := by
  apply le_antisymm
  · rw [← mdpPolicyValue_mdpOptimalPolicy M hSel (M.horizon - t) t rfl s]
    exact mdpInfOptimalValue_le_mdpPolicyValue M (measurable_mdpOptimalPolicy M hSel) t s
  · exact le_mdpInfOptimalValue M t s fun π hπ ↦
      mdpOptimalValue_le_mdpPolicyValue M hSel hπ (M.horizon - t) t rfl s

/-! ### 3. Finite-horizon POMDPs and policy-independent beliefs (Section 2 & Section 4.1) -/

/-- A finite-horizon discrete-time POMDP `P = ⟨S, Y, A, ξ, {P_t}, {c_t}, T⟩` with initial
state-observation distribution `ξ ∈ Δ(S × Y)`, joint transition-observation Markov kernels
`P_t : S × A → Δ(S × Y)`, and uniformly bounded jointly measurable costs `c_t`. -/
structure POMDPModel (S : Type u₁) (Y : Type u₂) (A : Type u₃) [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace A] where
  /-- Time horizon `T : ℕ`. -/
  horizon : ℕ
  /-- Initial joint distribution `ξ ∈ Δ(S × Y)` of `(S_0, Y_0)`. -/
  initDist : Measure (S × Y)
  /-- `ξ` is a probability measure. -/
  isProbInit : IsProbabilityMeasure initDist
  /-- Controlled joint state-observation transition Markov kernels `P_t : S × A → Δ(S × Y)`. -/
  kernel : ℕ → Kernel (S × A) (S × Y)
  /-- Each transition kernel is a Markov kernel. -/
  isMarkovKernel : ∀ t : ℕ, IsMarkovKernel (kernel t)
  /-- Per-step cost functions `c_t : S × A → ℝ`. -/
  cost : ℕ → S → A → ℝ
  /-- Joint measurability of `c_t`. -/
  costMeasurable : ∀ t : ℕ, Measurable (fun p : S × A ↦ cost t p.1 p.2)
  /-- Uniform upper bound `c_max ≥ 0` on `|c_t(s, a)|`. -/
  costBound : ℝ
  /-- Non-negativity of `costBound`. -/
  costBound_nonneg : 0 ≤ costBound
  /-- Uniform boundedness `|c_t(s, a)| ≤ c_max` for `t < T`. -/
  cost_abs_le : ∀ t < horizon, ∀ s a, |cost t s a| ≤ costBound

instance instIsProbabilityMeasureInitDist {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) :
    IsProbabilityMeasure P.initDist :=
  P.isProbInit

instance instIsMarkovKernelPOMDP {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) (t : ℕ) :
    IsMarkovKernel (P.kernel t) :=
  P.isMarkovKernel t

/-- State marginal transition kernel `P_{S, t}(· | s, a) = (P_t(· | s, a)).fst`. -/
def stateKernel {S : Type u₁} {Y : Type u₂} {A : Type u₃} [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) (t : ℕ) : Kernel (S × A) S :=
  (P.kernel t).fst

/-- Observation marginal transition kernel `P_{Y, t}(· | s, a) = (P_t(· | s, a)).snd`. -/
def obsKernel {S : Type u₁} {Y : Type u₂} {A : Type u₃} [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) (t : ℕ) : Kernel (S × A) Y :=
  (P.kernel t).snd

theorem stateKernel_apply {S : Type u₁} {Y : Type u₂} {A : Type u₃} [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) (t : ℕ) (s : S) (a : A) :
    stateKernel P t (s, a) = (P.kernel t (s, a)).fst := by
  rw [stateKernel, Kernel.fst_apply (P.kernel t)]
  rfl

/-- The underlying full-state MDP `M = ⟨S, A, {P_{S,t}}, {c_t}, T⟩` associated with `P`. -/
@[expose] def POMDPModel.toMDP {S : Type u₁} {Y : Type u₂} {A : Type u₃} [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) : MDPModel S A where
  horizon := P.horizon
  kernel := stateKernel P
  isMarkovKernel := fun t ↦ by dsimp [stateKernel]; infer_instance
  cost := P.cost
  costMeasurable := P.costMeasurable
  costBound := P.costBound
  costBound_nonneg := P.costBound_nonneg
  cost_abs_le := P.cost_abs_le

@[simp]
theorem POMDPModel.toMDP_horizon {S : Type u₁} {Y : Type u₂} {A : Type u₃} [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) :
    P.toMDP.horizon = P.horizon := rfl

@[simp]
theorem POMDPModel.toMDP_kernel {S : Type u₁} {Y : Type u₂} {A : Type u₃} [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) :
    P.toMDP.kernel = stateKernel P := rfl

@[simp]
theorem POMDPModel.toMDP_cost {S : Type u₁} {Y : Type u₂} {A : Type u₃} [MeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSpace A] (P : POMDPModel S Y A) :
    P.toMDP.cost = P.cost := rfl

section Beliefs

variable {S : Type u₁} {Y : Type u₂} {A : Type u₃}
  [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]

private def beliefStateAux (P : POMDPModel S Y A) :
    (t : ℕ) → { κ : Kernel (History Y A t) S // IsMarkovKernel κ }
  | 0 => ⟨Kernel.comap (P.initDist.map Prod.swap).condKernel (historyObs (Y := Y) (A := A))
      measurable_historyObs, inferInstance⟩
  | t + 1 =>
    let prev := beliefStateAux P t
    have _ : IsMarkovKernel prev.1 := prev.2
    let pred : Kernel (History Y A t × A) (S × Y) :=
      P.kernel t ∘ₖ (prev.1 ∥ₖ Kernel.id)
    ⟨Kernel.comap (Kernel.condKernel (Kernel.swapRight pred))
      (historySuccProj Y A t) (measurable_historySuccProj Y A t),
      inferInstance⟩

/-- **Policy-independent belief state kernel `b_{t|t}(· | h_t) : Kernel (History Y A t) S`**
(Section 4.1). Constructed recursively by Bayes disintegration of `ξ` at `t = 0` and of
`b_{t+1|t}(· | h_t, a_t)` at `t + 1`, with zero dependence on any control policy `μ`. -/
def beliefState (P : POMDPModel S Y A) (t : ℕ) : Kernel (History Y A t) S :=
  (beliefStateAux P t).1

instance instIsMarkovKernelBeliefState (P : POMDPModel S Y A) (t : ℕ) :
    IsMarkovKernel (beliefState P t) :=
  (beliefStateAux P t).2

omit [Nonempty Y] in
private theorem beliefState_zero (P : POMDPModel S Y A) :
    beliefState P 0 = Kernel.comap (P.initDist.map Prod.swap).condKernel
      (historyObs (Y := Y) (A := A)) measurable_historyObs :=
  rfl

omit [Nonempty Y] in
private theorem beliefState_succ (P : POMDPModel S Y A) (t : ℕ) :
    beliefState P (t + 1) =
      Kernel.comap (Kernel.condKernel (Kernel.swapRight
        (P.kernel t ∘ₖ (beliefState P t ∥ₖ Kernel.id))))
        (historySuccProj Y A t) (measurable_historySuccProj Y A t) :=
  rfl

/-- **One-step predictive belief kernel `b_{t+1|t}(·, · | h_t, a_t)`** on `S × Y` (eq. 751):
`b_{t+1|t}(M_S × M_Y | h_t, a_t) = ∫ P_t(M_S × M_Y | s_t, a_t) b_{t|t}(ds_t | h_t)`. -/
def predBelief (P : POMDPModel S Y A) (t : ℕ) : Kernel (History Y A t × A) (S × Y) :=
  P.kernel t ∘ₖ (beliefState P t ∥ₖ Kernel.id)

/-- Observation marginal `b_{t+1|t}^Y(· | h_t, a_t)` of `b_{t+1|t}`. -/
@[expose] def predObsBelief (P : POMDPModel S Y A) (t : ℕ) : Kernel (History Y A t × A) Y :=
  (predBelief P t).snd

/-- State marginal `b_{t+1|t}^S(· | h_t, a_t)` of `b_{t+1|t}`. -/
@[expose] def predStateBelief (P : POMDPModel S Y A) (t : ℕ) : Kernel (History Y A t × A) S :=
  (predBelief P t).fst

omit [Nonempty Y] in
@[simp]
theorem predObsBelief_apply (P : POMDPModel S Y A) (t : ℕ) (h : History Y A t) (a : A) :
    predObsBelief P t (h, a) = (predBelief P t (h, a)).snd := by
  rw [predObsBelief, Kernel.snd_apply (predBelief P t)]
  rfl

omit [Nonempty Y] in
@[simp]
theorem predStateBelief_apply_fst (P : POMDPModel S Y A) (t : ℕ) (h : History Y A t) (a : A) :
    predStateBelief P t (h, a) = (predBelief P t (h, a)).fst := by
  rw [predStateBelief, Kernel.fst_apply (predBelief P t)]
  rfl

instance instIsMarkovKernelPredBelief (P : POMDPModel S Y A) (t : ℕ) :
    IsMarkovKernel (predBelief P t) := by
  dsimp [predBelief]; infer_instance

instance instIsMarkovKernelPredObsBelief (P : POMDPModel S Y A) (t : ℕ) :
    IsMarkovKernel (predObsBelief P t) := by
  dsimp [predObsBelief]; infer_instance

instance instIsMarkovKernelPredStateBelief (P : POMDPModel S Y A) (t : ℕ) :
    IsMarkovKernel (predStateBelief P t) := by
  dsimp [predStateBelief]; infer_instance

omit [Nonempty Y] in
/-- Evaluation formula for `predBelief P t (h, a)` as a kernel mixture against `b_{t|t}(· | h)`. -/
theorem predBelief_apply (P : POMDPModel S Y A) (t : ℕ) (h : History Y A t) (a : A) :
    predBelief P t (h, a) =
      (Kernel.comap (P.kernel t) (fun s : S ↦ (s, a)) (measurable_id.prodMk measurable_const)) ∘ₘ
        beliefState P t h := by
  ext U hU
  rw [predBelief, Kernel.comp_apply' _ _ _ hU,
    Measure.bind_apply hU (Kernel.aemeasurable _),
    Kernel.parallelComp_apply, Kernel.id_apply,
    MeasureTheory.lintegral_prod _ (Kernel.measurable_coe _ hU).aemeasurable]
  refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  have hm : Measurable (fun y : A ↦ P.kernel t (s, y) U) :=
    (Kernel.measurable_coe (P.kernel t) hU).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_dirac' a hm, Kernel.comap_apply]

omit [Nonempty Y] in
/-- State marginal of `predBelief P t (h, a)` equals the state-kernel mixture against
`b_{t|t}(· | h)`. -/
theorem predStateBelief_apply (P : POMDPModel S Y A) (t : ℕ) (h : History Y A t) (a : A) :
    predStateBelief P t (h, a) =
      (Kernel.comap (stateKernel P t) (fun s : S ↦ (s, a))
        (measurable_id.prodMk measurable_const)) ∘ₘ beliefState P t h := by
  ext M hM
  rw [predStateBelief, Kernel.fst_apply' _ _ hM, predBelief_apply]
  change (Kernel.comap (P.kernel t) (fun s : S ↦ (s, a))
      (measurable_id.prodMk measurable_const) ∘ₘ beliefState P t h) (Prod.fst ⁻¹' M) = _
  rw [Measure.bind_apply (measurable_fst hM) (Kernel.aemeasurable _),
    Measure.bind_apply hM (Kernel.aemeasurable _)]
  refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [Kernel.comap_apply, Kernel.comap_apply, stateKernel, Kernel.fst_apply' _ _ hM]
  rfl

omit [Nonempty Y] in
/-- Bayes disintegration of `predBelief P t (h, a)` into `predObsBelief P t (h, a)` and
`beliefState P (t + 1) (History.step h a y')` in `ℝ≥0∞`. -/
theorem lintegral_predBelief_eq (P : POMDPModel S Y A) (t : ℕ) (h : History Y A t) (a : A)
    {g : S × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂predBelief P t (h, a) =
      ∫⁻ y', ∫⁻ s', g (s', y') ∂beliefState P (t + 1) (History.step h a y')
        ∂predObsBelief P t (h, a) := by
  let κ := Kernel.swapRight (predBelief P t)
  have hdis : Kernel.fst κ ⊗ₖ Kernel.condKernel κ = κ := Kernel.disintegrate κ (Kernel.condKernel κ)
  have hfst : Kernel.fst κ = predObsBelief P t := Kernel.fst_swapRight (predBelief P t)
  have hswap : ∫⁻ p, g p ∂predBelief P t (h, a) = ∫⁻ q, (g ∘ Prod.swap) q ∂κ (h, a) := by
    symm
    rw [Kernel.swapRight_apply,
      lintegral_map (f := g ∘ Prod.swap) (hg.comp measurable_swap) measurable_swap]
    rfl
  rw [hswap, ← hdis, hfst,
    Kernel.lintegral_compProd (predObsBelief P t) (Kernel.condKernel κ) (h, a)
      (hg.comp measurable_swap)]
  refine lintegral_congr_ae (.of_forall fun y' ↦ ?_)
  dsimp only [Function.comp_apply, Prod.swap]
  have hb : beliefState P (t + 1) (History.step h a y') = Kernel.condKernel κ ((h, a), y') := by
    rw [beliefState_succ, Kernel.comap_apply]
    rfl
  rw [hb]

omit [Nonempty Y] in
/-- Real-valued Bayes disintegration of `predBelief P t (h, a)` for bounded measurable `g`. -/
theorem integral_predBelief_eq (P : POMDPModel S Y A) (t : ℕ) (h : History Y A t) (a : A)
    {g : S × Y → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ p, |g p| ≤ B) :
    ∫ p, g p ∂predBelief P t (h, a) =
      ∫ y', ∫ s', g (s', y') ∂beliefState P (t + 1) (History.step h a y')
        ∂predObsBelief P t (h, a) := by
  let κ := Kernel.swapRight (predBelief P t)
  have hdis : Kernel.fst κ ⊗ₖ Kernel.condKernel κ = κ := Kernel.disintegrate κ (Kernel.condKernel κ)
  have hfst : Kernel.fst κ = predObsBelief P t := Kernel.fst_swapRight (predBelief P t)
  have hswap : ∫ p, g p ∂predBelief P t (h, a) = ∫ q, g q.swap ∂κ (h, a) := by
    symm
    rw [Kernel.swapRight_apply,
      integral_map (f := fun q : Y × S ↦ g q.swap)
        measurable_swap.aemeasurable (hg.comp measurable_swap).aestronglyMeasurable]
    rfl
  have hint : Integrable (fun q : Y × S ↦ g q.swap)
      ((predObsBelief P t ⊗ₖ Kernel.condKernel κ) (h, a)) :=
    Integrable.of_bound (hg.comp measurable_swap).aestronglyMeasurable B
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hB q.swap)
  rw [hswap, ← hdis, hfst, ProbabilityTheory.integral_compProd hint]
  refine integral_congr_ae (.of_forall fun y' ↦ ?_)
  dsimp only
  have hb : beliefState P (t + 1) (History.step h a y') = Kernel.condKernel κ ((h, a), y') := by
    rw [beliefState_succ, Kernel.comap_apply]
    rfl
  rw [hb]
  rfl

/-- One-step trajectory transition kernel on `(S × History Y A t)` induced by policy `μ`. -/
def trajStepKernel (P : POMDPModel S Y A) (μ : HistoryPolicy Y A) (t : ℕ)
    (hμ : Measurable (μ t)) : Kernel (S × History Y A t) (S × History Y A (t + 1)) :=
  let fAct : (S × History Y A t) × (S × History Y A t) → S × A := fun q ↦ (q.1.1, μ t q.1.2)
  have hfAct : Measurable fAct :=
    measurable_fst.fst.prodMk (hμ.comp measurable_fst.snd)
  let fStep : (S × History Y A t) × (S × Y) → S × History Y A (t + 1) :=
    fun q ↦ (q.2.1, History.step q.1.2 (μ t q.1.2) q.2.2)
  Kernel.map (Kernel.id ⊗ₖ Kernel.comap (P.kernel t) fAct hfAct) fStep

instance instIsMarkovKernelTrajStepKernel (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    (t : ℕ) (hμ : Measurable (μ t)) : IsMarkovKernel (trajStepKernel P μ t hμ) := by
  have hfStep : Measurable (fun q : (S × History Y A t) × (S × Y) ↦
      (q.2.1, History.step q.1.2 (μ t q.1.2) q.2.2)) :=
    measurable_snd.fst.prodMk
      ((measurable_historyStep t).comp
        (measurable_fst.snd.prodMk ((hμ.comp measurable_fst.snd).prodMk measurable_snd.snd)))
  exact Kernel.IsMarkovKernel.map _ hfStep

omit [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Y] [Nonempty Y] in
theorem trajStepKernel_eq (P : POMDPModel S Y A) (μ : HistoryPolicy Y A) (t : ℕ)
    (hμ : Measurable (μ t)) :
    trajStepKernel P μ t hμ =
      Kernel.map
        (Kernel.id ⊗ₖ Kernel.comap (P.kernel t) (fun q ↦ (q.1.1, μ t q.1.2))
          (measurable_fst.fst.prodMk (hμ.comp measurable_fst.snd)))
        (fun q ↦ (q.2.1, History.step q.1.2 (μ t q.1.2) q.2.2)) := by
  rfl

/-- Joint trajectory law of `(S_t, H_t)` under a measurable history-dependent policy `μ`. -/
def trajMeasure (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    (hμ : MeasurableHistoryPolicy μ) : (t : ℕ) → Measure (S × History Y A t)
  | 0 => P.initDist.map (fun p : S × Y ↦ (p.1, History.init p.2))
  | t + 1 => trajStepKernel P μ t (hμ t) ∘ₘ trajMeasure P μ hμ t

omit [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Y] [Nonempty Y] in
@[simp]
theorem trajMeasure_zero (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    (hμ : MeasurableHistoryPolicy μ) :
    trajMeasure P μ hμ 0 = P.initDist.map (fun p : S × Y ↦ (p.1, History.init p.2)) := by
  exact trajMeasure.eq_1 P μ hμ

omit [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace Y] [Nonempty Y] in
@[simp]
theorem trajMeasure_succ (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    (hμ : MeasurableHistoryPolicy μ) (t : ℕ) :
    trajMeasure P μ hμ (t + 1) = trajStepKernel P μ t (hμ t) ∘ₘ trajMeasure P μ hμ t := by
  exact trajMeasure.eq_2 P μ hμ t

instance instIsProbabilityMeasureTrajMeasure (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    (hμ : MeasurableHistoryPolicy μ) (t : ℕ) : IsProbabilityMeasure (trajMeasure P μ hμ t) := by
  induction t with
  | zero =>
    rw [trajMeasure]
    have hf : Measurable (fun p : S × Y ↦ (p.1, History.init (A := A) p.2)) :=
      measurable_fst.prodMk (measurable_historyInit.comp measurable_snd)
    exact ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  | succ t ih =>
    rw [trajMeasure]
    infer_instance

omit [Nonempty Y] in
/-- **Policy independence of belief states (Section 4.1, Remark 2).**
For every measurable history-dependent policy `μ` and every time `t`, the policy-independent
kernel `beliefState P t` disintegrates the joint law of `(H_t, S_t)` induced by `μ`:
`((trajMeasure P μ hμ t).map Prod.swap).fst ⊗ₘ beliefState P t =
  (trajMeasure P μ hμ t).map Prod.swap`. -/
theorem beliefState_disintegrates_trajMeasure (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    (hμ : MeasurableHistoryPolicy μ) :
    ∀ t : ℕ,
      ((trajMeasure P μ hμ t).map Prod.swap).fst ⊗ₘ beliefState P t =
        (trajMeasure P μ hμ t).map Prod.swap
  | 0 => by
    ext U hU
    have hf1 : Measurable (fun p : S × Y ↦ (p.1, History.init (A := A) p.2)) :=
      measurable_fst.prodMk (measurable_historyInit.comp measurable_snd)
    have hf2 : Measurable (fun q : Y × S ↦ (History.init (A := A) q.1, q.2)) :=
      (measurable_historyInit.comp measurable_fst).prodMk measurable_snd
    have hswap0 : (trajMeasure P μ hμ 0).map Prod.swap =
        (P.initDist.map Prod.swap).map (fun q : Y × S ↦ (History.init q.1, q.2)) := by
      rw [trajMeasure, Measure.map_map measurable_swap hf1, Measure.map_map hf2 measurable_swap]
      rfl
    have hfst0 : ((trajMeasure P μ hμ 0).map Prod.swap).fst =
        (P.initDist.map Prod.swap).fst.map History.init := by
      rw [hswap0, Measure.fst, Measure.fst, Measure.map_map measurable_fst hf2,
        Measure.map_map measurable_historyInit measurable_fst]
      rfl
    rw [Measure.compProd_apply hU, hfst0,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hU) measurable_historyInit,
      hswap0, Measure.map_apply hf2 hU]
    have hdis0 : (P.initDist.map Prod.swap).fst ⊗ₘ (P.initDist.map Prod.swap).condKernel =
        P.initDist.map Prod.swap :=
      Measure.IsCondKernel.disintegrate
    have hpre : MeasurableSet ((fun q : Y × S ↦ (History.init (A := A) q.1, q.2)) ⁻¹' U) :=
      hf2 hU
    conv_rhs => rw [← hdis0, Measure.compProd_apply hpre]
    refine lintegral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    have hb0 : beliefState P 0 (History.init y) = (P.initDist.map Prod.swap).condKernel y := by
      rw [beliefState_zero, Kernel.comap_apply]
      rfl
    rw [hb0]
    rfl
  | t + 1 => by
    have ih := beliefState_disintegrates_trajMeasure P μ hμ t
    let νH : Measure (History Y A t) := ((trajMeasure P μ hμ t).map Prod.swap).fst
    have hνH : IsFiniteMeasure νH := by dsimp [νH]; infer_instance
    have htraj_t : trajMeasure P μ hμ t = (νH ⊗ₘ beliefState P t).map Prod.swap := by
      rw [ih, Measure.map_map measurable_swap measurable_swap]
      simp
    ext U hU
    let fStep : (S × History Y A t) × (S × Y) → S × History Y A (t + 1) :=
      fun q ↦ (q.2.1, History.step q.1.2 (μ t q.1.2) q.2.2)
    have hfStep : Measurable fStep :=
      measurable_snd.fst.prodMk
        ((measurable_historyStep t).comp
          (measurable_fst.snd.prodMk (((hμ t).comp measurable_fst.snd).prodMk measurable_snd.snd)))
    have h_inner : ∀ (s : S) (h : History Y A t) {V : Set (History Y A (t + 1) × S)}
        (hV : MeasurableSet V),
        trajStepKernel P μ t (hμ t) (s, h) (Prod.swap ⁻¹' V) =
          ∫⁻ sy', V.indicator 1 (History.step h (μ t h) sy'.2, sy'.1) ∂P.kernel t (s, μ t h) := by
      intro s h V hV
      have h_ind : Measurable
          ((fStep ⁻¹' Prod.swap ⁻¹' V).indicator (1 : (S × History Y A t) × (S × Y) → ℝ≥0∞)) :=
        measurable_const.indicator (hfStep (measurable_swap hV))
      rw [trajStepKernel, Kernel.map_apply' _ hfStep _ (measurable_swap hV),
        ← lintegral_indicator_one (hfStep (measurable_swap hV)),
        Kernel.lintegral_compProd, Kernel.id_apply]
      · simp only [Kernel.comap_apply]
        rw [lintegral_dirac' (s, h)
          (f := fun b : S × History Y A t ↦
            ∫⁻ c : S × Y, (fStep ⁻¹' Prod.swap ⁻¹' V).indicator 1 (b, c) ∂P.kernel t (s, μ t h))
          h_ind.lintegral_prod_right']
        rfl
      · exact h_ind
    have h_rhs : ((trajMeasure P μ hμ (t + 1)).map Prod.swap) U =
        ∫⁻ h, ∫⁻ sy', U.indicator 1 (History.step h (μ t h) sy'.2, sy'.1)
          ∂predBelief P t (h, μ t h) ∂νH := by
      rw [Measure.map_apply measurable_swap hU, trajMeasure,
        Measure.bind_apply (measurable_swap hU) (Kernel.aemeasurable _), htraj_t,
        lintegral_map (Kernel.measurable_coe _ (measurable_swap hU)) measurable_swap]
      change ∫⁻ x,
        ((fun p : S × History Y A t ↦ trajStepKernel P μ t (hμ t) p (Prod.swap ⁻¹' U)) ∘
          Prod.swap) x ∂(νH ⊗ₘ beliefState P t) = _
      rw [Measure.lintegral_compProd (μ := νH) (κ := beliefState P t)
        ((Kernel.measurable_coe _ (measurable_swap hU)).comp measurable_swap)]
      refine lintegral_congr_ae (.of_forall fun h ↦ ?_)
      dsimp only [Function.comp_apply, Prod.swap]
      have h_eq1 : ∫⁻ s, trajStepKernel P μ t (hμ t) (s, h) (Prod.swap ⁻¹' U) ∂beliefState P t h =
          ∫⁻ s, ∫⁻ sy', U.indicator 1 (History.step h (μ t h) sy'.2, sy'.1)
            ∂P.kernel t (s, μ t h) ∂beliefState P t h := by
        refine lintegral_congr_ae (.of_forall fun s ↦ h_inner s h hU)
      have hstep_y : Measurable (fun sy' : S × Y ↦ (History.step h (μ t h) sy'.2, sy'.1)) :=
        ((measurable_historyStep t).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_snd))).prodMk measurable_fst
      rw [h_eq1, predBelief_apply,
        Measure.lintegral_bind (Kernel.aemeasurable _)
          (f := fun sy' : S × Y ↦ U.indicator 1 (History.step h (μ t h) sy'.2, sy'.1))
          (((measurable_indicator_const_iff 1).2 hU).comp hstep_y).aemeasurable]
      simp only [Kernel.comap_apply]
    have h_lhs : (((trajMeasure P μ hμ (t + 1)).map Prod.swap).fst ⊗ₘ beliefState P (t + 1)) U =
        ∫⁻ h, ∫⁻ sy', U.indicator 1 (History.step h (μ t h) sy'.2, sy'.1)
          ∂predBelief P t (h, μ t h) ∂νH := by
      let hf_meas : History Y A (t + 1) → ℝ≥0∞ :=
        fun h' ↦ beliefState P (t + 1) h' (Prod.mk h' ⁻¹' U)
      have h_hf_meas : Measurable hf_meas := Kernel.measurable_kernel_prodMk_left hU
      rw [Measure.compProd_apply hU, Measure.fst,
        lintegral_map h_hf_meas measurable_fst]
      change ∫⁻ a, (hf_meas ∘ Prod.fst) a ∂Measure.map Prod.swap (trajMeasure P μ hμ (t + 1)) = _
      rw [lintegral_map (h_hf_meas.comp measurable_fst) measurable_swap, trajMeasure]
      change ∫⁻ a : S × History Y A (t + 1), (hf_meas ∘ Prod.snd) a
        ∂(trajStepKernel P μ t (hμ t) ∘ₘ trajMeasure P μ hμ t) = _
      rw [Measure.lintegral_bind (Kernel.aemeasurable _)
          (f := hf_meas ∘ Prod.snd)
          (h_hf_meas.comp measurable_snd).aemeasurable,
        htraj_t,
        lintegral_map
          (f := fun p : S × History Y A t ↦
            ∫⁻ a, (hf_meas ∘ Prod.snd) a ∂trajStepKernel P μ t (hμ t) p)
          (h_hf_meas.comp measurable_snd).lintegral_kernel
          measurable_swap]
      change ∫⁻ x,
        ((fun p : S × History Y A t ↦
          ∫⁻ a, (hf_meas ∘ Prod.snd) a ∂trajStepKernel P μ t (hμ t) p) ∘ Prod.swap) x
          ∂(νH ⊗ₘ beliefState P t) = _
      rw [Measure.lintegral_compProd (μ := νH) (κ := beliefState P t)
        ((h_hf_meas.comp measurable_snd).lintegral_kernel.comp measurable_swap)]
      refine lintegral_congr_ae (.of_forall fun h ↦ ?_)
      dsimp only [Function.comp_apply, Prod.swap]
      have h_eq1 : ∫⁻ s, ∫⁻ a, hf_meas a.2 ∂trajStepKernel P μ t (hμ t) (s, h) ∂beliefState P t h =
          ∫⁻ s, ∫⁻ sy', beliefState P (t + 1) (History.step h (μ t h) sy'.2)
            (Prod.mk (History.step h (μ t h) sy'.2) ⁻¹' U)
            ∂P.kernel t (s, μ t h) ∂beliefState P t h := by
        refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
        dsimp only
        have h_comp : Measurable ((hf_meas ∘ Prod.snd) ∘ fStep) :=
          (h_hf_meas.comp measurable_snd).comp hfStep
        rw [trajStepKernel, Kernel.map_apply _ hfStep,
          lintegral_map (f := fun a : S × History Y A (t + 1) ↦ hf_meas a.2)
            (h_hf_meas.comp measurable_snd) hfStep,
          Kernel.lintegral_compProd, Kernel.id_apply]
        · simp only [Kernel.comap_apply]
          rw [lintegral_dirac' (s, h)
            (f := fun b : S × History Y A t ↦
              ∫⁻ c : S × Y, hf_meas (fStep (b, c)).2 ∂P.kernel t (s, μ t h))
            h_comp.lintegral_prod_right']
        · exact h_comp
      have hstep_h' : Measurable (fun sy' : S × Y ↦ History.step h (μ t h) sy'.2) :=
        (measurable_historyStep t).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_snd))
      have hstep_y : Measurable (fun sy' : S × Y ↦ (History.step h (μ t h) sy'.2, sy'.1)) :=
        hstep_h'.prodMk measurable_fst
      have hdis_y := lintegral_predBelief_eq P t h (μ t h)
        (g := fun sy' : S × Y ↦ U.indicator 1 (History.step h (μ t h) sy'.2, sy'.1))
        (((measurable_indicator_const_iff 1).2 hU).comp hstep_y)
      have hdis_hf := lintegral_predBelief_eq P t h (μ t h)
        (g := fun sy' : S × Y ↦ hf_meas (History.step h (μ t h) sy'.2))
        (h_hf_meas.comp hstep_h')
      rw [predBelief_apply,
        Measure.lintegral_bind (Kernel.aemeasurable _)
          (f := fun sy' : S × Y ↦ U.indicator 1 (History.step h (μ t h) sy'.2, sy'.1))
          (((measurable_indicator_const_iff 1).2 hU).comp hstep_y).aemeasurable] at hdis_y
      rw [predBelief_apply,
        Measure.lintegral_bind (Kernel.aemeasurable _)
          (f := fun sy' : S × Y ↦ hf_meas (History.step h (μ t h) sy'.2))
          (h_hf_meas.comp hstep_h').aemeasurable] at hdis_hf
      simp only [Kernel.comap_apply] at hdis_y hdis_hf
      rw [h_eq1, predBelief_apply,
        Measure.lintegral_bind (Kernel.aemeasurable _)
          (f := fun sy' : S × Y ↦ U.indicator 1 (History.step h (μ t h) sy'.2, sy'.1))
          (((measurable_indicator_const_iff 1).2 hU).comp hstep_y).aemeasurable]
      simp only [Kernel.comap_apply]
      rw [hdis_hf, hdis_y]
      refine lintegral_congr_ae (.of_forall fun y' ↦ ?_)
      simp only [hf_meas, lintegral_const, measure_univ, mul_one]
      rw [← lintegral_indicator_one (measurable_prodMk_left hU)]
      rfl
    rw [h_lhs, h_rhs]

/-- Conditional expectation `𝔼[f(S_t) | h_t] = ∫ s, f s ∂b_{t|t}(· | h_t)` under the
policy-independent belief state. -/
@[expose] def condExpState (P : POMDPModel S Y A) (t : ℕ) (f : S → ℝ) (h : History Y A t) : ℝ :=
  ∫ s, f s ∂beliefState P t h

omit [Nonempty Y] in
@[simp]
theorem condExpState_apply (P : POMDPModel S Y A) (t : ℕ) (f : S → ℝ) (h : History Y A t) :
    condExpState P t f h = ∫ s, f s ∂beliefState P t h := rfl

/-- Auxiliary backward recursion for POMDP value functions with `k` steps remaining. -/
def pomdpValueAux (P : POMDPModel S Y A) (μ : HistoryPolicy Y A) :
    (k t : ℕ) → History Y A t → ℝ
  | 0, _, _ => 0
  | k + 1, t, h =>
    condExpState P t (fun s ↦ P.cost t s (μ t h)) h +
      ∫ y', pomdpValueAux P μ k (t + 1) (History.step h (μ t h) y')
        ∂predObsBelief P t (h, μ t h)

/-- Value function `W^{P, μ}_t(h_t)` of a history-dependent policy `μ` at time `t`
(with `W^{P, μ}_T ≡ 0`). -/
def pomdpPolicyValue (P : POMDPModel S Y A) (μ : HistoryPolicy Y A) (t : ℕ)
    (h : History Y A t) : ℝ :=
  pomdpValueAux P μ (P.horizon - t) t h

omit [Nonempty Y] in
/-- Measurability and uniform bound `|W^{P, μ}_t(h_t)| ≤ (T - t) * c_max` for measurable `μ`. -/
theorem measurable_and_bound_pomdpValueAux (P : POMDPModel S Y A) {μ : HistoryPolicy Y A}
    (hμ : MeasurableHistoryPolicy μ) :
    ∀ (k t : ℕ), t + k ≤ P.horizon →
      Measurable (pomdpValueAux P μ k t) ∧
        ∀ h : History Y A t, |pomdpValueAux P μ k t h| ≤ (k : ℝ) * P.costBound
  | 0, _, _ => ⟨measurable_const, fun _ ↦ by simp [pomdpValueAux]⟩
  | k + 1, t, htk => by
    obtain ⟨hV_meas, hV_bdd⟩ := measurable_and_bound_pomdpValueAux P hμ k (t + 1) (by omega)
    have ht : t < P.horizon := by omega
    have hcost_joint : StronglyMeasurable (Function.uncurry fun (h : History Y A t) (s : S) ↦
        P.cost t s (μ t h)) :=
      ((P.costMeasurable t).comp
        (measurable_snd.prodMk ((hμ t).comp measurable_fst))).stronglyMeasurable
    have hcost_meas : Measurable (fun h : History Y A t ↦
        condExpState P t (fun s ↦ P.cost t s (μ t h)) h) := by
      dsimp only [condExpState]
      exact hcost_joint.integral_kernel_prod_right.measurable
    have hstep_meas : StronglyMeasurable (Function.uncurry fun (q : History Y A t × A) (y' : Y) ↦
        pomdpValueAux P μ k (t + 1) (History.step q.1 q.2 y')) :=
      (hV_meas.comp ((measurable_historyStep t).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).stronglyMeasurable
    have hint_meas : Measurable (fun h : History Y A t ↦
        ∫ y', pomdpValueAux P μ k (t + 1) (History.step h (μ t h) y')
          ∂predObsBelief P t (h, μ t h)) :=
      hstep_meas.integral_kernel_prod_right.measurable.comp (measurable_id.prodMk (hμ t))
    refine ⟨hcost_meas.add hint_meas, fun h ↦ ?_⟩
    have hc_int : Integrable (fun s ↦ P.cost t s (μ t h)) (beliefState P t h) :=
      Integrable.of_bound ((P.costMeasurable t).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable P.costBound
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact P.cost_abs_le t ht s (μ t h))
    have hc_abs : |condExpState P t (fun s ↦ P.cost t s (μ t h)) h| ≤ P.costBound := by
      calc |∫ s, P.cost t s (μ t h) ∂beliefState P t h|
          ≤ ∫ s, |P.cost t s (μ t h)| ∂beliefState P t h := abs_integral_le_integral_abs
        _ ≤ ∫ _ : S, P.costBound ∂beliefState P t h :=
            integral_mono hc_int.abs (integrable_const _) fun s ↦ P.cost_abs_le t ht s (μ t h)
        _ = P.costBound := by simp
    have hstep_y : Measurable (fun y' : Y ↦ History.step h (μ t h) y') :=
      (measurable_historyStep t).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hv_int : Integrable (fun y' ↦ pomdpValueAux P μ k (t + 1) (History.step h (μ t h) y'))
        (predObsBelief P t (h, μ t h)) :=
      Integrable.of_bound (hV_meas.comp hstep_y).aestronglyMeasurable
        ((k : ℝ) * P.costBound)
        (.of_forall fun y' ↦ by
          rw [Real.norm_eq_abs]; exact hV_bdd (History.step h (μ t h) y'))
    have hv_abs :
        |∫ y', pomdpValueAux P μ k (t + 1) (History.step h (μ t h) y')
          ∂predObsBelief P t (h, μ t h)| ≤ (k : ℝ) * P.costBound := by
      calc |∫ y', pomdpValueAux P μ k (t + 1) (History.step h (μ t h) y')
            ∂predObsBelief P t (h, μ t h)|
          ≤ ∫ y', |pomdpValueAux P μ k (t + 1) (History.step h (μ t h) y')|
              ∂predObsBelief P t (h, μ t h) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _ : Y, (k : ℝ) * P.costBound ∂predObsBelief P t (h, μ t h) :=
            integral_mono hv_int.abs (integrable_const _) fun y' ↦
              hV_bdd (History.step h (μ t h) y')
        _ = (k : ℝ) * P.costBound := by simp
    calc |pomdpValueAux P μ (k + 1) t h|
        ≤ |condExpState P t (fun s ↦ P.cost t s (μ t h)) h| +
            |∫ y', pomdpValueAux P μ k (t + 1) (History.step h (μ t h) y')
              ∂predObsBelief P t (h, μ t h)| :=
          abs_add_le _ _
      _ ≤ P.costBound + (k : ℝ) * P.costBound := add_le_add hc_abs hv_abs
      _ = ((k + 1 : ℕ) : ℝ) * P.costBound := by push_cast; ring

omit [Nonempty Y] in
theorem measurable_pomdpPolicyValue (P : POMDPModel S Y A) {μ : HistoryPolicy Y A}
    (hμ : MeasurableHistoryPolicy μ) {t : ℕ} (ht : t ≤ P.horizon) :
    Measurable (pomdpPolicyValue P μ t) :=
  (measurable_and_bound_pomdpValueAux P hμ (P.horizon - t) t (by omega)).1

omit [Nonempty Y] in
theorem abs_pomdpPolicyValue_le (P : POMDPModel S Y A) {μ : HistoryPolicy Y A}
    (hμ : MeasurableHistoryPolicy μ) {t : ℕ} (ht : t ≤ P.horizon) (h : History Y A t) :
    |pomdpPolicyValue P μ t h| ≤ ((P.horizon - t : ℕ) : ℝ) * P.costBound :=
  (measurable_and_bound_pomdpValueAux P hμ (P.horizon - t) t (by omega)).2 h

/-- **Optimal POMDP value function `W^P_t(h_t) = inf_μ W^{P, μ}_t(h_t)`** (eq. 193), taken over
all measurable history-dependent policies `μ`. -/
def pomdpOptimalValue (P : POMDPModel S Y A) (t : ℕ) (h : History Y A t) : ℝ :=
  sInf { v : ℝ | ∃ (μ : HistoryPolicy Y A) (_ : MeasurableHistoryPolicy μ),
    pomdpPolicyValue P μ t h = v }

omit [Nonempty Y] in
/-- Any measurable history-dependent policy `μ` upper-bounds `W^P_t(h_t)`. -/
theorem pomdpOptimalValue_le_pomdpPolicyValue (P : POMDPModel S Y A)
    {μ : HistoryPolicy Y A} (hμ : MeasurableHistoryPolicy μ) {t : ℕ} (ht : t ≤ P.horizon)
    (h : History Y A t) :
    pomdpOptimalValue P t h ≤ pomdpPolicyValue P μ t h := by
  refine csInf_le ⟨-((P.horizon - t : ℕ) : ℝ) * P.costBound, ?_⟩ ⟨μ, hμ, rfl⟩
  rintro _ ⟨μ', hμ', rfl⟩
  have hbdd := abs_pomdpPolicyValue_le P hμ' ht h
  linarith [(abs_le.1 hbdd).1]

omit [Nonempty Y] in
@[simp]
theorem pomdpPolicyValue_horizon (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    (h : History Y A P.horizon) :
    pomdpPolicyValue P μ P.horizon h = 0 := by
  rw [pomdpPolicyValue, Nat.sub_self P.horizon, pomdpValueAux]

omit [Nonempty Y] in
theorem pomdpPolicyValue_eq_zero (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    {t : ℕ} (ht : P.horizon ≤ t) (h : History Y A t) :
    pomdpPolicyValue P μ t h = 0 := by
  have hsub : P.horizon - t = 0 := by omega
  simp [pomdpPolicyValue, hsub, pomdpValueAux]

omit [Nonempty Y] in
/-- One-step recursive equation for `W^{P, μ}_t(h_t)` when `t < P.horizon`. -/
theorem pomdpPolicyValue_eq (P : POMDPModel S Y A) (μ : HistoryPolicy Y A)
    {t : ℕ} (ht : t < P.horizon) (h : History Y A t) :
    pomdpPolicyValue P μ t h =
      condExpState P t (fun s ↦ P.cost t s (μ t h)) h +
        ∫ y', pomdpPolicyValue P μ (t + 1) (History.step h (μ t h) y')
          ∂predObsBelief P t (h, μ t h) := by
  have hk : P.horizon - t = (P.horizon - (t + 1)) + 1 := by omega
  simp only [pomdpPolicyValue, hk, pomdpValueAux]

omit [Nonempty Y] in
/-- Lower bound characterization of `W^P_t(h_t)` from uniform lower bounds over measurable
policies. -/
theorem le_pomdpOptimalValue [Nonempty A] (P : POMDPModel S Y A) (t : ℕ) (h : History Y A t)
    {L : ℝ} (hL : ∀ (μ : HistoryPolicy Y A) (_ : MeasurableHistoryPolicy μ),
      L ≤ pomdpPolicyValue P μ t h) :
    L ≤ pomdpOptimalValue P t h := by
  refine le_csInf ⟨pomdpPolicyValue P (fun _ _ ↦ Classical.arbitrary A) t h,
    ⟨fun _ _ ↦ Classical.arbitrary A, fun _ ↦ measurable_const, rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact hL μ hμ

end Beliefs

end Papers.arxiv_2602_02814
