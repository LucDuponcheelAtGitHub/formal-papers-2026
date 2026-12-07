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

public import Papers.arxiv_2602_02814.AIS
public import PaperLib.MeasureTheory.OptimalTransport.KernelMixtureConvexity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# State Abstraction, Key Lemmas, and Main Sub-Optimality Theorems

This module formalizes Sections 2.1, 2.2, 4.3, and 4.4 of Bozkurt, Mahajan, Nayyar, and Ouyang
(`arXiv:2602.02814`):

- **State Abstraction and Abstract MDP (`StateAbstraction`, `abstractMDP`)**: measurable
  abstraction `φ : S → S̃` with fiber-supported lifting Markov kernels `λ^P_t, λ^c_t : S̃ → Δ(S)`
  inducing abstract transition kernels `P̃_t` (eq. 300) and abstract costs `c̃_t` (eq. 306).
- **Lemma 2 (`lemma_1_ap1`, `lem:P1`)**: `(AP1)` cost approximation bound
  `|𝔼[c_t(S_t, a) | h_t] - c̃_t(ℰ_t(h_t), a)| ≤ F^c_t(η_t)`.
- **Lemma 3 (`lemma_2_dWas`, `lem:dWas`)**: single-step Wasserstein-1 abstraction distance
  `W_1(P^φ_{S,t}(· | s_t, a_t), P̃_t(· | ŝ_t, a_t)) ≤ F^P_t(d_{S̃}(φ(s_t), ŝ_t))`.
- **Lemma 4 (`lemma_3_ap2`, `lem:P2`)**: `(AP2)` next-abstract-state prediction bound
  `W_1(ψ̂_t(· | h_t, a_t), P̃_t(· | ℰ_t(h_t), a_t)) ≤ F^P_t(η_t) + η_{t+1}`.
- **Theorem 2 (`theorem_2_main_abstract`, `thm:main_theorem2`)**: sub-optimality bound
  `W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t) ≤ 2 α_t` for certainty equivalent policies with state
  abstraction, proved by verifying `(AP1)`, `(AP2)`, `(M)` and invoking Theorem 3.
- **Theorem 1 (`theorem_1_main`, `thm:main_theorem`)**: specialization of Theorem 2 to the
  identity state abstraction `φ = id` on `S̃ = S`.
- **Corollary 1 (`corollary_1_eta_zero`, `cor:eta_zero`)**: finite-horizon abstract-MDP policy
  transfer bound `V^{M, π̃ ∘ φ}_t(s) - V^M_t(s) ≤ 2 α_t` with `ε_t = F^c_t(0)` and `δ_t = F^P_t(0)`.
- **Remark 1 (`remark_1_bellman_lipschitz`, `rem:lip_linear`)**: Bellman Lipschitz recursion
  `Lip(V^M_t) ≤ L^c_t + L^P_t Lip(V^M_{t+1})` and unrolled bound, together with a concrete
  2-stage counterexample (`remark_1_typo_counterexample`) showing why the paper's `L^P_{t+1}`
  subscript in eq. (249) is a typographical slip for `L^P_t`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_02814

universe u₁ u₂ u₃ u₄

/-! ### 1. State abstraction and abstract MDP (Section 2.2) -/

/-- State abstraction `(S̃, φ, λ^P, λ^c)` from state space `S` into abstract state space `S̃`
(Section 2.2, eqs. 296–307). -/
structure StateAbstraction (S : Type u₁) (S' : Type u₂) [MeasurableSpace S]
    [MeasurableSpace S'] where
  /-- Measurable state abstraction map `φ : S → S̃`. -/
  phi : S → S'
  /-- Measurability of `φ`. -/
  phiMeasurable : Measurable phi
  /-- Lifting Markov kernels `λ^P_t : S̃ → Δ(S)` for the abstract dynamics. -/
  liftKernelP : ℕ → Kernel S' S
  /-- Each `λ^P_t` is a Markov kernel. -/
  isMarkovLiftKernelP : ∀ t : ℕ, IsMarkovKernel (liftKernelP t)
  /-- `λ^P_t(· | z)` is supported on the fiber `φ⁻¹({z})`. -/
  liftKernelP_fiber : ∀ t : ℕ, ∀ z : S', liftKernelP t z (phi ⁻¹' {z}) = 1
  /-- Lifting Markov kernels `λ^c_t : S̃ → Δ(S)` for the abstract cost. -/
  liftKernelC : ℕ → Kernel S' S
  /-- Each `λ^c_t` is a Markov kernel. -/
  isMarkovLiftKernelC : ∀ t : ℕ, IsMarkovKernel (liftKernelC t)
  /-- `λ^c_t(· | z)` is supported on the fiber `φ⁻¹({z})`. -/
  liftKernelC_fiber : ∀ t : ℕ, ∀ z : S', liftKernelC t z (phi ⁻¹' {z}) = 1

instance instIsMarkovLiftKernelP {S : Type u₁} {S' : Type u₂} [MeasurableSpace S]
    [MeasurableSpace S'] (φ : StateAbstraction S S') (t : ℕ) :
    IsMarkovKernel (φ.liftKernelP t) :=
  φ.isMarkovLiftKernelP t

instance instIsMarkovLiftKernelC {S : Type u₁} {S' : Type u₂} [MeasurableSpace S]
    [MeasurableSpace S'] (φ : StateAbstraction S S') (t : ℕ) :
    IsMarkovKernel (φ.liftKernelC t) :=
  φ.isMarkovLiftKernelC t

/-- Identity state abstraction `(S, id, δ, δ)` used to deduce Theorem 1 from Theorem 2. -/
def StateAbstraction.id (S : Type u₁) [MeasurableSpace S] [MeasurableSingletonClass S] :
    StateAbstraction S S where
  phi := _root_.id
  phiMeasurable := measurable_id
  liftKernelP := fun _ ↦ Kernel.id
  isMarkovLiftKernelP := fun _ ↦ inferInstance
  liftKernelP_fiber := fun _ z ↦ by
    rw [Kernel.id_apply]
    change (Measure.dirac z) {z} = 1
    rw [Measure.dirac_apply' _ (measurableSet_singleton z)]
    simp
  liftKernelC := fun _ ↦ Kernel.id
  isMarkovLiftKernelC := fun _ ↦ inferInstance
  liftKernelC_fiber := fun _ z ↦ by
    rw [Kernel.id_apply]
    change (Measure.dirac z) {z} = 1
    rw [Measure.dirac_apply' _ (measurableSet_singleton z)]
    simp

private theorem ae_phi_eq_of_fiber {S : Type u₁} {S' : Type u₂} [MeasurableSpace S]
    [MeasurableSpace S'] [MeasurableSingletonClass S'] {phi : S → S'} (hphi : Measurable phi)
    {κ : Measure S} [IsProbabilityMeasure κ] {z : S'} (hfib : κ (phi ⁻¹' {z}) = 1) :
    ∀ᵐ s ∂κ, phi s = z := by
  have hmeas : MeasurableSet (phi ⁻¹' {z}) := hphi (measurableSet_singleton z)
  rw [ae_iff]
  have hcompl : κ (phi ⁻¹' {z})ᶜ = 0 := (prob_compl_eq_zero_iff hmeas).2 hfib
  simpa only [Set.compl_def, Set.mem_preimage, Set.mem_singleton_iff] using hcompl

/-- Abstracted next-state kernel `P^φ_{S,t}(· | s, a) = P_{S,t}(φ(S_{t+1}) ∈ · | s, a)`
(Assumption 5, eq. 343). -/
def abstractedStateKernel {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') (t : ℕ) : Kernel (S × A) S' :=
  (stateKernel P t).map φ.phi

@[simp]
theorem abstractedStateKernel_apply {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') (t : ℕ) (s : S) (a : A) :
    abstractedStateKernel P φ t (s, a) = (stateKernel P t (s, a)).map φ.phi := by
  rw [abstractedStateKernel, Kernel.map_apply (stateKernel P t) φ.phiMeasurable]

instance instIsMarkovAbstractedStateKernel {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    {S' : Type u₄} [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A]
    [MeasurableSpace S'] (P : POMDPModel S Y A) (φ : StateAbstraction S S') (t : ℕ) :
    IsMarkovKernel (abstractedStateKernel P φ t) := by
  have : IsMarkovKernel (stateKernel P t) := P.toMDP.isMarkovKernel t
  exact Kernel.IsMarkovKernel.map (stateKernel P t) φ.phiMeasurable

/-- Abstract MDP transition kernel `P̃_t : S̃ × A → Δ(S̃)` (eq. `eq:abstract-P`). -/
def abstractKernel {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') (t : ℕ) : Kernel (S' × A) S' :=
  abstractedStateKernel P φ t ∘ₖ (φ.liftKernelP t ∥ₖ Kernel.id)

instance instIsMarkovAbstractKernel {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') (t : ℕ) :
    IsMarkovKernel (abstractKernel P φ t) := by
  dsimp [abstractKernel]; infer_instance

theorem abstractKernel_apply {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') (t : ℕ) (z : S') (a : A) :
    abstractKernel P φ t (z, a) =
      (Kernel.comap (abstractedStateKernel P φ t) (fun s : S ↦ (s, a))
        (measurable_id.prodMk measurable_const)) ∘ₘ φ.liftKernelP t z := by
  ext M hM
  rw [abstractKernel, Kernel.comp_apply' _ _ _ hM,
    Measure.bind_apply hM (Kernel.aemeasurable _),
    Kernel.parallelComp_apply, Kernel.id_apply,
    MeasureTheory.lintegral_prod _ (Kernel.measurable_coe _ hM).aemeasurable]
  refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  have hm : Measurable (fun b : A ↦ abstractedStateKernel P φ t (s, b) M) :=
    (Kernel.measurable_coe (abstractedStateKernel P φ t) hM).comp
      (measurable_const.prodMk measurable_id)
  rw [lintegral_dirac' a hm, Kernel.comap_apply]

/-- Abstract MDP per-step cost `c̃_t(z, a) = ∫ c_t(s, a) λ^c_t(ds | z)` (eq. `eq:abstract-c`). -/
def abstractCost {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') (t : ℕ) (z : S') (a : A) : ℝ :=
  ∫ s, P.cost t s a ∂φ.liftKernelC t z

theorem measurable_abstractCost {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') (t : ℕ) :
    Measurable (fun p : S' × A ↦ abstractCost P φ t p.1 p.2) := by
  let κ : Kernel (S' × A) S := Kernel.comap (φ.liftKernelC t) Prod.fst measurable_fst
  have hf : StronglyMeasurable (Function.uncurry fun (p : S' × A) (s : S) ↦ P.cost t s p.2) :=
    ((P.costMeasurable t).comp (measurable_snd.prodMk measurable_fst.snd)).stronglyMeasurable
  exact (hf.integral_kernel_prod_right (κ := κ)).measurable

/-- Abstract finite-horizon MDP `M̃ = ⟨S̃, A, {P̃_t}, {c̃_t}, T⟩` induced by `P` and `φ`. -/
def abstractMDP {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') : MDPModel S' A where
  horizon := P.horizon
  kernel := abstractKernel P φ
  isMarkovKernel := instIsMarkovAbstractKernel P φ
  cost := abstractCost P φ
  costMeasurable := measurable_abstractCost P φ
  costBound := P.costBound
  costBound_nonneg := P.costBound_nonneg
  cost_abs_le := fun t ht z a ↦ by
    dsimp only [abstractCost]
    have hint : Integrable (fun s ↦ P.cost t s a) (φ.liftKernelC t z) :=
      Integrable.of_bound
        ((P.costMeasurable t).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        P.costBound (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact P.cost_abs_le t ht s a)
    calc |∫ s, P.cost t s a ∂φ.liftKernelC t z|
        ≤ ∫ s, |P.cost t s a| ∂φ.liftKernelC t z := abs_integral_le_integral_abs
      _ ≤ ∫ _ : S, P.costBound ∂φ.liftKernelC t z :=
          integral_mono hint.abs (integrable_const _) fun s ↦ P.cost_abs_le t ht s a
      _ = P.costBound := by simp

theorem abstractMDP_id {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) :
    abstractMDP P (StateAbstraction.id S) = P.toMDP := by
  have hk : abstractKernel P (StateAbstraction.id S) = stateKernel P := by
    funext t
    ext ⟨s, a⟩ M hM
    rw [abstractKernel_apply, StateAbstraction.id]
    dsimp only [abstractedStateKernel]
    rw [Kernel.id_apply, Measure.bind_apply hM (Kernel.aemeasurable _),
      lintegral_dirac' s (Kernel.measurable_coe _ hM),
      Kernel.comap_apply, Kernel.map_apply' _ measurable_id _ hM]
    rfl
  have hc : abstractCost P (StateAbstraction.id S) = P.cost := by
    funext t s a
    dsimp only [abstractCost, StateAbstraction.id]
    rw [Kernel.id_apply, integral_dirac]
  cases P
  dsimp only [abstractMDP]
  simp only [hk, hc]
  rfl

/-! ### 2. Smoothness and estimation-error assumptions (Section 2.2) -/

/-- **Assumption 5 (`ass:lipschitz2`)**: concave non-decreasing moduli
`F^P_t, F^c_t : [0, ∞) → [0, ∞)` bounding the abstracted state kernel in `W_1` and the per-step cost
in `|·|` in terms of `d_{S̃}(φ(s), φ(s'))`. -/
structure AbstractSmoothnessAssumption {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') (FP Fc : ℕ → ℝ → ℝ) : Prop where
  /-- Concavity of `F^P_t` on `[0, ∞)`. -/
  concave_FP : ∀ t, t + 1 < P.horizon → ConcaveOn ℝ (Set.Ici 0) (FP t)
  /-- Monotonicity of `F^P_t` on `[0, ∞)`. -/
  mono_FP : ∀ t, t + 1 < P.horizon → MonotoneOn (FP t) (Set.Ici 0)
  /-- Non-negativity of `F^P_t` on `[0, ∞)`. -/
  nonneg_FP : ∀ t, t + 1 < P.horizon → ∀ x ≥ 0, 0 ≤ FP t x
  /-- Concavity of `F^c_t` on `[0, ∞)`. -/
  concave_Fc : ∀ t < P.horizon, ConcaveOn ℝ (Set.Ici 0) (Fc t)
  /-- Monotonicity of `F^c_t` on `[0, ∞)`. -/
  mono_Fc : ∀ t < P.horizon, MonotoneOn (Fc t) (Set.Ici 0)
  /-- Non-negativity of `F^c_t` on `[0, ∞)`. -/
  nonneg_Fc : ∀ t < P.horizon, ∀ x ≥ 0, 0 ≤ Fc t x
  /-- `W_1` smoothness of `P^φ_{S,t}` with respect to `d_{S̃}(φ(s), φ(s'))`. -/
  lip_P : ∀ t, t + 1 < P.horizon → ∀ (s s' : S) (a : A),
    TauCeti.wassersteinEDist 1
        (abstractedStateKernel P φ t (s, a)) (abstractedStateKernel P φ t (s', a)) ≤
      ENNReal.ofReal (FP t (dist (φ.phi s) (φ.phi s')))
  /-- Cost smoothness with respect to `d_{S̃}(φ(s), φ(s'))`. -/
  lip_c : ∀ t < P.horizon, ∀ (s s' : S) (a : A),
    |P.cost t s a - P.cost t s' a| ≤ Fc t (dist (φ.phi s) (φ.phi s'))

/-- Worst-case conditional expected abstract-state estimation error
`η_t = sup_{h_t} 𝔼[d_{S̃}(φ(S_t), ℰ_t(h_t)) | h_t]` (eq. `eq:closeness_assm2`). -/
def abstractEstError {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    (E : (t : ℕ) → History Y A t → S') (t : ℕ) : ℝ :=
  ⨆ h : History Y A t, condExpState P t (fun s ↦ dist (φ.phi s) (E t h)) h

/-- **Assumption 6 (`ass:finite_eta2`)**: integrability and finite supremum `η_t < ∞` of the
conditional expected abstract-state estimation error for all `t < T`. -/
structure FiniteAbstractEstimationError {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    (E : (t : ℕ) → History Y A t → S') : Prop where
  /-- Integrability of `s ↦ d_{S̃}(φ(s), ℰ_t(h))` under `b_{t|t}(· | h)`. -/
  integrable_dist : ∀ t < P.horizon, ∀ h : History Y A t,
    Integrable (fun s ↦ dist (φ.phi s) (E t h)) (beliefState P t h)
  /-- Uniform upper boundedness across histories (`η_t < ∞`). -/
  bddAbove : ∀ t < P.horizon,
    BddAbove (Set.range fun h : History Y A t ↦ condExpState P t (fun s ↦ dist (φ.phi s) (E t h)) h)

theorem condExpState_dist_le_abstractEstError {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    {S' : Type u₄} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    {E : (t : ℕ) → History Y A t → S'} (hFin : FiniteAbstractEstimationError P φ E)
    {t : ℕ} (ht : t < P.horizon) (h : History Y A t) :
    condExpState P t (fun s ↦ dist (φ.phi s) (E t h)) h ≤ abstractEstError P φ E t :=
  le_ciSup (f := fun h' ↦ condExpState P t (fun s ↦ dist (φ.phi s) (E t h')) h')
    (hFin.bddAbove t ht) h

theorem abstractEstError_nonneg {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    {E : (t : ℕ) → History Y A t → S'} (hFin : FiniteAbstractEstimationError P φ E)
    {t : ℕ} (ht : t < P.horizon) :
    0 ≤ abstractEstError P φ E t := by
  cases t with
  | zero =>
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    let h₀ : History Y A 0 := History.init y₀
    have h0 : 0 ≤ condExpState P 0 (fun s ↦ dist (φ.phi s) (E 0 h₀)) h₀ :=
      integral_nonneg fun _ ↦ dist_nonneg
    exact h0.trans (condExpState_dist_le_abstractEstError P φ hFin ht h₀)
  | succ n =>
    by_cases hA : Nonempty A
    · have ⟨h₀⟩ : Nonempty (History Y A (n + 1)) := by
        have hn : ∀ m : ℕ, Nonempty (History Y A m) := by
          intro m
          induction m with
          | zero => obtain ⟨y⟩ := (inferInstance : Nonempty Y); exact ⟨History.init y⟩
          | succ k ih =>
            obtain ⟨h⟩ := ih; obtain ⟨a⟩ := hA; obtain ⟨y⟩ := (inferInstance : Nonempty Y)
            exact ⟨History.step h a y⟩
        exact hn (n + 1)
      have h0 : 0 ≤ condExpState P (n + 1) (fun s ↦ dist (φ.phi s) (E (n + 1) h₀)) h₀ :=
        integral_nonneg fun _ ↦ dist_nonneg
      exact h0.trans (condExpState_dist_le_abstractEstError P φ hFin ht h₀)
    · have : IsEmpty (History Y A (n + 1)) := ⟨fun | History.step _ a _ => hA ⟨a⟩⟩
      simp [abstractEstError, iSup_of_empty', Real.sSup_empty]

theorem abstractEstError_le {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    {E : (t : ℕ) → History Y A t → S'} {t : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ h : History Y A t, condExpState P t (fun s ↦ dist (φ.phi s) (E t h)) h ≤ c) :
    abstractEstError P φ E t ≤ c := by
  cases t with
  | zero =>
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    have : Nonempty (History Y A 0) := ⟨History.init y₀⟩
    exact ciSup_le h
  | succ n =>
    by_cases hA : Nonempty A
    · have : Nonempty (History Y A (n + 1)) := by
        have hn : ∀ m : ℕ, Nonempty (History Y A m) := by
          intro m
          induction m with
          | zero => obtain ⟨y⟩ := (inferInstance : Nonempty Y); exact ⟨History.init y⟩
          | succ k ih =>
            obtain ⟨h'⟩ := ih; obtain ⟨a⟩ := hA; obtain ⟨y⟩ := (inferInstance : Nonempty Y)
            exact ⟨History.step h' a y⟩
        exact hn (n + 1)
      exact ciSup_le h
    · have : IsEmpty (History Y A (n + 1)) := ⟨fun | History.step _ a _ => hA ⟨a⟩⟩
      simpa [abstractEstError, iSup_of_empty', Real.sSup_empty] using hc

/-! ### 3. Key Lemmas 2, 3, and 4 (Section 4.3) -/

/-- **Lemma 2 (`lem:P1`, `(AP1)` for abstract MDP)**:
`|𝔼[c_t(S_t, a) | h_t] - c̃_t(ℰ_t(h_t), a)| ≤ F^c_t(η_t)`. -/
theorem lemma_1_ap1 {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [PolishSpace S'] [MeasurableSpace S'] [BorelSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') {FP Fc : ℕ → ℝ → ℝ}
    (hSmooth : AbstractSmoothnessAssumption P φ FP Fc)
    {E : (t : ℕ) → History Y A t → S'} (hFin : FiniteAbstractEstimationError P φ E)
    {t : ℕ} (ht : t < P.horizon) (h : History Y A t) (a : A) :
    |condExpState P t (fun s ↦ P.cost t s a) h - abstractCost P φ t (E t h) a| ≤
      Fc t (abstractEstError P φ E t) := by
  set z := E t h
  have hcost_meas : Measurable (fun s : S ↦ P.cost t s a) :=
    (P.costMeasurable t).comp (measurable_id.prodMk measurable_const)
  have hinner : ∀ s : S,
      |P.cost t s a - abstractCost P φ t z a| ≤ Fc t (dist (φ.phi s) z) := by
    intro s
    have hint_c : Integrable (fun s' : S ↦ P.cost t s' a) (φ.liftKernelC t z) :=
      Integrable.of_bound hcost_meas.aestronglyMeasurable P.costBound
        (.of_forall fun s' ↦ by rw [Real.norm_eq_abs]; exact P.cost_abs_le t ht s' a)
    have hdiff : P.cost t s a - abstractCost P φ t z a =
        ∫ s', (P.cost t s a - P.cost t s' a) ∂φ.liftKernelC t z := by
      dsimp only [abstractCost]
      rw [integral_sub (integrable_const _) hint_c, integral_const]
      simp
    have hae := ae_phi_eq_of_fiber φ.phiMeasurable (φ.liftKernelC_fiber t z)
    calc |P.cost t s a - abstractCost P φ t z a|
        = |∫ s', (P.cost t s a - P.cost t s' a) ∂φ.liftKernelC t z| := by rw [hdiff]
      _ ≤ ∫ s', |P.cost t s a - P.cost t s' a| ∂φ.liftKernelC t z := abs_integral_le_integral_abs
      _ ≤ ∫ _ : S, Fc t (dist (φ.phi s) z) ∂φ.liftKernelC t z := by
          refine integral_mono_ae ((integrable_const _).sub hint_c).abs (integrable_const _) ?_
          filter_upwards [hae] with s' hs'
          have hlip := hSmooth.lip_c t ht s s' a
          rwa [hs'] at hlip
      _ = Fc t (dist (φ.phi s) z) := by simp
  have hint_s : Integrable (fun s : S ↦ P.cost t s a) (beliefState P t h) :=
    Integrable.of_bound hcost_meas.aestronglyMeasurable P.costBound
      (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact P.cost_abs_le t ht s a)
  have hdist_int : Integrable (fun s : S ↦ dist (φ.phi s) z) (beliefState P t h) :=
    hFin.integrable_dist t ht h
  have hconc_int : Integrable (fun s : S ↦ Fc t (dist (φ.phi s) z)) (beliefState P t h) :=
    MeasureTheory.integrable_comp_of_concaveOn_Ici (hSmooth.concave_Fc t ht)
      (hSmooth.mono_Fc t ht) (hSmooth.nonneg_Fc t ht) (fun _ ↦ dist_nonneg) hdist_int
  have hjensen := MeasureTheory.integral_comp_le_of_concaveOn_Ici (hSmooth.concave_Fc t ht)
    (hSmooth.mono_Fc t ht) (hSmooth.nonneg_Fc t ht) (fun _ ↦ dist_nonneg) hdist_int
  have hmono := hSmooth.mono_Fc t ht
    (integral_nonneg fun _ ↦ dist_nonneg)
    (abstractEstError_nonneg P φ hFin ht)
    (condExpState_dist_le_abstractEstError P φ hFin ht h)
  calc |condExpState P t (fun s ↦ P.cost t s a) h - abstractCost P φ t z a|
      = |∫ s, (P.cost t s a - abstractCost P φ t z a) ∂beliefState P t h| := by
          rw [condExpState_apply, integral_sub hint_s (integrable_const _), integral_const]
          simp
    _ ≤ ∫ s, |P.cost t s a - abstractCost P φ t z a| ∂beliefState P t h :=
          abs_integral_le_integral_abs
    _ ≤ ∫ s, Fc t (dist (φ.phi s) z) ∂beliefState P t h :=
          integral_mono (hint_s.sub (integrable_const _)).abs hconc_int hinner
    _ ≤ Fc t (condExpState P t (fun s ↦ dist (φ.phi s) z) h) := hjensen
    _ ≤ Fc t (abstractEstError P φ E t) := hmono

/-- **Lemma 3 (`lem:dWas`)**: single-step `W_1` abstraction distance
`W_1(P^φ_{S,t}(· | s_t, a_t), P̃_t(· | ŝ_t, a_t)) ≤ F^P_t(d_{S̃}(φ(s_t), ŝ_t))`. -/
theorem lemma_2_dWas {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [PolishSpace S'] [MeasurableSpace S'] [BorelSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') {FP Fc : ℕ → ℝ → ℝ}
    (hSmooth : AbstractSmoothnessAssumption P φ FP Fc)
    {t : ℕ} (ht : t + 1 < P.horizon) (s : S) (z : S') (a : A) :
    TauCeti.wassersteinEDist 1
        (abstractedStateKernel P φ t (s, a)) (abstractKernel P φ t (z, a)) ≤
      ENNReal.ofReal (FP t (dist (φ.phi s) z)) := by
  rw [abstractKernel_apply]
  have hae := ae_phi_eq_of_fiber φ.phiMeasurable (φ.liftKernelP_fiber t z)
  calc TauCeti.wassersteinEDist 1 (abstractedStateKernel P φ t (s, a))
          ((Kernel.comap (abstractedStateKernel P φ t) (fun s' : S ↦ (s', a))
            (measurable_id.prodMk measurable_const)) ∘ₘ φ.liftKernelP t z)
      ≤ ∫⁻ s', TauCeti.wassersteinEDist 1 (abstractedStateKernel P φ t (s, a))
          (abstractedStateKernel P φ t (s', a)) ∂φ.liftKernelP t z :=
        MeasureTheory.wassersteinEDist_one_comp_right_le_lintegral _ _ _
    _ ≤ ∫⁻ _ : S, ENNReal.ofReal (FP t (dist (φ.phi s) z)) ∂φ.liftKernelP t z := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with s' hs'
        have hlip := hSmooth.lip_P t ht s s' a
        rwa [hs'] at hlip
    _ = ENNReal.ofReal (FP t (dist (φ.phi s) z)) := by simp

/-- Predictive abstract-state estimate distribution `ψ̂_t(· | h_t, a_t) ∈ Δ(S̃)`
(eq. `eq:hatnu`). -/
def hatPsiKernel {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace A]
    [MeasurableSpace S']
    (P : POMDPModel S Y A) (E : (t : ℕ) → History Y A t → S')
    (t : ℕ) (h : History Y A t) (a : A) : Measure S' :=
  (predObsBelief P t (h, a)).map (fun y' ↦ E (t + 1) (History.step h a y'))

/-- Predictive true abstract-state distribution `ψ̃_t(· | h_t, a_t) ∈ Δ(S̃)`
(eq. `eq:tilde-psi`). -/
def tildePsiKernel {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace A]
    [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    (t : ℕ) (h : History Y A t) (a : A) : Measure S' :=
  (predStateBelief P t (h, a)).map φ.phi

private theorem tildePsiKernel_eq_comp {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace A]
    [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    (t : ℕ) (h : History Y A t) (a : A) :
    tildePsiKernel P φ t h a =
      (Kernel.comap (abstractedStateKernel P φ t) (fun s : S ↦ (s, a))
        (measurable_id.prodMk measurable_const)) ∘ₘ beliefState P t h := by
  ext M hM
  rw [tildePsiKernel, Measure.map_apply φ.phiMeasurable hM, predStateBelief_apply,
    Measure.bind_apply (φ.phiMeasurable hM) (Kernel.aemeasurable _),
    Measure.bind_apply hM (Kernel.aemeasurable _)]
  refine lintegral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  rw [Kernel.comap_apply, Kernel.comap_apply, abstractedStateKernel,
    Kernel.map_apply' _ φ.phiMeasurable _ hM]

/-- **Lemma 4 (`lem:P2`, `(AP2)` for abstract MDP)**:
`W_1(ψ̂_t(· | h_t, a_t), P̃_t(· | ℰ_t(h_t), a_t)) ≤ F^P_t(η_t) + η_{t+1}`. -/
theorem lemma_3_ap2 {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    [PseudoMetricSpace S'] [PolishSpace S'] [MeasurableSpace S'] [BorelSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') {FP Fc : ℕ → ℝ → ℝ}
    (hSmooth : AbstractSmoothnessAssumption P φ FP Fc)
    {E : (t : ℕ) → History Y A t → S'} (hEMeas : ∀ t : ℕ, Measurable (E t))
    (hFin : FiniteAbstractEstimationError P φ E)
    {t : ℕ} (ht : t + 1 < P.horizon) (h : History Y A t) (a : A) :
    TauCeti.wassersteinEDist 1
        (hatPsiKernel P E t h a) (abstractKernel P φ t (E t h, a)) ≤
      ENNReal.ofReal (FP t (abstractEstError P φ E t) + abstractEstError P φ E (t + 1)) := by
  have ht0 : t < P.horizon := by omega
  have hstep_y : Measurable (fun y' : Y ↦ E (t + 1) (History.step h a y')) :=
    (hEMeas (t + 1)).comp
      ((measurable_historyStep t).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have : IsProbabilityMeasure (hatPsiKernel P E t h a) :=
    ⟨by rw [hatPsiKernel, Measure.map_apply hstep_y MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : IsProbabilityMeasure (tildePsiKernel P φ t h a) :=
    ⟨by rw [tildePsiKernel, Measure.map_apply φ.phiMeasurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  -- Step 1: Bound `W_1(ψ̂_t, ψ̃_t) ≤ η_{t+1}` using the predictive joint law `b_{t+1|t}`
  let fPair : S × Y → S' × S' := fun sy' ↦ (E (t + 1) (History.step h a sy'.2), φ.phi sy'.1)
  have hfPair : Measurable fPair :=
    (hstep_y.comp measurable_snd).prodMk (φ.phiMeasurable.comp measurable_fst)
  let π : Measure (S' × S') := (predBelief P t (h, a)).map fPair
  have hπ : TauCeti.IsCoupling π (hatPsiKernel P E t h a) (tildePsiKernel P φ t h a) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hfPair]
      ext M hM
      rw [hatPsiKernel, predObsBelief_apply, Measure.snd,
        Measure.map_apply hstep_y hM, Measure.map_apply measurable_snd (hstep_y hM),
        Measure.map_apply (measurable_fst.comp hfPair) hM]
      rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hfPair]
      ext M hM
      rw [tildePsiKernel, predStateBelief_apply_fst, Measure.fst,
        Measure.map_apply φ.phiMeasurable hM,
        Measure.map_apply measurable_fst (φ.phiMeasurable hM),
        Measure.map_apply (measurable_snd.comp hfPair) hM]
      rfl
  have hterm1 : TauCeti.wassersteinEDist 1
      (hatPsiKernel P E t h a) (tildePsiKernel P φ t h a) ≤
      ENNReal.ofReal (abstractEstError P φ E (t + 1)) := by
    have hle_coup : TauCeti.wassersteinEDist 1
        (hatPsiKernel P E t h a) (tildePsiKernel P φ t h a) ≤
        ∫⁻ w : S' × S', edist w.1 w.2 ∂π := by
      calc TauCeti.wassersteinEDist 1 (hatPsiKernel P E t h a) (tildePsiKernel P φ t h a)
          ≤ eLpNorm (fun w : S' × S' ↦ edist w.1 w.2) 1 π := TauCeti.wassersteinEDist_le hπ 1
        _ = ∫⁻ w : S' × S', edist w.1 w.2 ∂π := by
            rw [eLpNorm_one_eq_lintegral_eNorm (measurable_edist.aestronglyMeasurable)]
            rfl
    have hed_meas : Measurable (fun sy' : S × Y ↦
        edist (E (t + 1) (History.step h a sy'.2)) (φ.phi sy'.1)) :=
      measurable_edist.comp hfPair
    have hdis := lintegral_predBelief_eq P t h a hed_meas
    have hinner_eta : ∀ y' : Y,
        (∫⁻ s', edist (E (t + 1) (History.step h a y')) (φ.phi s')
          ∂beliefState P (t + 1) (History.step h a y')) ≤
          ENNReal.ofReal (abstractEstError P φ E (t + 1)) := by
      intro y'
      set h' := History.step h a y'
      have hint_d := hFin.integrable_dist (t + 1) ht h'
      have heq_ed : (fun s' : S ↦ edist (E (t + 1) h') (φ.phi s')) =
          fun s' : S ↦ ENNReal.ofReal (dist (φ.phi s') (E (t + 1) h')) := by
        funext s'
        rw [edist_comm, edist_dist]
      rw [heq_ed, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_d
        (.of_forall fun _ ↦ dist_nonneg)]
      exact ENNReal.ofReal_le_ofReal (condExpState_dist_le_abstractEstError P φ hFin ht h')
    calc TauCeti.wassersteinEDist 1 (hatPsiKernel P E t h a) (tildePsiKernel P φ t h a)
        ≤ ∫⁻ w : S' × S', edist w.1 w.2 ∂π := hle_coup
      _ = ∫⁻ sy' : S × Y, edist (E (t + 1) (History.step h a sy'.2)) (φ.phi sy'.1)
            ∂predBelief P t (h, a) := lintegral_map measurable_edist hfPair
      _ = ∫⁻ y' : Y, ∫⁻ s' : S, edist (E (t + 1) (History.step h a y')) (φ.phi s')
            ∂beliefState P (t + 1) (History.step h a y') ∂predObsBelief P t (h, a) := hdis
      _ ≤ ∫⁻ _ : Y, ENNReal.ofReal (abstractEstError P φ E (t + 1)) ∂predObsBelief P t (h, a) :=
            lintegral_mono hinner_eta
      _ = ENNReal.ofReal (abstractEstError P φ E (t + 1)) := by simp
  -- Step 2: Bound `W_1(ψ̃_t, P̃_t(· | ℰ_t(h), a)) ≤ F^P_t(η_t)` via Lemma 3 and Jensen
  have hdist_int : Integrable (fun s : S ↦ dist (φ.phi s) (E t h)) (beliefState P t h) :=
    hFin.integrable_dist t ht0 h
  have hconc_int : Integrable (fun s : S ↦ FP t (dist (φ.phi s) (E t h))) (beliefState P t h) :=
    MeasureTheory.integrable_comp_of_concaveOn_Ici (hSmooth.concave_FP t ht)
      (hSmooth.mono_FP t ht) (hSmooth.nonneg_FP t ht) (fun _ ↦ dist_nonneg) hdist_int
  have hjensen := MeasureTheory.integral_comp_le_of_concaveOn_Ici (hSmooth.concave_FP t ht)
    (hSmooth.mono_FP t ht) (hSmooth.nonneg_FP t ht) (fun _ ↦ dist_nonneg) hdist_int
  have hmono := hSmooth.mono_FP t ht
    (integral_nonneg fun _ ↦ dist_nonneg)
    (abstractEstError_nonneg P φ hFin ht0)
    (condExpState_dist_le_abstractEstError P φ hFin ht0 h)
  have hterm2 : TauCeti.wassersteinEDist 1
      (tildePsiKernel P φ t h a) (abstractKernel P φ t (E t h, a)) ≤
      ENNReal.ofReal (FP t (abstractEstError P φ E t)) := by
    rw [tildePsiKernel_eq_comp]
    calc TauCeti.wassersteinEDist 1
            ((Kernel.comap (abstractedStateKernel P φ t) (fun s : S ↦ (s, a))
              (measurable_id.prodMk measurable_const)) ∘ₘ beliefState P t h)
            (abstractKernel P φ t (E t h, a))
        ≤ ∫⁻ s : S, TauCeti.wassersteinEDist 1
            (abstractedStateKernel P φ t (s, a)) (abstractKernel P φ t (E t h, a))
            ∂beliefState P t h :=
          MeasureTheory.wassersteinEDist_one_comp_left_le_lintegral _ _ _
      _ ≤ ∫⁻ s : S, ENNReal.ofReal (FP t (dist (φ.phi s) (E t h))) ∂beliefState P t h :=
          lintegral_mono fun s ↦ lemma_2_dWas P φ hSmooth ht s (E t h) a
      _ = ENNReal.ofReal (∫ s : S, FP t (dist (φ.phi s) (E t h)) ∂beliefState P t h) :=
          (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hconc_int
            (.of_forall fun s ↦ hSmooth.nonneg_FP t ht _ dist_nonneg)).symm
      _ ≤ ENNReal.ofReal (FP t (abstractEstError P φ E t)) :=
          ENNReal.ofReal_le_ofReal (hjensen.trans hmono)
  -- Step 3: Combine via the Wasserstein-1 triangle inequality
  calc TauCeti.wassersteinEDist 1 (hatPsiKernel P E t h a) (abstractKernel P φ t (E t h, a))
      ≤ TauCeti.wassersteinEDist 1 (hatPsiKernel P E t h a) (tildePsiKernel P φ t h a) +
          TauCeti.wassersteinEDist 1 (tildePsiKernel P φ t h a) (abstractKernel P φ t (E t h, a)) :=
        TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _
    _ ≤ ENNReal.ofReal (abstractEstError P φ E (t + 1)) +
          ENNReal.ofReal (FP t (abstractEstError P φ E t)) :=
        add_le_add hterm1 hterm2
    _ = ENNReal.ofReal (FP t (abstractEstError P φ E t) + abstractEstError P φ E (t + 1)) := by
        rw [← ENNReal.ofReal_add (abstractEstError_nonneg P φ hFin ht)
          (hSmooth.nonneg_FP t ht _ (abstractEstError_nonneg P φ hFin ht0)), add_comm]

/-! ### 4. Main Sub-Optimality Theorems (Theorems 1 & 2, Corollary 1, Remark 1) -/

/-- Certainty equivalent policy `μ^ℰ_t(h_t) = π^{M̃}_t(ℰ_t(h_t))` with respect to the abstract MDP
`M̃` and abstract state estimators `{ℰ_t}` (eq. `eq:cert_equiv2`). -/
def abstractCEPolicy {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    (E : (t : ℕ) → History Y A t → S')
    (hSel : SatisfiesMeasurableSelection (abstractMDP P φ))
    (t : ℕ) (h : History Y A t) : A :=
  mdpOptimalPolicy (abstractMDP P φ) hSel t (E t h)

theorem measurable_abstractCEPolicy {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S')
    {E : (t : ℕ) → History Y A t → S'} (hEMeas : ∀ t : ℕ, Measurable (E t))
    (hSel : SatisfiesMeasurableSelection (abstractMDP P φ)) :
    MeasurableHistoryPolicy (abstractCEPolicy P φ E hSel) := fun t ↦
  (measurable_mdpOptimalPolicy (abstractMDP P φ) hSel t).comp (hEMeas t)

/-- **Theorem 2 (`thm:main_theorem2`, Main sub-optimality bound with state abstraction)**:
Under Assumptions 4 (`hSel`), 5 (`hSmooth`), and 6 (`hFin`), setting `ε_t = F^c_t(η_t)` and
`δ_t = F^P_t(η_t) + η_{t+1}`, the certainty equivalent policy `μ^ℰ` satisfies
`W^{P, μ^ℰ}_t(h_t) - W^P_t(h_t) ≤ 2 α_t` in `ℝ≥0∞` (with no finite-Lipschitz guard). -/
theorem theorem_2_main_abstract {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace A] [Nonempty A]
    [PseudoMetricSpace S'] [PolishSpace S'] [MeasurableSpace S'] [BorelSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') {FP Fc : ℕ → ℝ → ℝ}
    {E : (t : ℕ) → History Y A t → S'} (hEMeas : ∀ t : ℕ, Measurable (E t))
    (hSel : SatisfiesMeasurableSelection (abstractMDP P φ))
    (hSmooth : AbstractSmoothnessAssumption P φ FP Fc)
    (hFin : FiniteAbstractEstimationError P φ E)
    {t : ℕ} (ht : t < P.horizon) (h : History Y A t) :
    ENNReal.ofReal
        (pomdpPolicyValue P (abstractCEPolicy P φ E hSel) t h - pomdpOptimalValue P t h) ≤
      2 * aisEBound P.horizon
        (fun τ ↦ Fc τ (abstractEstError P φ E τ))
        (fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1))
        (mdpOptimalValue (abstractMDP P φ) hSel) t := by
  let G : AISGenerator Y A S' :=
    { horizon := P.horizon
      compress := E
      compressMeasurable := hEMeas
      cost := abstractCost P φ
      costMeasurable := measurable_abstractCost P φ
      costBound := P.costBound
      costBound_nonneg := P.costBound_nonneg
      cost_abs_le := (abstractMDP P φ).cost_abs_le
      kernel := abstractKernel P φ
      isMarkovKernel := instIsMarkovAbstractKernel P φ }
  let ε : ℕ → ℝ := fun τ ↦ Fc τ (abstractEstError P φ E τ)
  let δ : ℕ → ℝ := fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1)
  have hAIS : IsAISGenerator P G ε δ :=
    { horizon_eq := rfl
      eps_nonneg := fun τ hτ ↦
        hSmooth.nonneg_Fc τ hτ _ (abstractEstError_nonneg P φ hFin hτ)
      delta_nonneg := fun τ hτ ↦
        add_nonneg
          (hSmooth.nonneg_FP τ hτ _ (abstractEstError_nonneg P φ hFin (by omega)))
          (abstractEstError_nonneg P φ hFin hτ)
      ap1 := fun τ hτ h' a ↦ lemma_1_ap1 P φ hSmooth hFin hτ h' a
      ap2 := fun τ hτ h' a ↦ lemma_3_ap2 P φ hSmooth hEMeas hFin hτ h' a
      measurableSelection := hSel }
  exact theorem_3_ais P G hAIS ht h

/-- Real-valued specialization of `theorem_2_main_abstract` when `δ_τ = 0` or
`Lip(V^{M̃}_{τ+1}) < ∞` for `τ ≥ t`. -/
theorem theorem_2_main_abstract_real {S : Type u₁} {Y : Type u₂} {A : Type u₃} {S' : Type u₄}
    [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace A] [Nonempty A]
    [PseudoMetricSpace S'] [PolishSpace S'] [MeasurableSpace S'] [BorelSpace S']
    (P : POMDPModel S Y A) (φ : StateAbstraction S S') {FP Fc : ℕ → ℝ → ℝ}
    {E : (t : ℕ) → History Y A t → S'} (hEMeas : ∀ t : ℕ, Measurable (E t))
    (hSel : SatisfiesMeasurableSelection (abstractMDP P φ))
    (hSmooth : AbstractSmoothnessAssumption P φ FP Fc)
    (hFin : FiniteAbstractEstimationError P φ E)
    {t : ℕ} (ht : t < P.horizon)
    (hLip : ∀ τ, t ≤ τ → τ + 1 < P.horizon →
      FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1) = 0 ∨
        MeasureTheory.lipENorm (mdpOptimalValue (abstractMDP P φ) hSel (τ + 1)) ≠ ⊤)
    (h : History Y A t) :
    pomdpPolicyValue P (abstractCEPolicy P φ E hSel) t h - pomdpOptimalValue P t h ≤
      2 * aisBound P.horizon
        (fun τ ↦ Fc τ (abstractEstError P φ E τ))
        (fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1))
        (mdpOptimalValue (abstractMDP P φ) hSel) t := by
  have he := theorem_2_main_abstract P φ hEMeas hSel hSmooth hFin ht h
  have heq := aisEBound_eq_ofReal (T := P.horizon)
    (ε := fun τ ↦ Fc τ (abstractEstError P φ E τ))
    (δ := fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1))
    (V := mdpOptimalValue (abstractMDP P φ) hSel) ht
    (fun τ _ hτ ↦ hSmooth.nonneg_Fc τ hτ _ (abstractEstError_nonneg P φ hFin hτ))
    (fun τ _ hτ ↦ add_nonneg
      (hSmooth.nonneg_FP τ hτ _ (abstractEstError_nonneg P φ hFin (by omega)))
      (abstractEstError_nonneg P φ hFin hτ))
    hLip
  have hnonneg : 0 ≤ 2 * aisBound P.horizon
      (fun τ ↦ Fc τ (abstractEstError P φ E τ))
      (fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1))
      (mdpOptimalValue (abstractMDP P φ) hSel) t := by
    refine mul_nonneg (by norm_num) (aisBound_nonneg ht ?_ ?_)
    · exact fun τ _ hτ ↦ hSmooth.nonneg_Fc τ hτ _ (abstractEstError_nonneg P φ hFin hτ)
    · exact fun τ _ hτ ↦ add_nonneg
        (hSmooth.nonneg_FP τ hτ _ (abstractEstError_nonneg P φ hFin (by omega)))
        (abstractEstError_nonneg P φ hFin hτ)
  have hmul_eq :
      ENNReal.ofReal (2 * aisBound P.horizon
          (fun τ ↦ Fc τ (abstractEstError P φ E τ))
          (fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1))
          (mdpOptimalValue (abstractMDP P φ) hSel) t) =
        2 * ENNReal.ofReal (aisBound P.horizon
          (fun τ ↦ Fc τ (abstractEstError P φ E τ))
          (fun τ ↦ FP τ (abstractEstError P φ E τ) + abstractEstError P φ E (τ + 1))
          (mdpOptimalValue (abstractMDP P φ) hSel) t) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [heq, ← hmul_eq] at he
  exact (ENNReal.ofReal_le_ofReal_iff hnonneg).1 he

/-- **Assumption 2 (`ass:lipschitz`)**: concave non-decreasing smoothness moduli `F^P_t, F^c_t` on
the original state space `(S, d_S)`. -/
abbrev SmoothnessAssumption {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) (FP Fc : ℕ → ℝ → ℝ) : Prop :=
  AbstractSmoothnessAssumption P (StateAbstraction.id S) FP Fc

theorem smoothnessAssumption_mk {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) {FP Fc : ℕ → ℝ → ℝ}
    (hConcP : ∀ t < P.horizon, ConcaveOn ℝ (Set.Ici 0) (FP t))
    (hMonoP : ∀ t < P.horizon, MonotoneOn (FP t) (Set.Ici 0))
    (hNonnegP : ∀ t < P.horizon, ∀ x ≥ 0, 0 ≤ FP t x)
    (hConcC : ∀ t < P.horizon, ConcaveOn ℝ (Set.Ici 0) (Fc t))
    (hMonoC : ∀ t < P.horizon, MonotoneOn (Fc t) (Set.Ici 0))
    (hNonnegC : ∀ t < P.horizon, ∀ x ≥ 0, 0 ≤ Fc t x)
    (hLipP : ∀ t, t + 1 < P.horizon → ∀ (s s' : S) (a : A),
      TauCeti.wassersteinEDist 1 (stateKernel P t (s, a)) (stateKernel P t (s', a)) ≤
        ENNReal.ofReal (FP t (dist s s')))
    (hLipC : ∀ t < P.horizon, ∀ (s s' : S) (a : A),
      |P.cost t s a - P.cost t s' a| ≤ Fc t (dist s s')) :
    SmoothnessAssumption P FP Fc where
  concave_FP := fun t ht ↦ hConcP t (by omega)
  mono_FP := fun t ht ↦ hMonoP t (by omega)
  nonneg_FP := fun t ht ↦ hNonnegP t (by omega)
  concave_Fc := hConcC
  mono_Fc := hMonoC
  nonneg_Fc := hNonnegC
  lip_P := fun t ht s s' a ↦ by
    have hk : abstractedStateKernel P (StateAbstraction.id S) t = stateKernel P t := by
      dsimp only [abstractedStateKernel, StateAbstraction.id]
      exact Kernel.map_id (stateKernel P t)
    rw [hk]
    exact hLipP t ht s s' a
  lip_c := hLipC

/-- Worst-case conditional expected state estimation error
`η_t = sup_{h_t} 𝔼[d_S(S_t, ℰ_t(h_t)) | h_t]` (eq. `eq:closeness_assm`). -/
abbrev estError {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) (E : (t : ℕ) → History Y A t → S) (t : ℕ) : ℝ :=
  abstractEstError P (StateAbstraction.id S) E t

theorem estError_eq_iSup {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) (E : (t : ℕ) → History Y A t → S) (t : ℕ) :
    estError P E t = ⨆ h : History Y A t, condExpState P t (fun s ↦ dist s (E t h)) h := by
  exact (by rfl : estError P E t = _)

theorem estError_le {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) {E : (t : ℕ) → History Y A t → S}
    {t : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ h : History Y A t, condExpState P t (fun s ↦ dist s (E t h)) h ≤ c) :
    estError P E t ≤ c :=
  abstractEstError_le P (StateAbstraction.id S) hc h

/-- **Assumption 3 (`ass:finite_eta`)**: finiteness `η_t < ∞` on `(S, d_S)`. -/
abbrev FiniteEstimationError {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) (E : (t : ℕ) → History Y A t → S) : Prop :=
  FiniteAbstractEstimationError P (StateAbstraction.id S) E

theorem finiteEstimationError_mk {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    (P : POMDPModel S Y A) {E : (t : ℕ) → History Y A t → S}
    (hInt : ∀ t < P.horizon, ∀ h : History Y A t,
      Integrable (fun s ↦ dist s (E t h)) (beliefState P t h))
    (hBdd : ∀ t < P.horizon,
      BddAbove (Set.range fun h : History Y A t ↦
        condExpState P t (fun s ↦ dist s (E t h)) h)) :
    FiniteEstimationError P E :=
  (⟨hInt, hBdd⟩ : FiniteEstimationError P E)

/-- Certainty equivalent policy `μ^ℰ_t(h_t) = π^M_t(ℰ_t(h_t))` on the original MDP `M`
(eq. `eq:cert_equiv`). -/
def cePolicy {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [MeasurableSpace S] [MeasurableSpace Y] [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel S Y A) (E : (t : ℕ) → History Y A t → S)
    (hSel : SatisfiesMeasurableSelection P.toMDP)
    (t : ℕ) (h : History Y A t) : A :=
  mdpOptimalPolicy P.toMDP hSel t (E t h)

/-- **Theorem 1 (`thm:main_theorem`, Main sub-optimality bound without state abstraction)**:
Direct specialization of Theorem 2 to `S̃ = S` and `φ(s) = s` in `ℝ≥0∞`. -/
theorem theorem_1_main {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel S Y A) {FP Fc : ℕ → ℝ → ℝ}
    {E : (t : ℕ) → History Y A t → S} (hEMeas : ∀ t : ℕ, Measurable (E t))
    (hSel : SatisfiesMeasurableSelection P.toMDP)
    (hSmooth : SmoothnessAssumption P FP Fc)
    (hFin : FiniteEstimationError P E)
    {t : ℕ} (ht : t < P.horizon) (h : History Y A t) :
    ENNReal.ofReal (pomdpPolicyValue P (cePolicy P E hSel) t h - pomdpOptimalValue P t h) ≤
      2 * aisEBound P.horizon
        (fun τ ↦ Fc τ (estError P E τ))
        (fun τ ↦ FP τ (estError P E τ) + estError P E (τ + 1))
        (mdpOptimalValue P.toMDP hSel) t := by
  dsimp only [estError, SmoothnessAssumption, FiniteEstimationError] at hSmooth hFin ⊢
  have hid : abstractMDP P (StateAbstraction.id S) = P.toMDP := abstractMDP_id P
  have hSel' : SatisfiesMeasurableSelection (abstractMDP P (StateAbstraction.id S)) := by
    rwa [hid]
  have hval_eq :
      mdpOptimalValue (abstractMDP P (StateAbstraction.id S)) hSel' =
        mdpOptimalValue P.toMDP hSel := by
    congr 1
  have hthm := theorem_2_main_abstract P (StateAbstraction.id S) hEMeas hSel' hSmooth hFin ht h
  have hpol : abstractCEPolicy P (StateAbstraction.id S) E hSel' = cePolicy P E hSel := by
    funext τ h'
    dsimp only [abstractCEPolicy, cePolicy]
    congr 1
  rw [hpol, hval_eq] at hthm
  exact hthm

/-- Real-valued specialization of `theorem_1_main` when `δ_τ = 0` or `Lip(V^M_{τ+1}) < ∞` for
`τ ≥ t`. -/
theorem theorem_1_main_real {S : Type u₁} {Y : Type u₂} {A : Type u₃}
    [PseudoMetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace A] [Nonempty A]
    (P : POMDPModel S Y A) {FP Fc : ℕ → ℝ → ℝ}
    {E : (t : ℕ) → History Y A t → S} (hEMeas : ∀ t : ℕ, Measurable (E t))
    (hSel : SatisfiesMeasurableSelection P.toMDP)
    (hSmooth : SmoothnessAssumption P FP Fc)
    (hFin : FiniteEstimationError P E)
    {t : ℕ} (ht : t < P.horizon)
    (hLip : ∀ τ, t ≤ τ → τ + 1 < P.horizon →
      FP τ (estError P E τ) + estError P E (τ + 1) = 0 ∨
        MeasureTheory.lipENorm (mdpOptimalValue P.toMDP hSel (τ + 1)) ≠ ⊤)
    (h : History Y A t) :
    pomdpPolicyValue P (cePolicy P E hSel) t h - pomdpOptimalValue P t h ≤
      2 * aisBound P.horizon
        (fun τ ↦ Fc τ (estError P E τ))
        (fun τ ↦ FP τ (estError P E τ) + estError P E (τ + 1))
        (mdpOptimalValue P.toMDP hSel) t := by
  dsimp only [estError, SmoothnessAssumption, FiniteEstimationError] at hSmooth hFin hLip ⊢
  have hid : abstractMDP P (StateAbstraction.id S) = P.toMDP := abstractMDP_id P
  have hSel' : SatisfiesMeasurableSelection (abstractMDP P (StateAbstraction.id S)) := by
    rwa [hid]
  have hval_eq :
      mdpOptimalValue (abstractMDP P (StateAbstraction.id S)) hSel' =
        mdpOptimalValue P.toMDP hSel := by
    congr 1
  have hLip' : ∀ τ, t ≤ τ → τ + 1 < P.horizon →
      FP τ (abstractEstError P (StateAbstraction.id S) E τ) +
          abstractEstError P (StateAbstraction.id S) E (τ + 1) = 0 ∨
        MeasureTheory.lipENorm
          (mdpOptimalValue (abstractMDP P (StateAbstraction.id S)) hSel' (τ + 1)) ≠ ⊤ := by
    intro τ hτt hτ
    rw [hval_eq]
    exact hLip τ hτt hτ
  have hthm := theorem_2_main_abstract_real P (StateAbstraction.id S) hEMeas hSel' hSmooth hFin
    ht hLip' h
  have hpol : abstractCEPolicy P (StateAbstraction.id S) E hSel' = cePolicy P E hSel := by
    funext τ h'
    dsimp only [abstractCEPolicy, cePolicy]
    congr 1
  rw [hpol, hval_eq] at hthm
  exact hthm

/-! ### 5. Corollary 1 (`cor:eta_zero`): Zero estimation error (`Y_t = S_t`, `ℰ_t(h_t) = φ(s_t)`) -/

/-- Abstract MDP induced directly from an MDP `M` and a state abstraction `φ`. -/
def mdpAbstractMDP {S : Type u₁} {A : Type u₂} {S' : Type u₃}
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace S']
    (M : MDPModel S A) (φ : StateAbstraction S S') : MDPModel S' A where
  horizon := M.horizon
  kernel := fun t ↦ (M.kernel t).map φ.phi ∘ₖ (φ.liftKernelP t ∥ₖ Kernel.id)
  isMarkovKernel := fun t ↦ by
    have : IsMarkovKernel ((M.kernel t).map φ.phi) :=
      Kernel.IsMarkovKernel.map (M.kernel t) φ.phiMeasurable
    exact Kernel.IsMarkovKernel.comp _ _
  cost := fun t z a ↦ ∫ s, M.cost t s a ∂φ.liftKernelC t z
  costMeasurable := fun t ↦ by
    let κ : Kernel (S' × A) S := Kernel.comap (φ.liftKernelC t) Prod.fst measurable_fst
    have hf : StronglyMeasurable (Function.uncurry fun (p : S' × A) (s : S) ↦ M.cost t s p.2) :=
      ((M.costMeasurable t).comp (measurable_snd.prodMk measurable_fst.snd)).stronglyMeasurable
    exact (hf.integral_kernel_prod_right (κ := κ)).measurable
  costBound := M.costBound
  costBound_nonneg := M.costBound_nonneg
  cost_abs_le := fun t ht z a ↦ by
    have hcost_meas : Measurable (fun s : S ↦ M.cost t s a) :=
      (M.costMeasurable t).comp (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun s ↦ M.cost t s a) (φ.liftKernelC t z) :=
      Integrable.of_bound hcost_meas.aestronglyMeasurable M.costBound
        (.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact M.cost_abs_le t ht s a)
    calc |∫ s, M.cost t s a ∂φ.liftKernelC t z|
        ≤ ∫ s, |M.cost t s a| ∂φ.liftKernelC t z := abs_integral_le_integral_abs
      _ ≤ ∫ _ : S, M.costBound ∂φ.liftKernelC t z :=
          integral_mono hint.abs (integrable_const _) fun s ↦ M.cost_abs_le t ht s a
      _ = M.costBound := by simp

private lemma mdpAbstractMDP_zero_bounds {S : Type u₁} {A : Type u₂} {S' : Type u₃}
    [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [PseudoMetricSpace S'] [PolishSpace S'] [MeasurableSpace S'] [BorelSpace S']
    (M : MDPModel S A) (φ : StateAbstraction S S') {FP Fc : ℕ → ℝ → ℝ}
    (hLipC : ∀ t < M.horizon, ∀ s s' a,
      |M.cost t s a - M.cost t s' a| ≤ Fc t (dist (φ.phi s) (φ.phi s')))
    (hLipP : ∀ t, t + 1 < M.horizon → ∀ s s' a,
      TauCeti.wassersteinEDist 1 ((M.kernel t (s, a)).map φ.phi) ((M.kernel t (s', a)).map φ.phi) ≤
        ENNReal.ofReal (FP t (dist (φ.phi s) (φ.phi s'))))
    (hSelAbs : SatisfiesMeasurableSelection (mdpAbstractMDP M φ)) :
    ∀ (k t : ℕ), t < M.horizon → M.horizon - t = k + 1 →
      (∀ τ, t ≤ τ → τ + 1 < M.horizon →
        max 0 (FP τ 0) = 0 ∨
          MeasureTheory.lipENorm (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs (τ + 1)) ≠ ⊤) →
      ∀ (s : S),
        (mdpPolicyValue M
            (fun τ s' ↦ mdpOptimalPolicy (mdpAbstractMDP M φ) hSelAbs τ (φ.phi s')) t s -
          mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs t (φ.phi s) ≤
            aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
              (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t) ∧
        (∀ (π : MarkovPolicy S A), MeasurableMarkovPolicy π →
          mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs t (φ.phi s) - mdpPolicyValue M π t s ≤
            aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
              (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t) := by
  let M' := mdpAbstractMDP M φ
  let πbar : MarkovPolicy S A := fun τ s' ↦ mdpOptimalPolicy M' hSelAbs τ (φ.phi s')
  have hπbar_meas : MeasurableMarkovPolicy πbar := fun τ ↦
    (measurable_mdpOptimalPolicy M' hSelAbs τ).comp φ.phiMeasurable
  have hap1_det : ∀ t < M.horizon, ∀ s a,
      |M.cost t s a - M'.cost t (φ.phi s) a| ≤ Fc t 0 := by
    intro t ht s a
    have hcost_meas : Measurable (fun s' : S ↦ M.cost t s' a) :=
      (M.costMeasurable t).comp (measurable_id.prodMk measurable_const)
    have hint_c : Integrable (fun s' : S ↦ M.cost t s' a) (φ.liftKernelC t (φ.phi s)) :=
      Integrable.of_bound hcost_meas.aestronglyMeasurable M.costBound
        (.of_forall fun s' ↦ by rw [Real.norm_eq_abs]; exact M.cost_abs_le t ht s' a)
    have hae := ae_phi_eq_of_fiber φ.phiMeasurable (φ.liftKernelC_fiber t (φ.phi s))
    have hdiff : M.cost t s a - M'.cost t (φ.phi s) a =
        ∫ s', (M.cost t s a - M.cost t s' a) ∂φ.liftKernelC t (φ.phi s) := by
      change M.cost t s a - ∫ s', M.cost t s' a ∂φ.liftKernelC t (φ.phi s) = _
      rw [integral_sub (integrable_const _) hint_c, integral_const]
      simp
    calc |M.cost t s a - M'.cost t (φ.phi s) a|
        = |∫ s', (M.cost t s a - M.cost t s' a) ∂φ.liftKernelC t (φ.phi s)| := by rw [hdiff]
      _ ≤ ∫ s', |M.cost t s a - M.cost t s' a| ∂φ.liftKernelC t (φ.phi s) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : S, Fc t 0 ∂φ.liftKernelC t (φ.phi s) := by
          refine integral_mono_ae ((integrable_const _).sub hint_c).abs (integrable_const _) ?_
          filter_upwards [hae] with s' hs'
          have hlip := hLipC t ht s s' a
          rwa [hs', dist_self] at hlip
      _ = Fc t 0 := by simp
  have hap2_det : ∀ t, t + 1 < M.horizon → ∀ s a,
      TauCeti.wassersteinEDist 1 ((M.kernel t (s, a)).map φ.phi) (M'.kernel t (φ.phi s, a)) ≤
        ENNReal.ofReal (max 0 (FP t 0)) := by
    intro t ht s a
    let κa : Kernel S S' :=
      Kernel.comap ((M.kernel t).map φ.phi) (fun s' : S ↦ (s', a))
        (measurable_id.prodMk measurable_const)
    have : IsMarkovKernel ((M.kernel t).map φ.phi) :=
      Kernel.IsMarkovKernel.map (M.kernel t) φ.phiMeasurable
    have : IsMarkovKernel κa := inferInstance
    have hkern : M'.kernel t (φ.phi s, a) = κa ∘ₘ φ.liftKernelP t (φ.phi s) := by
      ext N hN
      change (((M.kernel t).map φ.phi ∘ₖ (φ.liftKernelP t ∥ₖ Kernel.id)) (φ.phi s, a)) N = _
      rw [Kernel.comp_apply' _ _ _ hN,
        Measure.bind_apply hN (Kernel.aemeasurable _),
        Kernel.parallelComp_apply, Kernel.id_apply,
        MeasureTheory.lintegral_prod _ (Kernel.measurable_coe _ hN).aemeasurable]
      refine lintegral_congr_ae (.of_forall fun s' ↦ ?_)
      dsimp only
      have hm : Measurable (fun b : A ↦ ((M.kernel t).map φ.phi) (s', b) N) :=
        (Kernel.measurable_coe ((M.kernel t).map φ.phi) hN).comp
          (measurable_const.prodMk measurable_id)
      rw [lintegral_dirac' a hm, Kernel.comap_apply]
    rw [hkern]
    have hae := ae_phi_eq_of_fiber φ.phiMeasurable (φ.liftKernelP_fiber t (φ.phi s))
    calc TauCeti.wassersteinEDist 1 ((M.kernel t (s, a)).map φ.phi)
            (κa ∘ₘ φ.liftKernelP t (φ.phi s))
        ≤ ∫⁻ s', TauCeti.wassersteinEDist 1 ((M.kernel t (s, a)).map φ.phi)
            (κa s') ∂φ.liftKernelP t (φ.phi s) :=
          MeasureTheory.wassersteinEDist_one_comp_right_le_lintegral _ _ _
      _ ≤ ∫⁻ _ : S, ENNReal.ofReal (max 0 (FP t 0)) ∂φ.liftKernelP t (φ.phi s) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with s' hs'
          dsimp only [κa]
          rw [Kernel.comap_apply]
          have hlip := hLipP t ht s s' a
          rw [hs', dist_self] at hlip
          refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right 0 _))
          simpa only [Kernel.map_apply _ φ.phiMeasurable] using hlip
      _ = ENNReal.ofReal (max 0 (FP t 0)) := by simp
  intro k
  induction k with
  | zero =>
    intro t ht hkt _ s
    have hlast : t + 1 = M.horizon := by omega
    rw [aisBound_last (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0)) _ hlast]
    refine ⟨?_, ?_⟩
    · rw [mdpPolicyValue_eq M πbar ht s, hlast]
      simp only [mdpPolicyValue_horizon, integral_zero, add_zero]
      have hbell := mdpOptimalValue_eq_bellman M' hSelAbs ht (φ.phi s)
      have hv_hor : mdpOptimalValue M' hSelAbs (t + 1) = fun _ ↦ 0 := by
        funext z'; rw [hlast]; exact mdpOptimalValue_horizon M' hSelAbs z'
      rw [hbell, hv_hor]
      simp only [integral_zero, add_zero]
      exact (abs_le.1 (hap1_det t ht s (πbar t s))).2
    · intro π _
      rw [mdpPolicyValue_eq M π ht s, hlast]
      simp only [mdpPolicyValue_horizon, integral_zero, add_zero]
      have hbell_a := mdpOptimalValue_le_bellman M' hSelAbs ht (φ.phi s) (π t s)
      have hv_a_hor : mdpOptimalValue M' hSelAbs (t + 1) = fun _ ↦ 0 := by
        funext z'; rw [hlast]; exact mdpOptimalValue_horizon M' hSelAbs z'
      rw [hv_a_hor] at hbell_a
      simp only [integral_zero, add_zero] at hbell_a
      have hc_le := (abs_le.1 (hap1_det t ht s (π t s))).1
      change mdpOptimalValue M' hSelAbs t (φ.phi s) - M.cost t s (π t s) ≤ Fc t 0
      linarith
  | succ k ih =>
    intro t ht hkt hLip s
    have ht1 : t + 1 < M.horizon := by omega
    have hkt1 : M.horizon - (t + 1) = k + 1 := by omega
    rw [aisBound_step (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0)) _ ht1]
    have hV_meas : Measurable (mdpOptimalValue M' hSelAbs (t + 1)) :=
      measurable_mdpOptimalValue M' hSelAbs (t + 1)
    have hV_bdd : ∀ z', |mdpOptimalValue M' hSelAbs (t + 1) z'| ≤
        ((M'.horizon - (t + 1) : ℕ) : ℝ) * M'.costBound :=
      abs_mdpOptimalValue_le M' hSelAbs (t + 1)
    have hkr : ∀ a : A,
        |∫ s', mdpOptimalValue M' hSelAbs (t + 1) (φ.phi s') ∂M.kernel t (s, a) -
          ∫ z', mdpOptimalValue M' hSelAbs (t + 1) z' ∂M'.kernel t (φ.phi s, a)| ≤
        max 0 (FP t 0) * lipConst (mdpOptimalValue M' hSelAbs (t + 1)) := by
      intro a
      rw [← integral_map φ.phiMeasurable.aemeasurable hV_meas.aestronglyMeasurable]
      have hint1 :
          Integrable (mdpOptimalValue M' hSelAbs (t + 1)) ((M.kernel t (s, a)).map φ.phi) :=
        Integrable.of_bound hV_meas.aestronglyMeasurable
          (((M'.horizon - (t + 1) : ℕ) : ℝ) * M'.costBound)
          (.of_forall fun z' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd z')
      have hint2 : Integrable (mdpOptimalValue M' hSelAbs (t + 1)) (M'.kernel t (φ.phi s, a)) :=
        Integrable.of_bound hV_meas.aestronglyMeasurable
          (((M'.horizon - (t + 1) : ℕ) : ℝ) * M'.costBound)
          (.of_forall fun z' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd z')
      exact abs_integral_sub_integral_le_lipConst_of_wassersteinEDist_one_le
        hint1 hint2 (le_max_left 0 _) (hap2_det t ht1 s a) (hLip t le_rfl ht1)
    refine ⟨?_, ?_⟩
    · rw [mdpPolicyValue_eq M πbar ht s, mdpOptimalValue_eq_bellman M' hSelAbs ht (φ.phi s)]
      have hc_le := (abs_le.1 (hap1_det t ht s (πbar t s))).2
      have hkr_le := (abs_le.1 (hkr (πbar t s))).2
      have hint_w : Integrable (mdpPolicyValue M πbar (t + 1)) (M.kernel t (s, πbar t s)) :=
        Integrable.of_bound (measurable_mdpPolicyValue M hπbar_meas (t + 1)).aestronglyMeasurable
          (((M.horizon - (t + 1) : ℕ) : ℝ) * M.costBound)
          (.of_forall fun s' ↦ by
            rw [Real.norm_eq_abs]; exact abs_mdpPolicyValue_le M hπbar_meas (t + 1) s')
      have hint_v : Integrable (fun s' ↦ mdpOptimalValue M' hSelAbs (t + 1) (φ.phi s'))
          (M.kernel t (s, πbar t s)) :=
        Integrable.of_bound (hV_meas.comp φ.phiMeasurable).aestronglyMeasurable
          (((M'.horizon - (t + 1) : ℕ) : ℝ) * M'.costBound)
          (.of_forall fun s' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd _)
      have hfut : ∫ s', mdpPolicyValue M πbar (t + 1) s' ∂M.kernel t (s, πbar t s) -
            ∫ s', mdpOptimalValue M' hSelAbs (t + 1) (φ.phi s') ∂M.kernel t (s, πbar t s) ≤
          aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
            (mdpOptimalValue M' hSelAbs) (t + 1) := by
        rw [← integral_sub hint_w hint_v]
        calc ∫ s', (mdpPolicyValue M πbar (t + 1) s' -
              mdpOptimalValue M' hSelAbs (t + 1) (φ.phi s')) ∂M.kernel t (s, πbar t s)
            ≤ ∫ _ : S, aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
                (mdpOptimalValue M' hSelAbs) (t + 1) ∂M.kernel t (s, πbar t s) :=
              integral_mono (hint_w.sub hint_v) (integrable_const _) fun s' ↦
                (ih (t + 1) ht1 hkt1 (fun τ hτ ↦ hLip τ (by omega)) s').1
          _ = aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
                (mdpOptimalValue M' hSelAbs) (t + 1) := by simp
      dsimp only [πbar] at hc_le hkr_le hfut ⊢
      linarith
    · intro π hπ
      rw [mdpPolicyValue_eq M π ht s]
      have hbell_a := mdpOptimalValue_le_bellman M' hSelAbs ht (φ.phi s) (π t s)
      have hc_le := (abs_le.1 (hap1_det t ht s (π t s))).1
      have hkr_le := (abs_le.1 (hkr (π t s))).1
      have hint_v : Integrable (fun s' ↦ mdpOptimalValue M' hSelAbs (t + 1) (φ.phi s'))
          (M.kernel t (s, π t s)) :=
        Integrable.of_bound (hV_meas.comp φ.phiMeasurable).aestronglyMeasurable
          (((M'.horizon - (t + 1) : ℕ) : ℝ) * M'.costBound)
          (.of_forall fun s' ↦ by rw [Real.norm_eq_abs]; exact hV_bdd _)
      have hint_pi : Integrable (mdpPolicyValue M π (t + 1)) (M.kernel t (s, π t s)) :=
        Integrable.of_bound (measurable_mdpPolicyValue M hπ (t + 1)).aestronglyMeasurable
          (((M.horizon - (t + 1) : ℕ) : ℝ) * M.costBound)
          (.of_forall fun s' ↦ by
            rw [Real.norm_eq_abs]; exact abs_mdpPolicyValue_le M hπ (t + 1) s')
      have hfut : ∫ s', mdpOptimalValue M' hSelAbs (t + 1) (φ.phi s') ∂M.kernel t (s, π t s) -
            ∫ s', mdpPolicyValue M π (t + 1) s' ∂M.kernel t (s, π t s) ≤
          aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
            (mdpOptimalValue M' hSelAbs) (t + 1) := by
        rw [← integral_sub hint_v hint_pi]
        calc ∫ s', (mdpOptimalValue M' hSelAbs (t + 1) (φ.phi s') -
              mdpPolicyValue M π (t + 1) s') ∂M.kernel t (s, π t s)
            ≤ ∫ _ : S, aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
                (mdpOptimalValue M' hSelAbs) (t + 1) ∂M.kernel t (s, π t s) :=
              integral_mono (hint_v.sub hint_pi) (integrable_const _) fun s' ↦
                (ih (t + 1) ht1 hkt1 (fun τ hτ ↦ hLip τ (by omega)) s').2 π hπ
          _ = aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
                (mdpOptimalValue M' hSelAbs) (t + 1) := by simp
      change mdpOptimalValue M' hSelAbs t (φ.phi s) -
          (M.cost t s (π t s) + ∫ s', mdpPolicyValue M π (t + 1) s' ∂M.kernel t (s, π t s)) ≤
          Fc t 0 + max 0 (FP t 0) * lipConst (mdpOptimalValue M' hSelAbs (t + 1)) +
            aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
              (mdpOptimalValue M' hSelAbs) (t + 1)
      linarith

/-- Real-valued specialization of `corollary_1_eta_zero` when `max 0 (F^P_τ(0)) = 0` or
`Lip(V^{M̃}_{τ+1}) < ∞` for `τ ≥ t` (requiring only `hSelAbs`, with no measurable-selection
assumption on `M`). -/
theorem corollary_1_eta_zero_real {S : Type u₁} {A : Type u₂} {S' : Type u₃}
    [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [PseudoMetricSpace S'] [PolishSpace S'] [MeasurableSpace S'] [BorelSpace S']
    (M : MDPModel S A) (φ : StateAbstraction S S') {FP Fc : ℕ → ℝ → ℝ}
    (hLipC : ∀ t < M.horizon, ∀ s s' a,
      |M.cost t s a - M.cost t s' a| ≤ Fc t (dist (φ.phi s) (φ.phi s')))
    (hLipP : ∀ t, t + 1 < M.horizon → ∀ s s' a,
      TauCeti.wassersteinEDist 1 ((M.kernel t (s, a)).map φ.phi) ((M.kernel t (s', a)).map φ.phi) ≤
        ENNReal.ofReal (FP t (dist (φ.phi s) (φ.phi s'))))
    (hSelAbs : SatisfiesMeasurableSelection (mdpAbstractMDP M φ))
    {t : ℕ} (ht : t < M.horizon)
    (hLip : ∀ τ, t ≤ τ → τ + 1 < M.horizon →
      max 0 (FP τ 0) = 0 ∨
        MeasureTheory.lipENorm (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs (τ + 1)) ≠ ⊤)
    (s : S) :
    mdpPolicyValue M
        (fun τ s' ↦ mdpOptimalPolicy (mdpAbstractMDP M φ) hSelAbs τ (φ.phi s')) t s -
        mdpInfOptimalValue M t s ≤
      2 * aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
        (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t := by
  have hk : M.horizon - t = (M.horizon - (t + 1)) + 1 := by omega
  have h := mdpAbstractMDP_zero_bounds M φ hLipC hLipP hSelAbs (M.horizon - (t + 1)) t ht hk hLip s
  have hlow : mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs t (φ.phi s) -
      aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
        (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t ≤
      mdpInfOptimalValue M t s := by
    refine le_mdpInfOptimalValue M t s fun π hπ ↦ ?_
    linarith [h.2 π hπ]
  linarith [h.1]

/-- **Corollary 1 (`cor:eta_zero`, Finite-horizon abstract-MDP policy transfer bound)**:
Under Assumptions 4 (`hSelAbs`) and 5 (`hLipC`, `hLipP`) alone (with no measurable-selection
assumption on `M` and no finite-Lipschitz guard), the lifted abstract optimal policy
`π̄_t(s) = π^{M̃}_t(φ(s))` satisfies `V^{M, π̄}_t(s) - V^M_t(s) ≤ 2 α_t` in `ℝ≥0∞` with
`ε_t = F^c_t(0)` and `δ_t = F^P_t(0)`. -/
theorem corollary_1_eta_zero {S : Type u₁} {A : Type u₂} {S' : Type u₃}
    [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [PseudoMetricSpace S'] [PolishSpace S'] [MeasurableSpace S'] [BorelSpace S']
    (M : MDPModel S A) (φ : StateAbstraction S S') {FP Fc : ℕ → ℝ → ℝ}
    (hLipC : ∀ t < M.horizon, ∀ s s' a,
      |M.cost t s a - M.cost t s' a| ≤ Fc t (dist (φ.phi s) (φ.phi s')))
    (hLipP : ∀ t, t + 1 < M.horizon → ∀ s s' a,
      TauCeti.wassersteinEDist 1 ((M.kernel t (s, a)).map φ.phi) ((M.kernel t (s', a)).map φ.phi) ≤
        ENNReal.ofReal (FP t (dist (φ.phi s) (φ.phi s'))))
    (hSelAbs : SatisfiesMeasurableSelection (mdpAbstractMDP M φ))
    {t : ℕ} (ht : t < M.horizon) (s : S) :
    ENNReal.ofReal
        (mdpPolicyValue M
            (fun τ s' ↦ mdpOptimalPolicy (mdpAbstractMDP M φ) hSelAbs τ (φ.phi s')) t s -
          mdpInfOptimalValue M t s) ≤
      2 * aisEBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ FP τ 0)
        (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t := by
  have heq_ebound :
      aisEBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ FP τ 0)
        (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t =
      aisEBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
        (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t := by
    rw [aisEBound_of_lt _ _ _ ht, aisEBound_of_lt _ _ _ ht]
    congr 1
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hof : ENNReal.ofReal (FP τ 0) = ENNReal.ofReal (max 0 (FP τ 0)) := by
      by_cases h : 0 ≤ FP τ 0
      · rw [max_eq_right h]
      · have hle : FP τ 0 ≤ 0 := le_of_not_ge h
        rw [max_eq_left hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
    rw [hof]
  rw [heq_ebound]
  by_cases htop :
      aisEBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
        (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t = ⊤
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  · have hLip : ∀ τ, t ≤ τ → τ + 1 < M.horizon →
        max 0 (FP τ 0) = 0 ∨
          MeasureTheory.lipENorm (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs (τ + 1)) ≠ ⊤ :=
      aisEBound_ne_top_imp htop ht fun _ _ _ ↦ le_max_left 0 _
    have hreal := corollary_1_eta_zero_real M φ hLipC hLipP hSelAbs ht hLip s
    have hFc_nonneg : ∀ τ, t ≤ τ → τ < M.horizon → 0 ≤ Fc τ 0 := by
      intro τ _ hτ
      have hc := hLipC τ hτ s s (Classical.arbitrary A)
      simpa using hc
    have heq := aisEBound_eq_ofReal (T := M.horizon) (ε := fun τ ↦ Fc τ 0)
      (δ := fun τ ↦ max 0 (FP τ 0)) (V := mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs)
      ht hFc_nonneg (fun _ _ _ ↦ le_max_left 0 _) hLip
    calc ENNReal.ofReal (mdpPolicyValue M
          (fun τ s' ↦ mdpOptimalPolicy (mdpAbstractMDP M φ) hSelAbs τ (φ.phi s')) t s -
          mdpInfOptimalValue M t s)
        ≤ ENNReal.ofReal (2 * aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
            (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = 2 * ENNReal.ofReal (aisBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
            (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ = 2 * aisEBound M.horizon (fun τ ↦ Fc τ 0) (fun τ ↦ max 0 (FP τ 0))
            (mdpOptimalValue (mdpAbstractMDP M φ) hSelAbs) t := by rw [heq]

/-! ### 6. Remark 1 (`rem:lip_linear`): Bellman Lipschitz bound & index-typo witness -/

private theorem mdpOptimalValue_lipschitzWith_step {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace A] [Nonempty A]
    (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    (LP Lc : ℕ → ℝ≥0)
    (hLipP : ∀ t, t + 1 < M.horizon → ∀ (s s' : S) (a : A),
      TauCeti.wassersteinEDist 1 (M.kernel t (s, a)) (M.kernel t (s', a)) ≤
        ENNReal.ofReal ((LP t : ℝ) * dist s s'))
    (hLipC : ∀ t < M.horizon, ∀ (s s' : S) (a : A),
      |M.cost t s a - M.cost t s' a| ≤ (Lc t : ℝ) * dist s s')
    {t : ℕ} (ht : t < M.horizon)
    (hfin : MeasureTheory.lipENorm (mdpOptimalValue M hSel (t + 1)) ≠ ⊤) :
    LipschitzWith
      ⟨(Lc t : ℝ) + (LP t : ℝ) * lipConst (mdpOptimalValue M hSel (t + 1)),
        add_nonneg (Lc t).coe_nonneg
          (mul_nonneg (LP t).coe_nonneg (lipConst_nonneg _))⟩
      (mdpOptimalValue M hSel t) := by
  have hV1_meas := measurable_mdpOptimalValue M hSel (t + 1)
  have hV1_bdd := abs_mdpOptimalValue_le M hSel (t + 1)
  set K1 : ℝ := lipConst (mdpOptimalValue M hSel (t + 1))
  have hK1_nonneg : 0 ≤ K1 := lipConst_nonneg _
  have hstep_pt : ∀ (s s' : S) (a : A),
      (M.cost t s a + ∫ y, mdpOptimalValue M hSel (t + 1) y ∂M.kernel t (s, a)) -
      (M.cost t s' a + ∫ y, mdpOptimalValue M hSel (t + 1) y ∂M.kernel t (s', a)) ≤
        ((Lc t : ℝ) + (LP t : ℝ) * K1) * dist s s' := by
    intro s s' a
    by_cases ht1 : t + 1 < M.horizon
    · have hint1 : Integrable (mdpOptimalValue M hSel (t + 1)) (M.kernel t (s, a)) :=
        Integrable.of_bound hV1_meas.aestronglyMeasurable
          (((M.horizon - (t + 1) : ℕ) : ℝ) * M.costBound)
          (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hV1_bdd y)
      have hint2 : Integrable (mdpOptimalValue M hSel (t + 1)) (M.kernel t (s', a)) :=
        Integrable.of_bound hV1_meas.aestronglyMeasurable
          (((M.horizon - (t + 1) : ℕ) : ℝ) * M.costBound)
          (.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hV1_bdd y)
      have hkr := abs_integral_sub_integral_le_lipConst_of_wassersteinEDist_one_le
        hint1 hint2 (mul_nonneg (LP t).coe_nonneg dist_nonneg) (hLipP t ht1 s s' a)
        (Or.inr hfin)
      have hc := (abs_le.1 (hLipC t ht s s' a)).2
      have hi := (abs_le.1 hkr).2
      dsimp only [K1]
      nlinarith
    · have hlast : t + 1 = M.horizon := by omega
      have hv_hor : mdpOptimalValue M hSel (t + 1) = fun _ ↦ 0 := by
        funext y; rw [hlast]; exact mdpOptimalValue_horizon M hSel y
      rw [hv_hor]
      simp only [integral_zero, add_zero]
      have hc := (abs_le.1 (hLipC t ht s s' a)).2
      have hnonneg : 0 ≤ (LP t : ℝ) * K1 * dist s s' :=
        mul_nonneg (mul_nonneg (LP t).coe_nonneg hK1_nonneg) dist_nonneg
      linarith
  let Ktot : ℝ≥0 := ⟨(Lc t : ℝ) + (LP t : ℝ) * K1,
    add_nonneg (Lc t).coe_nonneg (mul_nonneg (LP t).coe_nonneg hK1_nonneg)⟩
  change LipschitzWith Ktot (mdpOptimalValue M hSel t)
  rw [lipschitzWith_iff_dist_le_mul]
  intro s s'
  rw [Real.dist_eq, abs_sub_le_iff]
  have hKtot : (Ktot : ℝ) = (Lc t : ℝ) + (LP t : ℝ) * K1 := rfl
  rw [hKtot]
  refine ⟨?_, ?_⟩
  · set a' := mdpOptimalPolicy M hSel t s'
    have h1 := mdpOptimalValue_le_bellman M hSel ht s a'
    have h2 := mdpOptimalValue_eq_bellman M hSel ht s'
    have h3 := hstep_pt s s' a'
    linarith
  · set a := mdpOptimalPolicy M hSel t s
    have h1 := mdpOptimalValue_le_bellman M hSel ht s' a
    have h2 := mdpOptimalValue_eq_bellman M hSel ht s
    have h3 := hstep_pt s' s a
    rw [dist_comm] at h3
    linarith

/-- Under linear Lipschitz dynamics and cost (`L^P_t`, `L^c_t`), the optimal MDP value function
`V^M_t` is globally Lipschitz (`lipENorm (V^M_t) ≠ ⊤`) at every stage `t ≤ M.horizon`. -/
theorem lipENorm_mdpOptimalValue_ne_top {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace A] [Nonempty A]
    (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    (LP Lc : ℕ → ℝ≥0)
    (hLipP : ∀ t, t + 1 < M.horizon → ∀ (s s' : S) (a : A),
      TauCeti.wassersteinEDist 1 (M.kernel t (s, a)) (M.kernel t (s', a)) ≤
        ENNReal.ofReal ((LP t : ℝ) * dist s s'))
    (hLipC : ∀ t < M.horizon, ∀ (s s' : S) (a : A),
      |M.cost t s a - M.cost t s' a| ≤ (Lc t : ℝ) * dist s s') :
    ∀ {t : ℕ}, t ≤ M.horizon → MeasureTheory.lipENorm (mdpOptimalValue M hSel t) ≠ ⊤ := by
  have hind : ∀ (k t : ℕ), t ≤ M.horizon → M.horizon - t = k →
      MeasureTheory.lipENorm (mdpOptimalValue M hSel t) ≠ ⊤ := by
    intro k
    induction k with
    | zero =>
      intro t ht hkt
      have hhor : t = M.horizon := by omega
      subst hhor
      have hv : mdpOptimalValue M hSel M.horizon = fun _ ↦ 0 := by
        funext s; exact mdpOptimalValue_horizon M hSel s
      rw [hv, MeasureTheory.lipENorm_const]
      exact ENNReal.zero_ne_top
    | succ k ih =>
      intro t ht hkt
      have ht_lt : t < M.horizon := by omega
      have hfin1 := ih (t + 1) (by omega) (by omega)
      have hLipV := mdpOptimalValue_lipschitzWith_step M hSel LP Lc hLipP hLipC ht_lt hfin1
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (MeasureTheory.lipENorm_le_coe.2 hLipV)
  exact fun {t} ht ↦ hind (M.horizon - t) t ht rfl

/-- **Remark 1 (`rem:lip_linear`)**: When `F^P_t(x) = L^P_t x` and `F^c_t(x) = L^c_t x` are linear,
the optimal value functions satisfy `Lip(V^M_t) ≤ L^c_t + L^P_t Lip(V^M_{t+1})` (note the time-`t`
subscript `L^P_t` from Assumption 2 at step `t`; see `remark_1_typo_counterexample`). -/
theorem remark_1_bellman_lipschitz {S : Type u₁} {A : Type u₂}
    [PseudoMetricSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace A] [Nonempty A]
    (M : MDPModel S A) (hSel : SatisfiesMeasurableSelection M)
    (LP Lc : ℕ → ℝ≥0)
    (hLipP : ∀ t, t + 1 < M.horizon → ∀ (s s' : S) (a : A),
      TauCeti.wassersteinEDist 1 (M.kernel t (s, a)) (M.kernel t (s', a)) ≤
        ENNReal.ofReal ((LP t : ℝ) * dist s s'))
    (hLipC : ∀ t < M.horizon, ∀ (s s' : S) (a : A),
      |M.cost t s a - M.cost t s' a| ≤ (Lc t : ℝ) * dist s s')
    {t : ℕ} (ht : t < M.horizon) :
    lipConst (mdpOptimalValue M hSel t) ≤
      (Lc t : ℝ) + (LP t : ℝ) * lipConst (mdpOptimalValue M hSel (t + 1)) := by
  have hfin1 := lipENorm_mdpOptimalValue_ne_top M hSel LP Lc hLipP hLipC (t := t + 1) (by omega)
  exact lipConst_le_of_lipschitzWith
    (mdpOptimalValue_lipschitzWith_step M hSel LP Lc hLipP hLipC ht hfin1)

/-- **Counterexample to the printed `L^P_{t+1}` subscript in Remark 1 (eq. 249)**:
For a 3-stage deterministic MDP on `S = ℝ`, `A = Unit` with strictly positive Lipschitz constants
`L^c_0 = 1/4`, `L^c_1 = 1`, `L^c_2 = 1/4` (`c_t(s, a) = L^c_t * max 0 (min 1 s)`), `s_1 = 4 s_0`
(`L^P_0 = 4 > 0`), and `s_2 = s_1 / 2` (`L^P_1 = 1/2 > 0`), both `t = 0` and `t = 1` are
constrained by `t + 1 < horizon = 3`, `Lip(V^M_1) ≤ 9/8`, and `Lip(V^M_0) ≥ 4`, while
`L^c_0 + L^P_1 Lip(V^M_1) ≤ 13/16 < 4 ≤ Lip(V^M_0)`. -/
theorem remark_1_typo_counterexample :
    ∃ (M : MDPModel ℝ Unit) (hSel : SatisfiesMeasurableSelection M) (LP Lc : ℕ → ℝ≥0),
      M.horizon = 3 ∧
      (∀ t, t + 1 < M.horizon → 0 < (LP t : ℝ)) ∧
      (∀ t < M.horizon, 0 < (Lc t : ℝ)) ∧
      (∀ t, t + 1 < M.horizon → ∀ (s s' : ℝ) (a : Unit),
        TauCeti.wassersteinEDist 1 (M.kernel t (s, a)) (M.kernel t (s', a)) ≤
          ENNReal.ofReal ((LP t : ℝ) * dist s s')) ∧
      (∀ t < M.horizon, ∀ (s s' : ℝ) (a : Unit),
        |M.cost t s a - M.cost t s' a| ≤ (Lc t : ℝ) * dist s s') ∧
      (Lc 0 : ℝ) + (LP 1 : ℝ) * lipConst (mdpOptimalValue M hSel 1) <
        lipConst (mdpOptimalValue M hSel 0) := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min 1 s)
  have hclamp_meas : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hclamp_bdd : ∀ s : ℝ, |clamp s| ≤ 1 := fun s ↦ abs_le.2
    ⟨by have : 0 ≤ clamp s := le_max_left 0 _; linarith, max_le (by norm_num) (min_le_left 1 s)⟩
  have hclamp_lip : LipschitzWith 1 clamp := by
    convert (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id)
      using 1
    · norm_num
    · ext x; simp [clamp]
  let LP : ℕ → ℝ≥0 := fun t ↦ if t = 0 then 4 else 1 / 2
  let Lc : ℕ → ℝ≥0 := fun t ↦ if t = 1 then 1 else 1 / 4
  let M : MDPModel ℝ Unit :=
    { horizon := 3
      kernel := fun t ↦ Kernel.comap (Kernel.deterministic _root_.id measurable_id)
        (fun p : ℝ × Unit ↦ if t = 0 then 4 * p.1 else if t = 1 then p.1 / 2 else 0)
        (by split_ifs <;> [exact measurable_const.mul measurable_fst;
          exact measurable_fst.div_const 2; exact measurable_const])
      isMarkovKernel := fun _ ↦ inferInstance
      cost := fun t s _ ↦ (Lc t : ℝ) * clamp s
      costMeasurable := fun t ↦ measurable_const.mul (hclamp_meas.comp measurable_fst)
      costBound := 1
      costBound_nonneg := zero_le_one
      cost_abs_le := fun t _ s _ ↦ by
        rw [abs_mul, abs_of_nonneg (Lc t).coe_nonneg]
        have hLc_le : (Lc t : ℝ) ≤ 1 := by dsimp only [Lc]; split_ifs <;> norm_num
        calc (Lc t : ℝ) * |clamp s|
            ≤ 1 * 1 := mul_le_mul hLc_le (hclamp_bdd s) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1 }
  have hSel : SatisfiesMeasurableSelection M := by
    intro t _ V hV _
    refine ⟨fun _ ↦ (), measurable_const, ?_, fun s ↦ ?_⟩
    · dsimp only [M]
      simp only [Kernel.comap_apply, Kernel.deterministic_apply, integral_dirac, id_eq]
      refine (measurable_const.mul hclamp_meas).add ?_
      split_ifs
      · exact hV.comp (measurable_const.mul measurable_id)
      · exact hV.comp (measurable_id.div_const 2)
      · exact measurable_const
    · rw [show (Set.range fun a : Unit ↦ M.cost t s a + ∫ s', V s' ∂M.kernel t (s, a)) =
          {M.cost t s () + ∫ s', V s' ∂M.kernel t (s, ())} by
        ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨⟨⟩, rfl⟩; rfl, by rintro rfl; exact ⟨(), rfl⟩⟩]
      exact isGLB_singleton
  have hLP : ∀ t, t + 1 < M.horizon → ∀ (s s' : ℝ) (a : Unit),
      TauCeti.wassersteinEDist 1 (M.kernel t (s, a)) (M.kernel t (s', a)) ≤
        ENNReal.ofReal ((LP t : ℝ) * dist s s') := by
    intro t ht s s' _
    have hcase : t = 0 ∨ t = 1 := by dsimp only [M] at ht; omega
    rcases hcase with rfl | rfl
    · simp only [M, LP, ↓reduceIte, NNReal.coe_ofNat, Kernel.comap_apply,
        Kernel.deterministic_apply, id_eq]
      rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq,
        show |4 * s - 4 * s'| = 4 * dist s s' by
          rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]]
    · simp only [M, LP, one_ne_zero, ↓reduceIte, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
        Kernel.comap_apply, Kernel.deterministic_apply, id_eq]
      rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq,
        show |s / 2 - s' / 2| = (1 / 2 : ℝ) * dist s s' by
          rw [Real.dist_eq, show s / 2 - s' / 2 = (1 / 2 : ℝ) * (s - s') by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]]
  have hLc : ∀ t < M.horizon, ∀ (s s' : ℝ) (a : Unit),
      |M.cost t s a - M.cost t s' a| ≤ (Lc t : ℝ) * dist s s' := by
    intro t _ s s' _; dsimp only [M]
    rw [← mul_sub, abs_mul, abs_of_nonneg (Lc t).coe_nonneg]
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
      mul_le_mul_of_nonneg_left (hclamp_lip.dist_le_mul s s') (Lc t).coe_nonneg
  refine ⟨M, hSel, LP, Lc, rfl, fun t _ ↦ by dsimp [LP]; split_ifs <;> norm_num,
    fun t _ ↦ by dsimp [Lc]; split_ifs <;> norm_num, hLP, hLc, ?_⟩
  have hV3 : mdpOptimalValue M hSel 3 = fun _ ↦ 0 := funext (mdpOptimalValue_horizon M hSel)
  have hV2_le : lipConst (mdpOptimalValue M hSel 2) ≤ 1 / 4 := by
    have h := remark_1_bellman_lipschitz M hSel LP Lc hLP hLc (t := 2) (by dsimp [M]; omega)
    rw [hV3, lipConst_apply (f := fun _ : ℝ ↦ (0 : ℝ)), MeasureTheory.lipENorm_const] at h
    simpa [Lc] using h
  have hV1_le : lipConst (mdpOptimalValue M hSel 1) ≤ 9 / 8 := by
    have h := remark_1_bellman_lipschitz M hSel LP Lc hLP hLc (t := 1) (by dsimp [M]; omega)
    rw [show (LP 1 : ℝ) = 1 / 2 by simp [LP], show (Lc 1 : ℝ) = 1 by simp [Lc]] at h; linarith
  have hV2 : ∀ s : ℝ, mdpOptimalValue M hSel 2 s = (1 / 4 : ℝ) * clamp s := fun s ↦ by
    rw [mdpOptimalValue_eq_bellman M hSel (by dsimp [M]; omega) s, hV3]
    simp [M, Lc, Kernel.comap_apply, Kernel.deterministic_apply]
  have hV1 : ∀ s : ℝ, mdpOptimalValue M hSel 1 s =
      clamp s + (1 / 4 : ℝ) * clamp (s / 2) := fun s ↦ by
    rw [mdpOptimalValue_eq_bellman M hSel (by dsimp [M]; omega) s]
    simp only [M, Kernel.comap_apply, Kernel.deterministic_apply, integral_dirac, id_eq]
    rw [hV2]; simp [Lc]
  have hV0 : ∀ s : ℝ, mdpOptimalValue M hSel 0 s =
      (1 / 4 : ℝ) * clamp s + (clamp (4 * s) + (1 / 4 : ℝ) * clamp (4 * s / 2)) := fun s ↦ by
    rw [mdpOptimalValue_eq_bellman M hSel (by dsimp [M]; omega) s]
    simp only [M, Kernel.comap_apply, Kernel.deterministic_apply, integral_dirac, id_eq]
    rw [hV1]; simp [Lc]
  have hnot : ¬ LipschitzWith 4 (mdpOptimalValue M hSel 0) := fun hLip0 ↦ by
    have hd := hLip0.dist_le_mul (1 / 4 : ℝ) (0 : ℝ)
    rw [hV0, hV0] at hd; dsimp only [clamp] at hd; norm_num [Real.dist_eq] at hd
  have hge : (4 : ℝ≥0∞) ≤ MeasureTheory.lipENorm (mdpOptimalValue M hSel 0) :=
    le_iInf₂ fun K hK ↦ by
      by_contra hlt; push Not at hlt
      exact hnot (hK.weaken (le_of_lt (ENNReal.coe_lt_coe.1 hlt)))
  have hne_top : MeasureTheory.lipENorm (mdpOptimalValue M hSel 0) ≠ ⊤ :=
    lipENorm_mdpOptimalValue_ne_top M hSel LP Lc hLP hLc (t := 0) (by dsimp [M]; omega)
  have h4_le : (4 : ℝ) ≤ lipConst (mdpOptimalValue M hSel 0) := by
    rw [lipConst_apply]
    simpa only [show ((4 : ℝ≥0∞)).toReal = (4 : ℝ) by norm_num] using
      ENNReal.toReal_mono hne_top hge
  rw [show (Lc 0 : ℝ) = 1 / 4 by simp [Lc], show (LP 1 : ℝ) = 1 / 2 by simp [LP]]; linarith

end Papers.arxiv_2602_02814
