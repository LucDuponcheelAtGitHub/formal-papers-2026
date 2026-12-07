module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Papers.arxiv_2604_22055.ReplicaExchangeKernels

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Sampler Assumptions and Two-Step Doeblin Minorization (`arXiv:2604.22055v1`)

Defines the repaired cold/hot sampler hypotheses (both local minorization + Harris recurrence and
global Doeblin minorization), constructs fixed-`ε` and `ε`-uniform component tube families around
each manifold component, and proves the core two-step local and global Doeblin minorization
factorizations `Q ∘ R ∘ Q` for replica-exchange kernels on `↥(implicitManifold ξ) × ℝ^n`.

## Main declarations

- `Papers.arxiv_2604_22055.ColdSamplerAssumptions`,
  `Papers.arxiv_2604_22055.HotLocalSamplerAssumptions`,
  `Papers.arxiv_2604_22055.LocalSamplerAssumptions`,
  `Papers.arxiv_2604_22055.HotSamplerAssumptions`,
  `Papers.arxiv_2604_22055.SamplerAssumptions`: repaired component-wise cold minorization and
  local/global ambient hot minorization hypotheses replacing bare irreducibility in
  Assumption 4.1.
- `Papers.arxiv_2604_22055.component_tube_family_of_fixed`,
  `Papers.arxiv_2604_22055.component_tube_family_of_uniform`: positive relaxed-measure mass and
  acceptance-probability lower bounds on component tubes (fixed-`ε` and `ε`-uniform).
- `Papers.arxiv_2604_22055.two_step_indep_minorized_of_exchange`,
  `Papers.arxiv_2604_22055.two_step_indep_minorized_of_exchange_local`: core 2-step global and
  local small-set minorizations of `Q ∘ R ∘ Q` against `jointTargetMeasure V ξ ε`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Assumption 4.1 and Theorems 4.4–4.5.
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace

section SamplerAssumptionsSection

variable {n m : ℕ}

/-- Repaired Assumption 4.1(i) for the cold chain `P_cold` on `↥M`:
reversible with respect to `manifoldTargetMeasure V ξ`, with a finite measurable component
partition `M_comp` of positive `μ`-measure on each of which `P_cold ^ K` is uniformly minorized
with weight `δ_c > 0`. -/
structure ColdSamplerAssumptions
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))) (K : ℕ)
    {M_k : ℕ} (M_comp : Fin M_k → Set (↥(implicitManifold ξ))) (δ_c : ℝ) : Prop where
  /-- Each component `M_comp i` is measurable. -/
  component_measurable : ∀ i, MeasurableSet (M_comp i)
  /-- Components `M_comp i` are pairwise disjoint. -/
  component_disjoint : Pairwise (Disjoint on M_comp)
  /-- The components cover all of `↥(implicitManifold ξ)`. -/
  component_cover : (⋃ i : Fin M_k, M_comp i) = univ
  /-- Each component carries strictly positive target probability mass. -/
  component_pos : ∀ i, 0 < manifoldTargetMeasure V ξ (M_comp i)
  /-- `P_cold` is a Markov kernel. -/
  cold_isMarkov : IsMarkovKernel P_cold
  /-- `P_cold` is reversible with respect to `manifoldTargetMeasure V ξ`. -/
  cold_reversible : P_cold.IsReversible (manifoldTargetMeasure V ξ)
  /-- Strictly positive cold minorization constant `δ_c > 0`. -/
  delta_cold_pos : 0 < δ_c
  /-- `K`-step component-wise Doeblin minorization of `P_cold ^ K` on each `M_comp i`. -/
  cold_component_minorized : ∀ i (q : ↥(implicitManifold ξ)), q ∈ M_comp i →
    ∀ ⦃B : Set (↥(implicitManifold ξ))⦄, MeasurableSet B →
      ENNReal.ofReal δ_c * (manifoldTargetMeasure V ξ).restrict (M_comp i) B ≤ (P_cold ^ K) q B

/-- Local-minorization and Harris-recurrence Assumption 4.1(ii) for the hot chain `P_hot` on `ℝ^n`:
reversible with respect to `relaxedMeasure V ξ ε`, `(P_hot ^ K)` is Harris recurrent wrt
`relaxedMeasure V ξ ε`, and `P_hot ^ K` is locally minorized on every closed ball `closedBall 0 R`.
Satisfied by standard local-proposal RWMH/HMC chains on unbounded `ℝ^n` without global Doeblin. -/
structure HotLocalSamplerAssumptions
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ) :
    Prop where
  /-- `P_hot` is a Markov kernel. -/
  hot_isMarkov : IsMarkovKernel P_hot
  /-- `P_hot` is reversible with respect to `relaxedMeasure V ξ ε`. -/
  hot_reversible : P_hot.IsReversible (relaxedMeasure V ξ ε)
  /-- `P_hot ^ K` is Harris recurrent with respect to `relaxedMeasure V ξ ε`. -/
  hot_harris : (P_hot ^ K).IsHarrisRecurrent (relaxedMeasure V ξ ε)
  /-- `K`-step local minorization of `P_hot ^ K` on every closed ball `closedBall 0 R`. -/
  hot_local_minorized : ∀ R : ℝ, 0 ≤ R →
    ∃ δ_R : ℝ, 0 < δ_R ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ∀ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄, MeasurableSet B →
          ENNReal.ofReal δ_R * (relaxedMeasure V ξ ε).restrict (closedBall 0 R) B ≤
            (P_hot ^ K) x B

/-- Combined local-minorization sampler assumptions at temperature `ε > 0`. -/
structure LocalSamplerAssumptions
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    {M_k : ℕ} (M_comp : Fin M_k → Set (↥(implicitManifold ξ))) (δ_c : ℝ) : Prop where
  /-- Cold-chain component-wise minorization and reversibility. -/
  cold : ColdSamplerAssumptions V ξ P_cold K M_comp δ_c
  /-- Hot-chain Harris recurrence and local ball minorization. -/
  hot : HotLocalSamplerAssumptions V ξ ε P_hot K

/-- Repaired Assumption 4.1(ii) for the hot chain `P_hot` on `ℝ^n`:
reversible with respect to `relaxedMeasure V ξ ε`, with `K`-step global Doeblin minorization
with weight `δ_h > 0`. -/
structure HotSamplerAssumptions
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    (δ_h : ℝ) : Prop where
  /-- `P_hot` is a Markov kernel. -/
  hot_isMarkov : IsMarkovKernel P_hot
  /-- `P_hot` is reversible with respect to `relaxedMeasure V ξ ε`. -/
  hot_reversible : P_hot.IsReversible (relaxedMeasure V ξ ε)
  /-- Strictly positive hot minorization constant `δ_h > 0`. -/
  delta_hot_pos : 0 < δ_h
  /-- `K`-step global Doeblin minorization of `P_hot ^ K` against `relaxedMeasure V ξ ε`. -/
  hot_minorized : IsDoeblinMinorized (P_hot ^ K) δ_h (relaxedMeasure V ξ ε)

/-- Combined repaired sampler assumptions at temperature `ε > 0`. -/
structure SamplerAssumptions
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) (K : ℕ)
    {M_k : ℕ} (M_comp : Fin M_k → Set (↥(implicitManifold ξ))) (δ_c δ_h : ℝ) : Prop where
  /-- Cold-chain component-wise minorization and reversibility. -/
  cold : ColdSamplerAssumptions V ξ P_cold K M_comp δ_c
  /-- Hot-chain global `K`-step Doeblin minorization and reversibility. -/
  hot : HotSamplerAssumptions V ξ ε P_hot K δ_h

/-- Global `K`-step Doeblin minorization on `ℝ^n` implies `HotLocalSamplerAssumptions`. -/
theorem HotSamplerAssumptions.toHotLocalSamplerAssumptions
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} (hε : 0 < ε) (hV : PotentialAssumptions V) (hξ : Continuous ξ)
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ} {δ_h : ℝ}
    (hs : HotSamplerAssumptions V ξ ε P_hot K δ_h) :
    HotLocalSamplerAssumptions V ξ ε P_hot K where
  hot_isMarkov := hs.hot_isMarkov
  hot_reversible := hs.hot_reversible
  hot_harris := by
    have := hs.hot_isMarkov
    have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
      isProbabilityMeasure_relaxedMeasure hV hξ hε
    have hinv : (P_hot ^ K).Invariant (relaxedMeasure V ξ ε) := hs.hot_reversible.invariant.pow K
    refine Kernel.isHarrisRecurrent_of_tendsto_tvDist hinv fun x ↦ ?_
    have htv := hs.hot_minorized.tendsto_tvDist_pow_comp_invariant hs.delta_hot_pos
      (μ := Measure.dirac x) hinv
    simpa only [Measure.dirac_bind (Kernel.measurable _)] using htv
  hot_local_minorized := fun R _ ↦ ⟨δ_h, hs.delta_hot_pos, fun x _ B hB ↦
    (mul_le_mul' le_rfl (Measure.restrict_le_self B)).trans
      (hs.hot_minorized.le_apply x hB)⟩

/-- Global `SamplerAssumptions` imply `LocalSamplerAssumptions`. -/
theorem SamplerAssumptions.toLocalSamplerAssumptions
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} (hε : 0 < ε) (hV : PotentialAssumptions V) (hξ : Continuous ξ)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K M_k : ℕ}
    {M_comp : Fin M_k → Set (↥(implicitManifold ξ))} {δ_c δ_h : ℝ}
    (hs : SamplerAssumptions V ξ ε P_cold P_hot K M_comp δ_c δ_h) :
    LocalSamplerAssumptions V ξ ε P_cold P_hot K M_comp δ_c where
  cold := hs.cold
  hot := hs.hot.toHotLocalSamplerAssumptions hε hV hξ

end SamplerAssumptionsSection

section TubeLowerBoundsAndTwoStepMinorization

variable {n m : ℕ}

private lemma measurable_ind1_m {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (fun x : α ↦ S.indicator (1 : α → ℝ≥0∞) x) :=
  measurable_one.indicator hS

/-- Compact potential and constraint bounds on a closed ball enclosing `M` and its `τ`-neighborhood,
together with a small fixed normal-coordinate radius `r_fix > 0`. -/
private lemma fixed_tube_potential_bounds
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ r_fix R_M V_max V_min Ξ_max : ℝ,
      0 < r_fix ∧ 1 ≤ R_M ∧
      (∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M) ∧
      (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ) ∧
      (∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        ‖normalGrad ξ q v‖ < τ → normalBundleInv ξ (q, v) ∈ closedBall 0 (R_M + τ)) ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ),
        V x ≤ V_max ∧ V_min ≤ V x ∧ ‖ξ x‖ ^ 2 ≤ Ξ_max) := by
  obtain ⟨q_max, _, hq_max_norm⟩ := hM_comp.exists_isMaxOn hM continuous_norm.continuousOn
  obtain ⟨q_ng, _, hq_ng⟩ := hM_comp.exists_isMaxOn hM
    (continuous_normalGrad hξ.smooth).norm.continuousOn
  obtain ⟨R_M, hR_M_ge1, hq_max_R⟩ : ∃ R_M : ℝ, 1 ≤ R_M ∧ ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M :=
    ⟨max ‖q_max‖ 1, le_max_right _ _, fun q hq ↦ (hq_max_norm hq).trans (le_max_left _ _)⟩
  obtain ⟨B_grad, hB_grad, hq_ng_B⟩ : ∃ B_grad : ℝ, 0 < B_grad ∧
      ∀ q ∈ implicitManifold ξ, ‖normalGrad ξ q‖ ≤ B_grad :=
    ⟨max ‖normalGrad ξ q_ng‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun q hq ↦ (hq_ng hq).trans (le_max_left _ _)⟩
  obtain ⟨r_fix, hr_fix, hng_small⟩ : ∃ r_fix : ℝ, 0 < r_fix ∧
      ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ := by
    refine ⟨τ / (2 * B_grad), div_pos hτ (by positivity), fun q hq v hv ↦ ?_⟩
    calc ‖normalGrad ξ q v‖ ≤ ‖normalGrad ξ q‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B_grad * (τ / (2 * B_grad)) := mul_le_mul (hq_ng_B q hq) hv (norm_nonneg _) hB_grad.le
      _ = τ / 2 := by field_simp [hB_grad.ne']
      _ < τ := half_lt_self hτ
  have hK_ne : (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ)).Nonempty :=
    ⟨0, by
      simp only [mem_closedBall, dist_self]
      exact add_nonneg (zero_le_one.trans hR_M_ge1) hτ.le⟩
  have hK_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ)) :=
    isCompact_closedBall 0 (R_M + τ)
  obtain ⟨x_Vmax, _, hx_Vmax⟩ := hK_comp.exists_isMaxOn hK_ne hV.smooth.continuous.continuousOn
  obtain ⟨x_Vmin, _, hx_Vmin⟩ := hK_comp.exists_isMinOn hK_ne hV.smooth.continuous.continuousOn
  obtain ⟨x_ξmax, _, hx_ξmax⟩ := hK_comp.exists_isMaxOn hK_ne
    (hξ.smooth.continuous.norm.pow 2).continuousOn
  refine ⟨r_fix, R_M, V x_Vmax, V x_Vmin, ‖ξ x_ξmax‖ ^ 2, hr_fix, hR_M_ge1, hq_max_R, hng_small,
    fun q hq v hv ↦ ?_, fun x hx ↦ ⟨hx_Vmax hx, hx_Vmin hx, hx_ξmax hx⟩⟩
  simp only [mem_closedBall, dist_zero_right, normalBundleInv_def]
  calc ‖q + normalGrad ξ q v‖ ≤ ‖q‖ + ‖normalGrad ξ q v‖ := norm_add_le _ _
    _ ≤ R_M + τ := add_le_add (hq_max_R q hq) hv.le

/-- Compact positive lower bound on `tubularJac` over the fixed normal ball `‖v‖ ≤ r_fix`. -/
private lemma fixed_tube_tubularJac_bound
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) {τ : ℝ}
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {r_fix : ℝ} (hr_fix : 0 < r_fix)
    (hng_small : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ) :
    ∃ c_J_tub : ℝ, 0 < c_J_tub ∧
      ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
        v ∈ closedBall 0 r_fix → c_J_tub ≤ tubularJac ξ q v := by
  let P_ball : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    implicitManifold ξ ×ˢ closedBall 0 r_fix
  have hP_comp : IsCompact P_ball := hM_comp.prod (isCompact_closedBall 0 r_fix)
  have ⟨q₀, hq₀⟩ := hM
  have hP_ne : P_ball.Nonempty := ⟨(q₀, 0), hq₀, mem_closedBall_self hr_fix.le⟩
  have hjac_cont_P : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      tubularJac ξ p.1 p.2) P_ball :=
    (continuousOn_tubularJac hξ).mono (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hP_comp.exists_isMinOn hP_ne hjac_cont_P
  have hc_J_tub : 0 < tubularJac ξ p_min.1 p_min.2 :=
    hjac p_min.1 hp_min_mem.1 p_min.2
      (hng_small p_min.1 hp_min_mem.1 p_min.2
        (by simpa [mem_closedBall, dist_zero_right] using hp_min_mem.2))
  refine ⟨tubularJac ξ p_min.1 p_min.2, hc_J_tub, fun q hq v hv ↦ ?_⟩
  have hmem : (q, v) ∈ P_ball := ⟨hq, hv⟩
  exact hp_min hmem

/-- Compact positive lower bound on `exactExchangeJac` over `M × T_M`. -/
private lemma fixed_tube_exchangeJac_bound
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {r_fix : ℝ} (hr_fix : 0 < r_fix)
    (hng_small : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r_fix → ‖normalGrad ξ q v‖ < τ) :
    ∃ c_J_ex : ℝ, 0 < c_J_ex ∧
      ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        z.1 ∈ implicitManifold ξ →
        (∃ q' ∈ implicitManifold ξ, ∃ v : EuclideanSpace ℝ (Fin m),
          ‖v‖ ≤ r_fix ∧ z.2 = normalBundleInv ξ (q', v)) →
        z ∈ involutiveTube ξ τ ∧ c_J_ex ≤ exactExchangeJac ξ z := by
  obtain ⟨_, _, _, _, hleft, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  let P_ball : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    implicitManifold ξ ×ˢ closedBall 0 r_fix
  have hP_comp : IsCompact P_ball := hM_comp.prod (isCompact_closedBall 0 r_fix)
  have ⟨q₀, hq₀⟩ := hM
  have hP_ne : P_ball.Nonempty := ⟨(q₀, 0), hq₀, mem_closedBall_self hr_fix.le⟩
  let T_M : Set (EuclideanSpace ℝ (Fin n)) := normalBundleInv ξ '' P_ball
  have hnb_cont : Continuous (normalBundleInv ξ) := by
    have hng_cont := continuous_normalGrad hξ.smooth
    have hev : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        normalGrad ξ p.1 p.2 := (hng_cont.comp continuous_fst).clm_apply continuous_snd
    exact (continuous_fst.add hev).congr fun p ↦ (normalBundleInv_def ξ p).symm
  have hTM_comp : IsCompact T_M := hP_comp.image hnb_cont
  have hTM_ne : T_M.Nonempty := hP_ne.image _
  have hTM_sub : implicitManifold ξ ×ˢ T_M ⊆ involutiveTube ξ τ := by
    rintro ⟨q, _⟩ ⟨hq, ⟨⟨q', v⟩, ⟨hq', hv⟩, rfl⟩⟩
    have hv' : ‖v‖ ≤ r_fix := by simpa [mem_closedBall, dist_zero_right] using hv
    obtain ⟨hnb, _, hv_eq⟩ := hleft (q', v) hq' (hng_small q' hq' v hv')
    rw [mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach]
    exact ⟨hq, hnb, by simpa [hv_eq] using hng_small q hq v hv'⟩
  have hMT_comp : IsCompact (implicitManifold ξ ×ˢ T_M) := hM_comp.prod hTM_comp
  have hMT_ne : (implicitManifold ξ ×ˢ T_M).Nonempty := hM.prod hTM_ne
  have hex_cont : ContinuousOn (exactExchangeJac ξ) (implicitManifold ξ ×ˢ T_M) :=
    (continuousOn_exactExchangeJac hξ hM hτ hreach hjac).mono hTM_sub
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := hMT_comp.exists_isMinOn hMT_ne hex_cont
  have hc_J_ex : 0 < exactExchangeJac ξ z_min := by
    rcases (mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach).mp
      (hTM_sub hz_min_mem) with ⟨hz1, hz2, hng1⟩
    obtain ⟨hqx, hng2, _⟩ := hright z_min.2 hz2
    rw [exactExchangeJac_def]
    exact div_pos (hjac _ hz1 _ hng1) (hjac _ hqx _ hng2)
  refine ⟨exactExchangeJac ξ z_min, hc_J_ex, fun z hz1 ⟨q', hq', v, hv, hz2⟩ ↦ ?_⟩
  have hz_mem : z ∈ implicitManifold ξ ×ˢ T_M :=
    ⟨hz1, ⟨(q', v), ⟨hq', by simpa [mem_closedBall, dist_zero_right] using hv⟩, hz2.symm⟩⟩
  exact ⟨hTM_sub hz_mem, hz_min hz_mem⟩

/-- Fixed-`ε` positive tube mass and acceptance ratio lower bound on any measurable `A ⊆ M` of
positive surface measure, without requiring small `ε` or exterior coercivity. -/
private lemma exists_fixed_tube_mass_lower_bound
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA_sub : A ⊆ implicitManifold ξ)
    (hA_meas : MeasurableSet A) (hA_pos : 0 < surfaceMeasure n m (implicitManifold ξ) A) :
    ∃ (c_mass c_acc : ℝ) (T_A : Set (EuclideanSpace ℝ (Fin n))),
      0 < c_mass ∧ 0 < c_acc ∧ MeasurableSet T_A ∧
      T_A ⊆ tubularDomain (implicitManifold ξ) τ ∧
      (implicitManifold ξ ×ˢ T_A) ⊆ involutiveTube ξ τ ∧
      (∀ x ∈ T_A, tubularProj ξ x ∈ A) ∧
      ENNReal.ofReal c_mass ≤ relaxedMeasure V ξ ε T_A ∧
      ∀ z ∈ implicitManifold ξ ×ˢ T_A,
        c_acc ≤ exactExchangeJac ξ z ∧
        c_acc ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ z) / unnormProdDensity V ξ ε z := by
  obtain ⟨r_fix, R_M, V_max, V_min, Ξ_max, hr_fix, _, hq_max_R, hng_small, hnb_mem_K,
      hball_bd⟩ :=
    fixed_tube_potential_bounds hξ hM hM_comp hV hτ
  obtain ⟨c_J_tub, hc_J_tub, hc_J_tub_min⟩ :=
    fixed_tube_tubularJac_bound hξ hM hM_comp hjac hr_fix hng_small
  obtain ⟨c_J_ex, hc_J_ex, hTM_bd⟩ :=
    fixed_tube_exchangeJac_bound hξ hM hM_comp hτ hreach hjac hr_fix hng_small
  let K_ball : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 (R_M + τ)
  have hM_mem_K : ∀ q ∈ implicitManifold ξ, q ∈ K_ball := fun q hq ↦ by
    simp only [K_ball, mem_closedBall, dist_zero_right]
    exact (hq_max_R q hq).trans (by linarith)
  have hV_max : ∀ x ∈ K_ball, V x ≤ V_max := fun x hx ↦ (hball_bd x hx).1
  have hV_min : ∀ x ∈ K_ball, V_min ≤ V x := fun x hx ↦ (hball_bd x hx).2.1
  have hΞ_max : ∀ x ∈ K_ball, ‖ξ x‖ ^ 2 ≤ Ξ_max := fun x hx ↦ (hball_bd x hx).2.2
  obtain ⟨_, hP_cont, hv_cont, _, hleft, hright⟩ :=
    tubular_bijection_of_le_federerReachEdist hξ hM hτ hreach
  have hT_meas : MeasurableSet (tubularDomain (implicitManifold ξ) τ) :=
    measurableSet_tubularDomain _ _
  obtain ⟨T_A, hTA_def⟩ : ∃ T_A : Set (EuclideanSpace ℝ (Fin n)),
      T_A = normalBundleInv ξ ''
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) | p.1 ∈ A ∧ ‖p.2‖ ≤ r_fix} :=
    ⟨_, rfl⟩
  let S_A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ tubularDomain (implicitManifold ξ) τ |
      tubularProj ξ x ∈ A ∧ ‖tubularNormalCoord ξ x‖ ≤ r_fix}
  have hTA_eq : T_A = S_A := by
    rw [hTA_def]
    ext x; constructor
    · rintro ⟨⟨q, v⟩, ⟨hqA, hv⟩, rfl⟩
      obtain ⟨hnb, hP, hv_eq⟩ := hleft (q, v) (hA_sub hqA) (hng_small q (hA_sub hqA) v hv)
      exact ⟨hnb, by simpa [hP] using hqA, by simpa [hv_eq] using hv⟩
    · rintro ⟨hxT, hxA, hxv⟩
      exact ⟨(tubularProj ξ x, tubularNormalCoord ξ x), ⟨hxA, hxv⟩, (hright x hxT).2.2⟩
  have hTA_meas : MeasurableSet T_A := by
    let T_τ := tubularDomain (implicitManifold ξ) τ
    let f : T_τ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
      T_τ.domRestrict fun x ↦ (tubularProj ξ x, tubularNormalCoord ξ x)
    have hf_meas : Measurable f := (hP_cont.prodMk hv_cont).domRestrict.measurable
    have himg : T_A = (Subtype.val : T_τ → EuclideanSpace ℝ (Fin n)) ''
        (f ⁻¹' (A ×ˢ closedBall 0 r_fix)) := by
      rw [hTA_eq]
      ext x; constructor
      · intro hx
        refine ⟨⟨x, hx.1⟩, ⟨hx.2.1, ?_⟩, rfl⟩
        dsimp only [f, domRestrict_apply]; rw [mem_closedBall, dist_zero_right]; exact hx.2.2
      · rintro ⟨⟨y, hyT⟩, ⟨hyA, hyBall⟩, rfl⟩
        dsimp only [f, domRestrict_apply] at hyA hyBall
        rw [mem_closedBall, dist_zero_right] at hyBall
        exact ⟨hyT, hyA, hyBall⟩
    rw [himg]
    exact (MeasurableEmbedding.subtype_coe hT_meas).measurableSet_image.mpr
      (hf_meas (hA_meas.prod measurableSet_closedBall))
  have hTA_sub : T_A ⊆ tubularDomain (implicitManifold ξ) τ := by rw [hTA_eq]; exact fun _ hx ↦ hx.1
  have hTA_rep : ∀ x ∈ T_A, ∃ q' ∈ implicitManifold ξ, ∃ v : EuclideanSpace ℝ (Fin m),
      ‖v‖ ≤ r_fix ∧ x = normalBundleInv ξ (q', v) := by
    rw [hTA_def]
    rintro x ⟨⟨q', v⟩, ⟨hqA, hv⟩, rfl⟩
    exact ⟨q', hA_sub hqA, v, hv, rfl⟩
  have hprod_sub : implicitManifold ξ ×ˢ T_A ⊆ involutiveTube ξ τ :=
    fun z hz ↦ (hTM_bd z hz.1 (hTA_rep z.2 hz.2)).1
  let μ_S := surfaceMeasure n m (implicitManifold ξ)
  have hA_lt_top : μ_S A < ⊤ := (measure_mono (subset_univ A)).trans_lt
    (surfaceMeasure_univ_lt_top hξ hM_comp)
  let c_dens : ℝ := Real.exp (-V_max - Ξ_max / ε)
  have hc_dens : 0 < c_dens := Real.exp_pos _
  let c_ball : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin m))).real (closedBall 0 r_fix)
  have hc_ball : 0 < c_ball := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin m)) hr_fix).ne'
    (measure_closedBall_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin m))) (r := r_fix)).ne
  let c_A : ℝ := μ_S.real A
  have hc_A : 0 < c_A := ENNReal.toReal_pos hA_pos.ne' hA_lt_top.ne
  let Z_ε : ℝ := relaxedNormalizer V ξ ε
  have hZ_pos : 0 < Z_ε := relaxedNormalizer_pos hV hξ.smooth.continuous hε
  let c_mass : ℝ := (c_J_tub * c_dens * c_ball * c_A) / Z_ε
  let c_rat : ℝ := Real.exp (-2 * V_max + 2 * V_min - Ξ_max / ε)
  let c_acc : ℝ := min c_J_ex c_rat
  have hc_mass : 0 < c_mass := by positivity
  have hc_acc : 0 < c_acc := lt_min hc_J_ex (Real.exp_pos _)
  have hmass : ENNReal.ofReal c_mass ≤ relaxedMeasure V ξ ε T_A := by
    have hw_meas := measurable_relaxedWeight ε hV.smooth.continuous hξ.smooth.continuous
    obtain ⟨_, hw_eq⟩ := relaxedNormalizer_lintegral_eq hV hξ.smooth.continuous hε
    rw [relaxedMeasure_def, normalizedDensityMeasure_apply _ _ hTA_meas, hw_eq]
    have hnum_eq : ∫⁻ x in T_A, relaxedWeight V ξ ε x ∂volume =
        ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
          T_A.indicator (relaxedWeight V ξ ε) x ∂volume := by
      have h1 : ∫⁻ x in tubularDomain (implicitManifold ξ) τ,
            T_A.indicator (relaxedWeight V ξ ε) x ∂volume =
          ∫⁻ x in T_A ∩ tubularDomain (implicitManifold ξ) τ, relaxedWeight V ξ ε x ∂volume :=
        setLIntegral_indicator hTA_meas (relaxedWeight V ξ ε)
      rw [inter_eq_left.mpr hTA_sub] at h1; exact h1.symm
    have hdis := lintegral_tubularDomain_eq hξ hM hτ hreach hjac (hw_meas.indicator hTA_meas)
    rw [hnum_eq, hdis]
    have hinner_mono : ∀ q ∈ A,
        ENNReal.ofReal (c_J_tub * c_dens) *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) ≤
        ∫⁻ v in {v : EuclideanSpace ℝ (Fin m) | ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q v) *
            T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume := by
      intro q hqA
      have hsub_V : closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix ⊆
          {v | ‖normalGrad ξ q v‖ < τ} := fun v hv ↦
        hng_small q (hA_sub hqA) v (by simpa [mem_closedBall, dist_zero_right] using hv)
      have hpt_ball : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix,
          ENNReal.ofReal (c_J_tub * c_dens) ≤ ENNReal.ofReal (tubularJac ξ q v) *
            T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) := by
        intro v hv
        have hv_le : ‖v‖ ≤ r_fix := by simpa [mem_closedBall, dist_zero_right] using hv
        have hnb_mem : normalBundleInv ξ (q, v) ∈ T_A := by
          rw [hTA_def]; exact ⟨(q, v), ⟨hqA, hv_le⟩, rfl⟩
        have hjac_lo : c_J_tub ≤ tubularJac ξ q v := hc_J_tub_min q (hA_sub hqA) v hv
        have hnb_K : normalBundleInv ξ (q, v) ∈ K_ball :=
          hnb_mem_K q (hA_sub hqA) v (hsub_V hv)
        have hdens_lo : c_dens ≤ Real.exp (-V (normalBundleInv ξ (q, v)) -
            ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε) := by
          refine Real.exp_le_exp.mpr ?_
          have hV_le : V (normalBundleInv ξ (q, v)) ≤ V_max := hV_max _ hnb_K
          have hξ_le : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 ≤ Ξ_max := hΞ_max _ hnb_K
          have hdiv : ‖ξ (normalBundleInv ξ (q, v))‖ ^ 2 / ε ≤ Ξ_max / ε :=
            div_le_div_of_nonneg_right hξ_le hε.le
          linarith
        rw [indicator_of_mem hnb_mem, relaxedWeight_def,
          ← ENNReal.ofReal_mul (tubularJac_nonneg _ _ _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul hjac_lo hdens_lo hc_dens.le
          (tubularJac_nonneg _ _ _))
      have hball_le : ENNReal.ofReal (c_J_tub * c_dens) *
            (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) ≤
          ∫⁻ v in closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix,
            ENNReal.ofReal (tubularJac ξ q v) *
              T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume := by
        rw [← setLIntegral_const (closedBall (0 : EuclideanSpace ℝ (Fin m)) r_fix)
          (ENNReal.ofReal (c_J_tub * c_dens))]
        exact setLIntegral_mono' measurableSet_closedBall hpt_ball
      exact hball_le.trans (lintegral_mono_set hsub_V)
    have houter : ENNReal.ofReal (c_J_tub * c_dens) *
          (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) * μ_S A ≤
        ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
          ENNReal.ofReal (tubularJac ξ q v) *
            T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume ∂μHE[n - m] := by
      calc ENNReal.ofReal (c_J_tub * c_dens) *
            (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) * μ_S A
        _ = (ENNReal.ofReal (c_J_tub * c_dens) *
              (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix)) *
              μHE[n - m] A := by
            dsimp only [μ_S]; rw [surfaceMeasure_def, Measure.restrict_apply hA_meas,
              inter_eq_left.mpr hA_sub]
        _ = ∫⁻ _q in A, ENNReal.ofReal (c_J_tub * c_dens) *
              (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) ∂μHE[n - m] :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ q in A, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q v) *
                T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume
              ∂μHE[n - m] := setLIntegral_mono' hA_meas hinner_mono
        _ ≤ ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q v) *
                T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume
              ∂μHE[n - m] := lintegral_mono_set hA_sub
    have hprod_eq : (ENNReal.ofReal Z_ε)⁻¹ *
          (ENNReal.ofReal (c_J_tub * c_dens) *
            (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) * μ_S A) =
        ENNReal.ofReal c_mass := by
      have hμA_eq : μ_S A = ENNReal.ofReal c_A := (ENNReal.ofReal_toReal hA_lt_top.ne).symm
      have hball_eq : (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) =
          ENNReal.ofReal c_ball :=
        (ENNReal.ofReal_toReal (measure_closedBall_lt_top (μ := volume)
          (x := (0 : EuclideanSpace ℝ (Fin m))) (r := r_fix)).ne).symm
      rw [hμA_eq, hball_eq, ← ENNReal.ofReal_inv_of_pos hZ_pos,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; simp only [c_mass]; field_simp [hZ_pos.ne']
    calc ENNReal.ofReal c_mass
      _ = (ENNReal.ofReal Z_ε)⁻¹ *
            (ENNReal.ofReal (c_J_tub * c_dens) *
              (volume : Measure (EuclideanSpace ℝ (Fin m))) (closedBall 0 r_fix) * μ_S A) :=
          hprod_eq.symm
      _ ≤ (ENNReal.ofReal Z_ε)⁻¹ *
            ∫⁻ q in implicitManifold ξ, ∫⁻ v in {v | ‖normalGrad ξ q v‖ < τ},
              ENNReal.ofReal (tubularJac ξ q v) *
                T_A.indicator (relaxedWeight V ξ ε) (normalBundleInv ξ (q, v)) ∂volume
              ∂μHE[n - m] := by gcongr
  refine ⟨c_mass, c_acc, T_A, hc_mass, hc_acc, hTA_meas, hTA_sub, hprod_sub,
    fun x hx ↦ (hTA_eq ▸ hx).2.1, hmass, fun z hz ↦ ?_⟩
  have hbd := hTM_bd z hz.1 (hTA_rep z.2 hz.2)
  refine ⟨(min_le_left _ _).trans hbd.2, (min_le_right _ _).trans ?_⟩
  have hzD : z ∈ involutiveTube ξ τ := hbd.1
  have hxT := hTA_sub hz.2
  obtain ⟨hqx, _, hx_eq⟩ := hright z.2 hxT
  have hxv_le : ‖tubularNormalCoord ξ z.2‖ ≤ r_fix := (hTA_eq ▸ hz.2).2.2
  let v := tubularNormalCoord ξ z.2
  let x' := normalBundleInv ξ (z.1, v)
  have hS : exchangeMap ξ τ z = (tubularProj ξ z.2, x') := exchangeMap_of_mem hzD
  have hx_K : z.2 ∈ K_ball := by
    rw [← hx_eq]
    exact hnb_mem_K (tubularProj ξ z.2) hqx v (hng_small _ hqx v hxv_le)
  have hx'_K : x' ∈ K_ball := hnb_mem_K z.1 hz.1 v (hng_small z.1 hz.1 v hxv_le)
  have hξ_x' : ‖ξ x'‖ ^ 2 / ε ≤ Ξ_max / ε :=
    div_le_div_of_nonneg_right (hΞ_max _ hx'_K) hε.le
  rw [hS, unnormProdDensity_def, unnormProdDensity_def, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_sub]
  refine Real.exp_le_exp.mpr ?_
  have hV1 : V_min ≤ V z.1 := hV_min _ (hM_mem_K z.1 hz.1)
  have hV2 : V_min ≤ V z.2 := hV_min _ hx_K
  have hV3 : V (tubularProj ξ z.2) ≤ V_max := hV_max _ (hM_mem_K _ hqx)
  have hV4 : V x' ≤ V_max := hV_max _ hx'_K
  have hξ2 : 0 ≤ ‖ξ z.2‖ ^ 2 / ε := div_nonneg (sq_nonneg _) hε.le
  dsimp only; linarith

private lemma nonempty_fin_of_cover
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hM : (implicitManifold ξ).Nonempty)
    {M_k : ℕ} {M_comp : Fin M_k → Set (↥(implicitManifold ξ))}
    (hcov : (⋃ i : Fin M_k, M_comp i) = univ) :
    Nonempty (Fin M_k) := by
  obtain ⟨q₀, hq₀⟩ := hM
  have hu : (⟨q₀, hq₀⟩ : ↥(implicitManifold ξ)) ∈ ⋃ i : Fin M_k, M_comp i := by
    rw [hcov]; exact mem_univ _
  obtain ⟨i, _⟩ := mem_iUnion.mp hu
  exact ⟨i⟩

/-- Fixed-`ε` family of component tubes `T_comp j` on which the relaxed measure and exact exchange
acceptance probability admit uniform positive lower bounds across all components `j : Fin M_k`. -/
theorem component_tube_family_of_fixed
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))} {K M_k : ℕ}
    {M_comp : Fin M_k → Set (↥(implicitManifold ξ))} {δ_c : ℝ}
    (hcold : ColdSamplerAssumptions V ξ P_cold K M_comp δ_c) :
    ∃ (c_mass c_α : ℝ) (T_comp : Fin M_k → Set (EuclideanSpace ℝ (Fin n))),
      0 < c_mass ∧ 0 < c_α ∧ c_α ≤ 1 ∧
      ∀ j : Fin M_k,
        MeasurableSet (T_comp j) ∧
        T_comp j ⊆ tubularDomain (implicitManifold ξ) τ ∧
        (implicitManifold ξ ×ˢ T_comp j) ⊆ involutiveTube ξ τ ∧
        (∀ x ∈ T_comp j, tubularProj ξ x ∈ Subtype.val '' M_comp j) ∧
        ENNReal.ofReal c_mass ≤ relaxedMeasure V ξ ε (T_comp j) ∧
        ∀ z : StateSpace ξ, z.2 ∈ T_comp j →
          ENNReal.ofReal c_α ≤ exactExchangeAcceptProb V ξ τ ε z := by
  classical
  have : Nonempty (Fin M_k) := nonempty_fin_of_cover hM hcold.component_cover
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hemb : MeasurableEmbedding
      (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtype_coe hM_meas
  have hper : ∀ j : Fin M_k, ∃ (cm ca : ℝ) (T_j : Set (EuclideanSpace ℝ (Fin n))),
      0 < cm ∧ 0 < ca ∧ MeasurableSet T_j ∧ T_j ⊆ tubularDomain (implicitManifold ξ) τ ∧
      (implicitManifold ξ ×ˢ T_j) ⊆ involutiveTube ξ τ ∧
      (∀ x ∈ T_j, tubularProj ξ x ∈ Subtype.val '' M_comp j) ∧
      ENNReal.ofReal cm ≤ relaxedMeasure V ξ ε T_j ∧
      ∀ z ∈ implicitManifold ξ ×ˢ T_j,
        ca ≤ exactExchangeJac ξ z ∧
        ca ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ z) / unnormProdDensity V ξ ε z := fun j ↦
    exists_fixed_tube_mass_lower_bound hξ hM hM_comp hV hε hτ hreach hjac
      (Subtype.coe_image_subset (implicitManifold ξ) (M_comp j))
      (hemb.measurableSet_image.mpr (hcold.component_measurable j))
      (surfaceMeasure_image_pos_of_manifoldTargetMeasure_pos hξ.smooth.continuous
        (hcold.component_measurable j) (hcold.component_pos j))
  choose cm ca T_comp hcm hca hT_meas hT_sub hT_tube hT_proj hT_mass hT_acc using hper
  let c_mass : ℝ := Finset.univ.inf' Finset.univ_nonempty cm
  let c_acc : ℝ := Finset.univ.inf' Finset.univ_nonempty ca
  have hc_mass : 0 < c_mass := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hcm j
  have hc_acc : 0 < c_acc := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hca j
  let c_α : ℝ := min 1 (c_acc * c_acc)
  have hc_α : 0 < c_α := lt_min zero_lt_one (mul_pos hc_acc hc_acc)
  refine ⟨c_mass, c_α, T_comp, hc_mass, hc_α, min_le_left _ _, fun j ↦
    ⟨hT_meas j, hT_sub j, hT_tube j, hT_proj j,
      (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ (Finset.mem_univ j))).trans (hT_mass j),
      fun z hz ↦ ?_⟩⟩
  have hz_amb : (z.1.1, z.2) ∈ implicitManifold ξ ×ˢ T_comp j := ⟨z.1.2, hz⟩
  have hzD : z ∈ manifoldInvolutiveTube ξ τ :=
    (mem_manifoldInvolutiveTube_iff).mpr (hT_tube j hz_amb)
  have h1 := (Finset.inf'_le ca (Finset.mem_univ j)).trans (hT_acc j _ hz_amb).1
  have h2 := (Finset.inf'_le ca (Finset.mem_univ j)).trans (hT_acc j _ hz_amb).2
  rw [exactExchangeAcceptProb_of_mem hzD]
  exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (mul_le_mul h2 h1 hc_acc.le
    (div_nonneg (unnormProdDensity_pos _ _ _ _).le (unnormProdDensity_pos _ _ _ _).le)))

/-- Small-`ε` uniform family of `√ε`-scaled component tubes `T_comp j` and global tube `T_all`,
giving `ε`-independent positive lower bounds on relaxed mass and Gram exchange acceptance
probabilities for `ε ∈ Ioc 0 ε₀`. -/
theorem component_tube_family_of_uniform
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))} {K M_k : ℕ}
    {M_comp : Fin M_k → Set (↥(implicitManifold ξ))} {δ_c : ℝ}
    (hcold : ColdSamplerAssumptions V ξ P_cold K M_comp δ_c) :
    ∃ ε₀ c_mass c_α c_mass_all c_acc_all : ℝ,
      0 < ε₀ ∧ 0 < c_mass ∧ 0 < c_α ∧ c_α ≤ 1 ∧ 0 < c_mass_all ∧ 0 < c_acc_all ∧
      ∀ ε ∈ Ioc 0 ε₀,
        ∃ (T_comp : Fin M_k → Set (EuclideanSpace ℝ (Fin n)))
          (T_all : Set (EuclideanSpace ℝ (Fin n))),
          (∀ j : Fin M_k,
            MeasurableSet (T_comp j) ∧
            T_comp j ⊆ tubularDomain (implicitManifold ξ) τ ∧
            (implicitManifold ξ ×ˢ T_comp j) ⊆ involutiveTube ξ τ ∧
            (∀ x ∈ T_comp j, tubularProj ξ x ∈ Subtype.val '' M_comp j) ∧
            ENNReal.ofReal c_mass ≤ relaxedMeasure V ξ ε (T_comp j) ∧
            ∀ z : StateSpace ξ, z.2 ∈ T_comp j →
              ENNReal.ofReal c_α ≤ gramExchangeAcceptProb V ξ τ ε z) ∧
          MeasurableSet T_all ∧
          T_all ⊆ tubularDomain (implicitManifold ξ) τ ∧
          (implicitManifold ξ ×ˢ T_all) ⊆ involutiveTube ξ τ ∧
          ENNReal.ofReal c_mass_all ≤ relaxedMeasure V ξ ε T_all ∧
          (∀ z : StateSpace ξ, z.2 ∈ T_all →
            (manifoldExchangeMap ξ τ z).2 ∈ T_all ∧
            c_acc_all ≤ exactExchangeJac ξ (z.1.1, z.2) ∧
            c_acc_all ≤ gramExchangeJac ξ (z.1.1, z.2) ∧
            c_acc_all ≤ unnormProdDensity V ξ ε (exchangeMap ξ τ (z.1.1, z.2)) /
              unnormProdDensity V ξ ε (z.1.1, z.2)) := by
  classical
  have : Nonempty (Fin M_k) := nonempty_fin_of_cover hM hcold.component_cover
  have hM_meas := (isClosed_implicitManifold hξ.smooth.continuous).measurableSet
  have hemb : MeasurableEmbedding
      (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtype_coe hM_meas
  have hper := fun j : Fin M_k ↦ exists_uniform_sqrt_tube_mass_lower_bound
    hξ hM hM_comp hV hcoer hτ hreach hE_bd
    (Subtype.coe_image_subset (implicitManifold ξ) (M_comp j))
    (hemb.measurableSet_image.mpr (hcold.component_measurable j))
    (surfaceMeasure_image_pos_of_manifoldTargetMeasure_pos hξ.smooth.continuous
      (hcold.component_measurable j) (hcold.component_pos j))
  choose εj rwj cmj caj hεj hrwj hcmj hcaj hpropj using hper
  have hsurf_M_pos : 0 < surfaceMeasure n m (implicitManifold ξ) (implicitManifold ξ) := by
    simpa only [surfaceMeasure_def, Measure.restrict_apply hM_meas, inter_self,
      Measure.restrict_apply MeasurableSet.univ, univ_inter] using surfaceMeasure_univ_pos hξ hM
  obtain ⟨ε_all, rw_all, cm_all, ca_all, hε_all, hrw_all, hcm_all, hca_all, hprop_all⟩ :=
    exists_uniform_sqrt_tube_mass_lower_bound hξ hM hM_comp hV hcoer hτ hreach hE_bd
      Subset.rfl hM_meas hsurf_M_pos
  let ε₀ : ℝ := min ε_all (Finset.univ.inf' Finset.univ_nonempty εj)
  have hε₀ : 0 < ε₀ := lt_min hε_all ((Finset.lt_inf'_iff _).mpr fun j _ ↦ hεj j)
  let c_mass : ℝ := Finset.univ.inf' Finset.univ_nonempty cmj
  let c_acc : ℝ := Finset.univ.inf' Finset.univ_nonempty caj
  have hc_mass : 0 < c_mass := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hcmj j
  have hc_acc : 0 < c_acc := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hcaj j
  let c_α : ℝ := min 1 (c_acc * c_acc)
  have hc_α : 0 < c_α := lt_min zero_lt_one (mul_pos hc_acc hc_acc)
  refine ⟨ε₀, c_mass, c_α, cm_all, ca_all, hε₀, hc_mass, hc_α, min_le_left _ _, hcm_all,
    hca_all, fun ε hε ↦ ?_⟩
  have hε_all_in : ε ∈ Ioc 0 ε_all := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_j_in : ∀ j : Fin M_k, ε ∈ Ioc 0 (εj j) := fun j ↦
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))⟩
  let T_comp : Fin M_k → Set (EuclideanSpace ℝ (Fin n)) := fun j ↦ normalBundleInv ξ ''
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      p.1 ∈ Subtype.val '' M_comp j ∧ ‖p.2‖ ≤ rwj j * Real.sqrt ε}
  let T_all : Set (EuclideanSpace ℝ (Fin n)) := normalBundleInv ξ ''
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
      p.1 ∈ implicitManifold ξ ∧ ‖p.2‖ ≤ rw_all * Real.sqrt ε}
  obtain ⟨hTa_m, hTa_s, hTa_t, hTa_p, hTa_mass, hTa_a⟩ := hprop_all ε hε_all_in
  refine ⟨T_comp, T_all, fun j ↦ ?_, hTa_m, hTa_s, hTa_t, hTa_mass, fun z hz ↦ ?_⟩
  · obtain ⟨hTj_m, hTj_s, hTj_t, hTj_p, hTj_mass, hTj_a⟩ := hpropj j ε (hε_j_in j)
    refine ⟨hTj_m, hTj_s, hTj_t, fun x hx ↦ (hTj_p x hx).1,
      (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ (Finset.mem_univ j))).trans hTj_mass,
      fun z hz ↦ ?_⟩
    have hz_amb : (z.1.1, z.2) ∈ implicitManifold ξ ×ˢ T_comp j := ⟨z.1.2, hz⟩
    have hzD : z ∈ manifoldInvolutiveTube ξ τ := (mem_manifoldInvolutiveTube_iff).mpr (hTj_t hz_amb)
    have ha := hTj_a (z.1.1, z.2) hz_amb
    have h1 := (Finset.inf'_le caj (Finset.mem_univ j)).trans ha.2.1
    have h2 := (Finset.inf'_le caj (Finset.mem_univ j)).trans ha.2.2
    rw [gramExchangeAcceptProb_of_mem hzD]
    exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (mul_le_mul h2 h1 hc_acc.le
      (div_nonneg (unnormProdDensity_pos _ _ _ _).le (unnormProdDensity_pos _ _ _ _).le)))
  · have hz_amb : (z.1.1, z.2) ∈ implicitManifold ξ ×ˢ T_all := ⟨z.1.2, hz⟩
    have hzD : (z.1.1, z.2) ∈ involutiveTube ξ τ := hTa_t hz_amb
    have ha := hTa_a (z.1.1, z.2) hz_amb
    have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach z
    have hS2 : (manifoldExchangeMap ξ τ z).2 =
        normalBundleInv ξ (z.1.1, tubularNormalCoord ξ z.2) := by
      rw [congrArg (Prod.snd : EuclideanSpace ℝ (Fin n) × _ → _) hcoe, exchangeMap_of_mem hzD]
    have hmem_T_all : (manifoldExchangeMap ξ τ z).2 ∈ T_all := by
      rw [hS2]
      exact ⟨(z.1.1, tubularNormalCoord ξ z.2), ⟨z.1.2, (hTa_p z.2 hz).2⟩, rfl⟩
    exact ⟨hmem_T_all, ha.1, ha.2.1, ha.2.2⟩

private lemma prob_measures_of_assumptions
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (manifoldTargetMeasure V ξ) ∧
      IsProbabilityMeasure (relaxedMeasure V ξ ε) ∧
      IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
  ⟨isProbabilityMeasure_manifoldTargetMeasure_of_isCompact hξ hM hM_comp hV.smooth.continuous,
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε,
    isProbabilityMeasure_jointTargetMeasure_of_isCompact hξ hM hM_comp hV hε⟩

/-- Core 2-step minorization factorization: for any Markov kernel `R` with accept-reject lower bound
`α z • δ_{S z}` on `T_comp j`, `Q ∘ₖ (R ∘ₖ Q)` globally minorizes `jointTargetMeasure V ξ ε` with
explicit positive constant `δ_h * (c_α * δ_h * c_mass) * δ_c`. -/
theorem two_step_indep_minorized_of_exchange
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K M_k : ℕ}
    {M_comp : Fin M_k → Set (↥(implicitManifold ξ))} {δ_c δ_h : ℝ}
    (hsamp : SamplerAssumptions V ξ ε P_cold P_hot K M_comp δ_c δ_h)
    {R : Kernel (StateSpace ξ) (StateSpace ξ)}
    {α : StateSpace ξ → ℝ≥0∞} {c_mass c_α : ℝ}
    (hc_mass : 0 < c_mass) (hc_α : 0 < c_α)
    {T_comp : Fin M_k → Set (EuclideanSpace ℝ (Fin n))}
    (hR_lb : ∀ z : StateSpace ξ, ∀ {B : Set (StateSpace ξ)}, MeasurableSet B →
      α z * B.indicator 1 (manifoldExchangeMap ξ τ z) ≤ R z B)
    (hT : ∀ j : Fin M_k,
      MeasurableSet (T_comp j) ∧
      (implicitManifold ξ ×ˢ T_comp j) ⊆ involutiveTube ξ τ ∧
      (∀ x ∈ T_comp j, tubularProj ξ x ∈ Subtype.val '' M_comp j) ∧
      ENNReal.ofReal c_mass ≤ relaxedMeasure V ξ ε (T_comp j) ∧
      ∀ z : StateSpace ξ, z.2 ∈ T_comp j → ENNReal.ofReal c_α ≤ α z) :
    ∀ (z₀ : StateSpace ξ) ⦃B : Set (StateSpace ξ)⦄, MeasurableSet B →
      ENNReal.ofReal (δ_h * (c_α * δ_h * c_mass) * δ_c) * jointTargetMeasure V ξ ε B ≤
        (indepEvolutionKernel P_cold P_hot K ∘ₖ
          (R ∘ₖ indepEvolutionKernel P_cold P_hot K)) z₀ B := by
  have := hsamp.cold.cold_isMarkov
  have := hsamp.hot.hot_isMarkov
  obtain ⟨_, _, _⟩ := prob_measures_of_assumptions hξ hM hM_comp hV hε
  let Q := indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have hS_M := measurable_manifoldExchangeMap hξ hM hτ hreach
  let c_1 : ℝ := c_α * δ_h * c_mass
  have hc_1 : 0 < c_1 := mul_pos (mul_pos hc_α hsamp.hot.delta_hot_pos) hc_mass
  have hstep1 : ∀ z₀ : StateSpace ξ, ∀ j : Fin M_k,
      ENNReal.ofReal c_1 ≤ (R ∘ₖ Q) z₀ (M_comp j ×ˢ univ) := fun z₀ j ↦ by
    obtain ⟨hTj_meas, hTj_tube, hTj_proj, hTj_mass, hTj_α⟩ := hT j
    have hMj_meas : MeasurableSet (M_comp j ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
      (hsamp.cold.component_measurable j).prod MeasurableSet.univ
    rw [Kernel.comp_apply' _ _ _ hMj_meas]
    have hR_int : ∀ z₁ : StateSpace ξ, z₁.2 ∈ T_comp j →
        ENNReal.ofReal c_α ≤ R z₁ (M_comp j ×ˢ univ) := fun z₁ hz₁ ↦ by
      have hSz1 : manifoldExchangeMap ξ τ z₁ ∈ M_comp j ×ˢ univ := by
        refine ⟨?_, mem_univ _⟩
        have hzD : z₁ ∈ manifoldInvolutiveTube ξ τ :=
          (mem_manifoldInvolutiveTube_iff).mpr (hTj_tube ⟨z₁.1.2, hz₁⟩)
        have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach z₁
        have hS_fst' : (manifoldExchangeMap ξ τ z₁).1.1 = (exchangeMap ξ τ (z₁.1.1, z₁.2)).1 :=
          congrArg Prod.fst hcoe
        have hS_fst : (manifoldExchangeMap ξ τ z₁).1.1 = tubularProj ξ z₁.2 := by
          rw [hS_fst', exchangeMap_of_mem (hTj_tube ⟨z₁.1.2, hz₁⟩)]
        obtain ⟨q', hq'M, hq'_eq⟩ := hTj_proj z₁.2 hz₁
        have heq_sub : (manifoldExchangeMap ξ τ z₁).1 = q' :=
          Subtype.ext (hS_fst.trans hq'_eq.symm)
        rwa [heq_sub]
      calc ENNReal.ofReal c_α ≤ α z₁ := hTj_α z₁ hz₁
        _ = α z₁ * (M_comp j ×ˢ univ).indicator 1 (manifoldExchangeMap ξ τ z₁) := by
            rw [indicator_of_mem hSz1, Pi.one_apply, mul_one]
        _ ≤ R z₁ (M_comp j ×ˢ univ) := hR_lb z₁ hMj_meas
    have hprod_ge : ENNReal.ofReal c_α *
          ((P_cold ^ K) z₀.1 univ * (P_hot ^ K) z₀.2 (T_comp j)) ≤
        ∫⁻ z₁, R z₁ (M_comp j ×ˢ univ) ∂(Q z₀) := by
      have huniv_T : (univ ×ˢ T_comp j : Set (StateSpace ξ)).indicator (fun _ ↦ ENNReal.ofReal c_α)
          ≤ fun z₁ ↦ R z₁ (M_comp j ×ˢ univ) := fun z₁ ↦ by
        by_cases hz₁ : z₁ ∈ (univ ×ˢ T_comp j : Set (StateSpace ξ))
        · rw [indicator_of_mem hz₁]; exact hR_int z₁ hz₁.2
        · rw [indicator_of_notMem hz₁]; exact bot_le
      calc ENNReal.ofReal c_α * ((P_cold ^ K) z₀.1 univ * (P_hot ^ K) z₀.2 (T_comp j))
        _ = ENNReal.ofReal c_α * (Q z₀) (univ ×ˢ T_comp j) := by
            rw [indepEvolutionKernel_apply, Measure.prod_prod]
        _ = ∫⁻ z₁, (univ ×ˢ T_comp j : Set (StateSpace ξ)).indicator
              (fun _ ↦ ENNReal.ofReal c_α) z₁ ∂(Q z₀) := by
            rw [lintegral_indicator (MeasurableSet.univ.prod hTj_meas), setLIntegral_const]
        _ ≤ ∫⁻ z₁, R z₁ (M_comp j ×ˢ univ) ∂(Q z₀) := lintegral_mono huniv_T
    have hP_cold_univ : (P_cold ^ K) z₀.1 univ = 1 := measure_univ
    have hP_hot_ge : ENNReal.ofReal δ_h * ENNReal.ofReal c_mass ≤ (P_hot ^ K) z₀.2 (T_comp j) :=
      (mul_le_mul' le_rfl hTj_mass).trans (hsamp.hot.hot_minorized.le_apply z₀.2 hTj_meas)
    have hmul_eq : ENNReal.ofReal c_α * (ENNReal.ofReal δ_h * ENNReal.ofReal c_mass) =
        ENNReal.ofReal c_1 := by
      rw [← ENNReal.ofReal_mul hsamp.hot.delta_hot_pos.le,
        ← ENNReal.ofReal_mul hc_α.le]
      congr 1; dsimp only [c_1]; ring
    calc ENNReal.ofReal c_1
      _ = ENNReal.ofReal c_α * (1 * (ENNReal.ofReal δ_h * ENNReal.ofReal c_mass)) := by
          rw [one_mul, hmul_eq]
      _ ≤ ENNReal.ofReal c_α * ((P_cold ^ K) z₀.1 univ * (P_hot ^ K) z₀.2 (T_comp j)) := by
          rw [hP_cold_univ]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hP_hot_ge)
      _ ≤ ∫⁻ z₁, R z₁ (M_comp j ×ˢ univ) ∂(Q z₀) := hprod_ge
  intro z₀ B hB
  rw [Kernel.comp_apply' _ _ _ hB]
  let μ₁ := (R ∘ₖ Q) z₀
  change ENNReal.ofReal (δ_h * c_1 * δ_c) * jointTargetMeasure V ξ ε B ≤ ∫⁻ z₁, Q z₁ B ∂μ₁
  let g : ↥(implicitManifold ξ) → ℝ≥0∞ := fun q₂ ↦
    ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂(relaxedMeasure V ξ ε)
  have hg_meas : Measurable g := (measurable_ind1_m hB).lintegral_prod_right'
  have hQ_lb : ∀ z₁ : StateSpace ξ,
      ENNReal.ofReal δ_h * ∫⁻ q₂, g q₂ ∂((P_cold ^ K) z₁.1) ≤ Q z₁ B := fun z₁ ↦ by
    rw [indepEvolutionKernel_apply, ← lintegral_indicator_one hB,
      MeasureTheory.lintegral_prod _ (measurable_ind1_m hB).aemeasurable]
    have hle_pt : ∀ q₂, ENNReal.ofReal δ_h * g q₂ ≤
        ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) z₁.2) := fun q₂ ↦ by
      have hsm := hsamp.hot.hot_minorized.smul_le z₁.2
      calc ENNReal.ofReal δ_h * g q₂
        _ = ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂(ENNReal.ofReal δ_h • relaxedMeasure V ξ ε) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) z₁.2) :=
            lintegral_mono' hsm le_rfl
    have h1 := lintegral_mono (μ := (P_cold ^ K) z₁.1) hle_pt
    simpa only [← lintegral_const_mul _ hg_meas] using h1
  have hcomp_lb : ∀ j : Fin M_k,
      ENNReal.ofReal (δ_h * c_1 * δ_c) * ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) ≤
        ∫⁻ z₁ in M_comp j ×ˢ univ, Q z₁ B ∂μ₁ := fun j ↦ by
    have hMj_meas : MeasurableSet (M_comp j ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
      (hsamp.cold.component_measurable j).prod MeasurableSet.univ
    have hpt_z1 : ∀ z₁ ∈ M_comp j ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (δ_h * δ_c) * ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) ≤
          Q z₁ B := fun z₁ hz₁ ↦ by
      have hsm_cold : ENNReal.ofReal δ_c • (manifoldTargetMeasure V ξ).restrict (M_comp j) ≤
          (P_cold ^ K) z₁.1 :=
        Measure.le_iff.mpr fun S hS ↦ by
          simpa only [smul_apply, smul_eq_mul] using
            hsamp.cold.cold_component_minorized j z₁.1 hz₁.1 hS
      have hcold_int : ENNReal.ofReal δ_c *
            ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) ≤
          ∫⁻ q₂, g q₂ ∂((P_cold ^ K) z₁.1) := by
        calc ENNReal.ofReal δ_c * ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ)
          _ = ∫⁻ q₂, g q₂ ∂(ENNReal.ofReal δ_c •
                (manifoldTargetMeasure V ξ).restrict (M_comp j)) := by
              rw [lintegral_smul_measure, smul_eq_mul]
          _ ≤ ∫⁻ q₂, g q₂ ∂((P_cold ^ K) z₁.1) := lintegral_mono' hsm_cold le_rfl
      calc ENNReal.ofReal (δ_h * δ_c) * ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ)
        _ = ENNReal.ofReal δ_h * (ENNReal.ofReal δ_c *
              ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hsamp.hot.delta_hot_pos.le]
        _ ≤ ENNReal.ofReal δ_h * ∫⁻ q₂, g q₂ ∂((P_cold ^ K) z₁.1) := mul_le_mul' le_rfl hcold_int
        _ ≤ Q z₁ B := hQ_lb z₁
    have hconst := setLIntegral_mono' (μ := μ₁) hMj_meas hpt_z1
    rw [setLIntegral_const] at hconst
    have hmul : ENNReal.ofReal (δ_h * c_1 * δ_c) =
        ENNReal.ofReal (δ_h * δ_c) * ENNReal.ofReal c_1 := by
      rw [show δ_h * c_1 * δ_c = (δ_h * δ_c) * c_1 by ring,
        ENNReal.ofReal_mul (mul_pos hsamp.hot.delta_hot_pos hsamp.cold.delta_cold_pos).le]
    rw [hmul, mul_right_comm]
    exact (mul_le_mul' le_rfl (hstep1 z₀ j)).trans hconst
  have hprod_disj : Pairwise (Disjoint on fun j : Fin M_k ↦ M_comp j ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hzi hzj ↦
      Set.disjoint_left.mp (hsamp.cold.component_disjoint hij) hzi.1 hzj.1
  have hprod_meas : ∀ j : Fin M_k,
      MeasurableSet (M_comp j ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) :=
    fun j ↦ (hsamp.cold.component_measurable j).prod MeasurableSet.univ
  have hcov_fin : (⋃ j ∈ (Finset.univ : Finset (Fin M_k)), M_comp j) = univ := by
    simpa only [Finset.mem_univ, iUnion_true] using hsamp.cold.component_cover
  have hsum_target : ∑ j : Fin M_k,
        ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) =
      jointTargetMeasure V ξ ε B := by
    rw [← MeasureTheory.lintegral_biUnion_finset
        (hsamp.cold.component_disjoint.set_pairwise _)
        (fun j _ ↦ hsamp.cold.component_measurable j),
      hcov_fin, setLIntegral_univ, jointTargetMeasure_def,
      ← lintegral_indicator_one hB,
      MeasureTheory.lintegral_prod _ (measurable_ind1_m hB).aemeasurable]
  calc ENNReal.ofReal (δ_h * c_1 * δ_c) * jointTargetMeasure V ξ ε B
    _ = ENNReal.ofReal (δ_h * c_1 * δ_c) *
          ∑ j : Fin M_k, ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) := by
        rw [hsum_target]
    _ = ∑ j : Fin M_k, ENNReal.ofReal (δ_h * c_1 * δ_c) *
          ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin M_k, ∫⁻ z₁ in M_comp j ×ˢ univ, Q z₁ B ∂μ₁ :=
        Finset.sum_le_sum fun j _ ↦ hcomp_lb j
    _ = ∫⁻ z₁ in ⋃ j ∈ (Finset.univ : Finset (Fin M_k)), M_comp j ×ˢ univ, Q z₁ B ∂μ₁ := by
        rw [MeasureTheory.lintegral_biUnion_finset (hprod_disj.set_pairwise _)
          (fun j _ ↦ hprod_meas j)]
    _ ≤ ∫⁻ z₁, Q z₁ B ∂μ₁ := setLIntegral_le_lintegral _ _

/-- Any point inside `tubularDomain M τ` lies in `closedBall 0 (R_M + τ)` when
`M ⊆ closedBall 0 R_M`. -/
theorem tubularDomain_subset_closedBall
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : M.Nonempty) {R_M τ : ℝ}
    (hM_bdd : ∀ q ∈ M, ‖q‖ ≤ R_M) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ tubularDomain M τ) :
    x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ) := by
  rw [mem_tubularDomain_iff] at hx
  obtain ⟨q, hqM, hxq⟩ := (Metric.infDist_lt_iff hM).mp hx
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖x‖ = ‖(x - q) + q‖ := by simp [sub_add_cancel]
    _ ≤ ‖x - q‖ + ‖q‖ := norm_add_le _ _
    _ = dist x q + ‖q‖ := by rw [dist_eq_norm]
    _ ≤ τ + R_M := add_le_add hxq.le (hM_bdd q hqM)
    _ = R_M + τ := add_comm _ _

/-- `manifoldExchangeMap ξ τ` preserves `univ ×ˢ closedBall 0 R` whenever `M ⊆ closedBall 0 R_M`
and `R_M + τ ≤ R`. -/
theorem manifoldExchangeMap_mem_closedBall_of_mem
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    {τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {R_M R : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M) (hR : R_M + τ ≤ R)
    {z : StateSpace ξ} (hz : z.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :
    (manifoldExchangeMap ξ τ z).2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  by_cases hmem : z ∈ manifoldInvolutiveTube ξ τ
  · have hw : (z.1.1, z.2) ∈ involutiveTube ξ τ := (mem_manifoldInvolutiveTube_iff).mp hmem
    rcases (mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach).mp hw with
      ⟨hz1, _, hng⟩
    have hcoe := congrArg Prod.snd (coe_manifoldExchangeMap hξ hM hτ hreach z)
    rw [hcoe, exchangeMap_of_mem hw, normalBundleInv_def]
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z.1.1 + normalGrad ξ z.1.1 (tubularNormalCoord ξ z.2)‖
      _ ≤ ‖z.1.1‖ + ‖normalGrad ξ z.1.1 (tubularNormalCoord ξ z.2)‖ := norm_add_le _ _
      _ ≤ R_M + τ := add_le_add (hM_bdd z.1.1 hz1) hng.le
      _ ≤ R := hR
  · have hw : (z.1.1, z.2) ∉ involutiveTube ξ τ := by
      simpa only [mem_manifoldInvolutiveTube_iff] using hmem
    have hcoe := congrArg Prod.snd (coe_manifoldExchangeMap hξ hM hτ hreach z)
    rw [hcoe, exchangeMap_of_not_mem hw]
    exact hz

/-- On any sufficiently large ambient ball `R ≥ R_M + τ`, the exact exchange kernel
preserves the restricted joint target measure
`(jointTargetMeasure V ξ ε).restrict (univ ×ˢ closedBall 0 R)`. -/
theorem exactExchangeKernel_comp_restrict_univ_prod_closedBall
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {R_M R : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M) (hR : R_M + τ ≤ R) :
    let U_R : Set (StateSpace ξ) :=
      (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
    exactExchangeKernel V ξ τ ε ∘ₘ (jointTargetMeasure V ξ ε).restrict U_R =
      (jointTargetMeasure V ξ ε).restrict U_R := by
  intro U_R
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε
  have : IsProbabilityMeasure (jointTargetMeasure V ξ ε) :=
    isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε
  let R_ex := exactExchangeKernel V ξ τ ε
  have : IsMarkovKernel R_ex :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have hU_meas : MeasurableSet U_R := MeasurableSet.univ.prod measurableSet_closedBall
  have hinv : R_ex ∘ₘ jointTargetMeasure V ξ ε = jointTargetMeasure V ξ ε :=
    exactExchangeKernel_invariant hξ hM hV hint hε hτ hreach hjac
  have hcompl_eq : R_ex ∘ₘ (jointTargetMeasure V ξ ε).restrict U_Rᶜ =
      (jointTargetMeasure V ξ ε).restrict U_Rᶜ := by
    ext B hB
    rw [Measure.bind_apply hB R_ex.aemeasurable, Measure.restrict_apply hB]
    have hcongr : ∫⁻ z in U_Rᶜ, R_ex z B ∂(jointTargetMeasure V ξ ε) =
        ∫⁻ z in U_Rᶜ, B.indicator 1 z ∂(jointTargetMeasure V ξ ε) := by
      refine setLIntegral_congr_fun hU_meas.compl fun z hz ↦ ?_
      have hz_out : z ∉ manifoldInvolutiveTube ξ τ := by
        intro hz_tube
        have hw_tube : (z.1.1, z.2) ∈ involutiveTube ξ τ :=
          (mem_manifoldInvolutiveTube_iff).mp hz_tube
        have hz_dom : z.2 ∈ tubularDomain (implicitManifold ξ) τ :=
          (mem_involutiveTube_iff_norm_normalGrad_lt hξ hM hτ hreach).mp hw_tube |>.2.1
        have hz_ball := tubularDomain_subset_closedBall hM hM_bdd hz_dom
        have hz_ball_R : z.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
          rw [Metric.mem_closedBall, dist_zero_right] at hz_ball ⊢
          exact hz_ball.trans hR
        exact hz ⟨mem_univ _, hz_ball_R⟩
      rw [exactExchangeKernel_apply_not_mem hξ hM hV.smooth.continuous ε hτ hreach hjac hz_out,
        Measure.dirac_apply' _ hB]
    rw [hcongr, setLIntegral_indicator hB]
    simp only [Pi.one_apply, setLIntegral_const, one_mul]
  ext B hB
  have hsum_lhs : (R_ex ∘ₘ (jointTargetMeasure V ξ ε).restrict U_R) B +
      (R_ex ∘ₘ (jointTargetMeasure V ξ ε).restrict U_Rᶜ) B =
      (R_ex ∘ₘ jointTargetMeasure V ξ ε) B := by
    rw [Measure.bind_apply hB R_ex.aemeasurable, Measure.bind_apply hB R_ex.aemeasurable,
      Measure.bind_apply hB R_ex.aemeasurable, lintegral_add_compl _ hU_meas]
  have hsum_rhs : (jointTargetMeasure V ξ ε).restrict U_R B +
      (jointTargetMeasure V ξ ε).restrict U_Rᶜ B =
      jointTargetMeasure V ξ ε B := by
    rw [← add_apply, Measure.restrict_add_restrict_compl hU_meas]
  have hfin : (jointTargetMeasure V ξ ε).restrict U_Rᶜ B ≠ ⊤ :=
    (measure_lt_top _ _).ne
  rw [hinv, hcompl_eq] at hsum_lhs
  exact (ENNReal.add_left_inj hfin).mp (hsum_lhs.trans hsum_rhs.symm)

/-- Core 2-step **local** minorization factorization on `U_R = univ ×ˢ closedBall 0 R` under
`LocalSamplerAssumptions`: when `M ⊆ closedBall 0 R_M`, `R_M + τ ≤ R`, and every component tube
`T_comp j` lies in `tubularDomain M τ`, `Q ∘ₖ (R ∘ₖ Q)` minorizes
`δ_R * (c_α * δ_R * c_mass) * δ_c` times `(jointTargetMeasure V ξ ε).restrict U_R` for every
initial state `z₀ ∈ U_R`. -/
theorem two_step_indep_minorized_of_exchange_local
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K M_k : ℕ}
    {M_comp : Fin M_k → Set (↥(implicitManifold ξ))} {δ_c : ℝ}
    (hsamp : LocalSamplerAssumptions V ξ ε P_cold P_hot K M_comp δ_c)
    {R_M R δ_R : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M)
    (hR : R_M + τ ≤ R) (hδ_R : 0 < δ_R)
    (hhot_loc : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄, MeasurableSet B →
        ENNReal.ofReal δ_R * (relaxedMeasure V ξ ε).restrict (closedBall 0 R) B ≤
          (P_hot ^ K) x B)
    {R_ex : Kernel (StateSpace ξ) (StateSpace ξ)}
    {α : StateSpace ξ → ℝ≥0∞} {c_mass c_α : ℝ}
    (hc_mass : 0 < c_mass) (hc_α : 0 < c_α)
    {T_comp : Fin M_k → Set (EuclideanSpace ℝ (Fin n))}
    (hR_lb : ∀ z : StateSpace ξ, ∀ {B : Set (StateSpace ξ)}, MeasurableSet B →
      α z * B.indicator 1 (manifoldExchangeMap ξ τ z) ≤ R_ex z B)
    (hT : ∀ j : Fin M_k,
      MeasurableSet (T_comp j) ∧
      T_comp j ⊆ tubularDomain (implicitManifold ξ) τ ∧
      (implicitManifold ξ ×ˢ T_comp j) ⊆ involutiveTube ξ τ ∧
      (∀ x ∈ T_comp j, tubularProj ξ x ∈ Subtype.val '' M_comp j) ∧
      ENNReal.ofReal c_mass ≤ relaxedMeasure V ξ ε (T_comp j) ∧
      ∀ z : StateSpace ξ, z.2 ∈ T_comp j → ENNReal.ofReal c_α ≤ α z) :
    let U_R : Set (StateSpace ξ) :=
      (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
    ∀ z₀ ∈ U_R, ∀ ⦃B : Set (StateSpace ξ)⦄, MeasurableSet B →
      ENNReal.ofReal (δ_R * (c_α * δ_R * c_mass) * δ_c) *
          (jointTargetMeasure V ξ ε).restrict U_R B ≤
        (indepEvolutionKernel P_cold P_hot K ∘ₖ
          (R_ex ∘ₖ indepEvolutionKernel P_cold P_hot K)) z₀ B := by
  intro U_R
  have := hsamp.cold.cold_isMarkov
  have := hsamp.hot.hot_isMarkov
  obtain ⟨_, _, _⟩ := prob_measures_of_assumptions hξ hM hM_comp hV hε
  let Q := indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have hS_M := measurable_manifoldExchangeMap hξ hM hτ hreach
  let c_1 : ℝ := c_α * δ_R * c_mass
  have hc_1 : 0 < c_1 := mul_pos (mul_pos hc_α hδ_R) hc_mass
  have hT_ball : ∀ j : Fin M_k, T_comp j ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro j x hx
    have hxb := tubularDomain_subset_closedBall hM hM_bdd ((hT j).2.1 hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hxb ⊢
    exact hxb.trans hR
  have hstep1 : ∀ z₀ ∈ U_R, ∀ j : Fin M_k,
      ENNReal.ofReal c_1 ≤ (R_ex ∘ₖ Q) z₀ (M_comp j ×ˢ closedBall 0 R) := by
    intro z₀ hz₀ j
    obtain ⟨hTj_meas, _, hTj_tube, hTj_proj, hTj_mass, hTj_α⟩ := hT j
    have hMj_meas : MeasurableSet (M_comp j ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      (hsamp.cold.component_measurable j).prod measurableSet_closedBall
    rw [Kernel.comp_apply' _ _ _ hMj_meas]
    have hR_int : ∀ z₁ : StateSpace ξ, z₁.2 ∈ T_comp j →
        ENNReal.ofReal c_α ≤ R_ex z₁ (M_comp j ×ˢ closedBall 0 R) := fun z₁ hz₁ ↦ by
      have hSz1 : manifoldExchangeMap ξ τ z₁ ∈ M_comp j ×ˢ closedBall 0 R := by
        refine ⟨?_, manifoldExchangeMap_mem_closedBall_of_mem hξ hM hτ hreach hM_bdd hR
          (hT_ball j hz₁)⟩
        have hcoe := coe_manifoldExchangeMap hξ hM hτ hreach z₁
        have hS_fst' : (manifoldExchangeMap ξ τ z₁).1.1 = (exchangeMap ξ τ (z₁.1.1, z₁.2)).1 :=
          congrArg Prod.fst hcoe
        have hS_fst : (manifoldExchangeMap ξ τ z₁).1.1 = tubularProj ξ z₁.2 := by
          rw [hS_fst', exchangeMap_of_mem (hTj_tube ⟨z₁.1.2, hz₁⟩)]
        obtain ⟨q', hq'M, hq'_eq⟩ := hTj_proj z₁.2 hz₁
        have heq_sub : (manifoldExchangeMap ξ τ z₁).1 = q' :=
          Subtype.ext (hS_fst.trans hq'_eq.symm)
        rwa [heq_sub]
      calc ENNReal.ofReal c_α ≤ α z₁ := hTj_α z₁ hz₁
        _ = α z₁ * (M_comp j ×ˢ closedBall 0 R).indicator 1 (manifoldExchangeMap ξ τ z₁) := by
            rw [indicator_of_mem hSz1, Pi.one_apply, mul_one]
        _ ≤ R_ex z₁ (M_comp j ×ˢ closedBall 0 R) := hR_lb z₁ hMj_meas
    have hprod_ge : ENNReal.ofReal c_α *
          ((P_cold ^ K) z₀.1 univ * (P_hot ^ K) z₀.2 (T_comp j)) ≤
        ∫⁻ z₁, R_ex z₁ (M_comp j ×ˢ closedBall 0 R) ∂(Q z₀) := by
      have huniv_T : (univ ×ˢ T_comp j : Set (StateSpace ξ)).indicator (fun _ ↦ ENNReal.ofReal c_α)
          ≤ fun z₁ ↦ R_ex z₁ (M_comp j ×ˢ closedBall 0 R) := fun z₁ ↦ by
        by_cases hz₁ : z₁ ∈ (univ ×ˢ T_comp j : Set (StateSpace ξ))
        · rw [indicator_of_mem hz₁]; exact hR_int z₁ hz₁.2
        · rw [indicator_of_notMem hz₁]; exact bot_le
      calc ENNReal.ofReal c_α * ((P_cold ^ K) z₀.1 univ * (P_hot ^ K) z₀.2 (T_comp j))
        _ = ENNReal.ofReal c_α * (Q z₀) (univ ×ˢ T_comp j) := by
            rw [indepEvolutionKernel_apply, Measure.prod_prod]
        _ = ∫⁻ z₁, (univ ×ˢ T_comp j : Set (StateSpace ξ)).indicator
              (fun _ ↦ ENNReal.ofReal c_α) z₁ ∂(Q z₀) := by
            rw [lintegral_indicator (MeasurableSet.univ.prod hTj_meas), setLIntegral_const]
        _ ≤ ∫⁻ z₁, R_ex z₁ (M_comp j ×ˢ closedBall 0 R) ∂(Q z₀) := lintegral_mono huniv_T
    have hP_cold_univ : (P_cold ^ K) z₀.1 univ = 1 := measure_univ
    have hT_res : relaxedMeasure V ξ ε (T_comp j) =
        (relaxedMeasure V ξ ε).restrict (closedBall 0 R) (T_comp j) := by
      rw [Measure.restrict_apply hTj_meas, Set.inter_eq_left.mpr (hT_ball j)]
    have hP_hot_ge : ENNReal.ofReal δ_R * ENNReal.ofReal c_mass ≤ (P_hot ^ K) z₀.2 (T_comp j) := by
      calc ENNReal.ofReal δ_R * ENNReal.ofReal c_mass
        _ ≤ ENNReal.ofReal δ_R * relaxedMeasure V ξ ε (T_comp j) :=
            mul_le_mul' le_rfl hTj_mass
        _ = ENNReal.ofReal δ_R * (relaxedMeasure V ξ ε).restrict (closedBall 0 R) (T_comp j) := by
            rw [hT_res]
        _ ≤ (P_hot ^ K) z₀.2 (T_comp j) := hhot_loc z₀.2 hz₀.2 hTj_meas
    have hmul_eq : ENNReal.ofReal c_α * (ENNReal.ofReal δ_R * ENNReal.ofReal c_mass) =
        ENNReal.ofReal c_1 := by
      rw [← ENNReal.ofReal_mul hδ_R.le, ← ENNReal.ofReal_mul hc_α.le]
      congr 1; dsimp only [c_1]; ring
    calc ENNReal.ofReal c_1
      _ = ENNReal.ofReal c_α * (1 * (ENNReal.ofReal δ_R * ENNReal.ofReal c_mass)) := by
          rw [one_mul, hmul_eq]
      _ ≤ ENNReal.ofReal c_α * ((P_cold ^ K) z₀.1 univ * (P_hot ^ K) z₀.2 (T_comp j)) := by
          rw [hP_cold_univ]; exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hP_hot_ge)
      _ ≤ ∫⁻ z₁, R_ex z₁ (M_comp j ×ˢ closedBall 0 R) ∂(Q z₀) := hprod_ge
  intro z₀ hz₀ B hB
  rw [Kernel.comp_apply' _ _ _ hB]
  let μ₁ := (R_ex ∘ₖ Q) z₀
  change ENNReal.ofReal (δ_R * c_1 * δ_c) * (jointTargetMeasure V ξ ε).restrict U_R B ≤
    ∫⁻ z₁, Q z₁ B ∂μ₁
  let g : ↥(implicitManifold ξ) → ℝ≥0∞ := fun q₂ ↦
    ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂((relaxedMeasure V ξ ε).restrict (closedBall 0 R))
  have hg_meas : Measurable g := (measurable_ind1_m hB).lintegral_prod_right'
  have hQ_lb : ∀ z₁ : StateSpace ξ, z₁.2 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R →
      ENNReal.ofReal δ_R * ∫⁻ q₂, g q₂ ∂((P_cold ^ K) z₁.1) ≤ Q z₁ B := fun z₁ hz₁ ↦ by
    rw [indepEvolutionKernel_apply, ← lintegral_indicator_one hB,
      MeasureTheory.lintegral_prod _ (measurable_ind1_m hB).aemeasurable]
    have hle_pt : ∀ q₂, ENNReal.ofReal δ_R * g q₂ ≤
        ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) z₁.2) := fun q₂ ↦ by
      have hsm : ENNReal.ofReal δ_R • (relaxedMeasure V ξ ε).restrict (closedBall 0 R) ≤
          (P_hot ^ K) z₁.2 :=
        Measure.le_iff.mpr fun S hS ↦ by
          simpa only [_root_.smul_apply, smul_eq_mul] using hhot_loc z₁.2 hz₁ hS
      calc ENNReal.ofReal δ_R * g q₂
        _ = ∫⁻ x₂, B.indicator 1 (q₂, x₂)
              ∂(ENNReal.ofReal δ_R • (relaxedMeasure V ξ ε).restrict (closedBall 0 R)) := by
            rw [lintegral_smul_measure, smul_eq_mul]
        _ ≤ ∫⁻ x₂, B.indicator 1 (q₂, x₂) ∂((P_hot ^ K) z₁.2) :=
            lintegral_mono' hsm le_rfl
    have h1 := lintegral_mono (μ := (P_cold ^ K) z₁.1) hle_pt
    simpa only [← lintegral_const_mul _ hg_meas] using h1
  have hcomp_lb : ∀ j : Fin M_k,
      ENNReal.ofReal (δ_R * c_1 * δ_c) * ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) ≤
        ∫⁻ z₁ in M_comp j ×ˢ closedBall 0 R, Q z₁ B ∂μ₁ := fun j ↦ by
    have hMj_meas : MeasurableSet (M_comp j ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      (hsamp.cold.component_measurable j).prod measurableSet_closedBall
    have hpt_z1 : ∀ z₁ ∈ M_comp j ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal (δ_R * δ_c) * ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) ≤
          Q z₁ B := fun z₁ hz₁ ↦ by
      have hsm_cold : ENNReal.ofReal δ_c • (manifoldTargetMeasure V ξ).restrict (M_comp j) ≤
          (P_cold ^ K) z₁.1 :=
        Measure.le_iff.mpr fun S hS ↦ by
          simpa only [smul_apply, smul_eq_mul] using
            hsamp.cold.cold_component_minorized j z₁.1 hz₁.1 hS
      have hcold_int : ENNReal.ofReal δ_c *
            ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) ≤
          ∫⁻ q₂, g q₂ ∂((P_cold ^ K) z₁.1) := by
        calc ENNReal.ofReal δ_c * ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ)
          _ = ∫⁻ q₂, g q₂ ∂(ENNReal.ofReal δ_c •
                (manifoldTargetMeasure V ξ).restrict (M_comp j)) := by
              rw [lintegral_smul_measure, smul_eq_mul]
          _ ≤ ∫⁻ q₂, g q₂ ∂((P_cold ^ K) z₁.1) := lintegral_mono' hsm_cold le_rfl
      calc ENNReal.ofReal (δ_R * δ_c) * ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ)
        _ = ENNReal.ofReal δ_R * (ENNReal.ofReal δ_c *
              ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hδ_R.le]
        _ ≤ ENNReal.ofReal δ_R * ∫⁻ q₂, g q₂ ∂((P_cold ^ K) z₁.1) := mul_le_mul' le_rfl hcold_int
        _ ≤ Q z₁ B := hQ_lb z₁ hz₁.2
    have hconst := setLIntegral_mono' (μ := μ₁) hMj_meas hpt_z1
    rw [setLIntegral_const] at hconst
    have hmul : ENNReal.ofReal (δ_R * c_1 * δ_c) =
        ENNReal.ofReal (δ_R * δ_c) * ENNReal.ofReal c_1 := by
      rw [show δ_R * c_1 * δ_c = (δ_R * δ_c) * c_1 by ring,
        ENNReal.ofReal_mul (mul_pos hδ_R hsamp.cold.delta_cold_pos).le]
    rw [hmul, mul_right_comm]
    exact (mul_le_mul' le_rfl (hstep1 z₀ hz₀ j)).trans hconst
  have hprod_disj : Pairwise (Disjoint on fun j : Fin M_k ↦ M_comp j ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hzi hzj ↦
      Set.disjoint_left.mp (hsamp.cold.component_disjoint hij) hzi.1 hzj.1
  have hprod_meas : ∀ j : Fin M_k,
      MeasurableSet (M_comp j ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    fun j ↦ (hsamp.cold.component_measurable j).prod measurableSet_closedBall
  have hcov_fin : (⋃ j ∈ (Finset.univ : Finset (Fin M_k)), M_comp j) = univ := by
    simpa only [Finset.mem_univ, iUnion_true] using hsamp.cold.component_cover
  have hres_prod : (jointTargetMeasure V ξ ε).restrict U_R =
      (manifoldTargetMeasure V ξ).prod ((relaxedMeasure V ξ ε).restrict (closedBall 0 R)) := by
    rw [jointTargetMeasure_def, ← Measure.restrict_univ (μ := manifoldTargetMeasure V ξ),
      Measure.prod_restrict, Measure.restrict_univ]
  have hsum_target : ∑ j : Fin M_k,
        ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) =
      (jointTargetMeasure V ξ ε).restrict U_R B := by
    rw [← MeasureTheory.lintegral_biUnion_finset
        (hsamp.cold.component_disjoint.set_pairwise _)
        (fun j _ ↦ hsamp.cold.component_measurable j),
      hcov_fin, setLIntegral_univ, hres_prod,
      ← lintegral_indicator_one hB,
      MeasureTheory.lintegral_prod _ (measurable_ind1_m hB).aemeasurable]
  calc ENNReal.ofReal (δ_R * c_1 * δ_c) * (jointTargetMeasure V ξ ε).restrict U_R B
    _ = ENNReal.ofReal (δ_R * c_1 * δ_c) *
          ∑ j : Fin M_k, ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) := by
        rw [hsum_target]
    _ = ∑ j : Fin M_k, ENNReal.ofReal (δ_R * c_1 * δ_c) *
          ∫⁻ q₂ in M_comp j, g q₂ ∂(manifoldTargetMeasure V ξ) := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin M_k, ∫⁻ z₁ in M_comp j ×ˢ closedBall 0 R, Q z₁ B ∂μ₁ :=
        Finset.sum_le_sum fun j _ ↦ hcomp_lb j
    _ = ∫⁻ z₁ in ⋃ j ∈ (Finset.univ : Finset (Fin M_k)),
          M_comp j ×ˢ closedBall 0 R, Q z₁ B ∂μ₁ := by
        rw [MeasureTheory.lintegral_biUnion_finset (hprod_disj.set_pairwise _)
          (fun j _ ↦ hprod_meas j)]
    _ ≤ ∫⁻ z₁, Q z₁ B ∂μ₁ := setLIntegral_le_lintegral _ _

/-- **Local 2-step small-set minorization** of `(replicaExchangeKernel V ξ τ ε P_cold P_hot K) ^ 2`
on any sufficiently large ball `U_R = univ ×ˢ closedBall 0 R` (`R ≥ 0`, `R_M + τ ≤ R`) under
`LocalSamplerAssumptions`. -/
theorem two_step_replicaExchange_local_minorized
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    {ε : ℝ} (hε : 0 < ε) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hjac : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → 0 < tubularJac ξ q v)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K M_k : ℕ}
    {M_comp : Fin M_k → Set (↥(implicitManifold ξ))} {δ_c : ℝ}
    (hsamp : LocalSamplerAssumptions V ξ ε P_cold P_hot K M_comp δ_c)
    {R_M R : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M)
    (hR0 : 0 ≤ R) (hR : R_M + τ ≤ R) :
    let U_R : Set (StateSpace ξ) :=
      (univ : Set (↥(implicitManifold ξ))) ×ˢ closedBall 0 R
    ∃ δ_loc : ℝ, 0 < δ_loc ∧ δ_loc ≤ 1 ∧
      0 < jointTargetMeasure V ξ ε U_R ∧
      ∀ z₀ ∈ U_R, ∀ ⦃B : Set (StateSpace ξ)⦄, MeasurableSet B →
        ENNReal.ofReal δ_loc * (jointTargetMeasure V ξ ε).restrict U_R B ≤
          ((replicaExchangeKernel V ξ τ ε P_cold P_hot K ^ 2 :
            Kernel (StateSpace ξ) (StateSpace ξ)) z₀) B := by
  intro U_R
  have := hsamp.cold.cold_isMarkov
  have := hsamp.hot.hot_isMarkov
  obtain ⟨_, _, _⟩ := prob_measures_of_assumptions hξ hM hM_comp hV hε
  obtain ⟨c_mass, c_α, T_comp, hc_mass, hc_α, hc_α1, hT⟩ :=
    component_tube_family_of_fixed hξ hM hM_comp hV hε hτ hreach hjac hsamp.cold
  obtain ⟨δ_R, hδ_R, hhot_loc⟩ := hsamp.hot.hot_local_minorized R hR0
  let R_ex := exactExchangeKernel V ξ τ ε
  let Q := indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel R_ex :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have hR_lb : ∀ z : StateSpace ξ, ∀ {B : Set (StateSpace ξ)}, MeasurableSet B →
      exactExchangeAcceptProb V ξ τ ε z * B.indicator 1 (manifoldExchangeMap ξ τ z) ≤ R_ex z B :=
    fun z B hB ↦ by
      rw [exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
      exact le_self_add
  have htwo := two_step_indep_minorized_of_exchange_local hξ hM hM_comp hV hε hτ hreach hsamp
    hM_bdd hR hδ_R hhot_loc hc_mass hc_α hR_lb fun j ↦
      ⟨(hT j).1, (hT j).2.1, (hT j).2.2.1, (hT j).2.2.2.1, (hT j).2.2.2.2.1, (hT j).2.2.2.2.2⟩
  let δ_raw : ℝ := δ_R * (c_α * δ_R * c_mass) * δ_c
  have hδ_raw : 0 < δ_raw :=
    mul_pos (mul_pos hδ_R (mul_pos (mul_pos hc_α hδ_R) hc_mass)) hsamp.cold.delta_cold_pos
  let δ_loc : ℝ := min δ_raw 1
  have hδ_loc_pos : 0 < δ_loc := lt_min hδ_raw zero_lt_one
  have hδ_loc_le : δ_loc ≤ 1 := min_le_right _ _
  have hU_pos : 0 < jointTargetMeasure V ξ ε U_R := by
    rw [jointTargetMeasure_def, Measure.prod_prod, measure_univ, one_mul]
    obtain ⟨j⟩ := nonempty_fin_of_cover hM hsamp.cold.component_cover
    have hTj_sub : T_comp j ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      intro x hx
      have hxb := tubularDomain_subset_closedBall hM hM_bdd ((hT j).2.1 hx)
      rw [Metric.mem_closedBall, dist_zero_right] at hxb ⊢
      exact hxb.trans hR
    exact (ENNReal.ofReal_pos.mpr hc_mass).trans_le
      ((hT j).2.2.2.2.1.trans (measure_mono hTj_sub))
  refine ⟨δ_loc, hδ_loc_pos, hδ_loc_le, hU_pos, fun z₀ hz₀ B hB ↦ ?_⟩
  have hsq_eq : (replicaExchangeKernel V ξ τ ε P_cold P_hot K ^ 2 :
      Kernel (StateSpace ξ) (StateSpace ξ)) = R_ex ∘ₖ (Q ∘ₖ (R_ex ∘ₖ Q)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, replicaExchangeKernel_def,
      Kernel.comp_assoc]
  have hR_inv_res : R_ex ∘ₘ (jointTargetMeasure V ξ ε).restrict U_R =
      (jointTargetMeasure V ξ ε).restrict U_R :=
    exactExchangeKernel_comp_restrict_univ_prod_closedBall
      hξ hM hM_comp hV hε hτ hreach hjac hM_bdd hR
  have hsm_qrq : ENNReal.ofReal δ_loc • (jointTargetMeasure V ξ ε).restrict U_R ≤
      (Q ∘ₖ (R_ex ∘ₖ Q)) z₀ := Measure.le_iff.mpr fun S hS ↦ by
    calc (ENNReal.ofReal δ_loc • (jointTargetMeasure V ξ ε).restrict U_R) S
      _ = ENNReal.ofReal δ_loc * (jointTargetMeasure V ξ ε).restrict U_R S := by
          simp [smul_eq_mul]
      _ ≤ ENNReal.ofReal δ_raw * (jointTargetMeasure V ξ ε).restrict U_R S :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl
      _ ≤ (Q ∘ₖ (R_ex ∘ₖ Q)) z₀ S := htwo z₀ hz₀ hS
  rw [hsq_eq, Kernel.comp_apply' _ _ _ hB]
  calc ENNReal.ofReal δ_loc * (jointTargetMeasure V ξ ε).restrict U_R B
    _ = ENNReal.ofReal δ_loc * (R_ex ∘ₘ (jointTargetMeasure V ξ ε).restrict U_R) B := by
        rw [hR_inv_res]
    _ = ENNReal.ofReal δ_loc *
          ∫⁻ z₁, R_ex z₁ B ∂((jointTargetMeasure V ξ ε).restrict U_R) := by
        rw [Measure.bind_apply hB R_ex.aemeasurable]
    _ = ∫⁻ z₁, R_ex z₁ B
          ∂(ENNReal.ofReal δ_loc • (jointTargetMeasure V ξ ε).restrict U_R) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ z₁, R_ex z₁ B ∂((Q ∘ₖ (R_ex ∘ₖ Q)) z₀) := lintegral_mono' hsm_qrq le_rfl

end TubeLowerBoundsAndTwoStepMinorization

end Papers.arxiv_2604_22055
