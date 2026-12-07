module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Suboptimal and Reduced-Order MPC via Timescale Separation",
   arXiv:2606.24641, https://arxiv.org/abs/2606.24641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24641.SamplingTime

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary-Layer System Analysis and Coupled Fast-Optimizer Decay

This module formalizes the boundary-layer coordinates, frozen-slow-state fast trajectories
(`IsFrozenFastFlow`, `frozenFastFlow`, and Picard-Lindelöf existence theorems
`exists_frozenFastFlow_of_univ`, `exists_frozenFastFlow_of_convex_closed_isPlantFlow`,
`exists_frozenFastFlow_local`, `frozenFastFlow_unique`), boundary-layer Lyapunov function `U`,
exponential stability of the frozen boundary-layer dynamics (`lemma_bl_frozen`,
`lemma_bl_frozen_of_isPlantFlow`), and the coupled fast-optimizer Lyapunov decrease bounds for
`arXiv:2606.24641v2` (Section 4.2, equations `(23)`–`(25)`, Lemma 2, and Appendix C; see
`Papers/arxiv_2606_24641/README.md` `## Formalization Notes`), all proved under standard Lean
axioms.
-/

public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_24641

/-- Specification that `ξF : ℝ → F` solves the frozen-`(x, u)` continuous-time fast dynamics
`ξ̇ = ε⁻¹ • g^c(x, ξ, u)` on `[0, δ]` starting at `ξF 0 = ξ` and remaining in `P.domXi`. -/
@[expose] def IsFrozenFastFlow {E F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PlantDynamics E F U) (ε : ℝ) (x : E) (u : U) (ξ : F) (δ : ℝ) (ξF : ℝ → F) : Prop :=
  ξF 0 = ξ ∧ ContinuousOn ξF (Set.Icc 0 δ) ∧ (∀ s ∈ Set.Icc (0 : ℝ) δ, ξF s ∈ P.domXi) ∧
    ∀ s ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt ξF (ε⁻¹ • P.gc x (ξF s) u) (Set.Ici s) s

/-- Definitional equality for `IsFrozenFastFlow`. -/
theorem isFrozenFastFlow_def {E F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PlantDynamics E F U) (ε : ℝ) (x : E) (u : U) (ξ : F) (δ : ℝ) (ξF : ℝ → F) :
    IsFrozenFastFlow P ε x u ξ δ ξF =
      (ξF 0 = ξ ∧ ContinuousOn ξF (Set.Icc 0 δ) ∧ (∀ s ∈ Set.Icc (0 : ℝ) δ, ξF s ∈ P.domXi) ∧
        ∀ s ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt ξF (ε⁻¹ • P.gc x (ξF s) u) (Set.Ici s) s) := rfl

/-- Unfolded characterization of `IsFrozenFastFlow`. -/
@[simp, grind =] theorem isFrozenFastFlow_iff {E F U : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {P : PlantDynamics E F U} {ε : ℝ} {x : E} {u : U} {ξ : F} {δ : ℝ}
    {ξF : ℝ → F} :
    IsFrozenFastFlow P ε x u ξ δ ξF ↔
      ξF 0 = ξ ∧ ContinuousOn ξF (Set.Icc 0 δ) ∧ (∀ s ∈ Set.Icc (0 : ℝ) δ, ξF s ∈ P.domXi) ∧
        ∀ s ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt ξF (ε⁻¹ • P.gc x (ξF s) u) (Set.Ici s) s :=
  Iff.rfl

/-- Sampled frozen-`(x, u)` fast state `ξ + ∫ s in 0..δ, ε⁻¹ • g^c(x, ξF s, u)`. -/
@[expose] noncomputable def sampledFrozenFast {E F U : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (P : PlantDynamics E F U) (ε : ℝ) (x : E) (ξ : F) (u : U) (δ : ℝ)
    (ξF : ℝ → F) : F := ξ + ∫ s in (0 : ℝ)..δ, ε⁻¹ • P.gc x (ξF s) u

/-- Definitional equality for `sampledFrozenFast`. -/
theorem sampledFrozenFast_def {E F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PlantDynamics E F U) (ε : ℝ) (x : E) (ξ : F) (u : U) (δ : ℝ) (ξF : ℝ → F) :
    sampledFrozenFast P ε x ξ u δ ξF = ξ + ∫ s in (0 : ℝ)..δ, ε⁻¹ • P.gc x (ξF s) u := rfl

/-- Under completeness of `F` and `PlantSlowness`, `sampledFrozenFast` recovers `ξF δ`. -/
theorem sampledFrozenFast_eq_flow {E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup U] {P : PlantDynamics E F U}
    (hLip : PlantSlowness P) {ε : ℝ} {x : E} (hx : x ∈ P.domX) {u : U} (hu : u ∈ P.domU)
    {ξ : F} {δ : ℝ} (hδ : 0 ≤ δ) {ξF : ℝ → F} (hξF : IsFrozenFastFlow P ε x u ξ δ ξF) :
    sampledFrozenFast P ε x ξ u δ ξF = ξF δ := by
  have hcont_gc : ContinuousOn (fun s ↦ ε⁻¹ • P.gc x (ξF s) u) (Set.Icc 0 δ) := by
    refine ContinuousOn.smul continuousOn_const (Metric.continuousOn_iff.mpr fun s hs e he ↦ ?_)
    have hL := hLip.L_gc_pos
    obtain ⟨d, hd, hb⟩ := Metric.continuousOn_iff.mp hξF.2.1 s hs (e / hLip.L_gc) (by positivity)
    refine ⟨d, hd, fun t ht htd ↦ ?_⟩
    have hnorm : ‖WithLp.toLp 2 (x - x, WithLp.toLp 2 (ξF t - ξF s, u - u))‖ ≤ ‖ξF t - ξF s‖ := by
      have h1 := norm_toLp_two_le_add (x - x) (WithLp.toLp 2 (ξF t - ξF s, u - u))
      have h2 := norm_toLp_two_le_add (ξF t - ξF s) (u - u)
      simp only [sub_self, norm_zero, zero_add, add_zero] at h1 h2 ⊢; exact h1.trans h2
    have hdist : ‖ξF t - ξF s‖ < e / hLip.L_gc := by simpa [dist_eq_norm] using hb t ht htd
    rw [dist_eq_norm]
    exact ((hLip.gc_lipschitz hx hx (hξF.2.2.1 t ht) (hξF.2.2.1 s hs) hu hu).trans
      (mul_le_mul_of_nonneg_left hnorm hL.le)).trans_lt
        ((mul_lt_mul_of_pos_left hdist hL).trans_eq (by field_simp [hL.ne']))
  have hint : IntervalIntegrable (fun s ↦ ε⁻¹ • P.gc x (ξF s) u) volume 0 δ :=
    hcont_gc.intervalIntegrable_of_Icc hδ
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      HasDerivWithinAt ξF (ε⁻¹ • P.gc x (ξF s) u) (Set.Ioi s) s :=
    fun s hs ↦ (hξF.2.2.2 s ⟨hs.1.le, hs.2⟩).mono Set.Ioi_subset_Ici_self
  rw [sampledFrozenFast_def,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hδ hξF.2.1 hderiv hint, hξF.1]; abel

/-- Global Picard-Lindelöf solution flow `ξF(s)` of the frozen-`(x, u)` continuous-time fast
subsystem `ξ̇ = ε⁻¹ • g^c(x, ξ, u)` starting at `ξF 0 = ξ`. -/
@[expose] noncomputable def frozenFastFlow {E F U : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (P : PlantDynamics E F U) (ε : ℝ) (x : E) (u : U) (ξ : F) : ℝ → F :=
  ODE.nonautFlowGlobal (fun _ η ↦ ε⁻¹ • P.gc x η u) 0 ξ

/-- Definitional equality for `frozenFastFlow`. -/
theorem frozenFastFlow_def {E F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PlantDynamics E F U) (ε : ℝ) (x : E) (u : U) (ξ : F) :
    frozenFastFlow P ε x u ξ =
      ODE.nonautFlowGlobal (fun _ η ↦ ε⁻¹ • P.gc x η u) 0 ξ := rfl

/-- Global Lipschitz continuity in `ξ` and forward invariance on `[0, δ]` yield an
`IsFrozenFastFlow` witness along `frozenFastFlow`. -/
theorem isFrozenFastFlow_of_lipschitz_invariant {E F U : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {P : PlantDynamics E F U} {ε : ℝ} {x : E} {u : U}
    {ξ : F} {δ : ℝ} (hδ : 0 ≤ δ) {L : ℝ}
    (hgc_lip : ∀ η₁ η₂ : F, ‖P.gc x η₁ u - P.gc x η₂ u‖ ≤ L * ‖η₁ - η₂‖)
    (hinv : ∀ s ∈ Set.Icc (0 : ℝ) δ, frozenFastFlow P ε x u ξ s ∈ P.domXi) :
    IsFrozenFastFlow P ε x u ξ δ (frozenFastFlow P ε x u ξ) := by
  let Vf : ℝ → F → F := fun _ η ↦ ε⁻¹ • P.gc x η u
  let K : ℝ := |ε⁻¹| * max L 0
  have hK_nn : 0 ≤ K := mul_nonneg (abs_nonneg _) (le_max_right _ _)
  have hlip : ∀ τ : ℝ, ∀ η₁ η₂ : F, ‖Vf τ η₁ - Vf τ η₂‖ ≤ K * ‖η₁ - η₂‖ := by
    intro _ η₁ η₂
    dsimp only [Vf]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    calc |ε⁻¹| * ‖P.gc x η₁ u - P.gc x η₂ u‖
      _ ≤ |ε⁻¹| * (L * ‖η₁ - η₂‖) :=
          mul_le_mul_of_nonneg_left (hgc_lip η₁ η₂) (abs_nonneg _)
      _ ≤ |ε⁻¹| * (max L 0 * ‖η₁ - η₂‖) := by
          gcongr
          exact le_max_left _ _
      _ = K * ‖η₁ - η₂‖ := by ring
  have hcont : Continuous (Function.uncurry Vf) := by
    have hlipW : LipschitzWith ⟨K, hK_nn⟩ (fun η : F ↦ ε⁻¹ • P.gc x η u) :=
      LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact hlip 0 η₁ η₂
    exact hlipW.continuous.comp continuous_snd
  refine isFrozenFastFlow_iff.mpr ⟨?_, ?_, hinv, ?_⟩
  · rw [frozenFastFlow_def]
    exact ODE.nonautFlowGlobal_init _ 0 ξ
  · have heq : Set.EqOn (frozenFastFlow P ε x u ξ) (ODE.nonautFlow Vf 0 δ 0 ξ) (Set.Icc 0 δ) :=
      fun s hs ↦ ODE.nonautFlowGlobal_eq_nonautFlow ⟨le_rfl, hδ⟩ hs hcont.continuousOn
        (fun τ _ ↦ hlip τ) ξ
    exact (ODE.continuousOn_nonautFlow ⟨le_rfl, hδ⟩ hcont.continuousOn
      (fun τ _ ↦ hlip τ) ξ).congr heq
  · intro s _
    rw [frozenFastFlow_def]
    exact (ODE.hasDerivAt_nonautFlowGlobal hcont hlip 0 ξ s).hasDerivWithinAt

private lemma norm_toLp_frozen_le {E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup U] (x : E) (η₁ η₂ : F) (u : U) :
    ‖WithLp.toLp 2 (x - x, WithLp.toLp 2 (η₁ - η₂, u - u))‖ ≤ ‖η₁ - η₂‖ := by
  have h1 := norm_toLp_two_le_add (x - x) (WithLp.toLp 2 (η₁ - η₂, u - u))
  have h2 := norm_toLp_two_le_add (η₁ - η₂) (u - u)
  simp only [sub_self, norm_zero, zero_add, add_zero] at h1 h2 ⊢
  exact h1.trans h2

/-- Unconditional `IsFrozenFastFlow` witness along `frozenFastFlow` when `P.domXi = Set.univ`. -/
theorem isFrozenFastFlow_frozenFastFlow_of_univ {E F U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) (hdomXi : P.domXi = Set.univ)
    {ε : ℝ} {x : E} (hx : x ∈ P.domX) {u : U} (hu : u ∈ P.domU) {ξ : F} {δ : ℝ}
    (hδ : 0 ≤ δ) :
    IsFrozenFastFlow P ε x u ξ δ (frozenFastFlow P ε x u ξ) := by
  refine isFrozenFastFlow_of_lipschitz_invariant hδ (L := hLip.L_gc) (fun η₁ η₂ ↦ ?_)
    (fun s _ ↦ hdomXi ▸ Set.mem_univ _)
  exact (hLip.gc_lipschitz hx hx (hdomXi ▸ Set.mem_univ η₁) (hdomXi ▸ Set.mem_univ η₂) hu hu).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_frozen_le x η₁ η₂ u) hLip.L_gc_pos.le)

/-- Unconditional existence of an `IsFrozenFastFlow` trajectory when `P.domXi = Set.univ`. -/
theorem exists_frozenFastFlow_of_univ {E F U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) (hdomXi : P.domXi = Set.univ)
    {ε : ℝ} {x : E} (hx : x ∈ P.domX) {u : U} (hu : u ∈ P.domU) {ξ : F} {δ : ℝ}
    (hδ : 0 ≤ δ) :
    ∃ ξF : ℝ → F, IsFrozenFastFlow P ε x u ξ δ ξF :=
  ⟨frozenFastFlow P ε x u ξ, isFrozenFastFlow_frozenFastFlow_of_univ hLip hdomXi hx hu hδ⟩

private noncomputable def xiProj {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {K : Set F} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (η : F) : F :=
  Classical.choose (exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv η)

private lemma xiProj_spec {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {K : Set F} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (η : F) :
    xiProj hne hclosed hconv η ∈ K ∧
      ‖η - xiProj hne hclosed hconv η‖ = ⨅ w : K, ‖η - w‖ :=
  Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv η)

private lemma xiProj_dist_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {K : Set F} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (η : F) {w : F} (hw : w ∈ K) :
    ‖η - xiProj hne hclosed hconv η‖ ≤ ‖η - w‖ := by
  rw [(xiProj_spec hne hclosed hconv η).2]
  exact ciInf_le (f := fun w' : K ↦ ‖η - w'‖) ⟨0, fun _ ⟨_, h⟩ ↦ h ▸ norm_nonneg _⟩ ⟨w, hw⟩

private lemma xiProj_eq_self {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {K : Set F} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {η : F} (hη : η ∈ K) :
    xiProj hne hclosed hconv η = η := by
  have hle := xiProj_dist_le hne hclosed hconv η hη
  rw [sub_self, norm_zero] at hle
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

private lemma xiProj_lipschitz {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {K : Set F} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (η₁ η₂ : F) :
    ‖xiProj hne hclosed hconv η₁ - xiProj hne hclosed hconv η₂‖ ≤ ‖η₁ - η₂‖ := by
  set v₁ := xiProj hne hclosed hconv η₁
  set v₂ := xiProj hne hclosed hconv η₂
  obtain ⟨hv₁, hmin₁⟩ := xiProj_spec hne hclosed hconv η₁
  obtain ⟨hv₂, hmin₂⟩ := xiProj_spec hne hclosed hconv η₂
  have hi₁ : ⟪η₁ - v₁, v₂ - v₁⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hv₁).mp hmin₁ v₂ hv₂
  have hi₂ : ⟪η₂ - v₂, v₁ - v₂⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv hv₂).mp hmin₂ v₁ hv₁
  rcases eq_or_lt_of_le (norm_nonneg (v₁ - v₂)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · have hneg : -⟪η₁ - v₁, v₁ - v₂⟫_ℝ = ⟪η₁ - v₁, v₂ - v₁⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hlin : ⟪v₁ - v₂, v₁ - v₂⟫_ℝ =
        ⟪η₁ - η₂, v₁ - v₂⟫_ℝ - ⟪η₁ - v₁, v₁ - v₂⟫_ℝ + ⟪η₂ - v₂, v₁ - v₂⟫_ℝ := by
      calc ⟪v₁ - v₂, v₁ - v₂⟫_ℝ
        _ = ⟪(η₁ - η₂) - (η₁ - v₁) + (η₂ - v₂), v₁ - v₂⟫_ℝ := by congr 1; abel
        _ = ⟪η₁ - η₂, v₁ - v₂⟫_ℝ - ⟪η₁ - v₁, v₁ - v₂⟫_ℝ + ⟪η₂ - v₂, v₁ - v₂⟫_ℝ := by
            rw [inner_add_left, inner_sub_left]
    have hsq : ‖v₁ - v₂‖ * ‖v₁ - v₂‖ ≤ ‖η₁ - η₂‖ * ‖v₁ - v₂‖ := by
      calc ‖v₁ - v₂‖ * ‖v₁ - v₂‖
        _ = ⟪v₁ - v₂, v₁ - v₂⟫_ℝ := (real_inner_self_eq_norm_mul_norm (v₁ - v₂)).symm
        _ ≤ ⟪η₁ - η₂, v₁ - v₂⟫_ℝ := by linarith
        _ ≤ ‖η₁ - η₂‖ * ‖v₁ - v₂‖ := real_inner_le_norm _ _
    exact le_of_mul_le_mul_right hsq hpos

/-- Existence of an `IsFrozenFastFlow` trajectory on `[0, δ]` when `P.domXi` is nonempty,
closed, and convex in a Hilbert space `F` and `P` admits a coupled plant flow `IsPlantFlow P`. -/
theorem exists_frozenFastFlow_of_convex_closed_isPlantFlow {E F U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hXi_ne : P.domXi.Nonempty) (hXi_closed : IsClosed P.domXi) (hXi_conv : Convex ℝ P.domXi)
    {ε : ℝ} (hε : 0 < ε) {x : E} (hx : x ∈ P.domX) {u : U} (hu : u ∈ P.domU)
    {ξ : F} (hξ : ξ ∈ P.domXi) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ ξF : ℝ → F, IsFrozenFastFlow P ε x u ξ δ ξF := by
  let π : F → F := xiProj hXi_ne hXi_closed hXi_conv
  let Vf : ℝ → F → F := fun _ η ↦ ε⁻¹ • P.gc x (π η) u
  have hVf_lip : ∀ τ : ℝ, ∀ η₁ η₂ : F,
      ‖Vf τ η₁ - Vf τ η₂‖ ≤ (ε⁻¹ * hLip.L_gc) * ‖η₁ - η₂‖ := by
    intro _ η₁ η₂
    have hgc := hLip.gc_lipschitz hx hx (xiProj_spec hXi_ne hXi_closed hXi_conv η₁).1
      (xiProj_spec hXi_ne hXi_closed hXi_conv η₂).1 hu hu
    dsimp only [Vf]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
    calc ε⁻¹ * ‖P.gc x (π η₁) u - P.gc x (π η₂) u‖
      _ ≤ ε⁻¹ * (hLip.L_gc * ‖π η₁ - π η₂‖) :=
          mul_le_mul_of_nonneg_left (hgc.trans (mul_le_mul_of_nonneg_left
            (norm_toLp_frozen_le x (π η₁) (π η₂) u) hLip.L_gc_pos.le)) (inv_pos.mpr hε).le
      _ ≤ ε⁻¹ * (hLip.L_gc * ‖η₁ - η₂‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (xiProj_lipschitz hXi_ne hXi_closed hXi_conv η₁ η₂) hLip.L_gc_pos.le)
            (inv_pos.mpr hε).le
      _ = (ε⁻¹ * hLip.L_gc) * ‖η₁ - η₂‖ := by ring
  have hVf_cont : Continuous (Function.uncurry Vf) := by
    have hlipW : LipschitzWith ⟨ε⁻¹ * hLip.L_gc, mul_nonneg (inv_pos.mpr hε).le hLip.L_gc_pos.le⟩
        (fun η : F ↦ ε⁻¹ • P.gc x (π η) u) :=
      LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact hVf_lip 0 η₁ η₂
    exact hlipW.continuous.comp continuous_snd
  let ξF : ℝ → F := ODE.nonautFlowGlobal Vf 0 ξ
  have hξF_init : ξF 0 = ξ := ODE.nonautFlowGlobal_init Vf 0 ξ
  have hξF_deriv : ∀ s : ℝ, HasDerivAt ξF (ε⁻¹ • P.gc x (π (ξF s)) u) s :=
    ODE.hasDerivAt_nonautFlowGlobal hVf_cont hVf_lip 0 ξ
  have hξF_cont : Continuous ξF :=
    continuous_iff_continuousAt.mpr fun s ↦ (hξF_deriv s).continuousAt
  have hfc_cont : Continuous (fun s : ℝ ↦ P.fc x (π (ξF s)) u) := by
    rw [continuous_iff_continuousAt]
    intro s
    rw [Metric.continuousAt_iff]
    intro e he
    have hL := hLip.L_fc_pos
    obtain ⟨d, hd, hb⟩ := Metric.continuousAt_iff.mp hξF_cont.continuousAt
      (e / hLip.L_fc) (by positivity)
    refine ⟨d, hd, fun t htd ↦ ?_⟩
    have hfc := hLip.fc_lipschitz hx hx (xiProj_spec hXi_ne hXi_closed hXi_conv (ξF t)).1
      (xiProj_spec hXi_ne hXi_closed hXi_conv (ξF s)).1 hu hu
    have hdist : ‖ξF t - ξF s‖ < e / hLip.L_fc := by simpa [dist_eq_norm] using hb htd
    rw [dist_eq_norm]
    calc ‖P.fc x (π (ξF t)) u - P.fc x (π (ξF s)) u‖
      _ ≤ hLip.L_fc * ‖π (ξF t) - π (ξF s)‖ :=
          hfc.trans (mul_le_mul_of_nonneg_left (norm_toLp_frozen_le x (π (ξF t)) (π (ξF s)) u)
            hL.le)
      _ ≤ hLip.L_fc * ‖ξF t - ξF s‖ :=
          mul_le_mul_of_nonneg_left (xiProj_lipschitz hXi_ne hXi_closed hXi_conv _ _) hL.le
      _ < hLip.L_fc * (e / hLip.L_fc) := mul_lt_mul_of_pos_left hdist hL
      _ = e := by field_simp [hL.ne']
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    (f := fun s : ℝ ↦ ‖P.fc x (π (ξF s)) u‖) hfc_cont.norm.continuousOn
  have hM₀_nn : 0 ≤ M₀ :=
    (norm_nonneg _).trans (hM₀ (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hδ)))
  have hM₀_bd : ∀ s ∈ Set.Icc (0 : ℝ) δ, ‖P.fc x (π (ξF s)) u‖ ≤ M₀ := fun s hs ↦
    hM₀ (Set.mem_image_of_mem _ hs)
  let K : ℝ := 2 * max hLip.L_fc (ε⁻¹ * hLip.L_gc)
  have hK_nn : 0 ≤ K := mul_nonneg zero_le_two (le_max_of_le_left hLip.L_fc_pos.le)
  have hgron : ∀ {μ : ℝ}, 0 < μ → μ ≤ 1 → ∀ s ∈ Set.Icc (0 : ℝ) δ,
      ‖(P.flow (μ * ε) x ξ u (μ * s)).2 - ξF s‖ ≤ gronwallBound 0 K (μ * M₀) s := by
    intro μ hμ hμ_le s hs
    let Z : ℝ → E × F := fun r ↦
      ((P.flow (μ * ε) x ξ u (μ * r)).1 - x, (P.flow (μ * ε) x ξ u (μ * r)).2 - ξF r)
    let Z' : ℝ → E × F := fun r ↦
      (μ • P.fc (P.flow (μ * ε) x ξ u (μ * r)).1 (P.flow (μ * ε) x ξ u (μ * r)).2 u,
        ε⁻¹ • P.gc (P.flow (μ * ε) x ξ u (μ * r)).1 (P.flow (μ * ε) x ξ u (μ * r)).2 u -
          ε⁻¹ • P.gc x (π (ξF r)) u)
    have hcontZ : ContinuousOn Z (Set.Icc 0 δ) := by
      have hmaps : Set.MapsTo (fun r : ℝ ↦ μ * r) (Set.Icc 0 δ) (Set.Ici 0) :=
        fun r hr ↦ mul_nonneg hμ.le hr.1
      have hfl_c : ContinuousOn (fun r : ℝ ↦ P.flow (μ * ε) x ξ u (μ * r)) (Set.Icc 0 δ) :=
        (hFlow.flow_continuousOn (mul_pos hμ hε) hx hξ hu).comp
          (continuous_const.mul continuous_id).continuousOn hmaps
      exact ((continuous_fst.comp_continuousOn hfl_c).sub continuousOn_const).prodMk
        ((continuous_snd.comp_continuousOn hfl_c).sub hξF_cont.continuousOn)
    have hderivZ : ∀ r ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt Z (Z' r) (Set.Ici r) r := by
      intro r hr
      have hfl_d := hFlow.flow_hasDerivWithinAt (mul_pos hμ hε) hx hξ hu (μ * r)
        (mul_nonneg hμ.le hr.1)
      have hmul_d : HasDerivWithinAt (fun t : ℝ ↦ μ * t) μ (Set.Ici r) r := by
        simpa using ((hasDerivAt_id r).const_mul μ).hasDerivWithinAt
      have hmaps : Set.MapsTo (fun t : ℝ ↦ μ * t) (Set.Ici r) (Set.Ici 0) :=
        fun t ht ↦ mul_nonneg hμ.le (hr.1.trans ht)
      have hcomp := hfl_d.scomp r hmul_d hmaps
      have hfst : HasDerivWithinAt (fun t : ℝ ↦ (P.flow (μ * ε) x ξ u (μ * t)).1 - x)
          (Z' r).1 (Set.Ici r) r := by
        simpa [Z', Prod.smul_mk] using
          ((ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt r hcomp).sub_const x
      have hsnd : HasDerivWithinAt (fun t : ℝ ↦ (P.flow (μ * ε) x ξ u (μ * t)).2 - ξF t)
          (Z' r).2 (Set.Ici r) r := by
        have h2 := ((ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt r hcomp).sub
          (hξF_deriv r).hasDerivWithinAt
        refine h2.congr_deriv ?_
        dsimp only [Z', Prod.smul_mk]
        rw [smul_smul, show μ * (μ * ε)⁻¹ = ε⁻¹ by field_simp [hμ.ne', hε.ne']]
        rfl
      exact hfst.prodMk hsnd
    have hinitZ : ‖Z 0‖ ≤ 0 := by
      simp only [Z, mul_zero, hFlow.flow_zero (mul_pos hμ hε) hx hξ hu, hξF_init, sub_self,
        Prod.norm_mk, norm_zero, max_self, le_rfl]
    have hboundZ : ∀ r ∈ Set.Ico (0 : ℝ) δ, ‖Z' r‖ ≤ K * ‖Z r‖ + μ * M₀ := by
      intro r hr
      have hr_icc : r ∈ Set.Icc (0 : ℝ) δ := ⟨hr.1, hr.2.le⟩
      have hmem := hFlow.flow_mem (mul_pos hμ hε) hx hξ hu (mul_nonneg hμ.le hr.1)
      have hπ_mem := (xiProj_spec hXi_ne hXi_closed hXi_conv (ξF r)).1
      set xr := (P.flow (μ * ε) x ξ u (μ * r)).1
      set ηr := (P.flow (μ * ε) x ξ u (μ * r)).2
      have hpi_ηr : π ηr = ηr := xiProj_eq_self hXi_ne hXi_closed hXi_conv hmem.2
      have hπ_diff : ‖ηr - π (ξF r)‖ ≤ ‖ηr - ξF r‖ := by
        calc ‖ηr - π (ξF r)‖
          _ = ‖π ηr - π (ξF r)‖ := by rw [hpi_ηr]
          _ ≤ ‖ηr - ξF r‖ := xiProj_lipschitz hXi_ne hXi_closed hXi_conv ηr (ξF r)
      have hxr_le : ‖xr - x‖ ≤ ‖Z r‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have hηr_le : ‖ηr - ξF r‖ ≤ ‖Z r‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      have hnorm_pair :
          ‖WithLp.toLp 2 (xr - x, WithLp.toLp 2 (ηr - π (ξF r), u - u))‖ ≤ 2 * ‖Z r‖ := by
        have h1 := norm_toLp_two_le_add (xr - x) (WithLp.toLp 2 (ηr - π (ξF r), u - u))
        have h2 := norm_toLp_two_le_add (ηr - π (ξF r)) (u - u)
        simp only [sub_self, norm_zero, add_zero] at h1 h2 ⊢
        linarith
      have h1 : ‖(Z' r).1‖ ≤ K * ‖Z r‖ + μ * M₀ := by
        dsimp only [Z']
        rw [norm_smul, Real.norm_of_nonneg hμ.le]
        have hfc_diff := (hLip.fc_lipschitz hmem.1 hx hmem.2 hπ_mem hu hu).trans
          (mul_le_mul_of_nonneg_left hnorm_pair hLip.L_fc_pos.le)
        have hfc_tri : ‖P.fc xr ηr u‖ ≤ M₀ + hLip.L_fc * (2 * ‖Z r‖) := by
          calc ‖P.fc xr ηr u‖
            _ = ‖P.fc x (π (ξF r)) u + (P.fc xr ηr u - P.fc x (π (ξF r)) u)‖ := by abel_nf
            _ ≤ ‖P.fc x (π (ξF r)) u‖ + ‖P.fc xr ηr u - P.fc x (π (ξF r)) u‖ := norm_add_le _ _
            _ ≤ M₀ + hLip.L_fc * (2 * ‖Z r‖) := add_le_add (hM₀_bd r hr_icc) hfc_diff
        have hle_max : 2 * hLip.L_fc * ‖Z r‖ ≤ K * ‖Z r‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two) (norm_nonneg _)
        have hnonneg_prod : 0 ≤ 2 * hLip.L_fc * ‖Z r‖ :=
          mul_nonneg (mul_nonneg zero_le_two hLip.L_fc_pos.le) (norm_nonneg _)
        calc μ * ‖P.fc xr ηr u‖
          _ ≤ μ * (M₀ + hLip.L_fc * (2 * ‖Z r‖)) := mul_le_mul_of_nonneg_left hfc_tri hμ.le
          _ = μ * (2 * hLip.L_fc * ‖Z r‖) + μ * M₀ := by ring
          _ ≤ 1 * (K * ‖Z r‖) + μ * M₀ :=
              add_le_add_left (mul_le_mul hμ_le hle_max hnonneg_prod zero_le_one) (μ * M₀)
          _ = K * ‖Z r‖ + μ * M₀ := by ring
      have h2 : ‖(Z' r).2‖ ≤ K * ‖Z r‖ + μ * M₀ := by
        dsimp only [Z']
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
        have hgc_diff := (hLip.gc_lipschitz hmem.1 hx hmem.2 hπ_mem hu hu).trans
          (mul_le_mul_of_nonneg_left hnorm_pair hLip.L_gc_pos.le)
        have hμM : 0 ≤ μ * M₀ := mul_nonneg hμ.le hM₀_nn
        calc ε⁻¹ * ‖P.gc xr ηr u - P.gc x (π (ξF r)) u‖
          _ ≤ ε⁻¹ * (hLip.L_gc * (2 * ‖Z r‖)) :=
              mul_le_mul_of_nonneg_left hgc_diff (inv_pos.mpr hε).le
          _ = 2 * (ε⁻¹ * hLip.L_gc) * ‖Z r‖ := by ring
          _ ≤ 2 * max hLip.L_fc (ε⁻¹ * hLip.L_gc) * ‖Z r‖ + μ * M₀ := by
              have hle : 2 * (ε⁻¹ * hLip.L_gc) * ‖Z r‖ ≤
                  2 * max hLip.L_fc (ε⁻¹ * hLip.L_gc) * ‖Z r‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two) (norm_nonneg _)
              linarith
          _ = K * ‖Z r‖ + μ * M₀ := rfl
      rw [Prod.norm_def]
      exact max_le h1 h2
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcontZ hderivZ hinitZ hboundZ s hs
    rw [sub_zero] at hgr
    exact (by rw [Prod.norm_def]; exact le_max_right _ _ : ‖(Z s).2‖ ≤ ‖Z s‖).trans hgr
  have hinv_ξF : ∀ s ∈ Set.Icc (0 : ℝ) δ, ξF s ∈ P.domXi := by
    intro s hs
    let μ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hμ_pos : ∀ n : ℕ, 0 < μ n := fun n ↦ by positivity
    have hμ_le : ∀ n : ℕ, μ n ≤ 1 := fun n ↦
      div_le_one_of_le₀ (by linarith) (by positivity)
    have hmem_n : ∀ n : ℕ, (P.flow (μ n * ε) x ξ u (μ n * s)).2 ∈ P.domXi := fun n ↦
      (hFlow.flow_mem (mul_pos (hμ_pos n) hε) hx hξ hu (mul_nonneg (hμ_pos n).le hs.1)).2
    have hlim_eps : Tendsto (fun n : ℕ ↦ μ n * M₀) atTop (𝓝 0) := by
      simpa [μ] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const M₀
    have hlim_gr : Tendsto (fun n : ℕ ↦ gronwallBound 0 K (μ n * M₀) s) atTop (𝓝 0) := by
      have hc := (gronwallBound_continuous_ε 0 K s).continuousAt.tendsto.comp hlim_eps
      rw [gronwallBound_ε0_δ0] at hc
      exact hc
    have hlim_norm : Tendsto (fun n : ℕ ↦ ‖(P.flow (μ n * ε) x ξ u (μ n * s)).2 - ξF s‖)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_gr
        (fun _ ↦ norm_nonneg _) (fun n ↦ hgron (hμ_pos n) (hμ_le n) s hs)
    exact hXi_closed.mem_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr hlim_norm)
      (Eventually.of_forall hmem_n)
  refine ⟨ξF, isFrozenFastFlow_iff.mpr ⟨hξF_init, hξF_cont.continuousOn, hinv_ξF, fun s hs ↦ ?_⟩⟩
  have hπ_eq : π (ξF s) = ξF s :=
    xiProj_eq_self hXi_ne hXi_closed hXi_conv (hinv_ξF s ⟨hs.1, hs.2.le⟩)
  simpa only [hπ_eq] using (hξF_deriv s).hasDerivWithinAt

/-- Local Picard-Lindelöf existence of an `IsFrozenFastFlow` trajectory starting at `ξ` when a
closed ball `Metric.closedBall ξ ρ` (`ρ > 0`) lies inside `P.domXi`. -/
theorem exists_frozenFastFlow_local {E F U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup U]
    {P : PlantDynamics E F U} (hLip : PlantSlowness P) {ε : ℝ} (hε : 0 < ε)
    {x : E} (hx : x ∈ P.domX) {u : U} (hu : u ∈ P.domU) {ξ : F} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.closedBall ξ ρ ⊆ P.domXi) :
    ∃ δ_exist > (0 : ℝ), ∀ ⦃δ : ℝ⦄, 0 ≤ δ → δ < δ_exist →
      ∃ ξF : ℝ → F, IsFrozenFastFlow P ε x u ξ δ ξF := by
  have hξ_mem : ξ ∈ P.domXi := hball (Metric.mem_closedBall_self hρ.le)
  let K_lip : ℝ := ε⁻¹ * hLip.L_gc
  have hK_pos : 0 < K_lip := mul_pos (inv_pos.mpr hε) hLip.L_gc_pos
  let M_bd : ℝ := ε⁻¹ * (‖P.gc x ξ u‖ + hLip.L_gc * ρ)
  have hM_nn : 0 ≤ M_bd :=
    mul_nonneg (inv_pos.mpr hε).le (add_nonneg (norm_nonneg _) (mul_nonneg hLip.L_gc_pos.le hρ.le))
  let δ_exist : ℝ := ρ / (M_bd + 1)
  have hδ_exist_pos : 0 < δ_exist := div_pos hρ (by linarith)
  refine ⟨δ_exist, hδ_exist_pos, fun δ hδ_nn hδ_lt ↦ ?_⟩
  rcases eq_or_lt_of_le hδ_nn with rfl | hδ_pos
  · exact ⟨fun _ ↦ ξ, isFrozenFastFlow_iff.mpr
      ⟨rfl, continuousOn_const, fun _ _ ↦ hξ_mem, fun s hs ↦ absurd hs (by simp)⟩⟩
  · let a_nn : ℝ≥0 := ⟨ρ, hρ.le⟩
    let L_nn : ℝ≥0 := ⟨M_bd, hM_nn⟩
    let K_nn : ℝ≥0 := ⟨K_lip, hK_pos.le⟩
    let t₀ : Set.Icc (0 : ℝ) δ := ⟨0, ⟨le_rfl, hδ_pos.le⟩⟩
    have hb : ∀ η ∈ Metric.closedBall ξ a_nn, ‖ε⁻¹ • P.gc x η u‖ ≤ L_nn := by
      intro η hη
      have hη_mem : η ∈ P.domXi := hball hη
      have hηξ : ‖η - ξ‖ ≤ ρ := mem_closedBall_iff_norm.mp hη
      have hgc_diff : ‖P.gc x η u - P.gc x ξ u‖ ≤ hLip.L_gc * ρ :=
        ((hLip.gc_lipschitz hx hx hη_mem hξ_mem hu hu).trans
          (mul_le_mul_of_nonneg_left (norm_toLp_frozen_le x η ξ u) hLip.L_gc_pos.le)).trans
            (mul_le_mul_of_nonneg_left hηξ hLip.L_gc_pos.le)
      change ‖ε⁻¹ • P.gc x η u‖ ≤ M_bd
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hε).le]
      have htri : ‖P.gc x η u‖ ≤ ‖P.gc x ξ u‖ + hLip.L_gc * ρ := by
        calc ‖P.gc x η u‖
          _ = ‖P.gc x ξ u + (P.gc x η u - P.gc x ξ u)‖ := by abel_nf
          _ ≤ ‖P.gc x ξ u‖ + ‖P.gc x η u - P.gc x ξ u‖ := norm_add_le _ _
          _ ≤ ‖P.gc x ξ u‖ + hLip.L_gc * ρ := add_le_add_right hgc_diff _
      exact mul_le_mul_of_nonneg_left htri (inv_pos.mpr hε).le
    have hl : LipschitzOnWith K_nn (fun η : F ↦ ε⁻¹ • P.gc x η u)
        (Metric.closedBall ξ a_nn) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro η₁ hη₁ η₂ hη₂
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr hε).le]
      have hgc_lip : ‖P.gc x η₁ u - P.gc x η₂ u‖ ≤ hLip.L_gc * ‖η₁ - η₂‖ :=
        (hLip.gc_lipschitz hx hx (hball hη₁) (hball hη₂) hu hu).trans
          (mul_le_mul_of_nonneg_left (norm_toLp_frozen_le x η₁ η₂ u) hLip.L_gc_pos.le)
      exact (mul_le_mul_of_nonneg_left hgc_lip (inv_pos.mpr hε).le).trans_eq
        (by rw [show (K_nn : ℝ) = K_lip from rfl, mul_assoc])
    have hm : (L_nn : ℝ) * max (δ - (t₀ : ℝ)) ((t₀ : ℝ) - 0) ≤ (a_nn : ℝ) - (0 : ℝ≥0) := by
      change M_bd * max (δ - 0) (0 - 0) ≤ ρ - 0
      rw [sub_zero, sub_self, sub_zero, max_eq_left hδ_pos.le]
      have hδ_mul : δ * (M_bd + 1) < ρ := (lt_div_iff₀ (by linarith)).mp hδ_lt
      nlinarith
    have hf : IsPicardLindelof (fun _ η ↦ ε⁻¹ • P.gc x η u) t₀ ξ a_nn 0 L_nn K_nn :=
      IsPicardLindelof.of_time_independent hb hl hm
    obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf (Metric.mem_closedBall_self le_rfl)
    refine ⟨α.compProj, isFrozenFastFlow_iff.mpr ⟨?_, α.continuous_compProj.continuousOn, ?_, ?_⟩⟩
    · change α.compProj (t₀ : ℝ) = ξ
      rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
    · intro s _
      exact hball (α.compProj_mem_closedBall hf.mul_max_le)
    · intro s hs
      have hderiv_Icc : HasDerivWithinAt α.compProj
          (ε⁻¹ • P.gc x (α.compProj s) u) (Set.Icc 0 δ) s := by
        refine (ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
          α.continuous_compProj.continuousOn
          (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le) ξ ⟨hs.1, hs.2.le⟩).congr_of_mem ?_
          ⟨hs.1, hs.2.le⟩
        intro t' ht'
        nth_rw 1 [← hα]
        rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
      have hnhds : Set.Icc 0 δ ∈ 𝓝[≥] s := by
        have hIic : Set.Iic δ ∈ 𝓝[≥] s := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hs.2)
        have hsub_s : Set.Ici s ∩ Set.Iic δ ⊆ Set.Icc 0 δ :=
          fun r hr ↦ ⟨hs.1.trans (Set.mem_Ici.mp hr.1), Set.mem_Iic.mp hr.2⟩
        exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hIic) hsub_s
      exact hderiv_Icc.mono_of_mem_nhdsWithin hnhds

/-- Uniqueness on `[0, δ]` of any `IsFrozenFastFlow` trajectory with the same initial state
and frozen `(x, u)`. -/
theorem frozenFastFlow_unique {E F U : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup U] {P : PlantDynamics E F U}
    (hLip : PlantSlowness P) {ε : ℝ} {x : E} (hx : x ∈ P.domX) {u : U} (hu : u ∈ P.domU)
    {ξ : F} {δ : ℝ} {ξF₁ ξF₂ : ℝ → F}
    (hξF₁ : IsFrozenFastFlow P ε x u ξ δ ξF₁) (hξF₂ : IsFrozenFastFlow P ε x u ξ δ ξF₂) :
    Set.EqOn ξF₁ ξF₂ (Set.Icc 0 δ) := by
  let K : ℝ≥0 := ⟨|ε⁻¹| * hLip.L_gc, mul_nonneg (abs_nonneg _) hLip.L_gc_pos.le⟩
  have hv : LipschitzOnWith K (fun η : F ↦ ε⁻¹ • P.gc x η u) P.domXi := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro η₁ hη₁ η₂ hη₂
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left ((hLip.gc_lipschitz hx hx hη₁ hη₂ hu hu).trans
      (mul_le_mul_of_nonneg_left (norm_toLp_frozen_le x η₁ η₂ u) hLip.L_gc_pos.le))
        (abs_nonneg _)).trans_eq (by rw [show (K : ℝ) = |ε⁻¹| * hLip.L_gc from rfl, mul_assoc])
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hv)
    hξF₁.2.1 hξF₁.2.2.2 (fun s hs ↦ hξF₁.2.2.1 s ⟨hs.1, hs.2.le⟩)
    hξF₂.2.1 hξF₂.2.2.2 (fun s hs ↦ hξF₂.2.2.1 s ⟨hs.1, hs.2.le⟩)
    (hξF₁.1.trans hξF₂.1.symm)

/-- Shifted optimizer update `Ã(z̃, x) := A(z̃ + z⋆(x), x) - z⋆(x)` in error coordinates. -/
@[expose] def tmpc {E U Z : Type*} [AddGroup Z] (M : MPCOptimizerSystem E U Z) (zStar : E → Z)
    (ztilde : Z) (x : E) : Z := M.alg (ztilde + zStar x) x - zStar x

/-- Definitional equality for `tmpc`. -/
theorem tmpc_def {E U Z : Type*} [AddGroup Z] (M : MPCOptimizerSystem E U Z) (zStar : E → Z) :
    tmpc M zStar = fun ztilde x ↦ M.alg (ztilde + zStar x) x - zStar x := rfl

/-- Evaluation formula for `tmpc`. -/
@[simp, grind =] theorem tmpc_apply {E U Z : Type*} [AddGroup Z] (M : MPCOptimizerSystem E U Z)
    (zStar : E → Z) (ztilde : Z) (x : E) :
    tmpc M zStar ztilde x = M.alg (ztilde + zStar x) x - zStar x := rfl

/-- Equilibrium manifold shift `Δξ^{eq}(x, x', z̃, z̃')`. -/
@[expose] def deltaXiEq {E F U Z : Type*} [Sub F] [Add Z] (M : MPCOptimizerSystem E U Z)
    (xiEq : E → U → F) (zStar : E → Z) (x x' : E) (ztilde ztilde' : Z) : F :=
  xiEq x (M.proj (ztilde + zStar x)) - xiEq x' (M.proj (ztilde' + zStar x'))

/-- Definitional equality for `deltaXiEq`. -/
theorem deltaXiEq_def {E F U Z : Type*} [Sub F] [Add Z] (M : MPCOptimizerSystem E U Z)
    (xiEq : E → U → F) (zStar : E → Z) :
    deltaXiEq M xiEq zStar = fun x x' ztilde ztilde' ↦
      xiEq x (M.proj (ztilde + zStar x)) - xiEq x' (M.proj (ztilde' + zStar x')) := rfl

/-- Evaluation formula for `deltaXiEq`. -/
@[simp, grind =] theorem deltaXiEq_apply {E F U Z : Type*} [Sub F] [Add Z]
    (M : MPCOptimizerSystem E U Z) (xiEq : E → U → F) (zStar : E → Z) (x x' : E)
    (ztilde ztilde' : Z) :
    deltaXiEq M xiEq zStar x x' ztilde ztilde' =
      xiEq x (M.proj (ztilde + zStar x)) - xiEq x' (M.proj (ztilde' + zStar x')) := rfl

/-- Boundary-layer candidate Lyapunov function `U(ξ̃, z̃) := G(ξ̃) + κ L(z̃)`. -/
@[expose] def blLyap {E F U Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (κ : ℝ) (ξtilde : F) (ztilde : Z) : ℝ := hFast.G ξtilde + κ * hMPC.L ztilde

/-- Definitional equality for `blLyap`. -/
theorem blLyap_def {E F U Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M) (κ : ℝ) :
    blLyap hFast hMPC κ = fun ξtilde ztilde ↦ hFast.G ξtilde + κ * hMPC.L ztilde := rfl

/-- Evaluation formula for `blLyap`. -/
@[simp, grind =] theorem blLyap_apply {E F U Z : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (κ : ℝ) (ξtilde : F) (ztilde : Z) :
    blLyap hFast hMPC κ ξtilde ztilde = hFast.G ξtilde + κ * hMPC.L ztilde := rfl

section Helpers
variable {E F U Z : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}

/-- Norm bound `‖Δξ^{eq}(x, x, z̃, Ã(z̃, x))‖ ≤ L_ξ L_Π (L_A + 1) ‖z̃‖` at frozen state `x`. -/
theorem deltaXiEq_same_x_norm_le (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) {x : E} (hx : x ∈ feasSet M) {ztilde : Z}
    (hz : ztilde + hMPC.zStar x ∈ M.domZ) :
    ‖deltaXiEq M hFast.xiEq hMPC.zStar x x ztilde (tmpc M hMPC.zStar ztilde x)‖ ≤
      hFast.L_xi * hMPC.L_proj * (hMPC.L_alg + 1) * ‖ztilde‖ := by
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  let z : Z := ztilde + hMPC.zStar x
  have halg_mem : M.alg z x ∈ M.domZ := hMPC.alg_mem hz hx
  have hxi := hFast.xiEq_lipschitz hx_dom hx_dom (hMPC.proj_mem hz) (hMPC.proj_mem halg_mem)
  have hlp_u : ‖WithLp.toLp 2 (x - x, M.proj z - M.proj (M.alg z x))‖ ≤
      ‖M.proj z - M.proj (M.alg z x)‖ := by
    have h := norm_toLp_two_le_add (x - x) (M.proj z - M.proj (M.alg z x)); simp [sub_self] at h ⊢
  have hdiff_z : ‖z - M.alg z x‖ ≤ (hMPC.L_alg + 1) * ‖ztilde‖ := by
    have hlp_z : ‖WithLp.toLp 2 (z - hMPC.zStar x, x - x)‖ ≤ ‖ztilde‖ := by
      have h := norm_toLp_two_le_add (z - hMPC.zStar x) (x - x); simp [z, sub_self] at h ⊢
    have halg' : ‖M.alg z x - hMPC.zStar x‖ ≤ hMPC.L_alg * ‖ztilde‖ := by
      rw [hMPC.zStar_fixed hx]; exact (hMPC.alg_lipschitz hz (hMPC.zStar_mem hx) hx hx).trans
        (mul_le_mul_of_nonneg_left hlp_z hMPC.L_alg_pos.le)
    rw [show z - M.alg z x = ztilde - (M.alg z x - hMPC.zStar x) by dsimp [z]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add_right halg' _).trans_eq (by ring))
  rw [deltaXiEq_apply, show tmpc M hMPC.zStar ztilde x + hMPC.zStar x = M.alg z x by simp [z]]
  exact (hxi.trans (mul_le_mul_of_nonneg_left hlp_u hFast.L_xi_pos.le)).trans
    ((mul_le_mul_of_nonneg_left ((hMPC.proj_lipschitz hz halg_mem).trans
      (mul_le_mul_of_nonneg_left hdiff_z hMPC.L_proj_pos.le)) hFast.L_xi_pos.le).trans_eq
        (by ring))

/-- Quadratic sandwich bounds for `blLyap` on admissible error states. -/
theorem blLyap_quadratic_bounds (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) {κ : ℝ} (hκ : 0 < κ) {x : E} (hx : x ∈ feasSet M)
    {ξtilde : F} {ztilde : Z}
    (hξ : ξtilde + hFast.xiEq x (M.proj (ztilde + hMPC.zStar x)) ∈ P.domXi)
    (hz : ztilde + hMPC.zStar x ∈ M.domZ) :
    min hFast.a₁ (κ * hMPC.d₁) * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ≤
        blLyap hFast hMPC κ ξtilde ztilde ∧
      blLyap hFast hMPC κ ξtilde ztilde ≤
        max hFast.a₂ (κ * hMPC.d₂) * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) := by
  have hG := hFast.G_bounds (hMPC.stateSet_subset hx.1) hξ (hMPC.proj_mem hz)
  have hL := hMPC.L_bounds hz hx
  rw [add_sub_cancel_right] at hG hL; rw [blLyap_apply]
  exact ⟨by nlinarith [min_le_left hFast.a₁ (κ * hMPC.d₁), min_le_right hFast.a₁ (κ * hMPC.d₁),
      sq_nonneg ‖ξtilde‖, sq_nonneg ‖ztilde‖, mul_le_mul_of_nonneg_left hL.1 hκ.le],
    by nlinarith [le_max_left hFast.a₂ (κ * hMPC.d₂), le_max_right hFast.a₂ (κ * hMPC.d₂),
      sq_nonneg ‖ξtilde‖, sq_nonneg ‖ztilde‖, mul_le_mul_of_nonneg_left hL.2 hκ.le]⟩

private theorem G_zero_eq_zero (hFast : FastSubsystemAssumption P) {x : E} (hx : x ∈ P.domX)
    {u : U} (hu : u ∈ P.domU) : hFast.G 0 = 0 := by
  have hbd := (hFast.G_bounds hx (hFast.xiEq_mem hx hu) hu).2
  rw [sub_self, norm_zero] at hbd; exact le_antisymm (by simpa using hbd) (hFast.G_nonneg 0)

private theorem g_add_sub_le (hFast : FastSubsystemAssumption P) {x : E} (hx : x ∈ P.domX)
    {u : U} (hu : u ∈ P.domU) (η Δ : F) :
    hFast.G (η + Δ) - hFast.G η ≤ (hFast.a₄ / 2) * (2 * (‖Δ‖ * ‖η‖) + ‖Δ‖ ^ 2) := by
  have ha₄ := hFast.a₄_pos
  have habs := le_of_abs_le ((abs_sub_le_of_fderiv_lipschitz_min ha₄.le hFast.G_nonneg
    (G_zero_eq_zero hFast hx hu) hFast.G_hasDeriv hFast.G_grad_lip (η + Δ) η).2)
  have hsum : ‖η + Δ - 0‖ + ‖η - 0‖ ≤ 2 * ‖η‖ + ‖Δ‖ := by
    simp only [sub_zero]; linarith [norm_add_le η Δ]
  rw [show η + Δ - η = Δ by abel] at habs
  exact (habs.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)

private theorem exp_decay_of_deriv_le {g g' : ℝ → ℝ} {δ β R : ℝ} (hδ : 0 ≤ δ) (hβ : 0 < β)
    (hcont : ContinuousOn g (Set.Icc 0 δ))
    (hderiv : ∀ s ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt g (g' s) (Set.Ici s) s)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) δ, g' s + β * g s ≤ R) :
    g δ ≤ Real.exp (-(β * δ)) * g 0 + ((1 - Real.exp (-(β * δ))) / β) * R := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (β * s) * g s - ((Real.exp (β * s) - 1) / β) * R
  let φ' : ℝ → ℝ := fun s ↦
    (β * Real.exp (β * s)) * g s + Real.exp (β * s) * g' s - Real.exp (β * s) * R
  have hcexp : Continuous (fun s : ℝ ↦ Real.exp (β * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hcφ : ContinuousOn φ (Set.Icc 0 δ) := (hcexp.continuousOn.mul hcont).sub
    (((hcexp.sub continuous_const).div_const β).mul continuous_const).continuousOn
  have hdφ : ∀ s ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt φ (φ' s) (Set.Ici s) s := fun s hs ↦ by
    have hde : HasDerivAt (fun t ↦ Real.exp (β * t)) (β * Real.exp (β * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul β).exp
    exact (hde.hasDerivWithinAt.mul (hderiv s hs)).sub
      ((((hde.sub_const 1).div_const β).mul_const R).congr_deriv
        (by field_simp [hβ.ne'])).hasDerivWithinAt
  have hbφ : ∀ s ∈ Set.Ico (0 : ℝ) δ, φ' s ≤ 0 := fun s hs ↦ by
    dsimp only [φ']; linear_combination mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (β * s)).le
      (sub_nonpos.mpr (hbound s hs))
  have hm := mul_le_mul_of_nonneg_left
    (image_le_of_deriv_right_le_deriv_boundary (B := fun _ ↦ φ 0) (B' := fun _ ↦ 0) hcφ hdφ le_rfl
      continuousOn_const (fun s _ ↦ hasDerivWithinAt_const s (Set.Ici s) (φ 0)) hbφ
      (Set.right_mem_Icc.mpr hδ)) (Real.exp_pos (-(β * δ))).le
  have hprod : Real.exp (-(β * δ)) * Real.exp (β * δ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  dsimp only [φ] at hm; rw [mul_zero, Real.exp_zero, one_mul, sub_self, zero_div, zero_mul] at hm
  have h1 : Real.exp (-(β * δ)) * (Real.exp (β * δ) * g δ) = g δ := by
    rw [← mul_assoc, hprod, one_mul]
  have h2 : Real.exp (-(β * δ)) * (((Real.exp (β * δ) - 1) / β) * R) =
      ((1 - Real.exp (-(β * δ))) / β) * R := by
    rw [show Real.exp (-(β * δ)) * (((Real.exp (β * δ) - 1) / β) * R) =
      (Real.exp (-(β * δ)) * (Real.exp (β * δ) - 1) / β) * R by ring,
      show Real.exp (-(β * δ)) * (Real.exp (β * δ) - 1) = 1 - Real.exp (-(β * δ)) by
        linear_combination hprod]
  linarith

private theorem sylvester_threshold_pos {a d k₁ k₂ κ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hκ : k₁ ^ 2 / (a * d) + k₂ / d < κ) : (-k₁) ^ 2 < a * (κ * d - k₂) := by
  have hmul := mul_lt_mul_of_pos_left (show k₁ ^ 2 / (a * d) < κ - k₂ / d by linarith)
    (mul_pos ha hd)
  rw [show a * d * (k₁ ^ 2 / (a * d)) = k₁ ^ 2 by field_simp [ha.ne', hd.ne'],
    show a * d * (κ - k₂ / d) = a * (κ * d - k₂) by field_simp [hd.ne']] at hmul
  simpa [neg_sq] using hmul

private theorem bl_step_algebra {g_end g_init g_bl l_next l_init a₃ d₃ κ k₁ k₂ b₃ u v : ℝ}
    (hdec : g_end - g_init ≤ -a₃ * u ^ 2) (hpert : g_bl - g_end ≤ 2 * k₁ * u * v + k₂ * v ^ 2)
    (hL : κ * (l_next - l_init) ≤ -κ * d₃ * v ^ 2)
    (hqs : b₃ * (u ^ 2 + v ^ 2) ≤ a₃ * u ^ 2 + 2 * -k₁ * u * v + (κ * d₃ - k₂) * v ^ 2) :
    (g_bl + κ * l_next) - (g_init + κ * l_init) ≤ -b₃ * (u ^ 2 + v ^ 2) := by
  linear_combination hdec + hpert + hL + hqs

private theorem coupled_step_algebra
    {g_end g_init g_bl l_next l_init a₃ C_G c_x C_uv d₃ κ k₁ k₂ b₃ δ x_sq u v : ℝ}
    (hdec : g_end - g_init ≤ -a₃ * u ^ 2 + C_G * δ ^ 2 * (x_sq + u ^ 2 + v ^ 2))
    (hpert : g_bl - g_end ≤ 2 * k₁ * u * v + k₂ * v ^ 2 + c_x * δ ^ 2 * x_sq)
    (hL : κ * (l_next - l_init) ≤ -κ * d₃ * v ^ 2)
    (huv : C_G * δ ^ 2 * (u ^ 2 + v ^ 2) ≤ C_uv * δ * (u ^ 2 + v ^ 2))
    (hqs : b₃ * (u ^ 2 + v ^ 2) ≤ a₃ * u ^ 2 + 2 * -k₁ * u * v + (κ * d₃ - k₂) * v ^ 2) :
    (g_bl + κ * l_next) - (g_init + κ * l_init) ≤
      -b₃ * (u ^ 2 + v ^ 2) + (C_G + c_x) * δ ^ 2 * x_sq + C_uv * δ * (u ^ 2 + v ^ 2) := by
  linear_combination hdec + hpert + hL + huv + hqs

/-- Exponential decay of `G` along a frozen-`(x, u)` fast trajectory on `[0, δ]` (`ε = η * δ`). -/
theorem frozenFast_G_decay (hFast : FastSubsystemAssumption P) {η δ : ℝ} (hη : 0 < η)
    (hδ : 0 < δ) {x : E} (hx : x ∈ P.domX) {u : U} (hu : u ∈ P.domU) {ξtilde : F} {ξF : ℝ → F}
    (hξF : IsFrozenFastFlow P (η * δ) x u (ξtilde + hFast.xiEq x u) δ ξF) :
    hFast.G (ξF δ - hFast.xiEq x u) ≤
        Real.exp (-(hFast.a₃ / (η * hFast.a₂))) * hFast.G ξtilde ∧
      hFast.G (ξF δ - hFast.xiEq x u) - hFast.G ξtilde ≤
        -((1 - Real.exp (-(hFast.a₃ / (η * hFast.a₂)))) * hFast.a₁) * ‖ξtilde‖ ^ 2 := by
  have hε : 0 < η * δ := mul_pos hη hδ
  have ha₁ := hFast.a₁_pos; have ha₂ := hFast.a₂_pos; have ha₃ := hFast.a₃_pos
  obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = hFast.a₃ / (η * δ * hFast.a₂) := ⟨_, rfl⟩
  have hβ_pos : 0 < β := by rw [hβ_def]; positivity
  have hcont : ContinuousOn (fun s ↦ hFast.G (ξF s - hFast.xiEq x u)) (Set.Icc 0 δ) :=
    (continuous_iff_continuousAt.mpr fun v ↦ (hFast.G_hasDeriv v).continuousAt).comp_continuousOn
      (hξF.2.1.sub continuousOn_const)
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) δ,
      HasDerivWithinAt (fun t ↦ hFast.G (ξF t - hFast.xiEq x u))
        ⟪hFast.G_grad (ξF s - hFast.xiEq x u), (η * δ)⁻¹ • P.gc x (ξF s) u⟫_ℝ (Set.Ici s) s :=
    fun s hs ↦ by
      have hc := (hFast.G_hasDeriv (ξF s - hFast.xiEq x u)).comp_hasDerivWithinAt s
        ((hξF.2.2.2 s hs).sub_const (hFast.xiEq x u))
      rwa [innerSL_apply_apply] at hc
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) δ,
      ⟪hFast.G_grad (ξF s - hFast.xiEq x u), (η * δ)⁻¹ • P.gc x (ξF s) u⟫_ℝ +
        β * hFast.G (ξF s - hFast.xiEq x u) ≤ 0 := fun s hs ↦ by
    have hmem : ξF s ∈ P.domXi := hξF.2.2.1 s ⟨hs.1, hs.2.le⟩
    have hinner : ⟪hFast.G_grad (ξF s - hFast.xiEq x u), (η * δ)⁻¹ • P.gc x (ξF s) u⟫_ℝ ≤
        -(hFast.a₃ / (η * δ)) * ‖ξF s - hFast.xiEq x u‖ ^ 2 := by
      rw [real_inner_smul_right]; exact (mul_le_mul_of_nonneg_left (hFast.G_descent hx hmem hu)
        (inv_nonneg.mpr hε.le)).trans_eq (by ring)
    have hβG : β * hFast.G (ξF s - hFast.xiEq x u) ≤
        (hFast.a₃ / (η * δ)) * ‖ξF s - hFast.xiEq x u‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (hFast.G_bounds hx hmem hu).2 hβ_pos.le).trans_eq
        (by rw [hβ_def]; field_simp [hη.ne', hδ.ne', ha₂.ne'])
    linarith
  have hdecay := exp_decay_of_deriv_le hδ.le hβ_pos hcont hderiv hbound
  rw [hξF.1, add_sub_cancel_right, mul_zero, add_zero,
    show β * δ = hFast.a₃ / (η * hFast.a₂) by rw [hβ_def]; field_simp [hη.ne', hδ.ne', ha₂.ne']]
    at hdecay
  have hξ0 : ξtilde + hFast.xiEq x u ∈ P.domXi :=
    hξF.1 ▸ hξF.2.2.1 0 (Set.left_mem_Icc.mpr hδ.le)
  have hG_low : hFast.a₁ * ‖ξtilde‖ ^ 2 ≤ hFast.G ξtilde := by
    simpa [add_sub_cancel_right] using (hFast.G_bounds hx hξ0 hu).1
  have hexp_lt : Real.exp (-(hFast.a₃ / (η * hFast.a₂))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  exact ⟨hdecay, by linarith [mul_le_mul_of_nonneg_left hG_low (sub_pos.mpr hexp_lt).le]⟩

/-- Exponential Lyapunov bounds and one-step decrease for frozen-`x` boundary-layer dynamics
along an explicit `IsFrozenFastFlow` witness. -/
theorem lemma_bl_frozen_of_isFrozenFastFlow (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) {η : ℝ} (hη : 0 < η) :
    ∃ κ_bar > (0 : ℝ), ∀ ⦃κ : ℝ⦄, κ_bar < κ →
      ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ b₃ > (0 : ℝ),
        ∀ ⦃δ : ℝ⦄, 0 < δ → ∀ ⦃x : E⦄, x ∈ feasSet M →
          ∀ ⦃ξtilde : F⦄ ⦃ztilde : Z⦄,
            ξtilde + hFast.xiEq x (M.proj (ztilde + hMPC.zStar x)) ∈ P.domXi →
            ztilde + hMPC.zStar x ∈ M.domZ →
            ∀ ⦃ξF : ℝ → F⦄,
              IsFrozenFastFlow P (η * δ) x (M.proj (ztilde + hMPC.zStar x))
                (ξtilde + hFast.xiEq x (M.proj (ztilde + hMPC.zStar x))) δ ξF →
              let ztilde' := tmpc M hMPC.zStar ztilde x
              let ξtilde' := (ξF δ - hFast.xiEq x (M.proj (ztilde + hMPC.zStar x))) +
                deltaXiEq M hFast.xiEq hMPC.zStar x x ztilde ztilde'
              b₁ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ≤ blLyap hFast hMPC κ ξtilde ztilde ∧
              blLyap hFast hMPC κ ξtilde ztilde ≤ b₂ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ∧
              blLyap hFast hMPC κ ξtilde' ztilde' - blLyap hFast hMPC κ ξtilde ztilde ≤
                -b₃ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) := by
  have ha₁ := hFast.a₁_pos; have ha₂ := hFast.a₂_pos
  have ha₃ := hFast.a₃_pos; have ha₄ := hFast.a₄_pos
  have hd₁ := hMPC.d₁_pos; have hd₃ := hMPC.d₃_pos
  have hexp_lt : Real.exp (-(hFast.a₃ / (η * hFast.a₂))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  obtain ⟨a₃_t, ha₃_def⟩ :
      ∃ c : ℝ, c = (1 - Real.exp (-(hFast.a₃ / (η * hFast.a₂)))) * hFast.a₁ := ⟨_, rfl⟩
  have ha₃_t_pos : 0 < a₃_t := ha₃_def ▸ mul_pos (sub_pos.mpr hexp_lt) ha₁
  obtain ⟨K_Δ, hK_Δ_def⟩ : ∃ c : ℝ, c = hFast.L_xi * hMPC.L_proj * (hMPC.L_alg + 1) := ⟨_, rfl⟩
  have hK_Δ_pos : 0 < K_Δ := by
    rw [hK_Δ_def]; have := hFast.L_xi_pos; have := hMPC.L_proj_pos; have := hMPC.L_alg_pos
    positivity
  obtain ⟨L_nom, hL_nom_def⟩ : ∃ c : ℝ, c = Real.sqrt (hFast.a₂ / hFast.a₁) := ⟨_, rfl⟩
  have hL_nom_pos : 0 < L_nom := hL_nom_def ▸ Real.sqrt_pos.mpr (div_pos ha₂ ha₁)
  obtain ⟨k₁, hk₁_def⟩ : ∃ c : ℝ, c = (hFast.a₄ / 2) * L_nom * K_Δ := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂_def⟩ : ∃ c : ℝ, c = (hFast.a₄ / 2) * K_Δ ^ 2 := ⟨_, rfl⟩
  obtain ⟨κ_bar, hκ_bar_def⟩ : ∃ c : ℝ, c = k₁ ^ 2 / (a₃_t * hMPC.d₃) + k₂ / hMPC.d₃ := ⟨_, rfl⟩
  have hκ_bar_pos : 0 < κ_bar := by rw [hκ_bar_def, hk₁_def, hk₂_def]; positivity
  refine ⟨κ_bar, hκ_bar_pos, fun κ hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := hκ_bar_pos.trans hκ
  obtain ⟨b₃, hb₃_pos, hsylv⟩ := quadForm_ge_of_sylvester_pos ha₃_t_pos
    (sylvester_threshold_pos ha₃_t_pos hd₃ (hκ_bar_def ▸ hκ))
  refine ⟨min hFast.a₁ (κ * hMPC.d₁), lt_min ha₁ (by positivity), max hFast.a₂ (κ * hMPC.d₂),
    lt_of_lt_of_le ha₂ (le_max_left _ _), b₃, hb₃_pos,
    fun δ hδ x hx ξtilde ztilde hξ hz ξF hξF ↦ ?_⟩; intro ztilde' ξtilde'
  have hquad := blLyap_quadratic_bounds hFast hMPC hκ_pos hx hξ hz
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  have hu : M.proj (ztilde + hMPC.zStar x) ∈ P.domU := hMPC.proj_mem hz
  have hdec := frozenFast_G_decay hFast hη hδ hx_dom hu hξF
  obtain ⟨η_nom, hη_nom_def⟩ :
      ∃ v : F, v = ξF δ - hFast.xiEq x (M.proj (ztilde + hMPC.zStar x)) := ⟨_, rfl⟩
  obtain ⟨Δξ, hΔξ_def⟩ : ∃ v : F, v = deltaXiEq M hFast.xiEq hMPC.zStar x x ztilde ztilde' :=
    ⟨_, rfl⟩
  have hη_norm : ‖η_nom‖ ≤ L_nom * ‖ξtilde‖ := by
    have hlow : hFast.a₁ * ‖η_nom‖ ^ 2 ≤ hFast.G η_nom :=
      hη_nom_def ▸ (hFast.G_bounds hx_dom (hξF.2.2.1 δ (Set.right_mem_Icc.mpr hδ.le)) hu).1
    have hup : hFast.G ξtilde ≤ hFast.a₂ * ‖ξtilde‖ ^ 2 := by
      simpa [add_sub_cancel_right] using (hFast.G_bounds hx_dom hξ hu).2
    have hG_le : hFast.G η_nom ≤ hFast.a₂ * ‖ξtilde‖ ^ 2 := (hη_nom_def ▸ hdec.1).trans
      ((mul_le_mul_of_nonneg_right hexp_lt.le (hFast.G_nonneg _)).trans (by linarith))
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hL_nom_def, mul_pow, Real.sq_sqrt (div_nonneg ha₂.le ha₁.le),
      div_mul_eq_mul_div, le_div_iff₀ ha₁]; linarith
  have hΔ_norm : ‖Δξ‖ ≤ K_Δ * ‖ztilde‖ := by
    rw [hΔξ_def, hK_Δ_def]; exact deltaXiEq_same_x_norm_le hFast hMPC hx hz
  have hpert : hFast.G (η_nom + Δξ) - hFast.G η_nom ≤
      2 * k₁ * ‖ξtilde‖ * ‖ztilde‖ + k₂ * ‖ztilde‖ ^ 2 := by
    have h2 : 2 * (‖Δξ‖ * ‖η_nom‖) + ‖Δξ‖ ^ 2 ≤
        2 * (K_Δ * ‖ztilde‖ * (L_nom * ‖ξtilde‖)) + K_Δ ^ 2 * ‖ztilde‖ ^ 2 := by
      have hp1 := mul_le_mul hΔ_norm hη_norm (norm_nonneg _) (by positivity)
      have hp2 : ‖Δξ‖ ^ 2 ≤ K_Δ ^ 2 * ‖ztilde‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2
      linarith
    rw [hk₁_def, hk₂_def]; exact (g_add_sub_le hFast hx_dom hu η_nom Δξ).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ hFast.a₄ / 2)).trans_eq (by ring))
  have hκL : κ * (hMPC.L ztilde' - hMPC.L ztilde) ≤ -κ * hMPC.d₃ * ‖ztilde‖ ^ 2 := by
    have hd : hMPC.L ztilde' - hMPC.L ztilde ≤ -hMPC.d₃ * ‖ztilde‖ ^ 2 := by
      change hMPC.L (tmpc M hMPC.zStar ztilde x) - hMPC.L ztilde ≤ _
      simpa [tmpc_apply, add_sub_cancel_right] using hMPC.L_descent hz hx
    linarith [mul_le_mul_of_nonneg_left hd hκ_pos.le]
  refine ⟨hquad.1, hquad.2, ?_⟩
  rw [blLyap_apply, blLyap_apply, show ξtilde' = η_nom + Δξ by rw [hη_nom_def, hΔξ_def]]
  exact bl_step_algebra (by rw [hη_nom_def, ha₃_def]; exact hdec.2) hpert hκL
    (hsylv ‖ξtilde‖ ‖ztilde‖)

/-- Exponential Lyapunov bounds and one-step decrease for frozen-`x` boundary-layer dynamics
with `frozenFastFlow` witnessing `IsFrozenFastFlow` when `P.domXi = Set.univ`. -/
theorem lemma_bl_frozen [CompleteSpace F] (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hdomXi : P.domXi = Set.univ) {η : ℝ} (hη : 0 < η) :
    ∃ κ_bar > (0 : ℝ), ∀ ⦃κ : ℝ⦄, κ_bar < κ →
      ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ b₃ > (0 : ℝ),
        ∀ ⦃δ : ℝ⦄, 0 < δ → ∀ ⦃x : E⦄, x ∈ feasSet M →
          ∀ ⦃ξtilde : F⦄ ⦃ztilde : Z⦄,
            ztilde + hMPC.zStar x ∈ M.domZ →
            let u := M.proj (ztilde + hMPC.zStar x)
            let ξ := ξtilde + hFast.xiEq x u
            let ξF := frozenFastFlow P (η * δ) x u ξ
            let ztilde' := tmpc M hMPC.zStar ztilde x
            let ξtilde' := (ξF δ - hFast.xiEq x u) +
              deltaXiEq M hFast.xiEq hMPC.zStar x x ztilde ztilde'
            IsFrozenFastFlow P (η * δ) x u ξ δ ξF ∧
            b₁ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ≤ blLyap hFast hMPC κ ξtilde ztilde ∧
            blLyap hFast hMPC κ ξtilde ztilde ≤ b₂ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ∧
            blLyap hFast hMPC κ ξtilde' ztilde' - blLyap hFast hMPC κ ξtilde ztilde ≤
              -b₃ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) := by
  obtain ⟨κ_bar, hκ_bar, h1⟩ := lemma_bl_frozen_of_isFrozenFastFlow hFast hMPC hη
  refine ⟨κ_bar, hκ_bar, fun κ hκ ↦ ?_⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h2⟩ := h1 hκ
  refine ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, fun δ hδ x hx ξtilde ztilde hz ↦ ?_⟩
  intro u ξ ξF ztilde' ξtilde'
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  have hu_dom : u ∈ P.domU := hMPC.proj_mem hz
  have hξ_mem : ξ ∈ P.domXi := hdomXi ▸ Set.mem_univ ξ
  have hξF : IsFrozenFastFlow P (η * δ) x u ξ δ ξF :=
    isFrozenFastFlow_frozenFastFlow_of_univ hLip hdomXi hx_dom hu_dom hδ.le
  exact ⟨hξF, h2 hδ hx hξ_mem hz hξF⟩

end Helpers

/-- Exponential Lyapunov bounds and one-step decrease for frozen-`x` boundary-layer dynamics on
nonempty closed convex `P.domXi`, combining `IsFrozenFastFlow` existence from `IsPlantFlow` with
the frozen-flow decrease bound. -/
theorem lemma_bl_frozen_of_isPlantFlow {E F U Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M)
    (hXi_ne : P.domXi.Nonempty) (hXi_closed : IsClosed P.domXi) (hXi_conv : Convex ℝ P.domXi)
    {η : ℝ} (hη : 0 < η) :
    ∃ κ_bar > (0 : ℝ), ∀ ⦃κ : ℝ⦄, κ_bar < κ →
      ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ b₃ > (0 : ℝ),
        ∀ ⦃δ : ℝ⦄, 0 < δ → ∀ ⦃x : E⦄, x ∈ feasSet M →
          ∀ ⦃ξtilde : F⦄ ⦃ztilde : Z⦄,
            ξtilde + hFast.xiEq x (M.proj (ztilde + hMPC.zStar x)) ∈ P.domXi →
            ztilde + hMPC.zStar x ∈ M.domZ →
            (∃ ξF : ℝ → F,
              IsFrozenFastFlow P (η * δ) x (M.proj (ztilde + hMPC.zStar x))
                (ξtilde + hFast.xiEq x (M.proj (ztilde + hMPC.zStar x))) δ ξF) ∧
            ∀ ⦃ξF : ℝ → F⦄,
              IsFrozenFastFlow P (η * δ) x (M.proj (ztilde + hMPC.zStar x))
                (ξtilde + hFast.xiEq x (M.proj (ztilde + hMPC.zStar x))) δ ξF →
              let ztilde' := tmpc M hMPC.zStar ztilde x
              let ξtilde' := (ξF δ - hFast.xiEq x (M.proj (ztilde + hMPC.zStar x))) +
                deltaXiEq M hFast.xiEq hMPC.zStar x x ztilde ztilde'
              b₁ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ≤ blLyap hFast hMPC κ ξtilde ztilde ∧
              blLyap hFast hMPC κ ξtilde ztilde ≤ b₂ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ∧
              blLyap hFast hMPC κ ξtilde' ztilde' - blLyap hFast hMPC κ ξtilde ztilde ≤
                -b₃ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) := by
  obtain ⟨κ_bar, hκ_bar, h1⟩ := lemma_bl_frozen_of_isFrozenFastFlow hFast hMPC hη
  refine ⟨κ_bar, hκ_bar, fun κ hκ ↦ ?_⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, h2⟩ := h1 hκ
  refine ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, fun δ hδ x hx ξtilde ztilde hξ hz ↦ ?_⟩
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  have hu_dom : M.proj (ztilde + hMPC.zStar x) ∈ P.domU := hMPC.proj_mem hz
  exact ⟨exists_frozenFastFlow_of_convex_closed_isPlantFlow hFlow hLip hXi_ne hXi_closed hXi_conv
    (mul_pos hη hδ) hx_dom hu_dom hξ hδ.le, fun ξF hξF ↦ h2 hδ hx hξ hz hξF⟩

/-- Decay of `G` and manifold-error norm bound along the coupled plant flow over `[0, δ]`. -/
theorem coupled_fast_G_decay {E F U Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup U] [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P) (hFast : FastSubsystemAssumption P)
    (hMPC : MPCOptimizerAssumption P M) (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ_bar₂ : ℝ} (hη : 0 < η) (hδ_bar₂ : 0 < δ_bar₂) :
    ∃ a₃_eff > (0 : ℝ), ∃ C_G > (0 : ℝ), ∃ K_η_v > (0 : ℝ), ∃ K_η_x > (0 : ℝ),
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₂ →
        ∀ ⦃x : E⦄, x ∈ feasSet M → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi → ∀ ⦃z : Z⦄, z ∈ M.domZ →
          let ξtilde := ξ - hFast.xiEq x (M.proj z)
          let ztilde := z - hMPC.zStar x
          let η_end := (P.flow (η * δ) x ξ (M.proj z) δ).2 - hFast.xiEq x (M.proj z)
          hFast.G η_end - hFast.G ξtilde ≤ -a₃_eff * ‖ξtilde‖ ^ 2 +
              C_G * δ ^ 2 * (‖x - hRed.xStar‖ ^ 2 + ‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ∧
          ‖η_end‖ ≤ K_η_v * (‖ξtilde‖ + ‖ztilde‖) + δ * K_η_x * ‖x - hRed.xStar‖ := by
  obtain ⟨C_x, hC_x_pos, hfst⟩ :=
    flow_fst_sub_init_le hFlow hLip hFast hMPC hRed hη (δ_bar₁ := δ_bar₂)
  have ha₁ := hFast.a₁_pos; have ha₂ := hFast.a₂_pos
  have ha₃ := hFast.a₃_pos; have ha₄ := hFast.a₄_pos
  obtain ⟨E_neg, hE_neg_def⟩ :
      ∃ c : ℝ, c = Real.exp (-(hFast.a₃ / (2 * η * hFast.a₂))) := ⟨_, rfl⟩
  have hE_neg_lt : E_neg < 1 :=
    hE_neg_def ▸ Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  obtain ⟨a₃_eff, ha₃_eff_def⟩ : ∃ c : ℝ, c = (1 - E_neg) * hFast.a₁ := ⟨_, rfl⟩
  have ha₃_eff_pos : 0 < a₃_eff := ha₃_eff_def ▸ mul_pos (sub_pos.mpr hE_neg_lt) ha₁
  obtain ⟨A_c, hA_c_def⟩ : ∃ c : ℝ, c = hFast.a₄ * hLip.L_gc * C_x / η := ⟨_, rfl⟩
  have hA_c_pos : 0 < A_c := by rw [hA_c_def]; have := hLip.L_gc_pos; positivity
  obtain ⟨C_G, hC_G_def⟩ :
      ∃ c : ℝ, c = 3 * (hFast.a₂ * A_c ^ 2 / hFast.a₃ ^ 2) * η ^ 2 := ⟨_, rfl⟩
  have hC_G_pos : 0 < C_G := by rw [hC_G_def]; positivity
  obtain ⟨K_η_x, hK_η_x_def⟩ : ∃ c : ℝ, c = Real.sqrt (C_G / hFast.a₁) := ⟨_, rfl⟩
  have hK_η_x_pos : 0 < K_η_x := hK_η_x_def ▸ Real.sqrt_pos.mpr (div_pos hC_G_pos ha₁)
  obtain ⟨r₁, hr₁_def⟩ : ∃ c : ℝ, c = Real.sqrt ((hFast.a₂ + C_G * δ_bar₂ ^ 2) / hFast.a₁) :=
    ⟨_, rfl⟩
  have hr₁_pos : 0 < r₁ := hr₁_def ▸ Real.sqrt_pos.mpr (by positivity)
  obtain ⟨K_η_v, hK_η_v_def⟩ : ∃ c : ℝ, c = r₁ + δ_bar₂ * K_η_x := ⟨_, rfl⟩
  have hK_η_v_pos : 0 < K_η_v := by rw [hK_η_v_def]; positivity
  refine ⟨a₃_eff, ha₃_eff_pos, C_G, hC_G_pos, K_η_v, hK_η_v_pos, K_η_x, hK_η_x_pos,
    fun δ hδ hδ_lt x hx ξ hξ z hz ↦ ?_⟩; intro ξtilde ztilde η_end
  have hε : 0 < η * δ := mul_pos hη hδ
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  have hu : M.proj z ∈ P.domU := hMPC.proj_mem hz
  obtain ⟨S, hS_def⟩ : ∃ c : ℝ, c = ‖x - hRed.xStar‖ + ‖ξtilde‖ + ‖ztilde‖ := ⟨_, rfl⟩
  have hS_nn : 0 ≤ S := by rw [hS_def]; positivity
  obtain ⟨β, hβ_def⟩ : ∃ c : ℝ, c = hFast.a₃ / (2 * η * δ * hFast.a₂) := ⟨_, rfl⟩
  have hβ_pos : 0 < β := by rw [hβ_def]; positivity
  obtain ⟨R_err, hR_def⟩ : ∃ c : ℝ, c = (η * δ * A_c ^ 2 / (2 * hFast.a₃)) * S ^ 2 := ⟨_, rfl⟩
  have hR_nn : 0 ≤ R_err := by rw [hR_def]; positivity
  let fl : ℝ → E × F := P.flow (η * δ) x ξ (M.proj z)
  let η_c : ℝ → F := fun s ↦ (fl s).2 - hFast.xiEq x (M.proj z)
  have hcont : ContinuousOn (fun s ↦ hFast.G (η_c s)) (Set.Icc 0 δ) :=
    (continuous_iff_continuousAt.mpr fun v ↦ (hFast.G_hasDeriv v).continuousAt).comp_continuousOn
      (((continuous_snd.comp_continuousOn (hFlow.flow_continuousOn hε hx_dom hξ hu)).sub
        continuousOn_const).mono Set.Icc_subset_Ici_self)
  have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) δ, HasDerivWithinAt (fun t ↦ hFast.G (η_c t))
      ⟪hFast.G_grad (η_c s), (η * δ)⁻¹ • P.gc (fl s).1 (fl s).2 (M.proj z)⟫_ℝ (Set.Ici s) s :=
    fun s hs ↦ by
      have hc := (hFast.G_hasDeriv (η_c s)).comp_hasDerivWithinAt s
        ((((ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt s
          (hFlow.flow_hasDerivWithinAt hε hx_dom hξ hu s hs.1)).mono
            (Set.Ici_subset_Ici.mpr hs.1)).sub_const (hFast.xiEq x (M.proj z)))
      rwa [innerSL_apply_apply] at hc
  have hG0_grad : hFast.G_grad 0 = 0 := (abs_sub_le_of_fderiv_lipschitz_min ha₄.le hFast.G_nonneg
    (G_zero_eq_zero hFast hx_dom hu) hFast.G_hasDeriv hFast.G_grad_lip 0 0).1
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) δ,
      ⟪hFast.G_grad (η_c s), (η * δ)⁻¹ • P.gc (fl s).1 (fl s).2 (M.proj z)⟫_ℝ +
        β * hFast.G (η_c s) ≤ R_err := fun s hs ↦ by
    have hm := hFlow.flow_mem hε hx_dom hξ hu hs.1
    have hgrad_le : ‖hFast.G_grad (η_c s)‖ ≤ hFast.a₄ * ‖η_c s‖ := by
      simpa [hG0_grad, sub_zero] using hFast.G_grad_lip (η_c s) 0
    have hgc_diff : ‖P.gc (fl s).1 (fl s).2 (M.proj z) - P.gc x (fl s).2 (M.proj z)‖ ≤
        δ * hLip.L_gc * C_x * S := by
      have hlp : ‖WithLp.toLp 2 ((fl s).1 - x,
          WithLp.toLp 2 ((fl s).2 - (fl s).2, M.proj z - M.proj z))‖ ≤ ‖(fl s).1 - x‖ := by
        have h1 := norm_toLp_two_le_add ((fl s).1 - x)
          (WithLp.toLp 2 ((fl s).2 - (fl s).2, M.proj z - M.proj z))
        have h2 := norm_toLp_two_le_add ((fl s).2 - (fl s).2) (M.proj z - M.proj z)
        simp only [sub_self, norm_zero, add_zero] at h1 h2 ⊢; linarith
      have hxs : ‖(fl s).1 - x‖ ≤ δ * C_x * S :=
        (hS_def ▸ hfst hδ hδ_lt hx hξ hz ⟨hs.1, hs.2.le⟩).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs.2.le hC_x_pos.le) hS_nn)
      exact ((hLip.gc_lipschitz hm.1 hx_dom hm.2 hm.2 hu hu).trans
        (mul_le_mul_of_nonneg_left hlp hLip.L_gc_pos.le)).trans
          ((mul_le_mul_of_nonneg_left hxs hLip.L_gc_pos.le).trans_eq (by ring))
    let Δgc : F := P.gc (fl s).1 (fl s).2 (M.proj z) - P.gc x (fl s).2 (M.proj z)
    rw [real_inner_smul_right, show P.gc (fl s).1 (fl s).2 (M.proj z) =
      P.gc x (fl s).2 (M.proj z) + Δgc by dsimp [Δgc]; abel, inner_add_right, mul_add]
    have hterm1 : (η * δ)⁻¹ * ⟪hFast.G_grad (η_c s), P.gc x (fl s).2 (M.proj z)⟫_ℝ ≤
        -(hFast.a₃ / (η * δ)) * ‖η_c s‖ ^ 2 := (mul_le_mul_of_nonneg_left
      (hFast.G_descent hx_dom hm.2 hu) (inv_nonneg.mpr hε.le)).trans_eq (by ring)
    have hterm2 : (η * δ)⁻¹ * ⟪hFast.G_grad (η_c s), Δgc⟫_ℝ ≤ A_c * ‖η_c s‖ * S :=
      (mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
        (mul_le_mul hgrad_le hgc_diff (norm_nonneg _) (by positivity)))
        (inv_nonneg.mpr hε.le)).trans_eq (by rw [hA_c_def]; field_simp [hη.ne', hδ.ne'])
    have hyoung : A_c * ‖η_c s‖ * S ≤ (hFast.a₃ / (2 * η * δ)) * ‖η_c s‖ ^ 2 + R_err := by
      have hid : (hFast.a₃ / (2 * η * δ)) * ‖η_c s‖ ^ 2 + R_err - A_c * ‖η_c s‖ * S =
          (hFast.a₃ * ‖η_c s‖ - η * δ * A_c * S) ^ 2 / (2 * η * δ * hFast.a₃) := by
        rw [hR_def]; field_simp [hη.ne', hδ.ne', ha₃.ne']; ring
      linarith [show 0 ≤ (hFast.a₃ * ‖η_c s‖ - η * δ * A_c * S) ^ 2 / (2 * η * δ * hFast.a₃)
        by positivity]
    have hG_up : hFast.G (η_c s) ≤ hFast.a₂ * ‖η_c s‖ ^ 2 := (hFast.G_bounds hx_dom hm.2 hu).2
    have hβG : β * hFast.G (η_c s) ≤ (hFast.a₃ / (2 * η * δ)) * ‖η_c s‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hG_up hβ_pos.le).trans_eq
        (by rw [hβ_def]; field_simp [hη.ne', hδ.ne', ha₂.ne'])
    linear_combination hterm1 + hterm2 + hyoung + hβG
  have hdecay := exp_decay_of_deriv_le hδ.le hβ_pos hcont hderiv hbound
  have hG_end_le : hFast.G η_end ≤ E_neg * hFast.G ξtilde + R_err / β := by
    change hFast.G (η_c δ) ≤ _
    rw [show Real.exp (-(β * δ)) = E_neg by rw [hE_neg_def, show β * δ =
        hFast.a₃ / (2 * η * hFast.a₂) by rw [hβ_def]; field_simp [hη.ne', hδ.ne', ha₂.ne']],
      show η_c 0 = ξtilde by dsimp [η_c, fl]; rw [hFlow.flow_zero hε hx_dom hξ hu]] at hdecay
    have hE_pos : 0 < E_neg := by rw [hE_neg_def]; exact Real.exp_pos _
    have h1m_le : (1 - E_neg) / β ≤ 1 / β := div_le_div_of_nonneg_right (by linarith) hβ_pos.le
    have hrem : ((1 - E_neg) / β) * R_err ≤ R_err / β :=
      (mul_le_mul_of_nonneg_right h1m_le hR_nn).trans_eq (by ring)
    linarith
  have hR_div_β : R_err / β ≤
      C_G * δ ^ 2 * (‖x - hRed.xStar‖ ^ 2 + ‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) := by
    have hS_sq : S ^ 2 ≤ 3 * (‖x - hRed.xStar‖ ^ 2 + ‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) := by
      rw [hS_def]; linear_combination sq_nonneg (‖x - hRed.xStar‖ - ‖ξtilde‖) +
        sq_nonneg (‖x - hRed.xStar‖ - ‖ztilde‖) + sq_nonneg (‖ξtilde‖ - ‖ztilde‖)
    rw [show R_err / β = (hFast.a₂ * A_c ^ 2 / hFast.a₃ ^ 2) * η ^ 2 * δ ^ 2 * S ^ 2 by
      rw [hR_def, hβ_def]; field_simp [hη.ne', hδ.ne', ha₂.ne', ha₃.ne']]
    exact (mul_le_mul_of_nonneg_left hS_sq (by positivity)).trans_eq (by rw [hC_G_def]; ring)
  have hG0_bd := hFast.G_bounds hx_dom hξ hu
  refine ⟨by rw [ha₃_eff_def]; linear_combination hG_end_le + hR_div_β +
      mul_le_mul_of_nonneg_left hG0_bd.1 (sub_pos.mpr hE_neg_lt).le, le_of_sq_le_sq ?_
    (by positivity)⟩
  have hG_end_low : hFast.a₁ * ‖η_end‖ ^ 2 ≤ hFast.G η_end :=
    (hFast.G_bounds hx_dom (hFlow.flow_mem hε hx_dom hξ hu hδ.le).2 hu).1
  have hG_end_up : hFast.G η_end ≤ (hFast.a₂ + C_G * δ_bar₂ ^ 2) * ‖ξtilde‖ ^ 2 +
      C_G * δ_bar₂ ^ 2 * ‖ztilde‖ ^ 2 + C_G * δ ^ 2 * ‖x - hRed.xStar‖ ^ 2 := by
    have hCδ : C_G * δ ^ 2 ≤ C_G * δ_bar₂ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hδ_lt.le 2) hC_G_pos.le
    have hE_G : E_neg * hFast.G ξtilde ≤ hFast.a₂ * ‖ξtilde‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hE_neg_lt.le (hFast.G_nonneg _)).trans
        (by linear_combination hG0_bd.2)
    linear_combination hG_end_le + hR_div_β + hE_G +
      mul_le_mul_of_nonneg_right hCδ (sq_nonneg ‖ξtilde‖) +
      mul_le_mul_of_nonneg_right hCδ (sq_nonneg ‖ztilde‖)
  have hr₁_sq : r₁ ^ 2 = (hFast.a₂ + C_G * δ_bar₂ ^ 2) / hFast.a₁ :=
    hr₁_def ▸ Real.sq_sqrt (by positivity)
  have hK_x_sq : K_η_x ^ 2 = C_G / hFast.a₁ :=
    hK_η_x_def ▸ Real.sq_sqrt (div_nonneg hC_G_pos.le ha₁.le)
  have hdiv : ‖η_end‖ ^ 2 ≤ r₁ ^ 2 * ‖ξtilde‖ ^ 2 + (δ_bar₂ * K_η_x) ^ 2 * ‖ztilde‖ ^ 2 +
      (δ * K_η_x * ‖x - hRed.xStar‖) ^ 2 := by
    have hdiv_le := div_le_div_of_nonneg_right (hG_end_low.trans hG_end_up) ha₁.le
    rw [mul_div_cancel_left₀ _ ha₁.ne'] at hdiv_le; refine hdiv_le.trans_eq ?_
    rw [show ((hFast.a₂ + C_G * δ_bar₂ ^ 2) * ‖ξtilde‖ ^ 2 + C_G * δ_bar₂ ^ 2 * ‖ztilde‖ ^ 2 +
        C_G * δ ^ 2 * ‖x - hRed.xStar‖ ^ 2) / hFast.a₁ =
      ((hFast.a₂ + C_G * δ_bar₂ ^ 2) / hFast.a₁) * ‖ξtilde‖ ^ 2 +
        δ_bar₂ ^ 2 * (C_G / hFast.a₁) * ‖ztilde‖ ^ 2 +
        δ ^ 2 * (C_G / hFast.a₁) * ‖x - hRed.xStar‖ ^ 2 by ring, ← hr₁_sq, ← hK_x_sq]; ring
  have hr₁_le : r₁ ≤ K_η_v := by rw [hK_η_v_def]; linarith [mul_pos hδ_bar₂ hK_η_x_pos]
  have hdK_le : δ_bar₂ * K_η_x ≤ K_η_v := by rw [hK_η_v_def]; linarith
  have hcross_v : 0 ≤ 2 * K_η_v ^ 2 * ‖ξtilde‖ * ‖ztilde‖ := by positivity
  have hcross_x : 0 ≤ 2 * (K_η_v * (‖ξtilde‖ + ‖ztilde‖)) * (δ * K_η_x * ‖x - hRed.xStar‖) := by
    positivity
  linear_combination hdiv +
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₁_pos.le hr₁_le 2) (sq_nonneg ‖ξtilde‖) +
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hdK_le 2) (sq_nonneg ‖ztilde‖) +
    hcross_v + hcross_x

/-- Coupled boundary-layer Lyapunov sandwich, decrease bound, and post-step fast error bound. -/
theorem coupled_bl_lyap_decrease {E F U Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup U] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : PlantDynamics E F U} {M : MPCOptimizerSystem E U Z}
    (hFlow : IsPlantFlow P) (hLip : PlantSlowness P)
    (hFast : FastSubsystemAssumption P) (hMPC : MPCOptimizerAssumption P M)
    (hRed : ReducedStabilityAssumption P M hFast hMPC)
    {η δ_bar₂ : ℝ} (hη : 0 < η) (hδ_bar₂ : 0 < δ_bar₂) :
    ∃ κ_bar > (0 : ℝ), ∃ C_ux ≥ (0 : ℝ), ∃ C_uv ≥ (0 : ℝ),
      ∃ K_bl_v ≥ (0 : ℝ), ∃ K_bl_x ≥ (0 : ℝ),
        ∀ ⦃κ : ℝ⦄, κ_bar < κ →
          ∃ b₁ > (0 : ℝ), ∃ b₂ > (0 : ℝ), ∃ b₃ > (0 : ℝ),
            ∀ ⦃δ : ℝ⦄, 0 < δ → δ < δ_bar₂ →
              ∀ ⦃x : E⦄, x ∈ feasSet M → ∀ ⦃ξ : F⦄, ξ ∈ P.domXi → ∀ ⦃z : Z⦄, z ∈ M.domZ →
                let ξtilde := ξ - hFast.xiEq x (M.proj z)
                let ztilde := z - hMPC.zStar x
                let z_plus := M.alg z x
                let ξ_plus := sampledFast P (η * δ) x ξ (M.proj z) δ
                let ξtilde_bl := ξ_plus - hFast.xiEq x (M.proj z_plus)
                let ztilde_bl := z_plus - hMPC.zStar x
                b₁ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ≤ blLyap hFast hMPC κ ξtilde ztilde ∧
                blLyap hFast hMPC κ ξtilde ztilde ≤ b₂ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ∧
                blLyap hFast hMPC κ ξtilde_bl ztilde_bl - blLyap hFast hMPC κ ξtilde ztilde ≤
                  -b₃ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) +
                    C_ux * δ ^ 2 * ‖x - hRed.xStar‖ ^ 2 +
                    C_uv * δ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ∧
                ‖ξtilde_bl‖ ≤ K_bl_v * (‖ξtilde‖ + ‖ztilde‖) + δ * K_bl_x * ‖x - hRed.xStar‖ := by
  obtain ⟨a₃_eff, ha₃_eff_pos, C_G, hC_G_pos, K_η_v, hK_η_v_pos, K_η_x, hK_η_x_pos, hcoupled⟩ :=
    coupled_fast_G_decay hFlow hLip hFast hMPC hRed hη hδ_bar₂
  have ha₁ := hFast.a₁_pos; have ha₂ := hFast.a₂_pos
  have ha₄ := hFast.a₄_pos; have hd₁ := hMPC.d₁_pos; have hd₃ := hMPC.d₃_pos
  obtain ⟨K_Δ, hK_Δ_def⟩ : ∃ c : ℝ, c = hFast.L_xi * hMPC.L_proj * (hMPC.L_alg + 1) := ⟨_, rfl⟩
  have hK_Δ_pos : 0 < K_Δ := by
    rw [hK_Δ_def]; have := hFast.L_xi_pos; have := hMPC.L_proj_pos; have := hMPC.L_alg_pos
    positivity
  obtain ⟨k₁, hk₁_def⟩ : ∃ c : ℝ, c = (hFast.a₄ / 2) * K_η_v * K_Δ := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂_def⟩ : ∃ c : ℝ,
      c = hFast.a₄ * K_η_v * K_Δ + (hFast.a₄ / 2) * K_Δ ^ 2 + (hFast.a₄ / 2) * K_Δ * K_η_x :=
    ⟨_, rfl⟩
  obtain ⟨κ_bar, hκ_bar_def⟩ : ∃ c : ℝ, c = k₁ ^ 2 / (a₃_eff * hMPC.d₃) + k₂ / hMPC.d₃ := ⟨_, rfl⟩
  have hκ_bar_pos : 0 < κ_bar := by rw [hκ_bar_def, hk₁_def, hk₂_def]; positivity
  obtain ⟨C_ux, hC_ux_def⟩ : ∃ c : ℝ, c = C_G + (hFast.a₄ / 2) * K_Δ * K_η_x := ⟨_, rfl⟩
  obtain ⟨C_uv, hC_uv_def⟩ : ∃ c : ℝ, c = C_G * δ_bar₂ := ⟨_, rfl⟩
  obtain ⟨K_bl_v, hK_bl_v_def⟩ : ∃ c : ℝ, c = K_η_v + K_Δ := ⟨_, rfl⟩
  refine ⟨κ_bar, hκ_bar_pos, C_ux, by rw [hC_ux_def]; positivity, C_uv,
    by rw [hC_uv_def]; positivity, K_bl_v, by rw [hK_bl_v_def]; positivity, K_η_x, hK_η_x_pos.le,
    fun κ hκ ↦ ?_⟩
  have hκ_pos : 0 < κ := hκ_bar_pos.trans hκ
  obtain ⟨b₃, hb₃_pos, hsylv⟩ := quadForm_ge_of_sylvester_pos ha₃_eff_pos
    (sylvester_threshold_pos ha₃_eff_pos hd₃ (hκ_bar_def ▸ hκ))
  refine ⟨min hFast.a₁ (κ * hMPC.d₁), lt_min ha₁ (by positivity), max hFast.a₂ (κ * hMPC.d₂),
    lt_of_lt_of_le ha₂ (le_max_left _ _), b₃, hb₃_pos,
    fun δ hδ hδ_lt x hx ξ hξ z hz ↦ ?_⟩; intro ξtilde ztilde z_plus ξ_plus ξtilde_bl ztilde_bl
  have hz_sum : ztilde + hMPC.zStar x = z := sub_add_cancel z (hMPC.zStar x)
  have hξ_sum : ξtilde + hFast.xiEq x (M.proj (ztilde + hMPC.zStar x)) ∈ P.domXi := by
    change (ξ - hFast.xiEq x (M.proj z)) + hFast.xiEq x (M.proj (ztilde + hMPC.zStar x)) ∈ P.domXi
    rwa [hz_sum, sub_add_cancel]
  have hz_sum_mem : ztilde + hMPC.zStar x ∈ M.domZ := hz_sum ▸ hz
  have hquad := blLyap_quadratic_bounds hFast hMPC hκ_pos hx hξ_sum hz_sum_mem
  have hx_dom : x ∈ P.domX := hMPC.stateSet_subset hx.1
  have hu : M.proj z ∈ P.domU := hMPC.proj_mem hz
  have hfast_eq : ξ_plus = (P.flow (η * δ) x ξ (M.proj z) δ).2 :=
    sampledFast_eq_flow_snd hFlow hLip (mul_pos hη hδ) hx_dom hξ hu hδ.le
  obtain ⟨η_end, hη_end_def⟩ :
      ∃ v : F, v = (P.flow (η * δ) x ξ (M.proj z) δ).2 - hFast.xiEq x (M.proj z) := ⟨_, rfl⟩
  obtain ⟨Δξ, hΔξ_def⟩ :
      ∃ v : F, v = deltaXiEq M hFast.xiEq hMPC.zStar x x ztilde (tmpc M hMPC.zStar ztilde x) :=
    ⟨_, rfl⟩
  have hξtilde_bl : ξtilde_bl = η_end + Δξ := by
    change ξ_plus - hFast.xiEq x (M.proj z_plus) = η_end + Δξ
    rw [hfast_eq, hη_end_def, hΔξ_def, deltaXiEq_apply, tmpc_apply, hz_sum, sub_add_cancel]
    change (P.flow (η * δ) x ξ (M.proj z) δ).2 - hFast.xiEq x (M.proj (M.alg z x)) = _; abel
  have hc_pair := hcoupled hδ hδ_lt hx hξ hz
  have hc1 : hFast.G η_end - hFast.G ξtilde ≤ -a₃_eff * ‖ξtilde‖ ^ 2 +
      C_G * δ ^ 2 * (‖x - hRed.xStar‖ ^ 2 + ‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) := hη_end_def ▸ hc_pair.1
  have hc2 : ‖η_end‖ ≤ K_η_v * (‖ξtilde‖ + ‖ztilde‖) + δ * K_η_x * ‖x - hRed.xStar‖ :=
    hη_end_def ▸ hc_pair.2
  have hΔ_norm : ‖Δξ‖ ≤ K_Δ * ‖ztilde‖ := by
    rw [hΔξ_def, hK_Δ_def]; exact deltaXiEq_same_x_norm_le hFast hMPC hx hz_sum_mem
  have hbl_norm :
      ‖ξtilde_bl‖ ≤ K_bl_v * (‖ξtilde‖ + ‖ztilde‖) + δ * K_η_x * ‖x - hRed.xStar‖ := by
    rw [hξtilde_bl]; exact (norm_add_le _ _).trans ((add_le_add hc2 hΔ_norm).trans (by
      rw [hK_bl_v_def]; linear_combination mul_nonneg hK_Δ_pos.le (norm_nonneg ξtilde)))
  have hpert : hFast.G (η_end + Δξ) - hFast.G η_end ≤ 2 * k₁ * ‖ξtilde‖ * ‖ztilde‖ +
      k₂ * ‖ztilde‖ ^ 2 + ((hFast.a₄ / 2) * K_Δ * K_η_x) * δ ^ 2 * ‖x - hRed.xStar‖ ^ 2 := by
    have hprod_η := mul_le_mul hΔ_norm hc2 (norm_nonneg _) (by positivity)
    have hprod_Δ : ‖Δξ‖ ^ 2 ≤ K_Δ ^ 2 * ‖ztilde‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2
    have h3 : 2 * K_Δ * K_η_x * (δ * ‖x - hRed.xStar‖ * ‖ztilde‖) ≤
        K_Δ * K_η_x * (δ ^ 2 * ‖x - hRed.xStar‖ ^ 2 + ‖ztilde‖ ^ 2) := by
      have hy : δ * ‖x - hRed.xStar‖ * ‖ztilde‖ ≤
          (1 / 2) * (δ ^ 2 * ‖x - hRed.xStar‖ ^ 2 + ‖ztilde‖ ^ 2) := by
        linear_combination (1 / 2) * sq_nonneg (δ * ‖x - hRed.xStar‖ - ‖ztilde‖)
      linear_combination mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 2 * K_Δ * K_η_x)
    have h23 : 2 * (‖Δξ‖ * ‖η_end‖) + ‖Δξ‖ ^ 2 ≤ 2 * K_Δ * K_η_v * ‖ξtilde‖ * ‖ztilde‖ +
        (2 * K_η_v * K_Δ + K_Δ ^ 2 + K_Δ * K_η_x) * ‖ztilde‖ ^ 2 +
        K_Δ * K_η_x * δ ^ 2 * ‖x - hRed.xStar‖ ^ 2 := by
      linear_combination 2 * hprod_η + hprod_Δ + h3
    rw [hk₁_def, hk₂_def]; exact (g_add_sub_le hFast hx_dom hu η_end Δξ).trans
      ((mul_le_mul_of_nonneg_left h23 (by positivity : 0 ≤ hFast.a₄ / 2)).trans_eq (by ring))
  have hL_desc : κ * (hMPC.L ztilde_bl - hMPC.L ztilde) ≤ -κ * hMPC.d₃ * ‖ztilde‖ ^ 2 := by
    change κ * (hMPC.L (M.alg z x - hMPC.zStar x) - hMPC.L (z - hMPC.zStar x)) ≤ _
    linear_combination mul_le_mul_of_nonneg_left (hMPC.L_descent hz hx) hκ_pos.le
  have hCG_uv : C_G * δ ^ 2 * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) ≤
      C_uv * δ * (‖ξtilde‖ ^ 2 + ‖ztilde‖ ^ 2) := by
    rw [hC_uv_def]; exact mul_le_mul_of_nonneg_right (by
      linear_combination mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hδ_lt.le hδ.le) hC_G_pos.le) (by positivity)
  refine ⟨hquad.1, hquad.2, ?_, hbl_norm⟩
  rw [blLyap_apply, blLyap_apply, hξtilde_bl, hC_ux_def]
  exact coupled_step_algebra hc1 hpert hL_desc hCG_uv (hsylv ‖ξtilde‖ ‖ztilde‖)

end Papers.arxiv_2606_24641
