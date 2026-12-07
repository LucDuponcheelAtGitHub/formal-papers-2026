module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Stephen Fiske, "Dynamic Level
   Sets", arXiv:2602.22530 (v2), https://arxiv.org/abs/2602.22530. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.NonautonomousStability
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2602_22530.Defs

import TauCeti.Analysis.Calculus.Gradient

/-!
# Classical Level Sets, Osher–Sethian Interfaces, and Self-Modifiability (Sections 1–3)

This module proves the general structural results across Sections 1–3 of Michael Stephen Fiske,
*Dynamic Level Sets* (`arXiv:2602.22530v2`):

1. **Classical level sets, sublevel sets, and Lyapunov stability (Section 1, Remark 1.1)**:
   - Partition and monotonicity properties of `levelSet` and `sublevelSet`.
   - Lyapunov sublevel-set and conserved-quantity level-set invariance criteria via Mathlib's
     canonical `IsForwardInvariant`, `Flow`, and `Flow.fromIter`, with $(\varepsilon, \delta)$
     Lyapunov stability from sublevel-set forward invariance
     (`lyapunov_stability_of_sublevelSet_forwardInvariant`,
     `flow_lyapunov_stable_of_sublevelSet_forwardInvariant`), instability from outward drift
     (`lyapunov_instability_of_outward_drift`), and concrete damped and undamped `Flow ℝ ℝ`
     witnesses (`exists_flow_lyapunov_forwardInvariant_witness`,
     `exists_flow_lyapunov_stability_and_instability_witnesses`).
2. **The Osher–Sethian level set method (Section 1, Remark 1.1)**:
   - Equivalence of `SatisfiesOsherSethianEquation` on `(0, ∞)` with classical `deriv`,
     `‖fderiv ℝ ...‖`, and `TauCeti.PDE.IsEvolutiveHJSolutionOn`.
   - Zero mean curvature and PDE verification for the planar traveling front
     `planarOsherSethianPhi u c`, solving both `SatisfiesOsherSethianEquation` and
     `SatisfiesCurvatureOsherSethianEquation`, with moving level sets $\Gamma(t_1) \ne \Gamma(t_2)$
     and a concrete witness for every `[NeZero n]` using `EuclideanGeometry.stdBasisVec 0`.
3. **Self-modifiability and boolean level-set partition (Sections 2–3)**:
   - Rule addition, replacement, and deletion under `MetaCommand.apply`; proof that any
     `SelfModifiableDiscreteSystem` generates a `Dynamics.nonautonomousOrbit`; embedding of
     autonomous systems; and an explicit rule-modifying witness.
   - Disjointness and partition of `boolLevelSet f false` and `boolLevelSet f true`.

## Source correspondence

- `ms.tex`:
  Section 1 (lines 148–236, Lyapunov stability/drift lines 161–165, Remark 1.1 lines 186–205,
  Osher–Sethian lines 207–236),
  Section 2 (, lines 240–268),
  Section 3 boolean level-set partition (lines 275–282).
-/

public section

namespace Papers.arxiv_2602_22530

open Set

/-! ### Section 1: Classical Level Sets, Sublevel Sets, and Lyapunov Invariance -/

section ClassicalLevelSets

variable {X T : Type*}

/-- Every level set $f^{-1}(c)$ is contained in the sublevel set $f^{-1}((-\infty, c])$. -/
lemma levelSet_subset_sublevelSet (f : X → ℝ) (c : ℝ) :
    levelSet f c ⊆ sublevelSet f c :=
  fun _ hx ↦ mem_sublevelSet_iff.mpr (le_of_eq (mem_levelSet_iff.mp hx))

/-- Sublevel sets are monotone with respect to the threshold `c`. -/
lemma sublevelSet_mono (f : X → ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    sublevelSet f c₁ ⊆ sublevelSet f c₂ :=
  fun _ hx ↦ mem_sublevelSet_iff.mpr (le_trans (mem_sublevelSet_iff.mp hx) hc)

/-- A sublevel set decomposes as the union of all level sets at values `a ≤ c`. -/
lemma biUnion_levelSet_Iic_eq_sublevelSet (f : X → ℝ) (c : ℝ) :
    (⋃ a ≤ c, levelSet f a) = sublevelSet f c := by
  ext x
  simp only [mem_iUnion, mem_levelSet_iff, mem_sublevelSet_iff, exists_prop, exists_eq_right']

/-- Distinct values `c₁ ≠ c₂` have disjoint level sets. -/
lemma disjoint_levelSet_of_ne (f : X → ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    Disjoint (levelSet f c₁) (levelSet f c₂) := by
  rw [disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_levelSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro h₁ h₂
  exact hc (h₁.symm.trans h₂)

/-- The level sets of `f : X → ℝ` partition the domain `X`. -/
lemma iUnion_levelSet_eq_univ (f : X → ℝ) : (⋃ c : ℝ, levelSet f c) = univ := by
  ext x
  simp

section ForwardInvariance

variable [Preorder T] [Zero T]

/-- Lyapunov sublevel-set invariance criterion for a general evolution rule `Φ : T → X → X`:
every sublevel set `sublevelSet V c` is forward-invariant under `Φ` (`IsForwardInvariant Φ`) if
and only if `V` is non-increasing along all forward trajectories (`0 ≤ t`). -/
theorem forall_isForwardInvariant_sublevelSet_iff (Φ : T → X → X) (V : X → ℝ) :
    (∀ c : ℝ, IsForwardInvariant Φ (sublevelSet V c)) ↔
      ∀ (x : X) (t : T), 0 ≤ t → V (Φ t x) ≤ V x := by
  refine ⟨fun h x t ht ↦ ?_, fun h c t ht x hx ↦ ?_⟩
  · exact mem_sublevelSet_iff.mp (h (V x) ht (mem_sublevelSet_iff.mpr (le_refl (V x))))
  · exact mem_sublevelSet_iff.mpr (le_trans (h x t ht) (mem_sublevelSet_iff.mp hx))

/-- Conserved-quantity level-set invariance criterion for `Φ : T → X → X`: every level set
`levelSet V c` is forward-invariant under `Φ` if and only if `V` is conserved along all forward
trajectories (`0 ≤ t`). -/
theorem forall_isForwardInvariant_levelSet_iff (Φ : T → X → X) (V : X → ℝ) :
    (∀ c : ℝ, IsForwardInvariant Φ (levelSet V c)) ↔
      ∀ (x : X) (t : T), 0 ≤ t → V (Φ t x) = V x := by
  refine ⟨fun h x t ht ↦ ?_, fun h c t ht x hx ↦ ?_⟩
  · exact h (V x) ht rfl
  · exact (h x t ht).trans hx

/-- Outward drift across sublevel sets (`ms.tex`, line 165): if `V (Φ t x) > V x` at some
`t ≥ 0`, then `sublevelSet V (V x)` fails to be forward-invariant under `Φ`. -/
theorem not_isForwardInvariant_sublevelSet_of_lt (Φ : T → X → X) (V : X → ℝ)
    {x : X} {t : T} (ht : 0 ≤ t) (hdrift : V x < V (Φ t x)) :
    ¬ IsForwardInvariant Φ (sublevelSet V (V x)) := by
  intro hinv
  have hmem : x ∈ sublevelSet V (V x) := mem_sublevelSet_iff.mpr (le_refl (V x))
  have hle : V (Φ t x) ≤ V x := mem_sublevelSet_iff.mp (hinv ht hmem)
  exact not_le_of_gt hdrift hle

end ForwardInvariance

section FlowForwardInvariance

variable [Preorder T] [TopologicalSpace T] [TopologicalSpace X] [AddZero T]

/-- Lyapunov sublevel-set forward-invariance characterization specialized to a canonical Mathlib
`Flow T X`. -/
theorem flow_forall_isForwardInvariant_sublevelSet_iff (Φ : Flow T X) (V : X → ℝ) :
    (∀ c : ℝ, IsForwardInvariant (fun t x ↦ Φ t x) (sublevelSet V c)) ↔
      ∀ (x : X) (t : T), 0 ≤ t → V (Φ t x) ≤ V x :=
  forall_isForwardInvariant_sublevelSet_iff (fun t x ↦ Φ t x) V

/-- Conserved-quantity level-set forward-invariance characterization specialized to a canonical
Mathlib `Flow T X`. -/
theorem flow_forall_isForwardInvariant_levelSet_iff (Φ : Flow T X) (V : X → ℝ) :
    (∀ c : ℝ, IsForwardInvariant (fun t x ↦ Φ t x) (levelSet V c)) ↔
      ∀ (x : X) (t : T), 0 ≤ t → V (Φ t x) = V x :=
  forall_isForwardInvariant_levelSet_iff (fun t x ↦ Φ t x) V

end FlowForwardInvariance

/-- For discrete autonomous dynamics `Flow.fromIter hF` over `ℕ`, forward invariance and
full invariance coincide. -/
theorem flow_fromIter_isForwardInvariant_iff_isInvariant [TopologicalSpace X]
    {F : X → X} (hF : Continuous F) (S : Set X) :
    IsForwardInvariant (fun n x ↦ Flow.fromIter hF n x) S ↔
      IsInvariant (fun n x ↦ Flow.fromIter hF n x) S :=
  isForwardInvariant_iff_isInvariant

/-- Lyapunov $(\varepsilon, \delta)$ stability from sublevel-set forward invariance (`ms.tex`,
lines 161–165): if `V : X → ℝ` vanishes and is continuous at `x₀`, satisfies the
positive-definiteness lower bound `∀ ε > 0, ∃ α > 0, ∀ x, ε ≤ dist x x₀ → α ≤ V x`, and every
positive sublevel set `sublevelSet V c` is forward-invariant under `Φ`, then trajectories starting
sufficiently close to `x₀` remain within `ε` for all `t ≥ 0`. -/
theorem lyapunov_stability_of_sublevelSet_forwardInvariant
    {T X : Type*} [Preorder T] [Zero T] [MetricSpace X]
    (Φ : T → X → X) (V : X → ℝ) (x₀ : X)
    (hV₀ : V x₀ = 0) (hV_cont : ContinuousAt V x₀)
    (hV_pd : ∀ ε > 0, ∃ α > 0, ∀ x : X, ε ≤ dist x x₀ → α ≤ V x)
    (hinv : ∀ c > 0, IsForwardInvariant Φ (sublevelSet V c)) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x x₀ < δ → ∀ t : T, 0 ≤ t → dist (Φ t x) x₀ < ε := by
  intro ε hε
  obtain ⟨α, hα, hpd⟩ := hV_pd ε hε
  obtain ⟨δ, hδ, hV_ball⟩ := Metric.continuousAt_iff.mp hV_cont (α / 2) (half_pos hα)
  refine ⟨δ, hδ, fun x hx t ht ↦ ?_⟩
  have hVx : V x ≤ α / 2 := by
    have hlt := hV_ball hx
    rw [hV₀, Real.dist_eq, sub_zero] at hlt
    exact (abs_lt.mp hlt).2.le
  have hmem : Φ t x ∈ sublevelSet V (α / 2) :=
    hinv (α / 2) (half_pos hα) ht (mem_sublevelSet_iff.mpr hVx)
  have hVΦ : V (Φ t x) ≤ α / 2 := mem_sublevelSet_iff.mp hmem
  by_contra hfar
  rw [not_lt] at hfar
  linarith [hpd (Φ t x) hfar]

/-- Lyapunov $(\varepsilon, \delta)$ stability from sublevel-set forward invariance specialized to a
canonical Mathlib `Flow T X`. -/
theorem flow_lyapunov_stable_of_sublevelSet_forwardInvariant
    {T X : Type*} [Preorder T] [TopologicalSpace T] [AddZero T] [MetricSpace X]
    (Φ : Flow T X) (V : X → ℝ) (x₀ : X)
    (hV₀ : V x₀ = 0) (hV_cont : ContinuousAt V x₀)
    (hV_pd : ∀ ε > 0, ∃ α > 0, ∀ x : X, ε ≤ dist x x₀ → α ≤ V x)
    (hinv : ∀ c > 0, IsForwardInvariant (fun t x ↦ Φ t x) (sublevelSet V c)) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x x₀ < δ → ∀ t : T, 0 ≤ t → dist (Φ t x) x₀ < ε :=
  lyapunov_stability_of_sublevelSet_forwardInvariant (fun t x ↦ Φ t x) V x₀ hV₀ hV_cont hV_pd hinv

/-- Lyapunov instability from outward drift across sublevel sets (`ms.tex`, lines 163–165): if `V`
remains bounded above by `M` on the open ball `{y | dist y x₀ < ε}` (`0 < ε`) while every
neighborhood of `x₀` contains a trajectory drifting out to `M < V (Φ t x)`, then `(Φ, x₀)` is
Lyapunov unstable. -/
theorem lyapunov_instability_of_outward_drift
    {T X : Type*} [Preorder T] [Zero T] [MetricSpace X]
    (Φ : T → X → X) (V : X → ℝ) (x₀ : X)
    {ε M : ℝ} (hε : 0 < ε) (hbound : ∀ y : X, dist y x₀ < ε → V y ≤ M)
    (hdrift : ∀ δ > 0, ∃ x : X, dist x x₀ < δ ∧ ∃ t : T, 0 ≤ t ∧ M < V (Φ t x)) :
    ¬ (∀ ε' > 0, ∃ δ > 0, ∀ x : X, dist x x₀ < δ → ∀ t : T, 0 ≤ t → dist (Φ t x) x₀ < ε') := by
  intro hstable
  obtain ⟨δ, hδ, hball⟩ := hstable ε hε
  obtain ⟨x, hx, t, ht, hM⟩ := hdrift δ hδ
  have hle : V (Φ t x) ≤ M := hbound (Φ t x) (hball x hx t ht)
  exact not_le_of_gt hM hle

/-- Concrete damped flow on `ℝ` (`Φ(t, x) = exp(-t) * x`) instantiating `Flow ℝ ℝ` and proving
non-vacuously that Lyapunov sublevel sets `{x | x ^ 2 ≤ c}` are forward-invariant (`0 ≤ t`)
even when two-sided invariance (`t < 0`) fails. -/
theorem exists_flow_lyapunov_forwardInvariant_witness :
    ∃ (Φ : Flow ℝ ℝ) (V : ℝ → ℝ),
      (∀ c : ℝ, IsForwardInvariant (fun t x ↦ Φ t x) (sublevelSet V c)) ∧
      ¬ IsInvariant (fun t x ↦ Φ t x) (sublevelSet V 1) := by
  let Φ : Flow ℝ ℝ :=
    { toFun := fun t x ↦ Real.exp (-t) * x
      cont' := (Real.continuous_exp.comp continuous_fst.neg).mul continuous_snd
      map_add' := fun t₁ t₂ x ↦ by
        rw [neg_add, Real.exp_add, mul_assoc]
      map_zero' := fun x ↦ by simp }
  refine ⟨Φ, (fun x ↦ x ^ 2), ?_, ?_⟩
  · rw [flow_forall_isForwardInvariant_sublevelSet_iff]
    intro x t ht
    change (Real.exp (-t) * x) ^ 2 ≤ x ^ 2
    rw [mul_pow]
    have hexp_le : Real.exp (-t) ^ 2 ≤ 1 := by
      have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      nlinarith [Real.exp_pos (-t)]
    nlinarith [sq_nonneg x]
  · intro hinv
    have h1 : (1 : ℝ) ∈ sublevelSet (fun x : ℝ ↦ x ^ 2) 1 := by
      simp
    have hmem : (Φ (-1) 1) ∈ sublevelSet (fun x : ℝ ↦ x ^ 2) 1 :=
      hinv (-1) h1
    rw [mem_sublevelSet_iff] at hmem
    have hexp : Real.exp 1 ^ 2 ≤ 1 := by simpa [Φ] using hmem
    have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith

/-- Non-vacuous stability and instability `Flow ℝ ℝ` witnesses around `0` (`ms.tex`, lines
161–165): the damped flow `exp(-t) * x` is Lyapunov stable via invariant sublevel sets of `x ^ 2`,
while the expanding flow `exp(t) * x` exhibits outward drift across sublevel sets and is Lyapunov
unstable. -/
theorem exists_flow_lyapunov_stability_and_instability_witnesses :
    (∃ Φ : Flow ℝ ℝ,
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, dist x 0 < δ → ∀ t : ℝ, 0 ≤ t → dist (Φ t x) 0 < ε) ∧
    (∃ Φ : Flow ℝ ℝ,
      ¬ (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, dist x 0 < δ → ∀ t : ℝ, 0 ≤ t → dist (Φ t x) 0 < ε)) := by
  let Φ_damped : Flow ℝ ℝ :=
    { toFun := fun t x ↦ Real.exp (-t) * x
      cont' := (Real.continuous_exp.comp continuous_fst.neg).mul continuous_snd
      map_add' := fun t₁ t₂ x ↦ by rw [neg_add, Real.exp_add, mul_assoc]
      map_zero' := fun x ↦ by simp }
  let Φ_exp : Flow ℝ ℝ :=
    { toFun := fun t x ↦ Real.exp t * x
      cont' := (Real.continuous_exp.comp continuous_fst).mul continuous_snd
      map_add' := fun t₁ t₂ x ↦ by rw [Real.exp_add, mul_assoc]
      map_zero' := fun x ↦ by simp }
  let V : ℝ → ℝ := fun x ↦ x ^ 2
  have hstable : ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, dist x 0 < δ →
      ∀ t : ℝ, 0 ≤ t → dist (Φ_damped t x) 0 < ε := by
    refine flow_lyapunov_stable_of_sublevelSet_forwardInvariant Φ_damped V 0 (by simp [V])
      ((continuous_id.pow 2).continuousAt) (fun ε hε ↦ ⟨ε ^ 2, sq_pos_of_pos hε, fun x hx ↦ ?_⟩)
      (fun c _ t ht x hx ↦ ?_)
    · rw [Real.dist_eq, sub_zero] at hx
      change ε ^ 2 ≤ x ^ 2
      nlinarith [sq_abs x]
    · rw [mem_sublevelSet_iff] at hx ⊢
      change (Real.exp (-t) * x) ^ 2 ≤ c
      rw [mul_pow]
      have hle1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      have hexp_le : Real.exp (-t) ^ 2 ≤ 1 := by nlinarith [Real.exp_pos (-t)]
      have hsq : Real.exp (-t) ^ 2 * x ^ 2 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
      exact hsq.trans hx
  have hunstable : ¬ (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, dist x 0 < δ →
      ∀ t : ℝ, 0 ≤ t → dist (Φ_exp t x) 0 < ε) := by
    refine lyapunov_instability_of_outward_drift (fun t x ↦ Φ_exp t x) V 0
      zero_lt_one (M := 1) (fun y hy ↦ ?_) (fun δ hδ ↦ ?_)
    · rw [Real.dist_eq, sub_zero] at hy
      change y ^ 2 ≤ 1
      nlinarith [abs_lt.mp hy]
    · let x := min (δ / 2) 1
      have hx_pos : 0 < x := lt_min (half_pos hδ) zero_lt_one
      have hx_lt : dist x 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      let t := max 0 (Real.log (2 / x))
      refine ⟨x, hx_lt, t, le_max_left _ _, ?_⟩
      change 1 < (Real.exp t * x) ^ 2
      have hlog : Real.log (2 / x) ≤ t := le_max_right _ _
      have hexp : 2 / x ≤ Real.exp t := by
        rw [← Real.exp_log (div_pos two_pos hx_pos)]
        exact Real.exp_le_exp.mpr hlog
      have hprod : 2 ≤ Real.exp t * x := (div_le_iff₀ hx_pos).mp hexp
      nlinarith
  exact ⟨⟨Φ_damped, hstable⟩, ⟨Φ_exp, hunstable⟩⟩

end ClassicalLevelSets

/-! ### Osher–Sethian Level Set Equation, Viscosity Bridge, and Traveling-Front Witness -/

section OsherSethian

/-- On the open positive time ray `t > 0`, `SatisfiesOsherSethianEquation` gives classical
two-sided time derivatives `deriv` and operator-norm spatial derivatives `‖fderiv ℝ ...‖`. -/
theorem satisfiesOsherSethianEquation_eq_classical_on_Ioi {n : ℕ}
    {φ F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ : SatisfiesOsherSethianEquation φ F)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun τ ↦ φ x τ) t ∧
    DifferentiableAt ℝ (fun y ↦ φ y t) x ∧
    deriv (fun τ ↦ φ x τ) t + F x t * ‖fderiv ℝ (fun y ↦ φ y t) x‖ = 0 := by
  rw [satisfiesOsherSethianEquation_iff] at hφ
  obtain ⟨hd_t, hd_x, hpde⟩ := hφ x t ht.le
  have hd_at : DifferentiableAt ℝ (fun τ ↦ φ x τ) t :=
    hd_t.differentiableAt (Ici_mem_nhds ht)
  refine ⟨hd_at, hd_x, ?_⟩
  have hderiv : derivWithin (fun τ ↦ φ x τ) (Ici 0) t = deriv (fun τ ↦ φ x τ) t :=
    hd_at.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)
  rw [← hderiv, ← TauCeti.norm_gradient_eq_norm_fderiv]
  exact hpde

/-- Bridge to canonical `TauCeti.PDE.IsEvolutiveHJSolutionOn`: any `C¹` solution on
`(0, ∞) × ℝ^n` to `SatisfiesOsherSethianEquation φ (fun _ _ ↦ c)` with constant speed `c`
is an evolutionary Hamilton–Jacobi viscosity solution with Hamiltonian `H _ p = c * ‖p‖`. -/
theorem isEvolutiveHJSolutionOn_of_satisfiesOsherSethianEquation {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {c : ℝ}
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ φ x t) (Ioi 0 ×ˢ univ))
    (hφ : SatisfiesOsherSethianEquation φ (fun _ _ ↦ c)) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ c * ‖p‖) (Ioi 0) univ
      (fun t x ↦ φ x t) := by
  rw [TauCeti.PDE.isEvolutiveHJSolutionOn_iff_classical (isOpen_Ioi.prod isOpen_univ) hC1]
  intro t₀ ht₀ x₀ _hx₀
  obtain ⟨_, _, hpde⟩ := satisfiesOsherSethianEquation_eq_classical_on_Ioi hφ x₀ ht₀
  simpa [TauCeti.norm_gradient_eq_norm_fderiv] using hpde

private lemma hasGradientAt_planarOsherSethianPhi {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ planarOsherSethianPhi u c z t) u y := by
  have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ planarOsherSethianPhi u c z t)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u) y := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ planarOsherSethianPhi u c z t) =
        fun z ↦ innerSL ℝ u z - c * t := by
      funext z
      rw [planarOsherSethianPhi_apply]
      rfl
    rw [hfun]
    change HasFDerivAt (fun z ↦ innerSL ℝ u z - c * t) (innerSL ℝ u) y
    exact (innerSL ℝ u).hasFDerivAt.sub_const (c * t)
  have hg := hL.hasGradientAt
  rwa [LinearIsometryEquiv.symm_apply_apply] at hg

/-- Spatial gradient of the planar traveling front `planarOsherSethianPhi u c` equals `u`. -/
lemma gradient_planarOsherSethianPhi {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gradient (fun z ↦ planarOsherSethianPhi u c z t) y = u :=
  (hasGradientAt_planarOsherSethianPhi u c y t).gradient

/-- A planar traveling front has zero mean curvature everywhere in `ℝ^n`. -/
@[simp]
lemma osherSethianMeanCurvature_planarOsherSethianPhi {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    osherSethianMeanCurvature (planarOsherSethianPhi u c) x t = 0 := by
  simp only [osherSethianMeanCurvature_def, gradient_planarOsherSethianPhi]
  exact EuclideanGeometry.euclideanDiv_const (‖u‖⁻¹ • u) x

/-- The planar traveling-front field $\varphi(x, t) = \langle u, x \rangle - c t$ with
$\lVert u \rVert = 1$ solves the Osher–Sethian equation
$\varphi_t + c \lvert \nabla \varphi \rvert = 0$
for all $t \ge 0$. -/
theorem satisfiesOsherSethianEquation_planarOsherSethianPhi {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (c : ℝ) :
    SatisfiesOsherSethianEquation (planarOsherSethianPhi u c) (fun _ _ ↦ c) := by
  rw [satisfiesOsherSethianEquation_iff]
  intro x t ht
  have hmul : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have htime : HasDerivAt (fun τ : ℝ ↦ planarOsherSethianPhi u c x τ) (-c) t := by
    have hfun : (fun τ : ℝ ↦ planarOsherSethianPhi u c x τ) =
        fun τ ↦ inner ℝ u x - c * τ := by
      funext τ
      exact planarOsherSethianPhi_apply u c x τ
    rw [hfun]
    exact hmul.const_sub (inner ℝ u x)
  have hgrad := hasGradientAt_planarOsherSethianPhi u c x t
  refine ⟨htime.differentiableAt.differentiableWithinAt,
    hgrad.differentiableAt, ?_⟩
  rw [htime.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht),
    hgrad.gradient, hu, mul_one, neg_add_cancel]

/-- Curvature-dependent Osher–Sethian PDE verification: `planarOsherSethianPhi u (speed 0)`
solves `SatisfiesCurvatureOsherSethianEquation` for any curvature-speed function
`speed : ℝ → ℝ`. -/
theorem satisfiesCurvatureOsherSethianEquation_planarOsherSethianPhi {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (speed : ℝ → ℝ) :
    SatisfiesCurvatureOsherSethianEquation (planarOsherSethianPhi u (speed 0)) speed := by
  rw [satisfiesCurvatureOsherSethianEquation_def]
  simpa [osherSethianMeanCurvature_planarOsherSethianPhi] using
    satisfiesOsherSethianEquation_planarOsherSethianPhi u hu (speed 0)

/-- The planar traveling-front field is also a `TauCeti.PDE.IsEvolutiveHJSolutionOn`
viscosity solution for `H _ p = c * ‖p‖` on `(0, ∞) × ℝ^n`. -/
theorem isEvolutiveHJSolutionOn_planarOsherSethianPhi {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (c : ℝ) :
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ c * ‖p‖) (Ioi 0) univ
      (fun t x ↦ planarOsherSethianPhi u c x t) := by
  have hfun : (Function.uncurry fun t x ↦ planarOsherSethianPhi u c x t) =
      fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ inner ℝ u q.2 - c * q.1 := by
    funext q
    exact planarOsherSethianPhi_apply u c q.2 q.1
  have hC1 : ContDiff ℝ 1 (Function.uncurry fun t x ↦ planarOsherSethianPhi u c x t) := by
    rw [hfun]
    exact ((innerSL ℝ u).contDiff.comp contDiff_snd).sub
      (contDiff_const.mul contDiff_fst)
  exact isEvolutiveHJSolutionOn_of_satisfiesOsherSethianEquation hC1.contDiffOn
    (satisfiesOsherSethianEquation_planarOsherSethianPhi u hu c)

/-- Verification of Remark 1.1: a level set family $\Gamma(t)$ determined by a fixed
Osher–Sethian PDE moves in phase space ($\Gamma(t_1) \ne \Gamma(t_2)$ for $t_1 \ne t_2$ and
$c \ne 0$), showing that determinacy under a fixed PDE does not imply stasis. -/
theorem osherSethianZeroLevelSet_planarOsherSethianPhi_ne {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) {c : ℝ} (hc : c ≠ 0)
    {t₁ t₂ : ℝ} (ht : t₁ ≠ t₂) :
    osherSethianZeroLevelSet (planarOsherSethianPhi u c) t₁ ≠
      osherSethianZeroLevelSet (planarOsherSethianPhi u c) t₂ := by
  intro hEq
  have hmem₁ : (c * t₁) • u ∈ osherSethianZeroLevelSet (planarOsherSethianPhi u c) t₁ := by
    simp only [mem_osherSethianZeroLevelSet_iff, planarOsherSethianPhi_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]
  have hmem₂ : (c * t₁) • u ∈ osherSethianZeroLevelSet (planarOsherSethianPhi u c) t₂ :=
    hEq ▸ hmem₁
  simp only [mem_osherSethianZeroLevelSet_iff, planarOsherSethianPhi_apply, inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_eq_zero] at hmem₂
  exact ht (mul_left_cancel₀ hc hmem₂)

/-- Concrete non-vacuity witness for every dimension `n ≥ 1` (`[NeZero n]`): taking
`u = EuclideanGeometry.stdBasisVec 0` and speed `1`, the planar front satisfies both the
Osher–Sethian PDE and `IsEvolutiveHJSolutionOn` while moving `Γ(0) ≠ Γ(1)`. -/
theorem exists_osherSethian_moving_witness (n : ℕ) [NeZero n] :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      SatisfiesOsherSethianEquation φ (fun _ _ ↦ 1) ∧
      TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ 1 * ‖p‖) (Ioi 0) univ
        (fun t x ↦ φ x t) ∧
      osherSethianZeroLevelSet φ 0 ≠ osherSethianZeroLevelSet φ 1 := by
  let u := EuclideanGeometry.stdBasisVec (d := n) 0
  have hu : ‖u‖ = 1 := EuclideanGeometry.norm_stdBasisVec 0
  exact ⟨planarOsherSethianPhi u 1,
    satisfiesOsherSethianEquation_planarOsherSethianPhi u hu 1,
    isEvolutiveHJSolutionOn_planarOsherSethianPhi u hu 1,
    osherSethianZeroLevelSet_planarOsherSethianPhi_ne u hu one_ne_zero zero_ne_one⟩

end OsherSethian

/-! ### Section 2: Principle of Self-Modifiability and Non-Autonomous Reduction -/

section SelfModifiability

/-- Adding rule `r` ensures `r` belongs to the updated rule collection (`ms.tex`, line 257). -/
lemma MetaCommand.mem_apply_add {R : Type*} [DecidableEq R] (r : R) (rs : Finset R) :
    r ∈ (MetaCommand.add r).apply rs := by
  rw [MetaCommand.apply_add]
  exact Finset.mem_insert_self r rs

/-- Replacing a distinct rule `old ∈ rs` with `new` inserts `new` and removes `old`
(`ms.tex`, line 257). -/
lemma MetaCommand.mem_apply_replace {R : Type*} [DecidableEq R]
    {old new : R} (hne : old ≠ new) {rs : Finset R} (hold : old ∈ rs) :
    new ∈ (MetaCommand.replace old new).apply rs ∧
      old ∉ (MetaCommand.replace old new).apply rs := by
  simp only [apply_replace, hold, ↓reduceIte, Finset.mem_insert, Finset.mem_erase,
    true_or, true_and]
  rintro (hEq | ⟨h0, _⟩)
  · exact hne hEq
  · exact h0 rfl

/-- Deleting rule `r` removes `r` from the active rule collection (`ms.tex`, line 258). -/
lemma MetaCommand.notMem_apply_delete {R : Type*} [DecidableEq R] (r : R) (rs : Finset R) :
    r ∉ (MetaCommand.delete r).apply rs := by
  rw [MetaCommand.apply_delete]
  exact Finset.notMem_erase r rs

/-- Every `SelfModifiableDiscreteSystem` generates a non-autonomous state trajectory agreeing
with `Dynamics.nonautonomousOrbit` under its time-dependent `inducedStepMap` (`ms.tex`,
lines 258–259). -/
theorem SelfModifiableDiscreteSystem.trajectory_fst_eq_nonautonomousOrbit
    {X R E : Type*} [DecidableEq R]
    (sys : SelfModifiableDiscreteSystem X R E) (ξ : ℕ → E)
    (x₀ : X) (rs₀ : Finset R) :
    (fun j ↦ (sys.trajectory ξ x₀ rs₀ j).1) =
      Dynamics.nonautonomousOrbit (sys.inducedStepMap ξ x₀ rs₀) 0 x₀ := by
  have htraj : ∀ n : ℕ, (sys.trajectory ξ x₀ rs₀ (n + 1)).1 =
      sys.inducedStepMap ξ x₀ rs₀ (0 + n) (sys.trajectory ξ x₀ rs₀ n).1 := fun n ↦ by
    simp [trajectory_succ, stepConfig_def, inducedStepMap_def]
  have hEq := (Dynamics.isNonautonomousTrajectory_iff_eq_nonautonomousOrbit
    (sys.inducedStepMap ξ x₀ rs₀) 0 (fun j ↦ (sys.trajectory ξ x₀ rs₀ j).1)).1 htraj
  simpa using hEq

/-- Embedding an autonomous discrete system `F : X → X` into `SelfModifiableDiscreteSystem`
using a singleton rule space and the constant `MetaCommand.keep` command. -/
def SelfModifiableDiscreteSystem.ofAutonomous {X : Type*} (F : X → X) :
    SelfModifiableDiscreteSystem X Unit Unit where
  applyRules _ x := F x
  metaCommand _ _ _ := .keep

/-- Along any event stream, the embedded autonomous system follows iterates `F^[j] x₀`
and agrees with `Flow.fromIter hF j x₀` when `F` is continuous. -/
theorem SelfModifiableDiscreteSystem.ofAutonomous_trajectory_fst {X : Type*}
    (F : X → X) (ξ : ℕ → Unit) (x₀ : X) (rs₀ : Finset Unit) (j : ℕ) :
    ((SelfModifiableDiscreteSystem.ofAutonomous F).trajectory ξ x₀ rs₀ j).1 = F^[j] x₀ := by
  induction j with
  | zero => simp
  | succ j ih =>
    simpa [SelfModifiableDiscreteSystem.trajectory_succ,
      SelfModifiableDiscreteSystem.stepConfig_def, ofAutonomous,
      Function.iterate_succ_apply'] using congrArg F ih

theorem SelfModifiableDiscreteSystem.ofAutonomous_trajectory_eq_flow
    {X : Type*} [TopologicalSpace X]
    {F : X → X} (hF : Continuous F) (ξ : ℕ → Unit) (x₀ : X) (rs₀ : Finset Unit) (j : ℕ) :
    ((SelfModifiableDiscreteSystem.ofAutonomous F).trajectory ξ x₀ rs₀ j).1 =
      Flow.fromIter hF j x₀ :=
  ofAutonomous_trajectory_fst F ξ x₀ rs₀ j

/-- Non-vacuity witness demonstrating a concrete `SelfModifiableDiscreteSystem` on `ℤ` with
rule space `ℕ` that genuinely exercises `.add`, `.replace`, and `.delete` meta-commands along
its trajectory. -/
theorem exists_selfModifiable_add_replace_delete_witness :
    ∃ (sys : SelfModifiableDiscreteSystem ℤ ℕ ℕ) (ξ : ℕ → ℕ) (x₀ : ℤ) (rs₀ : Finset ℕ),
      (sys.trajectory ξ x₀ rs₀ 0).2 = {1} ∧
      (sys.trajectory ξ x₀ rs₀ 1).2 = {1, 2} ∧
      (sys.trajectory ξ x₀ rs₀ 2).2 = {2, 3} ∧
      (sys.trajectory ξ x₀ rs₀ 3).2 = {3} ∧
      (sys.trajectory ξ x₀ rs₀ 3).1 ≠ x₀ := by
  let sys : SelfModifiableDiscreteSystem ℤ ℕ ℕ :=
    { applyRules := fun rs x ↦ x + rs.sum (fun r ↦ (r : ℤ))
      metaCommand := fun _ _ e ↦
        if e = 0 then .add 2
        else if e = 1 then .replace 1 3
        else .delete 2 }
  have h1 : sys.trajectory id 0 {1} 1 = (3, {1, 2}) := by
    rw [SelfModifiableDiscreteSystem.trajectory_succ, SelfModifiableDiscreteSystem.stepConfig_def]
    simp only [sys, SelfModifiableDiscreteSystem.trajectory_zero, id_eq, ↓reduceIte,
      MetaCommand.apply_add, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_singleton]
    norm_num
    ext a
    simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
  have h2 : sys.trajectory id 0 {1} 2 = (8, {2, 3}) := by
    rw [SelfModifiableDiscreteSystem.trajectory_succ, SelfModifiableDiscreteSystem.stepConfig_def,
      h1]
    simp only [sys, id_eq, Nat.one_ne_zero, ↓reduceIte, MetaCommand.apply_replace,
      Finset.mem_insert, Finset.mem_singleton, true_or]
    have hsum : (insert (3 : ℕ) (Finset.erase ({1, 2} : Finset ℕ) 1)).sum
        (fun r ↦ (r : ℤ)) = 5 := by decide
    have hset : insert (3 : ℕ) (Finset.erase ({1, 2} : Finset ℕ) 1) = ({2, 3} : Finset ℕ) := by
      decide
    rw [hsum, hset]
    norm_num
  have h3 : sys.trajectory id 0 {1} 3 = (11, {3}) := by
    rw [SelfModifiableDiscreteSystem.trajectory_succ, SelfModifiableDiscreteSystem.stepConfig_def,
      h2]
    simp only [sys, id_eq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      MetaCommand.apply_delete]
    have hsum : (Finset.erase ({2, 3} : Finset ℕ) 2).sum (fun r ↦ (r : ℤ)) = 3 := by decide
    have hset : Finset.erase ({2, 3} : Finset ℕ) 2 = ({3} : Finset ℕ) := by decide
    rw [hsum, hset]
    norm_num
  refine ⟨sys, id, 0, {1}, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [h1]
  · rw [h2]
  · rw [h3]
  · rw [h3]; decide

end SelfModifiability

/-! ### Section 3: Active Element Machine Boolean Level Sets and Minsky UTM $\eta_3$ -/

section ActiveElementMachine

/-- The two boolean level sets `f⁻¹{false}` and `f⁻¹{true}` are disjoint. -/
lemma disjoint_boolLevelSet_false_true {X : Type*} (f : X → Bool) :
    Disjoint (boolLevelSet f false) (boolLevelSet f true) := by
  rw [disjoint_iff_inter_eq_empty]
  ext x
  simp only [mem_inter_iff, mem_boolLevelSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro h₀ h₁
  rw [h₀] at h₁
  exact Bool.false_ne_true h₁

/-- The two boolean level sets `f⁻¹{false}` and `f⁻¹{true}` partition `X`. -/
lemma boolLevelSet_false_union_true {X : Type*} (f : X → Bool) :
    boolLevelSet f false ∪ boolLevelSet f true = univ := by
  ext x
  simp only [mem_union, mem_boolLevelSet_iff, mem_univ, iff_true]
  cases f x <;> simp

end ActiveElementMachine

end Papers.arxiv_2602_22530
