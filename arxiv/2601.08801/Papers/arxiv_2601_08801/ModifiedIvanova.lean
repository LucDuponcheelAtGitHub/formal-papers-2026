module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pranav Agarwal, Gheorghe Craciun, Abhishek
   Deshpande, Jiaxin Jin, "Extinction in Reaction Network Models", arXiv:2601.08801,
   https://arxiv.org/abs/2601.08801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Bendixson
public import Papers.arxiv_2601_08801.LaSalleExtinction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2601_08801.ModifiedIvanovaLimitSet

/-!
# Example 3.9 & Remark 3.10: The Modified Ivanova Network and Qualitative Dynamics

Formalization of Example 3.9 and Remark 3.10 in
Agarwal, Craciun, Deshpande, and Jin (`arXiv:2601.08801`, 2026):

- **Part 1 — Network, equilibria, and planar Bendixson–Dulac exclusion
  (`lines 633–696`, Eq. (7)–(8))**:
  `modifiedIvanovaNetwork` (`X + Y → 2Y`, `Y + Z → 2Z`, `X + Z → 2X`, `2X + Y + Z → 3X + Y`) with
  unit rate constants, conservation law `x + y + z = 1` on `cl(𝒮_{x₀})` for
  `x₀ = (0.4, 0.3, 0.3)`, compactness of `cl(𝒮_{x₀})`, global forward trajectory
  existence/uniqueness, exact classification of the four equilibria in `cl(𝒮_{x₀})`
  (three boundary vertices together with the unique interior equilibrium `(x*, 1 - 2x*, x*)`,
  `x* ∈ (0.31, 0.33)`), and non-existence of simple closed orbits inside `𝒮_{x₀}` via
  Bendixson–Dulac (`ODE.not_simpleClosed_tangent_of_mul_div_pos`) with multiplier
  `B(x, y) = (x y (1 - x - y))⁻¹` (`div(B F) = 1 > 0`).
- **Part 2 — Unstable spiral linearization and boundary omega-limit consequences
  (`lines 697–710`, Example 3.9 & Remark 3.10)**:
  exact planar Jacobian computation at `w* = (x*, 1 - 2x*)` showing positive trace
  `a + d = (x*)² (1 - 2x*) > 0`, negative discriminant, and complex-conjugate eigenvalues with
  positive real part `(x*)² (1 - 2x*) / 2 > 0`; unconditional proof of the boundary omega-limit
  set `ω(x₀) = ∂𝒮_{x₀}` (`modifiedIvanova_omegaLimitSet_eq`); and deduction that all species
  exhibit weak extinction but not strong extinction, while every `C¹` Lyapunov function `V` on
  `cl(𝒮_{x₀})` satisfies `V̇(z) = 0` on `∂𝒮_{x₀}` and hence cannot be strict.

## Main declarations

- `Papers.arxiv_2601_08801.modifiedIvanovaNetwork`,
  `Papers.arxiv_2601_08801.modifiedIvanova_massActionDrift_apply`,
  `Papers.arxiv_2601_08801.modifiedIvanova_closure_isCompact`,
  `Papers.arxiv_2601_08801.modifiedIvanova_existsUnique_globalForward`.
- `Papers.arxiv_2601_08801.modifiedIvanova_erratum_counterexample`,
  `Papers.arxiv_2601_08801.modifiedIvanova_equilibria_iff`,
  `Papers.arxiv_2601_08801.modifiedIvanova_exists_unique_interiorEquilibrium`.
- `Papers.arxiv_2601_08801.modifiedIvanovaPlanar_eq_massActionDrift`,
  `Papers.arxiv_2601_08801.modifiedIvanova_not_simpleClosed_orbit`,
  `Papers.arxiv_2601_08801.modifiedIvanova_interior_unstable_spiral`.
- `Papers.arxiv_2601_08801.modifiedIvanova_omegaLimitSet_eq`,
  `Papers.arxiv_2601_08801.modifiedIvanova_boundary_omega_consequences`.

## Formalization notes

In `final.tex` (line 695), the interior equilibrium in
`cl(𝒮_{x₀})` is listed numerically as `(0.32, 0.34, 0.32)`. Since `0.32 + 0.34 + 0.32 = 0.98 ≠ 1`
and the mass-action vector field does not vanish at `(0.32, 0.34, 0.32)`, that triple is a
rounded numerical coordinate; `modifiedIvanova_equilibria_iff` and
`modifiedIvanova_exists_unique_interiorEquilibrium` establish the exact interior equilibrium
`(x*, 1 - 2x*, x*)`, where `x* ∈ (0.31, 0.33)` is the unique root of
`2(x*)³ - (x*)² - 3x* + 1 = 0` in `[0, 1/2]`. Furthermore, `modifiedIvanova_omegaLimitSet_eq`
proves `ω(x₀) = ∂𝒮_{x₀}` unconditionally, discharging the paper's numerical phase-portrait
observation.

## Source correspondence

- `final.tex`, lines 633–710 (Example 3.9 and Remark 3.10).
-/

public section

namespace Papers.arxiv_2601_08801

open Filter MeasureTheory Polynomial Set TauCeti
open scoped NNReal Topology

/-! ### 1. Network Definition, Mass-Action ODE, and Compatibility Class -/

section ModifiedIvanovaNetwork

/-- The modified Ivanova reaction network on species `(X, Y, Z)` indexed by `Fin 3`:
`X + Y → 2Y`, `Y + Z → 2Z`, `X + Z → 2X`, and `2X + Y + Z → 3X + Y`. -/
@[expose] noncomputable def modifiedIvanovaNetwork : ReactionNetwork (Fin 3) where
  V := {![1, 1, 0], ![0, 2, 0], ![0, 1, 1], ![0, 0, 2],
        ![1, 0, 1], ![2, 0, 0], ![2, 1, 1], ![3, 1, 0]}
  E := {((![1, 1, 0] : Fin 3 → ℝ), ![0, 2, 0]),
        ((![0, 1, 1] : Fin 3 → ℝ), ![0, 0, 2]),
        ((![1, 0, 1] : Fin 3 → ℝ), ![2, 0, 0]),
        ((![2, 1, 1] : Fin 3 → ℝ), ![3, 1, 0])}
  source_mem := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl | rfl <;> simp
  target_mem := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he ⊢
    rcases he with rfl | rfl | rfl | rfl <;> simp
  no_self_loop := by
    intro e he h; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact absurd (congrFun h 0) (by norm_num)
    · exact absurd (congrFun h 1) (by norm_num)
    · exact absurd (congrFun h 0) (by norm_num)
    · exact absurd (congrFun h 0) (by norm_num)
  no_isolated := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(![1, 1, 0], ![0, 2, 0]), by simp, Or.inl rfl⟩
    · exact ⟨(![1, 1, 0], ![0, 2, 0]), by simp, Or.inr rfl⟩
    · exact ⟨(![0, 1, 1], ![0, 0, 2]), by simp, Or.inl rfl⟩
    · exact ⟨(![0, 1, 1], ![0, 0, 2]), by simp, Or.inr rfl⟩
    · exact ⟨(![1, 0, 1], ![2, 0, 0]), by simp, Or.inl rfl⟩
    · exact ⟨(![1, 0, 1], ![2, 0, 0]), by simp, Or.inr rfl⟩
    · exact ⟨(![2, 1, 1], ![3, 1, 0]), by simp, Or.inl rfl⟩
    · exact ⟨(![2, 1, 1], ![3, 1, 0]), by simp, Or.inr rfl⟩

/-- Explicit vertex set of `modifiedIvanovaNetwork`. -/
@[simp] theorem modifiedIvanovaNetwork_V :
    modifiedIvanovaNetwork.V =
      {![1, 1, 0], ![0, 2, 0], ![0, 1, 1], ![0, 0, 2],
       ![1, 0, 1], ![2, 0, 0], ![2, 1, 1], ![3, 1, 0]} := rfl

/-- Explicit reaction set of `modifiedIvanovaNetwork`. -/
@[simp] theorem modifiedIvanovaNetwork_E :
    modifiedIvanovaNetwork.E =
      {((![1, 1, 0] : Fin 3 → ℝ), ![0, 2, 0]), ((![0, 1, 1] : Fin 3 → ℝ), ![0, 0, 2]),
       ((![1, 0, 1] : Fin 3 → ℝ), ![2, 0, 0]), ((![2, 1, 1] : Fin 3 → ℝ), ![3, 1, 0])} := rfl

/-- All stoichiometric coefficients in `modifiedIvanovaNetwork` are natural numbers. -/
theorem modifiedIvanova_hasNatComplexes :
    ReactionNetwork.HasNatComplexes modifiedIvanovaNetwork := by
  intro y hy i
  simp only [modifiedIvanovaNetwork_V, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp; done)
    | (refine ⟨1, ?_⟩; simp; done)
    | (refine ⟨2, ?_⟩; simp; done)
    | exact ⟨3, by simp⟩

/-- Mass-action ODE system of `modifiedIvanovaNetwork` with unit rate constants:
`dx/dt = -x y + x z + x² y z`, `dy/dt = x y - y z`, `dz/dt = y z - x z - x² y z`. -/
theorem modifiedIvanova_massActionDrift_apply (x : Fin 3 → ℝ) :
    ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1) x =
      ![-x 0 * x 1 + x 0 * x 2 + x 0 ^ 2 * x 1 * x 2,
        x 0 * x 1 - x 1 * x 2,
        x 1 * x 2 - x 0 * x 2 - x 0 ^ 2 * x 1 * x 2] := by
  have hp1 : ReactionNetwork.complexPower x ![1, 1, 0] = x 0 * x 1 := by
    simp [ReactionNetwork.complexPower_def, Fin.prod_univ_three, Real.rpow_one, Real.rpow_zero]
  have hp2 : ReactionNetwork.complexPower x ![0, 1, 1] = x 1 * x 2 := by
    simp [ReactionNetwork.complexPower_def, Fin.prod_univ_three, Real.rpow_one, Real.rpow_zero]
  have hp3 : ReactionNetwork.complexPower x ![1, 0, 1] = x 0 * x 2 := by
    simp [ReactionNetwork.complexPower_def, Fin.prod_univ_three, Real.rpow_one, Real.rpow_zero]
  have hp4 : ReactionNetwork.complexPower x ![2, 1, 1] = x 0 ^ 2 * x 1 * x 2 := by
    simp [ReactionNetwork.complexPower_def, Fin.prod_univ_three, Real.rpow_one]
  ext i
  rw [ReactionNetwork.massActionDrift_apply]
  change (∑ e ∈ modifiedIvanovaNetwork.E.attach,
    (1 : ℝ) * ReactionNetwork.complexPower x e.1.1 * (e.1.2 i - e.1.1 i)) = _
  rw [Finset.sum_attach modifiedIvanovaNetwork.E (fun e : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
    (1 : ℝ) * ReactionNetwork.complexPower x e.1 * (e.2 i - e.1 i))]
  simp only [modifiedIvanovaNetwork_E]
  rw [Finset.sum_insert (by simp [Prod.ext_iff, funext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Prod.ext_iff, funext_iff, Fin.forall_fin_succ]),
    Finset.sum_insert (by simp [Prod.ext_iff, funext_iff, Fin.forall_fin_succ]),
    Finset.sum_singleton]
  simp only [one_mul, hp1, hp2, hp3, hp4]
  fin_cases i <;> simp <;> ring

/-- The initial condition `x₀ = (0.4, 0.3, 0.3)` for `modifiedIvanovaNetwork`. -/
@[expose] noncomputable def modifiedIvanovaX₀ : Fin 3 → ℝ := ![0.4, 0.3, 0.3]

/-- The stoichiometric subspace of `modifiedIvanovaNetwork` is `{v ∈ ℝ³ | v₀ + v₁ + v₂ = 0}`. -/
theorem stoichiometricSubspace_modifiedIvanovaNetwork :
    ReactionNetwork.stoichiometricSubspace modifiedIvanovaNetwork =
      {v : Fin 3 → ℝ | v 0 + v 1 + v 2 = 0} := by
  ext v; simp only [SetLike.mem_coe, Set.mem_ofPred_eq]
  rw [ReactionNetwork.stoichiometricSubspace_def]
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem _ hw =>
      rcases hw with ⟨⟨e, he⟩, rfl⟩
      simp only [modifiedIvanovaNetwork_E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp <;> norm_num
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [Pi.add_apply]; linarith
    | smul a _ _ h1 => simp only [Pi.smul_apply, smul_eq_mul]; linear_combination a * h1
  · intro hv
    have hv_eq : v = (v 1) • (![-1, 1, 0] : Fin 3 → ℝ) +
        (v 2) • (![-1, 0, 1] : Fin 3 → ℝ) := by ext i; fin_cases i <;> simp; linarith
    have hm1 : (![-1, 1, 0] : Fin 3 → ℝ) ∈ Submodule.span ℝ
        (Set.range (fun e : modifiedIvanovaNetwork.E ↦ ReactionNetwork.reactionVec e.1)) := by
      refine Submodule.subset_span ⟨⟨(![1, 1, 0], ![0, 2, 0]), by simp⟩, ?_⟩
      ext i; fin_cases i <;> simp; norm_num
    have hm_yz : (![0, -1, 1] : Fin 3 → ℝ) ∈ Submodule.span ℝ
        (Set.range (fun e : modifiedIvanovaNetwork.E ↦ ReactionNetwork.reactionVec e.1)) := by
      refine Submodule.subset_span ⟨⟨(![0, 1, 1], ![0, 0, 2]), by simp⟩, ?_⟩
      ext i; fin_cases i <;> simp; norm_num
    have hm2 : (![-1, 0, 1] : Fin 3 → ℝ) ∈ Submodule.span ℝ
        (Set.range (fun e : modifiedIvanovaNetwork.E ↦ ReactionNetwork.reactionVec e.1)) := by
      rw [show (![-1, 0, 1] : Fin 3 → ℝ) = ![-1, 1, 0] + ![0, -1, 1] from by
        ext i; fin_cases i <;> simp]
      exact Submodule.add_mem _ hm1 hm_yz
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm1) (Submodule.smul_mem _ _ hm2)

/-- Characterization of the open stoichiometric compatibility class
`𝒮_{x₀} = {z ∈ ℝ_{>0}^3 | z₀ + z₁ + z₂ = 1}` for `x₀ = (0.4, 0.3, 0.3)`. -/
theorem modifiedIvanova_stoichiometricCompatibilityClass :
    ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork modifiedIvanovaX₀ =
      {z : Fin 3 → ℝ | (∀ i, 0 < z i) ∧ z 0 + z 1 + z 2 = 1} := by
  ext z
  simp only [ReactionNetwork.stoichiometricCompatibilityClass_def, Set.mem_ofPred_eq]
  rw [← SetLike.mem_coe, stoichiometricSubspace_modifiedIvanovaNetwork]
  simp only [Set.mem_ofPred_eq, Pi.sub_apply, modifiedIvanovaX₀, Matrix.cons_val]
  constructor
  · rintro ⟨hsub, hpos⟩; exact ⟨hpos, by linarith⟩
  · rintro ⟨hpos, hsum⟩; exact ⟨by linarith, hpos⟩

/-- Characterization of the compact closure
`cl(𝒮_{x₀}) = {z ∈ ℝ_{≥0}^3 | z₀ + z₁ + z₂ = 1}` for `x₀ = (0.4, 0.3, 0.3)`. -/
theorem modifiedIvanova_closure_stoichiometricCompatibilityClass :
    closure (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀) =
      {z : Fin 3 → ℝ | (∀ i, 0 ≤ z i) ∧ z 0 + z 1 + z 2 = 1} := by
  ext z
  constructor
  · intro hz
    have hsub := ReactionNetwork.closure_stoichiometricCompatibilityClass_subset
      modifiedIvanovaNetwork modifiedIvanovaX₀ hz
    have hsub1 : z - modifiedIvanovaX₀ ∈
        (modifiedIvanovaNetwork.stoichiometricSubspace : Set (Fin 3 → ℝ)) := hsub.1
    rw [stoichiometricSubspace_modifiedIvanovaNetwork] at hsub1
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, modifiedIvanovaX₀, Matrix.cons_val] at hsub1
    exact ⟨hsub.2, by linarith⟩
  · rintro ⟨hnn, hsum⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (ε / 4) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    let w : Fin 3 → ℝ := fun i ↦ (1 - 3 * δ) * z i + δ
    refine ⟨w, ?_, ?_⟩
    · rw [modifiedIvanova_stoichiometricCompatibilityClass]
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h1 : 0 < 1 - 3 * δ := by linarith [min_le_right (ε / 4) (1 / 4 : ℝ)]
        have h2 : 0 ≤ (1 - 3 * δ) * z i := mul_nonneg h1.le (hnn i)
        dsimp [w]; linarith
      · dsimp [w]; linear_combination (1 - 3 * δ) * hsum
    · rw [dist_pi_lt_iff hε]
      intro i
      have hzi_le : z i ≤ 1 := by fin_cases i <;> simp <;> linarith [hnn 0, hnn 1, hnn 2]
      have habs : |w i - z i| ≤ 3 * δ := by
        have heq : w i - z i = δ * (1 - 3 * z i) := by dsimp [w]; ring
        rw [heq, abs_mul, abs_of_pos hδ_pos]
        have h1 : |1 - 3 * z i| ≤ 3 := by rw [abs_le]; constructor <;> linarith [hnn i]
        nlinarith
      rw [Real.dist_eq, abs_sub_comm]
      linarith [min_le_left (ε / 4) (1 / 4 : ℝ)]

/-- Compactness of `cl(𝒮_{x₀})` for `x₀ = (0.4, 0.3, 0.3)`. -/
theorem modifiedIvanova_closure_isCompact :
    IsCompact (closure (modifiedIvanovaNetwork.stoichiometricCompatibilityClass
      modifiedIvanovaX₀)) := by
  have hbdd : Bornology.IsBounded (closure
      (modifiedIvanovaNetwork.stoichiometricCompatibilityClass modifiedIvanovaX₀)) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]
    refine ⟨1, fun z hz ↦ ?_⟩
    rw [modifiedIvanova_closure_stoichiometricCompatibilityClass] at hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hz.1 i)]
    fin_cases i <;> simp <;> linarith [hz.1 0, hz.1 1, hz.1 2, hz.2]
  exact hbdd.isCompact_closure.of_isClosed_subset isClosed_closure subset_closure

/-- Global existence and uniqueness on `[0, ∞)` of the forward trajectory of
`modifiedIvanovaNetwork` with unit rates starting at `x₀ = (0.4, 0.3, 0.3)`, remaining in
`𝒮_{x₀}` for all `t ≥ 0`. -/
theorem modifiedIvanova_existsUnique_globalForward :
    ∃ x : ℝ → Fin 3 → ℝ,
      IsGlobalForwardTrajectory
        (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1))
        modifiedIvanovaX₀ x ∧
      (∀ t ≥ 0,
        x t ∈ ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
          modifiedIvanovaX₀) ∧
      ∀ y : ℝ → Fin 3 → ℝ,
        IsGlobalForwardTrajectory
          (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1))
          modifiedIvanovaX₀ y →
        EqOn y x (Ici 0) := by
  have hbdd : Bornology.IsBounded
      (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀) :=
    modifiedIvanova_closure_isCompact.isBounded.subset subset_closure
  have hx₀_pos : modifiedIvanovaX₀ ∈ posOrthant := by
    intro i; fin_cases i <;> simp [modifiedIvanovaX₀] <;> norm_num
  have hx₀_class : modifiedIvanovaX₀ ∈
      ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀ := by
    rw [modifiedIvanova_stoichiometricCompatibilityClass]
    refine ⟨hx₀_pos, ?_⟩
    simp [modifiedIvanovaX₀]; norm_num
  obtain ⟨x, hx_traj, hx_pos, hx_uniq⟩ :=
    ReactionNetwork.existsUnique_globalForward_of_bounded_compatibilityClass
      modifiedIvanovaNetwork modifiedIvanova_hasNatComplexes (fun _ ↦ zero_le_one)
      hx₀_class hbdd
  have hx_class : ∀ t ≥ 0,
      x t ∈ ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀ :=
    (isForwardInvariant_iff_forall_trajectory.mp
      (ReactionNetwork.stoichiometricCompatibilityClass_forwardInvariant
        modifiedIvanovaNetwork modifiedIvanova_hasNatComplexes (fun _ ↦ zero_le_one)
        modifiedIvanovaX₀))
      x hx_traj.2 (hx_traj.1.symm ▸ hx₀_class)
  exact ⟨x, hx_traj, hx_class, hx_uniq⟩

end ModifiedIvanovaNetwork

/-! ### 2. Equilibria in `cl(𝒮_{x₀})` and Interior Coordinate Verification -/

section ModifiedIvanovaEquilibria

/-- The numerical coordinate `(0.32, 0.34, 0.32)` neither lies in `cl(𝒮_{x₀})`
(`0.32 + 0.34 + 0.32 = 0.98 ≠ 1`) nor vanishes under the mass-action vector field of
`modifiedIvanovaNetwork`. -/
theorem modifiedIvanova_erratum_counterexample :
    let z : Fin 3 → ℝ := ![0.32, 0.34, 0.32]
    z 0 + z 1 + z 2 ≠ 1 ∧
    z ∉ closure (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
      modifiedIvanovaX₀) ∧
    ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1) z ≠ 0 := by
  dsimp only
  refine ⟨by simp; norm_num, ?_, ?_⟩
  · rw [modifiedIvanova_closure_stoichiometricCompatibilityClass]; simp; norm_num
  · intro h0; rw [modifiedIvanova_massActionDrift_apply] at h0
    have h1 := congrFun h0 0; simp at h1; norm_num at h1

/-- Complete classification of equilibria in `cl(𝒮_{x₀})`: a point `z ∈ cl(𝒮_{x₀})` is an
equilibrium of `modifiedIvanovaNetwork` if and only if `z` is one of the three boundary vertices
`(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` or an interior point `(x*, 1 - 2x*, x*)` with
`0 < x* < 1/2` and `2(x*)³ - (x*)² - 3x* + 1 = 0`. -/
theorem modifiedIvanova_equilibria_iff (z : Fin 3 → ℝ)
    (hz : z ∈ closure (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
      modifiedIvanovaX₀)) :
    ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1) z = 0 ↔
      z = ![1, 0, 0] ∨ z = ![0, 1, 0] ∨ z = ![0, 0, 1] ∨
      ∃ x_star : ℝ, 0 < x_star ∧ x_star < 1 / 2 ∧
        2 * x_star ^ 3 - x_star ^ 2 - 3 * x_star + 1 = 0 ∧
        z = ![x_star, 1 - 2 * x_star, x_star] := by
  rw [modifiedIvanova_closure_stoichiometricCompatibilityClass] at hz
  rcases hz with ⟨hnn, hsum⟩
  rw [modifiedIvanova_massActionDrift_apply]
  constructor
  · intro hf0
    have f0 := congrFun hf0 0; have f1 := congrFun hf0 1; have f2 := congrFun hf0 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Pi.zero_apply] at f0 f1 f2
    have hy_fac : z 1 * (z 0 - z 2) = 0 := by linarith
    rcases mul_eq_zero.mp hy_fac with hy0 | hxz
    · have hxz0 : z 0 * z 2 = 0 := by rw [hy0] at f0; linarith
      rcases mul_eq_zero.mp hxz0 with hx0 | hz0
      · right; right; left; ext i; fin_cases i <;> simp <;> linarith
      · left; ext i; fin_cases i <;> simp <;> linarith
    · have hz2_eq : z 2 = z 0 := (sub_eq_zero.mp hxz).symm
      have hz1_eq : z 1 = 1 - 2 * z 0 := by linarith
      by_cases hx0 : z 0 = 0
      · right; left; ext i; fin_cases i <;> simp <;> linarith
      · right; right; right
        have hx_pos : 0 < z 0 := lt_of_le_of_ne (hnn 0) (Ne.symm hx0)
        have hpoly : 2 * z 0 ^ 3 - z 0 ^ 2 - 3 * z 0 + 1 = 0 := by
          have hsub0 : -z 0 * z 1 + z 0 * z 2 + z 0 ^ 2 * z 1 * z 2 = 0 := f0
          rw [hz2_eq, hz1_eq] at hsub0
          have hprod : z 0 * (2 * z 0 ^ 3 - z 0 ^ 2 - 3 * z 0 + 1) = 0 := by
            linear_combination -hsub0
          exact (mul_eq_zero.mp hprod).resolve_left hx0
        have hx_lt_half : z 0 < 1 / 2 := by
          by_contra hge; push Not at hge
          have hy_eq0 : z 1 = 0 := le_antisymm (by linarith) (hnn 1)
          have hx_half : z 0 = 1 / 2 := by linarith
          rw [hx_half] at hpoly; norm_num at hpoly
        refine ⟨z 0, hx_pos, hx_lt_half, hpoly, ?_⟩
        ext i; fin_cases i <;> simp [hz1_eq, hz2_eq]
  · rintro (rfl | rfl | rfl | ⟨x_star, _, _, hpoly, rfl⟩)
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i
      · simp; linear_combination -x_star * hpoly
      · simp; ring
      · simp; linear_combination x_star * hpoly

/-- Existence and uniqueness of the interior equilibrium: there exists a unique
`x* ∈ (0.31, 0.33)` such that `2(x*)³ - (x*)² - 3x* + 1 = 0`, and `z* = (x*, 1 - 2x*, x*)` is the
unique equilibrium of `modifiedIvanovaNetwork` in the open simplex `𝒮_{x₀}`. -/
theorem modifiedIvanova_exists_unique_interiorEquilibrium :
    ∃! z : Fin 3 → ℝ,
      z ∈ ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀ ∧
      ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1) z = 0 ∧
      ∃ x_star : ℝ, 0.31 < x_star ∧ x_star < 0.33 ∧
        2 * x_star ^ 3 - x_star ^ 2 - 3 * x_star + 1 = 0 ∧
        z = ![x_star, 1 - 2 * x_star, x_star] := by
  let p : ℝ → ℝ := fun t ↦ 2 * t ^ 3 - t ^ 2 - 3 * t + 1
  have hp_cont : Continuous p := by unfold p; continuity
  have hp_anti : StrictAntiOn p (Icc 0 (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) hp_cont.continuousOn fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt p (6 * t ^ 2 - 2 * t - 3) t := by
      have h3 := (hasDerivAt_pow 3 t).const_mul 2
      have h2 := hasDerivAt_pow 2 t
      have h1 := (hasDerivAt_id' t).const_mul 3
      convert ((h3.sub h2).sub h1).add_const (1 : ℝ) using 1; ring
    rw [hd.deriv]; nlinarith [ht.1, ht.2]
  have hp_lo : 0 < p 0.31 := by dsimp [p]; norm_num
  have hp_hi : p 0.33 < 0 := by dsimp [p]; norm_num
  obtain ⟨x_star, hx_icc, hx_root⟩ :=
    intermediate_value_Icc' (by norm_num) hp_cont.continuousOn ⟨hp_hi.le, hp_lo.le⟩
  have hx_gt : 0.31 < x_star := lt_of_le_of_ne hx_icc.1 (by rintro rfl; linarith)
  have hx_lt : x_star < 0.33 := lt_of_le_of_ne hx_icc.2 (by rintro rfl; linarith)
  let z_star : Fin 3 → ℝ := ![x_star, 1 - 2 * x_star, x_star]
  have hz_class : z_star ∈
      ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀ := by
    rw [modifiedIvanova_stoichiometricCompatibilityClass]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [z_star] <;> linarith
    · simp [z_star]; ring
  have hz_eq : ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1) z_star = 0 := by
    rw [modifiedIvanova_equilibria_iff z_star (subset_closure hz_class)]
    right; right; right
    exact ⟨x_star, by linarith, by linarith, hx_root, rfl⟩
  refine ⟨z_star, ⟨hz_class, hz_eq, x_star, hx_gt, hx_lt, hx_root, rfl⟩, ?_⟩
  rintro w ⟨hw_class, hw_eq, y_star, hy_gt, hy_lt, hy_root, rfl⟩
  have hy_eq_x : y_star = x_star := by
    rcases lt_trichotomy y_star x_star with hlt | heq | hgt
    · have := hp_anti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
      linarith [show p y_star = 0 from hy_root, show p x_star = 0 from hx_root]
    · exact heq
    · have := hp_anti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hgt
      linarith [show p y_star = 0 from hy_root, show p x_star = 0 from hx_root]
  subst hy_eq_x; rfl

end ModifiedIvanovaEquilibria

/-! ### 3. Planar Reduction and Bendixson–Dulac Criterion -/

section PlanarQualitativeAnalysis

/-- The open `2`-simplex `U = {(x, y) ∈ ℝ² | x > 0, y > 0, x + y < 1}` parameterizing the open
stoichiometric compatibility class `𝒮_{x₀}` via `(x, y) ↦ (x, y, 1 - x - y)`. -/
@[expose] def modifiedIvanovaSimplex2D : Set ℂ :=
  {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.re + w.im < 1}

/-- The open `2`-simplex `modifiedIvanovaSimplex2D` is open in `ℂ`. -/
theorem isOpen_modifiedIvanovaSimplex2D : IsOpen modifiedIvanovaSimplex2D :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

/-- First planar drift component `X(x, y) = -x y + x(1 - x - y) + x² y(1 - x - y)` on
`x + y + z = 1`. -/
@[expose] def modifiedIvanovaPlanarX (w : ℂ) : ℝ :=
  -w.re * w.im + w.re * (1 - w.re - w.im) + w.re ^ 2 * w.im * (1 - w.re - w.im)

/-- Second planar drift component `Y(x, y) = x y - y(1 - x - y)` on `x + y + z = 1`. -/
@[expose] def modifiedIvanovaPlanarY (w : ℂ) : ℝ :=
  w.re * w.im - w.im * (1 - w.re - w.im)

/-- Dulac multiplier `B(x, y) = (x y (1 - x - y))⁻¹` on `modifiedIvanovaSimplex2D`. -/
@[expose] noncomputable def modifiedIvanovaDulacB (w : ℂ) : ℝ :=
  (w.re * w.im * (1 - w.re - w.im))⁻¹

/-- Agreement between the 3D mass-action drift restricted to the invariant plane `x + y + z = 1`
and the planar vector field `(modifiedIvanovaPlanarX, modifiedIvanovaPlanarY)`. -/
theorem modifiedIvanovaPlanar_eq_massActionDrift (w : ℂ) :
    modifiedIvanovaNetwork.massActionDrift (fun _ ↦ 1) ![w.re, w.im, 1 - w.re - w.im] 0 =
      modifiedIvanovaPlanarX w ∧
    modifiedIvanovaNetwork.massActionDrift (fun _ ↦ 1) ![w.re, w.im, 1 - w.re - w.im] 1 =
      modifiedIvanovaPlanarY w := by
  rw [modifiedIvanova_massActionDrift_apply]
  exact ⟨rfl, rfl⟩

/-- **Bendixson–Dulac non-existence of periodic orbits in `𝒮_{x₀}`**: with Dulac multiplier
`B(x, y) = (x y (1 - x - y))⁻¹`, the weighted divergence `∂ₓ(B X) + ∂ᵧ(B Y) = 1 > 0` throughout
`modifiedIvanovaSimplex2D`. Consequently, no simple closed absolutely continuous curve `γ` in
`modifiedIvanovaSimplex2D` is tangent to `(X, Y)` almost everywhere. -/
theorem modifiedIvanova_not_simpleClosed_orbit
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hregion : filledHull (γ '' uIcc a b) ⊆ modifiedIvanovaSimplex2D) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        modifiedIvanovaPlanarX (γ t) * (deriv γ t).im -
          modifiedIvanovaPlanarY (γ t) * (deriv γ t).re = 0) := by
  have hre_cd : ContDiff ℝ 1 (fun w : ℂ ↦ w.re) := Complex.reCLM.contDiff
  have him_cd : ContDiff ℝ 1 (fun w : ℂ ↦ w.im) := Complex.imCLM.contDiff
  have hB_cd : ContDiffOn ℝ 1 modifiedIvanovaDulacB modifiedIvanovaSimplex2D := by
    refine ContDiffOn.inv ((hre_cd.mul him_cd |>.mul
      ((contDiff_const.sub hre_cd).sub him_cd)).contDiffOn) fun w hw ↦ ?_
    have h1 : 0 < w.re := hw.1; have h2 : 0 < w.im := hw.2.1
    have h3 : 0 < 1 - w.re - w.im := by linarith [hw.2.2]
    positivity
  have hX_cd : ContDiffOn ℝ 1 modifiedIvanovaPlanarX modifiedIvanovaSimplex2D := by
    unfold modifiedIvanovaPlanarX
    exact ((hre_cd.neg.mul him_cd).add (hre_cd.mul ((contDiff_const.sub hre_cd).sub him_cd))
      |>.add (((hre_cd.pow 2).mul him_cd).mul
        ((contDiff_const.sub hre_cd).sub him_cd))).contDiffOn
  have hY_cd : ContDiffOn ℝ 1 modifiedIvanovaPlanarY modifiedIvanovaSimplex2D := by
    unfold modifiedIvanovaPlanarY
    exact ((hre_cd.mul him_cd).sub
      (him_cd.mul ((contDiff_const.sub hre_cd).sub him_cd))).contDiffOn
  refine ODE.not_simpleClosed_tangent_of_mul_div_pos isOpen_modifiedIvanovaSimplex2D
    hB_cd hX_cd hY_cd (fun z hz ↦ ?_) hab hγ hclosed hinj hregion
  have hz_re : z.re ≠ 0 := hz.1.ne'
  have hz_im : z.im ≠ 0 := hz.2.1.ne'
  have hz_s : 1 - z.re - z.im ≠ 0 := by linarith [hz.2.2]
  have hev_eq : (fun w ↦ modifiedIvanovaDulacB w * modifiedIvanovaPlanarX w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ -(1 - w.re - w.im)⁻¹ + (w.im)⁻¹ + w.re := by
    filter_upwards [isOpen_modifiedIvanovaSimplex2D.mem_nhds hz] with w hw
    dsimp [modifiedIvanovaDulacB, modifiedIvanovaPlanarX]
    field_simp [hw.1.ne', hw.2.1.ne', show 1 - w.re - w.im ≠ 0 by linarith [hw.2.2]]
  have hev_eqY : (fun w ↦ modifiedIvanovaDulacB w * modifiedIvanovaPlanarY w) =ᶠ[𝓝 z]
      fun w : ℂ ↦ (1 - w.re - w.im)⁻¹ - (w.re)⁻¹ := by
    filter_upwards [isOpen_modifiedIvanovaSimplex2D.mem_nhds hz] with w hw
    dsimp [modifiedIvanovaDulacB, modifiedIvanovaPlanarY]
    field_simp [hw.1.ne', hw.2.1.ne', show 1 - w.re - w.im ≠ 0 by linarith [hw.2.2]]
  have hd_re : HasFDerivAt (fun w : ℂ ↦ w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have hd_im : HasFDerivAt (fun w : ℂ ↦ w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have hd_s : HasFDerivAt (fun w : ℂ ↦ 1 - w.re - w.im) (-Complex.reCLM - Complex.imCLM) z := by
    convert ((hasFDerivAt_const (1 : ℝ) z).sub hd_re).sub hd_im using 1
    ext u; simp [sub_eq_add_neg]
  have hd_sinv := (hasDerivAt_inv hz_s).comp_hasFDerivAt z hd_s
  have hd_iminv := (hasDerivAt_inv hz_im).comp_hasFDerivAt z hd_im
  have hd_reinv := (hasDerivAt_inv hz_re).comp_hasFDerivAt z hd_re
  have hd_BX := (hd_sinv.neg.add hd_iminv |>.add hd_re).congr_of_eventuallyEq hev_eq
  have hd_BY := (hd_sinv.sub hd_reinv).congr_of_eventuallyEq hev_eqY
  rw [hd_BX.fderiv, hd_BY.fderiv]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  ring_nf
  exact zero_lt_one

/-- **Unstable spiral linearization at the unique interior equilibrium**: at `w* = (x*, 1 - 2x*)`
(`0.31 < x* < 0.33`, `2(x*)³ - (x*)² - 3x* + 1 = 0`), the planar Jacobian `(a, b; c, d)` of
`(modifiedIvanovaPlanarX, modifiedIvanovaPlanarY)` at `w*` has strictly positive trace
`a + d = (x*)² (1 - 2x*) > 0` and strictly negative discriminant `(a + d)² - 4(a d - b c) < 0`,
yielding a complex-conjugate pair of characteristic roots with strictly positive real part
`(x*)² (1 - 2x*) / 2 > 0` and positive imaginary part. -/
theorem modifiedIvanova_interior_unstable_spiral
    {x_star : ℝ} (hx_lo : 0.31 < x_star) (hx_hi : x_star < 0.33)
    (hpoly : 2 * x_star ^ 3 - x_star ^ 2 - 3 * x_star + 1 = 0) :
    let y_star : ℝ := 1 - 2 * x_star
    let w_star : ℂ := ⟨x_star, y_star⟩
    let a : ℝ := 1 - 2 * x_star - 2 * y_star + 2 * x_star * y_star -
      3 * x_star ^ 2 * y_star - 2 * x_star * y_star ^ 2
    let b : ℝ := -2 * x_star + x_star ^ 2 - x_star ^ 3 - 2 * x_star ^ 2 * y_star
    let c : ℝ := 2 * y_star
    let d : ℝ := 2 * x_star + 2 * y_star - 1
    fderiv ℝ modifiedIvanovaPlanarX w_star 1 = a ∧
    fderiv ℝ modifiedIvanovaPlanarX w_star Complex.I = b ∧
    fderiv ℝ modifiedIvanovaPlanarY w_star 1 = c ∧
    fderiv ℝ modifiedIvanovaPlanarY w_star Complex.I = d ∧
    a + d = x_star ^ 2 * (1 - 2 * x_star) ∧
    0 < a + d ∧
    (a + d) ^ 2 - 4 * (a * d - b * c) < 0 ∧
    ∃ μ : ℂ, μ.re = (x_star ^ 2 * (1 - 2 * x_star)) / 2 ∧
      0 < μ.re ∧ 0 < μ.im ∧
      ODE.IsPlanarCharRoot a b c d μ ∧
      ODE.IsPlanarCharRoot a b c d (starRingEnd ℂ μ) := by
  dsimp only
  set y_star : ℝ := 1 - 2 * x_star
  set w_star : ℂ := ⟨x_star, y_star⟩
  set a : ℝ := 1 - 2 * x_star - 2 * y_star + 2 * x_star * y_star -
    3 * x_star ^ 2 * y_star - 2 * x_star * y_star ^ 2
  set b : ℝ := -2 * x_star + x_star ^ 2 - x_star ^ 3 - 2 * x_star ^ 2 * y_star
  set c : ℝ := 2 * y_star
  set d : ℝ := 2 * x_star + 2 * y_star - 1
  have hd_re : HasFDerivAt (fun w : ℂ ↦ w.re) Complex.reCLM w_star := Complex.reCLM.hasFDerivAt
  have hd_im : HasFDerivAt (fun w : ℂ ↦ w.im) Complex.imCLM w_star := Complex.imCLM.hasFDerivAt
  have hd_s : HasFDerivAt (fun w : ℂ ↦ 1 - w.re - w.im)
      (-Complex.reCLM - Complex.imCLM) w_star := by
    convert ((hasFDerivAt_const (1 : ℝ) w_star).sub hd_re).sub hd_im using 1
    ext u; simp [sub_eq_add_neg]
  have hdX := ((hd_re.fun_neg.fun_mul hd_im).fun_add (hd_re.fun_mul hd_s)).fun_add
    (((hd_re.pow 2).fun_mul hd_im).fun_mul hd_s)
  have hdY := (hd_re.fun_mul hd_im).fun_sub (hd_im.fun_mul hd_s)
  have hfX1 : fderiv ℝ modifiedIvanovaPlanarX w_star 1 = a := by
    unfold modifiedIvanovaPlanarX
    rw [hdX.fderiv]
    simp only [add_apply, sub_apply, neg_apply, smul_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.one_re, Complex.one_im, smul_eq_mul]
    dsimp [w_star, a]; ring
  have hfXI : fderiv ℝ modifiedIvanovaPlanarX w_star Complex.I = b := by
    unfold modifiedIvanovaPlanarX
    rw [hdX.fderiv]
    simp only [add_apply, sub_apply, neg_apply, smul_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.I_re, Complex.I_im, smul_eq_mul]
    dsimp [w_star, b]; ring
  have hfY1 : fderiv ℝ modifiedIvanovaPlanarY w_star 1 = c := by
    unfold modifiedIvanovaPlanarY
    rw [hdY.fderiv]
    simp only [add_apply, sub_apply, neg_apply, smul_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.one_re, Complex.one_im, smul_eq_mul]
    dsimp [w_star, c]; ring
  have hfYI : fderiv ℝ modifiedIvanovaPlanarY w_star Complex.I = d := by
    unfold modifiedIvanovaPlanarY
    rw [hdY.fderiv]
    simp only [add_apply, sub_apply, neg_apply, smul_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.I_re, Complex.I_im, smul_eq_mul]
    dsimp [w_star, d]; ring
  have hy_pos : 0 < y_star := by dsimp [y_star]; linarith
  have htr_eq : a + d = x_star ^ 2 * (1 - 2 * x_star) := by
    dsimp [a, d, y_star]; ring
  have htr_pos : 0 < a + d := by
    rw [htr_eq]
    exact mul_pos (by positivity) hy_pos
  have hdet_eq : a * d - b * c = (1 - 2 * x_star) * (3 - 6 * x_star - x_star ^ 2) := by
    have h1 : a * d - b * c - (1 - 2 * x_star) * (3 - 6 * x_star - x_star ^ 2) =
        -4 * (1 - 2 * x_star) * (2 * x_star ^ 3 - x_star ^ 2 - 3 * x_star + 1) := by
      dsimp [a, b, c, d, y_star]; ring
    linear_combination h1 + (-4 * (1 - 2 * x_star)) * hpoly
  have hdisc_neg : (a + d) ^ 2 - 4 * (a * d - b * c) < 0 := by
    rw [htr_eq, hdet_eq]
    have hfactor : (x_star ^ 2 * (1 - 2 * x_star)) ^ 2 -
        4 * ((1 - 2 * x_star) * (3 - 6 * x_star - x_star ^ 2)) =
        (1 - 2 * x_star) * ((1 - 2 * x_star) * x_star ^ 4 + 4 * x_star ^ 2 + 24 * x_star - 12) := by
      ring
    rw [hfactor]
    have hx4_lt : x_star ^ 4 < (0.33 : ℝ) ^ 4 := by nlinarith
    have hx2_lt : x_star ^ 2 < (0.33 : ℝ) ^ 2 := by nlinarith
    have hinner_neg : (1 - 2 * x_star) * x_star ^ 4 + 4 * x_star ^ 2 + 24 * x_star - 12 < 0 := by
      nlinarith
    exact mul_neg_of_pos_of_neg hy_pos hinner_neg
  obtain ⟨μ, hre, hre_pos, him_pos, hroot1, hroot2⟩ :=
    ODE.exists_complex_pos_re_roots_of_trace_pos_disc_neg htr_pos hdisc_neg
  rw [htr_eq] at hre
  exact ⟨hfX1, hfXI, hfY1, hfYI, htr_eq, htr_pos, hdisc_neg,
    μ, hre, hre_pos, him_pos, hroot1, hroot2⟩

end PlanarQualitativeAnalysis

/-! ### 4. Boundary Omega-Limit Consequences and Non-Strictness of Lyapunov Functions -/

section BoundaryOmegaConsequences

/-- **Unconditional boundary omega-limit set for Example 3.9**: for any global forward trajectory
`x(t)` of `modifiedIvanovaNetwork` with unit rate constants starting at `x₀ = (0.4, 0.3, 0.3)`,
`ω(x₀) = ∂𝒮_{x₀} = cl(𝒮_{x₀}) \ 𝒮_{x₀}`. -/
theorem modifiedIvanova_omegaLimitSet_eq
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsGlobalForwardTrajectory
      (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1))
      modifiedIvanovaX₀ x) :
    omegaLimitSet x =
      closure (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀) \
      ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀ := by
  rw [modifiedIvanova_closure_stoichiometricCompatibilityClass,
    modifiedIvanova_stoichiometricCompatibilityClass]
  exact modifiedIvanova_omegaLimitSet_eq_aux modifiedIvanova_massActionDrift_apply rfl hx

/-- Boundary omega-limit consequences for `modifiedIvanovaNetwork`: for any global forward
trajectory `x(t)` starting at `x₀ = (0.4, 0.3, 0.3)` with unit rate constants, since
`ω(x₀) = ∂𝒮_{x₀} = cl(𝒮_{x₀}) \ 𝒮_{x₀}` (`modifiedIvanova_omegaLimitSet_eq`):
1. Every species `i ∈ {0, 1, 2}` exhibits weak extinction (`liminf_{t → ∞} x_i(t) = 0`,
   `∀ ε > 0, ∃ᶠ t in atTop, x t i < ε`, and `modifiedIvanovaNetwork.ExhibitsWeakExtinctionIn`),
   while no species exhibits strong extinction (`¬ Tendsto (fun t ↦ x t i) atTop (𝓝 0)`).
2. Any `C¹` Lyapunov function `V` on `cl(𝒮_{x₀})` satisfies `V̇(z) = 0` for all `z ∈ ∂𝒮_{x₀}`
   and therefore cannot be a strict Lyapunov function on `cl(𝒮_{x₀})`. -/
theorem modifiedIvanova_boundary_omega_consequences
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsGlobalForwardTrajectory
      (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1))
      modifiedIvanovaX₀ x) :
    (∀ i : Fin 3,
      Filter.liminf (fun t ↦ x t i) atTop = 0 ∧ ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε) ∧
    (∀ i : Fin 3, modifiedIvanovaNetwork.ExhibitsWeakExtinctionIn (fun _ ↦ 1) i) ∧
    (∀ i : Fin 3, ¬ Tendsto (fun t ↦ x t i) atTop (𝓝 0)) ∧
    (∀ V : (Fin 3 → ℝ) → ℝ,
      IsLyapunovFunctionOn
        (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1))
        (closure (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
          modifiedIvanovaX₀)) V →
      (∀ z ∈ closure (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
          modifiedIvanovaX₀) \
        ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
          modifiedIvanovaX₀,
        lieDeriv (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1)) V z = 0) ∧
      ¬ IsStrictLyapunovFunctionOn
        (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1))
        (closure (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
          modifiedIvanovaX₀)) V) := by
  have homega_eq := modifiedIvanova_omegaLimitSet_eq hx
  let D : Set (Fin 3 → ℝ) :=
    closure (ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
      modifiedIvanovaX₀)
  let S : Set (Fin 3 → ℝ) :=
    ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
      modifiedIvanovaX₀
  have hD_comp : IsCompact D := modifiedIvanova_closure_isCompact
  have hx₀_S : modifiedIvanovaX₀ ∈ S := by
    rw [show S = ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
      modifiedIvanovaX₀ from rfl, modifiedIvanova_stoichiometricCompatibilityClass]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [modifiedIvanovaX₀] <;> norm_num
    · simp [modifiedIvanovaX₀]; norm_num
  have hx₀_pos : ∀ j : Fin 3, 0 < modifiedIvanovaX₀ j := by
    rw [show S = ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
      modifiedIvanovaX₀ from rfl, modifiedIvanova_stoichiometricCompatibilityClass] at hx₀_S
    exact hx₀_S.1
  have hx_S : ∀ t ≥ 0, x t ∈ S :=
    (isForwardInvariant_iff_forall_trajectory.mp
      (ReactionNetwork.stoichiometricCompatibilityClass_forwardInvariant
        modifiedIvanovaNetwork modifiedIvanova_hasNatComplexes (fun _ ↦ zero_le_one)
        modifiedIvanovaX₀))
      x hx.2 (hx.1.symm ▸ hx₀_S)
  have hx_pos : ∀ t ≥ 0, ∀ j : Fin 3, 0 < x t j := fun t ht ↦ by
    have hmem := hx_S t ht
    rw [show S = ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
      modifiedIvanovaX₀ from rfl, modifiedIvanova_stoichiometricCompatibilityClass] at hmem
    exact hmem.1
  have hx_nonneg : ∀ t ≥ 0, ∀ j, 0 ≤ x t j := fun t ht j ↦ (hx_pos t ht j).le
  have hD_inv : IsForwardInvariant
      (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1)) D :=
    ReactionNetwork.closure_stoichiometricCompatibilityClass_forwardInvariant
      modifiedIvanovaNetwork modifiedIvanova_hasNatComplexes (fun _ ↦ zero_le_one)
      modifiedIvanovaX₀
  have hbdd_traj : Bornology.IsBounded (x '' Ici 0) :=
    hD_comp.isBounded.subset (by
      rintro _ ⟨t, ht, rfl⟩
      exact subset_closure (hx_S t ht))
  have hv0_mem : (![0, 1, 0] : Fin 3 → ℝ) ∈ D \ S := by
    refine ⟨?_, ?_⟩
    · rw [show D = closure S from rfl, modifiedIvanova_closure_stoichiometricCompatibilityClass]
      exact ⟨fun i ↦ by fin_cases i <;> simp, by simp⟩
    · rw [show S = ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀ from rfl, modifiedIvanova_stoichiometricCompatibilityClass]
      rintro ⟨hpos, _⟩
      have := hpos 0
      simp at this
  have hv1_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ D \ S := by
    refine ⟨?_, ?_⟩
    · rw [show D = closure S from rfl, modifiedIvanova_closure_stoichiometricCompatibilityClass]
      exact ⟨fun i ↦ by fin_cases i <;> simp, by simp⟩
    · rw [show S = ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀ from rfl, modifiedIvanova_stoichiometricCompatibilityClass]
      rintro ⟨hpos, _⟩
      have := hpos 1
      simp at this
  have hv2_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈ D \ S := by
    refine ⟨?_, ?_⟩
    · rw [show D = closure S from rfl, modifiedIvanova_closure_stoichiometricCompatibilityClass]
      exact ⟨fun i ↦ by fin_cases i <;> simp, by simp⟩
    · rw [show S = ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
        modifiedIvanovaX₀ from rfl, modifiedIvanova_stoichiometricCompatibilityClass]
      rintro ⟨hpos, _⟩
      have := hpos 0
      simp at this
  have hweak : ∀ i : Fin 3,
      Filter.liminf (fun t ↦ x t i) atTop = 0 ∧ ∀ ε > 0, ∃ᶠ t in atTop, x t i < ε := by
    intro i
    have hlim : Filter.liminf (fun t ↦ x t i) atTop = 0 := by
      rw [liminf_coord_eq_zero_iff_exists_omegaLimitSet_coord_eq_zero hx_nonneg hbdd_traj i]
      fin_cases i
      · exact ⟨![0, 1, 0], homega_eq.symm ▸ hv0_mem, by simp⟩
      · exact ⟨![1, 0, 0], homega_eq.symm ▸ hv1_mem, by simp⟩
      · exact ⟨![1, 0, 0], homega_eq.symm ▸ hv1_mem, by simp⟩
    exact ⟨hlim, liminf_coord_eq_zero_frequently_lt hx_nonneg hbdd_traj hlim⟩
  refine ⟨hweak, ?_, ?_, ?_⟩
  · intro i
    rw [ReactionNetwork.exhibitsWeakExtinctionIn_iff]
    exact ⟨modifiedIvanovaX₀, hx₀_pos, x, hx, hx_pos, (hweak i).1, (hweak i).2⟩
  · intro i hlim
    have hcontra : ∀ (v : Fin 3 → ℝ), v ∈ D \ S → v i = 1 → False := by
      intro v hv hvi
      have hv_omega : v ∈ omegaLimitSet x := homega_eq.symm ▸ hv
      rw [mem_omegaLimitSet_iff_exists_seq] at hv_omega
      obtain ⟨_, s, hs_lim, hs_conv⟩ := hv_omega
      have hs_eq := tendsto_nhds_unique
        ((continuous_apply i).continuousAt.tendsto.comp hs_conv) (hlim.comp hs_lim)
      linarith
    fin_cases i
    · exact hcontra ![1, 0, 0] hv1_mem rfl
    · exact hcontra ![0, 1, 0] hv0_mem rfl
    · exact hcontra ![0, 0, 1] hv2_mem rfl
  · intro V hV
    have hf_cont : ContinuousOn
        (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1)) D :=
      (ReactionNetwork.continuous_massActionDrift_of_hasNatComplexes
        modifiedIvanovaNetwork modifiedIvanova_hasNatComplexes _).continuousOn
    have homega_lasalle : omegaLimitSet x ⊆
        largestInvariantSubset (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1))
          {z ∈ D | lieDeriv (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1))
            V z = 0} := by
      rw [omegaLimitSet_eq_ODE_omegaLimitSet_of_nonneg hx_nonneg]
      exact ODE.lasalle_invariance_principle hD_comp hD_inv hf_cont
        hV.1 hV.2.2 (subset_closure hx₀_S) hx
    have hlie_bdry : ∀ z ∈ D \ S,
        lieDeriv (ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1)) V z = 0 := by
      intro z hz
      have hz_omega : z ∈ omegaLimitSet x := homega_eq.symm ▸ hz
      exact (largestInvariantSubset_subset _ _ (homega_lasalle hz_omega)).2
    refine ⟨hlie_bdry, fun hV_strict ↦ ?_⟩
    let p_non_eq : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    have hp_bdry : p_non_eq ∈ D \ S := by
      refine ⟨?_, ?_⟩
      · rw [show D = closure S from rfl, modifiedIvanova_closure_stoichiometricCompatibilityClass]
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [p_non_eq]
        · simp [p_non_eq]; norm_num
      · rw [show S = ReactionNetwork.stoichiometricCompatibilityClass modifiedIvanovaNetwork
          modifiedIvanovaX₀ from rfl, modifiedIvanova_stoichiometricCompatibilityClass]
        rintro ⟨hpos, _⟩
        have := hpos 2
        simp [p_non_eq] at this
    have hf_zero :
        ReactionNetwork.massActionDrift modifiedIvanovaNetwork (fun _ ↦ 1) p_non_eq = 0 :=
      (hV_strict.2 p_non_eq hp_bdry.1).mp (hlie_bdry p_non_eq hp_bdry)
    rw [modifiedIvanova_massActionDrift_apply] at hf_zero
    have h0 := congrFun hf_zero 0
    simp [p_non_eq] at h0

end BoundaryOmegaConsequences

end Papers.arxiv_2601_08801
