module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2607_08986.NewtonEvolution

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Global Cauchy–Lipschitz Well-Posedness of the $N$-Particle Newton ODE System

This module establishes global-in-time Cauchy–Lipschitz existence, uniqueness, Hamiltonian
conservation, and weak Vlasov evolution for the $N$-particle mean-field Newton ODE system
from Joseph K. Miller, *A Formalization of the Mean-Field Derivation of the Vlasov Equation*
(`arXiv:2607.08986v2`), using the global Picard–Lindelöf flow `ODE.nonautFlowGlobal`.

## Main declarations

* `Papers.arxiv_2607_08986.NewtonPhaseSpace` and
  `Papers.arxiv_2607_08986.newtonVectorField`: the $N$-particle phase space
  $(\mathbb{R}^d)^N \times (\mathbb{R}^d)^N$ and the autonomous Newton vector field
  $(x, v) \mapsto (v, (-N^{-1} \sum_{j \neq i} \nabla W(x_i - x_j))_i)$.
* `Papers.arxiv_2607_08986.lipschitzWith_newtonVectorField`: global Lipschitz bound
  $\max(1, 2L)$ for `newtonVectorField` when $\nabla W$ is $L$-Lipschitz.
* `Papers.arxiv_2607_08986.newtonFlow`, `Papers.arxiv_2607_08986.newtonX`, and
  `Papers.arxiv_2607_08986.newtonV`: global-in-time solution trajectories of the $N$-particle
  Newton system constructed via `ODE.nonautFlowGlobal`.
* `Papers.arxiv_2607_08986.isNewtonSolution_newtonFlow`,
  `Papers.arxiv_2607_08986.isNewtonSolution_newtonFlow_of_assW`,
  `Papers.arxiv_2607_08986.eq_newtonFlow_of_isNewtonSolution`,
  `Papers.arxiv_2607_08986.existsUnique_isNewtonSolution`, and
  `Papers.arxiv_2607_08986.newtonSystem_wellPosedness`: global existence and uniqueness of
  solutions to the $N$-particle Newton ODE system for any initial positions and velocities
  $(x_0, v_0)$ under `LipschitzWith L gradW` and `[AssW W]`.
* `Papers.arxiv_2607_08986.newtonEmpiricalMeasureCurve`,
  `Papers.arxiv_2607_08986.hasDerivAt_newtonHamiltonian_newtonFlow`, and
  `Papers.arxiv_2607_08986.newtonEmpiricalMeasureCurve_solvesVlasov`: conservation of the
  mean-field Hamiltonian and exact weak Vlasov evolution along the constructed Newton flow.

## Source correspondence

* Section 1.3, equation (1) (`\label{eqn:Newton-Intro}`) and Section 3.1
  (`\label{ssec:newton-to-weak}`), lines 754–778 -> `NewtonPhaseSpace`, `newtonVectorField`,
  `lipschitzWith_newtonVectorField`, `newtonFlow`, `newtonX`, `newtonV`,
  `isNewtonSolution_newtonFlow`, `isNewtonSolution_newtonFlow_of_assW`,
  `eq_newtonFlow_of_isNewtonSolution`, `eq_newtonX_of_isNewtonSolution`,
  `eq_newtonV_of_isNewtonSolution`, `existsUnique_isNewtonSolution`,
  `newtonSystem_wellPosedness`, `newtonEmpiricalMeasureCurve`,
  `hasDerivAt_newtonHamiltonian_newtonFlow`, `newtonEmpiricalMeasureCurve_solvesVlasov`
-/

public section

noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_08986

/-! ### Phase Space and Newton Vector Field -/

/-- Phase space $(\mathbb{R}^d)^N \times (\mathbb{R}^d)^N$ for the $N$-particle Newton system. -/
abbrev NewtonPhaseSpace (d N : ℕ) : Type :=
  (Fin N → PhysSpace d) × (Fin N → PhysSpace d)

/-- Autonomous phase-space vector field governing the mean-field $N$-particle Newton equations:
$$(x, v) \mapsto \bigl(v, \, (-N^{-1} \textstyle\sum_{j \neq i} \nabla W(x_i - x_j))_i\bigr).$$ -/
def newtonVectorField {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (z : NewtonPhaseSpace d N) : NewtonPhaseSpace d N :=
  (z.2, fun i ↦ -(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (z.1 i - z.1 j))

/-- Unfolding lemma for `newtonVectorField`. -/
theorem newtonVectorField_def {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (z : NewtonPhaseSpace d N) :
    newtonVectorField N gradW z =
      (z.2, fun i ↦ -(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (z.1 i - z.1 j)) := by
  rfl

/-- First (position-derivative) component of `newtonVectorField`. -/
@[simp]
theorem newtonVectorField_fst {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (z : NewtonPhaseSpace d N) :
    (newtonVectorField N gradW z).1 = z.2 := by
  rfl

/-- Second (velocity-derivative) component of `newtonVectorField`. -/
@[simp]
theorem newtonVectorField_snd {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (z : NewtonPhaseSpace d N) :
    (newtonVectorField N gradW z).2 =
      fun i ↦ -(N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, gradW (z.1 i - z.1 j) := by
  rfl

/-- Global Lipschitz bound $\max(1, 2L)$ for `newtonVectorField` whenever `gradW` is
$L$-Lipschitz. -/
theorem lipschitzWith_newtonVectorField {d : ℕ} (N : ℕ) {gradW : PhysSpace d → PhysSpace d}
    {L : NNReal} (hL : LipschitzWith L gradW) :
    LipschitzWith (max 1 (2 * L)) (newtonVectorField N gradW) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [newtonVectorField_fst, newtonVectorField_fst]
    calc dist z₁.2 z₂.2
        ≤ dist z₁ z₂ := le_max_right _ _
      _ = (1 : ℝ) * dist z₁ z₂ := (one_mul _).symm
      _ ≤ ↑(max 1 (2 * L)) * dist z₁ z₂ := by
          gcongr
          exact_mod_cast le_max_left (1 : NNReal) (2 * L)
  · rw [dist_pi_le_iff (by positivity)]
    intro i
    have hN : 0 < N := i.pos
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rw [newtonVectorField_snd, newtonVectorField_snd, dist_eq_norm, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
    have hterm : ∀ j ∈ Finset.univ.erase i,
        ‖gradW (z₁.1 i - z₁.1 j) - gradW (z₂.1 i - z₂.1 j)‖ ≤
          (2 * (L : ℝ)) * dist z₁ z₂ := by
      intro j _
      have hlip : ‖gradW (z₁.1 i - z₁.1 j) - gradW (z₂.1 i - z₂.1 j)‖ ≤
          (L : ℝ) * ‖(z₁.1 i - z₁.1 j) - (z₂.1 i - z₂.1 j)‖ := by
        simpa only [dist_eq_norm] using hL.dist_le_mul (z₁.1 i - z₁.1 j) (z₂.1 i - z₂.1 j)
      have htri : ‖(z₁.1 i - z₁.1 j) - (z₂.1 i - z₂.1 j)‖ ≤ 2 * dist z₁ z₂ := by
        have hdecomp : (z₁.1 i - z₁.1 j) - (z₂.1 i - z₂.1 j) =
            (z₁.1 i - z₂.1 i) - (z₁.1 j - z₂.1 j) := by
          abel
        have hi : ‖z₁.1 i - z₂.1 i‖ ≤ dist z₁ z₂ := by
          rw [← dist_eq_norm]
          exact (dist_le_pi_dist z₁.1 z₂.1 i).trans (le_max_left _ _)
        have hj : ‖z₁.1 j - z₂.1 j‖ ≤ dist z₁ z₂ := by
          rw [← dist_eq_norm]
          exact (dist_le_pi_dist z₁.1 z₂.1 j).trans (le_max_left _ _)
        rw [hdecomp]
        calc ‖(z₁.1 i - z₂.1 i) - (z₁.1 j - z₂.1 j)‖
            ≤ ‖z₁.1 i - z₂.1 i‖ + ‖z₁.1 j - z₂.1 j‖ := norm_sub_le _ _
          _ ≤ dist z₁ z₂ + dist z₁ z₂ := add_le_add hi hj
          _ = 2 * dist z₁ z₂ := by ring
      calc ‖gradW (z₁.1 i - z₁.1 j) - gradW (z₂.1 i - z₂.1 j)‖
          ≤ (L : ℝ) * ‖(z₁.1 i - z₁.1 j) - (z₂.1 i - z₂.1 j)‖ := hlip
        _ ≤ (L : ℝ) * (2 * dist z₁ z₂) := by gcongr
        _ = (2 * (L : ℝ)) * dist z₁ z₂ := by ring
    have hsum : ‖∑ j ∈ Finset.univ.erase i, (gradW (z₁.1 i - z₁.1 j) - gradW (z₂.1 i - z₂.1 j))‖ ≤
        (N : ℝ) * ((2 * (L : ℝ)) * dist z₁ z₂) := by
      calc ‖∑ j ∈ Finset.univ.erase i, (gradW (z₁.1 i - z₁.1 j) - gradW (z₂.1 i - z₂.1 j))‖
          ≤ ∑ j ∈ Finset.univ.erase i,
              ‖gradW (z₁.1 i - z₁.1 j) - gradW (z₂.1 i - z₂.1 j)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, (2 * (L : ℝ)) * dist z₁ z₂ :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase i).card : ℝ) * ((2 * (L : ℝ)) * dist z₁ z₂) := by
            simp [nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((2 * (L : ℝ)) * dist z₁ z₂) := by
            gcongr
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq
              (by simp)
    calc (N : ℝ)⁻¹ *
          ‖∑ j ∈ Finset.univ.erase i, (gradW (z₁.1 i - z₁.1 j) - gradW (z₂.1 i - z₂.1 j))‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((2 * (L : ℝ)) * dist z₁ z₂)) := by gcongr
      _ = (2 * (L : ℝ)) * dist z₁ z₂ := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
      _ ≤ ↑(max 1 (2 * L)) * dist z₁ z₂ := by
          gcongr
          exact_mod_cast le_max_right (1 : NNReal) (2 * L)

/-! ### Global Newton Flow Construction and Unfolding API -/

/-- Global-in-time trajectory $t \mapsto (X(t), V(t))$ of the $N$-particle Newton system starting
from initial positions $x_0$ and velocities $v_0$ at $t = 0$. -/
def newtonFlow {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) : NewtonPhaseSpace d N :=
  ODE.nonautFlowGlobal (fun _ ↦ newtonVectorField N gradW) 0 (x₀, v₀) t

/-- Unfolding lemma for `newtonFlow`. -/
theorem newtonFlow_def {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) :
    newtonFlow N gradW x₀ v₀ t =
      ODE.nonautFlowGlobal (fun _ ↦ newtonVectorField N gradW) 0 (x₀, v₀) t := by
  rfl

/-- Position trajectory $t \mapsto X(t) \in (\mathbb{R}^d)^N$ of `newtonFlow`. -/
def newtonX {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) : Fin N → PhysSpace d :=
  (newtonFlow N gradW x₀ v₀ t).1

/-- Unfolding lemma for `newtonX`. -/
theorem newtonX_def {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) :
    newtonX N gradW x₀ v₀ t = (newtonFlow N gradW x₀ v₀ t).1 := by
  rfl

/-- Velocity trajectory $t \mapsto V(t) \in (\mathbb{R}^d)^N$ of `newtonFlow`. -/
def newtonV {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) : Fin N → PhysSpace d :=
  (newtonFlow N gradW x₀ v₀ t).2

/-- Unfolding lemma for `newtonV`. -/
theorem newtonV_def {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) :
    newtonV N gradW x₀ v₀ t = (newtonFlow N gradW x₀ v₀ t).2 := by
  rfl

/-- Initial condition for `newtonFlow` at $t = 0$. -/
@[simp]
theorem newtonFlow_zero {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) :
    newtonFlow N gradW x₀ v₀ 0 = (x₀, v₀) :=
  ODE.nonautFlowGlobal_init (fun _ ↦ newtonVectorField N gradW) 0 (x₀, v₀)

/-- Initial condition for `newtonX` at $t = 0$. -/
@[simp]
theorem newtonX_zero {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) :
    newtonX N gradW x₀ v₀ 0 = x₀ := by
  simp [newtonX_def]

/-- Initial condition for `newtonV` at $t = 0$. -/
@[simp]
theorem newtonV_zero {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) :
    newtonV N gradW x₀ v₀ 0 = v₀ := by
  simp [newtonV_def]

/-- Product decomposition of `newtonFlow` into `(newtonX, newtonV)`. -/
theorem newtonFlow_eq_prod {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) :
    newtonFlow N gradW x₀ v₀ t = (newtonX N gradW x₀ v₀ t, newtonV N gradW x₀ v₀ t) :=
  Prod.ext rfl rfl

/-! ### Global Existence and Uniqueness (Cauchy–Lipschitz) -/

/-- Joint continuity on $\mathbb{R} \times \mathrm{NewtonPhaseSpace}\ d\ N$ of the autonomous Newton
vector field. -/
private theorem continuous_uncurry_newtonVectorField {d : ℕ} (N : ℕ)
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW) :
    Continuous (uncurry fun _ : ℝ ↦ newtonVectorField N gradW) :=
  (lipschitzWith_newtonVectorField N hL).continuous.comp continuous_snd

/-- Global norm-Lipschitz estimate on `NewtonPhaseSpace d N` for `newtonVectorField`. -/
private theorem norm_newtonVectorField_sub_le {d : ℕ} (N : ℕ)
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    (z₁ z₂ : NewtonPhaseSpace d N) :
    ‖newtonVectorField N gradW z₁ - newtonVectorField N gradW z₂‖ ≤
      ↑(max 1 (2 * L)) * ‖z₁ - z₂‖ := by
  simpa only [dist_eq_norm] using (lipschitzWith_newtonVectorField N hL).dist_le_mul z₁ z₂

/-- The global flow `(newtonX, newtonV)` solves the $N$-particle Newton ODE system on $\mathbb{R}$
whenever `gradW` is globally Lipschitz. -/
theorem isNewtonSolution_newtonFlow {d : ℕ} (N : ℕ) {gradW : PhysSpace d → PhysSpace d}
    {L : NNReal} (hL : LipschitzWith L gradW) (x₀ v₀ : Fin N → PhysSpace d) :
    IsNewtonSolution N gradW (newtonX N gradW x₀ v₀) (newtonV N gradW x₀ v₀) := by
  have hF_cont := continuous_uncurry_newtonVectorField N hL
  have hF_lip : ∀ _τ : ℝ, ∀ z₁ z₂ : NewtonPhaseSpace d N,
      ‖newtonVectorField N gradW z₁ - newtonVectorField N gradW z₂‖ ≤
        ↑(max 1 (2 * L)) * ‖z₁ - z₂‖ :=
    fun _ ↦ norm_newtonVectorField_sub_le N hL
  rw [isNewtonSolution_def]
  refine ⟨fun t i ↦ ?_, fun t i ↦ ?_⟩
  · have hd := ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 (x₀, v₀) t
    let projX : NewtonPhaseSpace d N →L[ℝ] PhysSpace d :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin N → PhysSpace d) (Fin N → PhysSpace d))
    exact projX.hasFDerivAt.comp_hasDerivAt t hd
  · have hd := ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip 0 (x₀, v₀) t
    let projV : NewtonPhaseSpace d N →L[ℝ] PhysSpace d :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin N → PhysSpace d) (Fin N → PhysSpace d))
    exact projV.hasFDerivAt.comp_hasDerivAt t hd

/-- Under `[AssW W]`, the global flow `(newtonX, newtonV)` solves the $N$-particle Newton ODE
system on $\mathbb{R}$. -/
theorem isNewtonSolution_newtonFlow_of_assW {d : ℕ} (N : ℕ) (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (x₀ v₀ : Fin N → PhysSpace d) :
    IsNewtonSolution N gradW (newtonX N gradW x₀ v₀) (newtonV N gradW x₀ v₀) := by
  obtain ⟨L, hL⟩ := AssW.exists_lipschitzWith_gradient W
  have hgradL : LipschitzWith L gradW := (funext hgradW) ▸ hL
  exact isNewtonSolution_newtonFlow N hgradL x₀ v₀

/-- Grönwall uniqueness on $\mathbb{R}$: any solution `(X, V)` of the $N$-particle Newton ODE
system coincides with `newtonFlow` starting from `(X 0, V 0)`. -/
theorem eq_newtonFlow_of_isNewtonSolution {d : ℕ} {N : ℕ} {gradW : PhysSpace d → PhysSpace d}
    {L : NNReal} (hL : LipschitzWith L gradW) {X V : ℝ → Fin N → PhysSpace d}
    (hSol : IsNewtonSolution N gradW X V) (t : ℝ) :
    (X t, V t) = newtonFlow N gradW (X 0) (V 0) t := by
  have hF_cont := continuous_uncurry_newtonVectorField N hL
  have hF_lip : ∀ _τ : ℝ, ∀ z₁ z₂ : NewtonPhaseSpace d N,
      ‖newtonVectorField N gradW z₁ - newtonVectorField N gradW z₂‖ ≤
        ↑(max 1 (2 * L)) * ‖z₁ - z₂‖ :=
    fun _ ↦ norm_newtonVectorField_sub_le N hL
  obtain ⟨hSolX, hSolV⟩ := (isNewtonSolution_def N gradW X V).mp hSol
  have hγ_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ (X r, V r)) (newtonVectorField N gradW (X s, V s)) s := fun s ↦ by
    rw [newtonVectorField_def]
    exact (hasDerivAt_pi.2 (hSolX s)).prodMk (hasDerivAt_pi.2 (hSolV s))
  exact ODE.eq_nonautFlowGlobal_of_hasDerivAt hF_cont hF_lip (t₀ := 0) (x₀ := (X 0, V 0))
    rfl hγ_deriv t

/-- Position uniqueness on $\mathbb{R}$ for any solution of the $N$-particle Newton ODE system. -/
theorem eq_newtonX_of_isNewtonSolution {d : ℕ} {N : ℕ} {gradW : PhysSpace d → PhysSpace d}
    {L : NNReal} (hL : LipschitzWith L gradW) {X V : ℝ → Fin N → PhysSpace d}
    (hSol : IsNewtonSolution N gradW X V) (t : ℝ) :
    X t = newtonX N gradW (X 0) (V 0) t :=
  congrArg Prod.fst (eq_newtonFlow_of_isNewtonSolution hL hSol t)

/-- Velocity uniqueness on $\mathbb{R}$ for any solution of the $N$-particle Newton ODE system. -/
theorem eq_newtonV_of_isNewtonSolution {d : ℕ} {N : ℕ} {gradW : PhysSpace d → PhysSpace d}
    {L : NNReal} (hL : LipschitzWith L gradW) {X V : ℝ → Fin N → PhysSpace d}
    (hSol : IsNewtonSolution N gradW X V) (t : ℝ) :
    V t = newtonV N gradW (X 0) (V 0) t :=
  congrArg Prod.snd (eq_newtonFlow_of_isNewtonSolution hL hSol t)

/-- **Global Cauchy–Lipschitz well-posedness of the $N$-particle Newton ODE system** for any
globally Lipschitz force field `gradW`. -/
theorem existsUnique_isNewtonSolution {d : ℕ} (N : ℕ) {gradW : PhysSpace d → PhysSpace d}
    {L : NNReal} (hL : LipschitzWith L gradW) (x₀ v₀ : Fin N → PhysSpace d) :
    ∃! XV : (ℝ → Fin N → PhysSpace d) × (ℝ → Fin N → PhysSpace d),
      XV.1 0 = x₀ ∧ XV.2 0 = v₀ ∧ IsNewtonSolution N gradW XV.1 XV.2 := by
  refine ⟨(newtonX N gradW x₀ v₀, newtonV N gradW x₀ v₀),
    ⟨newtonX_zero N gradW x₀ v₀, newtonV_zero N gradW x₀ v₀,
      isNewtonSolution_newtonFlow N hL x₀ v₀⟩, ?_⟩
  rintro ⟨X, V⟩ ⟨hX0, hV0, hSol⟩
  ext t
  · rw [eq_newtonX_of_isNewtonSolution hL hSol t, hX0, hV0]
  · rw [eq_newtonV_of_isNewtonSolution hL hSol t, hX0, hV0]

/-- **Global well-posedness of the $N$-particle Newton ODE system under `[AssW W]`**: for every
initial configuration $(x_0, v_0) \in (\mathbb{R}^d)^N \times (\mathbb{R}^d)^N$, there exists a
unique global solution $(X, V)$ on $\mathbb{R}$ with $(X(0), V(0)) = (x_0, v_0)$. -/
theorem newtonSystem_wellPosedness {d : ℕ} (N : ℕ) (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (x₀ v₀ : Fin N → PhysSpace d) :
    ∃! XV : (ℝ → Fin N → PhysSpace d) × (ℝ → Fin N → PhysSpace d),
      XV.1 0 = x₀ ∧ XV.2 0 = v₀ ∧ IsNewtonSolution N gradW XV.1 XV.2 := by
  obtain ⟨L, hL⟩ := AssW.exists_lipschitzWith_gradient W
  have hgradL : LipschitzWith L gradW := (funext hgradW) ▸ hL
  exact existsUnique_isNewtonSolution N hgradL x₀ v₀

/-! ### Empirical Measure Curve and Conservation Laws along the Newton Flow -/

/-- The $N$-particle empirical measure curve $t \mapsto \mu^N_t$ along the constructed Newton
flow starting from $(x_0, v_0)$. -/
def newtonEmpiricalMeasureCurve {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) : Measure (PhaseSpace d) :=
  empiricalMeasureCurve N (newtonX N gradW x₀ v₀) (newtonV N gradW x₀ v₀) t

/-- Unfolding lemma for `newtonEmpiricalMeasureCurve`. -/
theorem newtonEmpiricalMeasureCurve_def {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) :
    newtonEmpiricalMeasureCurve N gradW x₀ v₀ t =
      empiricalMeasureCurve N (newtonX N gradW x₀ v₀) (newtonV N gradW x₀ v₀) t := by
  rfl

/-- Initial value of `newtonEmpiricalMeasureCurve` at $t = 0$. -/
@[simp]
theorem newtonEmpiricalMeasureCurve_zero {d : ℕ} (N : ℕ) (gradW : PhysSpace d → PhysSpace d)
    (x₀ v₀ : Fin N → PhysSpace d) :
    newtonEmpiricalMeasureCurve N gradW x₀ v₀ 0 = empiricalMeasure N x₀ v₀ := by
  simp [newtonEmpiricalMeasureCurve_def]

/-- Conservation of the mean-field $N$-particle Hamiltonian along the constructed Newton flow
under `[AssW W]`. -/
theorem hasDerivAt_newtonHamiltonian_newtonFlow {d : ℕ} (N : ℕ) (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (x₀ v₀ : Fin N → PhysSpace d) (t : ℝ) :
    HasDerivAt
      (fun s ↦ newtonHamiltonian N W (newtonX N gradW x₀ v₀ s) (newtonV N gradW x₀ v₀ s))
      0 t :=
  hasDerivAt_newtonHamiltonian_eq_zero W gradW hgradW
    (isNewtonSolution_newtonFlow_of_assW N W gradW hgradW x₀ v₀) t

/-- Under `[AssW W]`, the empirical measure curve along the constructed Newton flow is an exact
global weak solution of the Vlasov equation. -/
theorem newtonEmpiricalMeasureCurve_solvesVlasov {d : ℕ} (N : ℕ) (W : PhysSpace d → ℝ) [AssW W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (x₀ v₀ : Fin N → PhysSpace d) :
    IsVlasovSolution gradW (newtonEmpiricalMeasureCurve N gradW x₀ v₀) :=
  empiricalMeasureSolvesVlasov N W gradW hgradW
    (newtonX N gradW x₀ v₀) (newtonV N gradW x₀ v₀)
    (isNewtonSolution_newtonFlow_of_assW N W gradW hgradW x₀ v₀)

end Papers.arxiv_2607_08986

end
