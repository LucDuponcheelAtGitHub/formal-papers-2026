module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29029.Case5Stability
public import Papers.arxiv_2607_29029.Case6WeakSol
public import Papers.arxiv_2607_29029.Case7WeakSol
public import Papers.arxiv_2607_29029.ClassicalRarefactionInteractions
public import Papers.arxiv_2607_29029.ClassicalShockInteractions
public import Papers.arxiv_2607_29029.NumericalScheme

/-!
# Theorem 3.1: Global Weak Solutions and Radon-Measure Stability of Riemann Solutions

This module synthesizes the complete wave-interaction classification (Cases 1–7 and all
equality/vacuum boundaries) to prove the main theorem of the paper and
Remark 1 under standard Lean axioms:

1. **Exhaustive regime classification**: every triple `(vMinus, vMid, vPlus) ∈ [0, ∞)^3` falls
   into one of the five interaction regimes (Regimes A, B, C, D1, D2), and the two local Riemann
   problems at `x = -ε` and `x = ε` can never simultaneously generate initial delta-shock waves
   (`not_both_initial_deltaShock`).
2. **Global Cauchy and distributional weak solutions**: for every continuous
   damping rate `σ : ℝ → ℝ`, all physical states `(vMinus, wMinus), (vMid, wMid), (vPlus, wPlus)`
   in `[0, ∞) × ℝ`, and every perturbation scale `ε > 0`, the unified perturbed Riemann solution
   `(perturbedRiemannSolV, perturbedRiemannSolWMeasure)` satisfies both `IsCauchyWeakSolution`
   and `IsDistributionalWeakSolution` with initial data Eq. (2).
3. **Vanishing-perturbation stability**: as `ε → 0⁺`, `perturbedRiemannSolV`
   converges to `riemannSolV` in `L¹_loc([-R, R] × [0, T])`, and `(perturbedRiemannSolVMeasure,
   perturbedRiemannSolWMeasure)` converges to `(riemannSolVMeasure, riemannSolWMeasure)` in the
   locally finite signed Radon measure space `M_loc(ClosedUpperHalfPlane)`.
4. **Classical `L¹_loc` and finite-horizon `L¹(ℝ × [0, T])` convergence (Remark 1)**: whenever
   neither local Riemann problem generates a delta shock (`isClassicalWaveInteraction`, covering
   Cases 1–4 and all classical boundaries), the second component carries zero singular Dirac mass
   and `perturbedRiemannSolWReg` also converges to `riemannSolWReg` in `L¹_loc([-R, R] × [0, T])`
   (`tendsto_perturbedRiemannSol_L1_classical`) and in `L¹(ℝ × [0, T])` for every `T ≥ 0`
   (`tendsto_perturbedRiemannSol_L1_slab_classical`), whereas global spacetime `L¹(ℝ × [0, ∞))`
   fails when `h(t)` does not vanish (`not_integrableOn_global_spacetime_L1_zero_sigma`).
5. **Intended-domain joint non-vacuity**: `exists_nondegenerate_perturbedRiemann_witness`
   instantiates all hypotheses jointly on the bounded-growth chromatography rate `numericalSigma`
   for both classical and delta-shock benchmark initial data.

## Main declarations

* `Papers.arxiv_2607_29029.isClassicalWaveInteraction`,
  `Papers.arxiv_2607_29029.perturbed_riemann_regime_cases`: exhaustive classification of
  `[0, ∞)^3` into classical and delta-shock interaction regimes.
* `Papers.arxiv_2607_29029.perturbedRiemannSolV`,
  `Papers.arxiv_2607_29029.perturbedRiemannSolWReg`,
  `Papers.arxiv_2607_29029.perturbedRiemannSolVMeasure`,
  `Papers.arxiv_2607_29029.perturbedRiemannSolWMeasure`: unified global perturbed Riemann
  solution across all `0 ≤ vMinus, 0 ≤ vMid, 0 ≤ vPlus`.
* `Papers.arxiv_2607_29029.isCauchyWeakSolution_perturbedRiemannSol`,
  `Papers.arxiv_2607_29029.isDistributionalWeakSolution_perturbedRiemannSol`,
  `Papers.arxiv_2607_29029.tendsto_perturbedRiemannSol_as_eps_zero`,
  `Papers.arxiv_2607_29029.main_thm_global_weak_and_stability`: Theorem 3.1.
* `Papers.arxiv_2607_29029.tendsto_perturbedRiemannSol_L1_classical`,
  `Papers.arxiv_2607_29029.tendsto_perturbedRiemannSol_L1_slab_classical`,
  `Papers.arxiv_2607_29029.not_integrableOn_global_spacetime_L1_zero_sigma`: Remark 1 `L¹_loc`
  and `L¹(ℝ × [0, T])` stability for classical wave interactions, and failure of global
  `L¹(ℝ × [0, ∞))`.
* `Papers.arxiv_2607_29029.exists_nondegenerate_perturbedRiemann_witness`: concrete joint
  non-vacuity witness on `numericalSigma` for Cases 1 and 7.

## Source correspondence

* Theorem 3.1 (Section 3, `main.tex` lines 281–283) — `isCauchyWeakSolution_perturbedRiemannSol`,
  `isDistributionalWeakSolution_perturbedRiemannSol`, `tendsto_perturbedRiemannSol_as_eps_zero`,
  `main_thm_global_weak_and_stability`.
* Section 3, Remark 1 (`main.tex` lines 285–287) — `isClassicalWaveInteraction`,
  `isClassicalWaveInteraction_iff`, `tendsto_perturbedRiemannSol_L1_classical`,
  `tendsto_perturbedRiemannSol_L1_slab_classical`,
  `not_integrableOn_global_spacetime_L1_zero_sigma`.
* Section 3, Remarks 3 & 4 (`main.tex` lines 731–733, 1105–1107) —
  `perturbed_riemann_regime_cases`, `not_both_initial_deltaShock`.

## Formalization Notes

* Section 3, Remark 1 (`main.tex` lines 285–287): states that the limit in Theorem 3.1 becomes an
  `L¹` limit for classical wave interactions without specifying the spacetime domain. Global
  spacetime `L¹(ℝ × [0, ∞))` fails when `h(t)` does not decay (`σ ≡ 0`, Case 1 data `(1, 2, 4)`,
  proved in `not_integrableOn_global_spacetime_L1_zero_sigma`); the formalization establishes both
  `L¹_loc([-R, R] × [0, T])` (`tendsto_perturbedRiemannSol_L1_classical`) and whole-space
  finite-horizon `L¹(ℝ × [0, T])` convergence (`tendsto_perturbedRiemannSol_L1_slab_classical`).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 1. Exhaustive Regime Classification on `[0, ∞)³` -/

/-- Predicate characterizing classical wave interactions (Cases 1–4 and their classical equality
or vacuum boundaries), i.e., triples `(vMinus, vMid, vPlus)` for which neither the left local
Riemann problem at `-ε` nor the right local Riemann problem at `ε` generates an initial delta
shock. -/
def isClassicalWaveInteraction (vMinus vMid vPlus : ℝ) : Prop :=
  ¬ (vMinus = 0 ∧ 0 < vMid) ∧ ¬ (vMid = 0 ∧ 0 < vPlus)

theorem isClassicalWaveInteraction_def (vMinus vMid vPlus : ℝ) :
    isClassicalWaveInteraction vMinus vMid vPlus =
      (¬ (vMinus = 0 ∧ 0 < vMid) ∧ ¬ (vMid = 0 ∧ 0 < vPlus)) := by
  unfold isClassicalWaveInteraction; rfl

private lemma regime_D2_of_not_others {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus))
    (hB : ¬ ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)))
    (hC : ¬ (vMid = 0 ∧ 0 < vPlus))
    (hD1 : ¬ (vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus)) :
    vMinus = 0 ∧ 0 < vMid ∧ vPlus < vMid := by
  rcases hvMinus.eq_or_lt with rfl | hvm
  · rcases hvMid.eq_or_lt with rfl | hvd
    · rcases hvPlus.eq_or_lt with rfl | hvp
      · exact (hB (Or.inr ⟨rfl, rfl, rfl⟩)).elim
      · exact (hC ⟨rfl, hvp⟩).elim
    · refine ⟨rfl, hvd, ?_⟩
      by_contra hle
      exact hD1 ⟨rfl, hvd, not_lt.mp hle⟩
  · rcases hvMid.eq_or_lt with rfl | hvd
    · rcases hvPlus.eq_or_lt with rfl | hvp
      · exact (hB (Or.inl ⟨hvm, le_rfl, le_rfl⟩)).elim
      · exact (hC ⟨rfl, hvp⟩).elim
    · by_cases hlt : vMid < vPlus
      · exact (hA ⟨hvm, hvd, hlt⟩).elim
      · exact (hB (Or.inl ⟨hvm, hvPlus, not_lt.mp hlt⟩)).elim

/-- **Exhaustive 5-Regime Classification**: every physical triple `(vMinus, vMid, vPlus)` with
`0 ≤ vMinus`, `0 ≤ vMid`, `0 ≤ vPlus` belongs to one of the five interaction regimes (Regimes A,
B, C, D1, D2). -/
theorem perturbed_riemann_regime_cases {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) :
    (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) ∨
      ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) ∨
      (0 ≤ vMinus ∧ vMid = 0 ∧ 0 < vPlus) ∨
      (vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus) ∨
      (vMinus = 0 ∧ 0 ≤ vPlus ∧ vPlus < vMid) := by
  by_cases hA : 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus
  · exact Or.inl hA
  · by_cases hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
        (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)
    · exact Or.inr (Or.inl hB)
    · by_cases hC : vMid = 0 ∧ 0 < vPlus
      · exact Or.inr (Or.inr (Or.inl ⟨hvMinus, hC.1, hC.2⟩))
      · by_cases hD1 : vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus
        · exact Or.inr (Or.inr (Or.inr (Or.inl hD1)))
        · obtain ⟨rfl, _, hlt⟩ := regime_D2_of_not_others hvMinus hvMid hvPlus hA hB hC hD1
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hvPlus, hlt⟩)))

/-- Equivalence between `isClassicalWaveInteraction` and belonging to the classical shock or
classical rarefaction regimes (Cases 1–4 and their classical boundaries). -/
theorem isClassicalWaveInteraction_iff {vMinus vMid vPlus : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) :
    isClassicalWaveInteraction vMinus vMid vPlus ↔
      (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) ∨
        ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) := by
  rw [isClassicalWaveInteraction_def]
  constructor
  · rintro ⟨hL, hR⟩
    rcases perturbed_riemann_regime_cases hvMinus hvMid hvPlus with
      hA | hB | ⟨_, hvd0, hvp⟩ | ⟨hvm0, hvd, _⟩ | ⟨hvm0, _, hlt⟩
    · exact Or.inl hA
    · exact Or.inr hB
    · exact (hR ⟨hvd0, hvp⟩).elim
    · exact (hL ⟨hvm0, hvd⟩).elim
    · exact (hL ⟨hvm0, hvPlus.trans_lt hlt⟩).elim
  · rintro (⟨hvm, hvd, _⟩ | (⟨hvm, _, _⟩ | ⟨rfl, rfl, rfl⟩))
    · exact ⟨fun h ↦ hvm.ne' h.1, fun h ↦ hvd.ne' h.1⟩
    · exact ⟨fun h ↦ hvm.ne' h.1, fun ⟨hvd0, hvp⟩ ↦ by linarith⟩
    · exact ⟨fun h ↦ lt_irrefl 0 h.2, fun h ↦ lt_irrefl 0 h.2⟩

/-! ### 2. Unified Global Perturbed Riemann Solution and Branch Reductions -/

/-- Unified global first-component solution `v_ε(x, t)` of the perturbed Riemann problem across
all physical initial states `(vMinus, vMid, vPlus) ∈ [0, ∞)³`. -/
noncomputable def perturbedRiemannSolV (σ : ℝ → ℝ) (vMinus vMid vPlus ε x t : ℝ) : ℝ :=
  if 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
    classicalShockSolV σ vMinus vMid vPlus ε x t
  else if (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
    classicalRareSolV σ vMinus vMid vPlus ε x t
  else if vMid = 0 ∧ 0 < vPlus then
    case5SolV σ vMinus vPlus ε x t
  else if vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
    case6SolV σ vMid vPlus ε x t
  else
    case7SolV σ vMid vPlus ε x t

/-- Unified global regular second-component field `w_ε^reg(x, t)` of the perturbed Riemann
problem across all physical initial states. -/
noncomputable def perturbedRiemannSolWReg (σ : ℝ → ℝ)
    (vMinus wMinus vMid wMid vPlus wPlus ε x t : ℝ) : ℝ :=
  if 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
    classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t
  else if (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
    classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t
  else if vMid = 0 ∧ 0 < vPlus then
    case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t
  else if vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
    case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t
  else
    case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t

/-- Unified global signed Radon measure `v_ε ∈ M_loc(ClosedUpperHalfPlane)` associated with
`perturbedRiemannSolV` for all `0 ≤ vMinus`, `0 ≤ vMid`, `0 ≤ vPlus`. -/
noncomputable def perturbedRiemannSolVMeasure {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vMid vPlus : ℝ) (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (ε : ℝ) : LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  if hA : 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
    classicalShockSolVMeasure hσ hA.1 hA.2.1 hA.2.2 ε
  else if hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
    classicalRareSolVMeasure hσ ε hB
  else if hC : vMid = 0 ∧ 0 < vPlus then
    case5SolVMeasure hσ hvMinus hC.2 ε
  else if hD1 : vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
    case6SolVMeasure hσ hD1.2.1 hD1.2.2 ε
  else
    have hD2 := regime_D2_of_not_others hvMinus hvMid hvPlus hA hB hC hD1
    case7SolVMeasure hσ hvPlus hD2.2.2 ε

/-- Unified global signed Radon measure `w_ε ∈ M_loc(ClosedUpperHalfPlane)` combining the regular
spacetime field and any singular Dirac delta-shock / delta-contact curve masses across all
`0 ≤ vMinus`, `0 ≤ vMid`, `0 ≤ vPlus`. -/
noncomputable def perturbedRiemannSolWMeasure {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ) (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid)
    (hvPlus : 0 ≤ vPlus) (ε : ℝ) : LocallyFiniteRadonMeasure ClosedUpperHalfPlane :=
  if hA : 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
    classicalShockSolWMeasure hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2 ε
  else if hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
    classicalRareSolWMeasure hσ wMinus wMid wPlus ε hB
  else if hC : vMid = 0 ∧ 0 < vPlus then
    case5SolWMeasure hσ wMinus wMid wPlus hvMinus hC.2 ε
  else if hD1 : vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
    case6SolWMeasure hσ wMinus wMid wPlus hD1.2.1 hD1.2.2 ε
  else
    have hD2 := regime_D2_of_not_others hvMinus hvMid hvPlus hA hB hC hD1
    case7SolWMeasure hσ wMinus wMid wPlus hvPlus hD2.2.2 ε

theorem perturbedRiemannSolV_def (σ : ℝ → ℝ) (vMinus vMid vPlus ε x t : ℝ) :
    perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      if 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
        classicalShockSolV σ vMinus vMid vPlus ε x t
      else if (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
          (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
        classicalRareSolV σ vMinus vMid vPlus ε x t
      else if vMid = 0 ∧ 0 < vPlus then
        case5SolV σ vMinus vPlus ε x t
      else if vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
        case6SolV σ vMid vPlus ε x t
      else
        case7SolV σ vMid vPlus ε x t := by
  unfold perturbedRiemannSolV; rfl

theorem perturbedRiemannSolWReg_def (σ : ℝ → ℝ)
    (vMinus wMinus vMid wMid vPlus wPlus ε x t : ℝ) :
    perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      if 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus then
        classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t
      else if (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
          (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0) then
        classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t
      else if vMid = 0 ∧ 0 < vPlus then
        case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t
      else if vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus then
        case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t
      else
        case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t := by
  unfold perturbedRiemannSolWReg; rfl

private lemma perturbedRiemann_regimeA_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hA : 0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      classicalShockSolV σ vMinus vMid vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      classicalShockSolVMeasure hσ hA.1 hA.2.1 hA.2.2 ε ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      classicalShockSolWMeasure hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2 ε := by
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

private lemma perturbedRiemann_regimeB_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      classicalRareSolV σ vMinus vMid vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      classicalRareSolVMeasure hσ ε hB ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      classicalRareSolWMeasure hσ wMinus wMid wPlus ε hB := by
  have hnotA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) := by
    rintro ⟨_, _, hlt⟩
    rcases hB with ⟨_, _, hle⟩ | ⟨_, rfl, rfl⟩
    · exact not_lt_of_ge hle hlt
    · exact lt_irrefl 0 hlt
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

private lemma perturbedRiemann_regimeC_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hC : vMid = 0 ∧ 0 < vPlus) (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      case5SolV σ vMinus vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      case5SolVMeasure hσ hvMinus hC.2 ε ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      case5SolWMeasure hσ wMinus wMid wPlus hvMinus hC.2 ε := by
  have hnotA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) := fun h ↦ h.2.1.ne' hC.1
  have hnotB : ¬ ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) := by
    rintro (⟨_, _, hle⟩ | ⟨_, _, rfl⟩)
    · linarith [hC.1, hC.2]
    · exact lt_irrefl 0 hC.2
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

private lemma perturbedRiemann_regimeD1_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hD1 : vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus) (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      case6SolV σ vMid vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      case6SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      case6SolVMeasure hσ hD1.2.1 hD1.2.2 ε ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      case6SolWMeasure hσ wMinus wMid wPlus hD1.2.1 hD1.2.2 ε := by
  have hnotA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) := fun h ↦ h.1.ne' hD1.1
  have hnotB : ¬ ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) := by
    rintro (⟨hvm, _, _⟩ | ⟨_, hvd, _⟩)
    · exact hvm.ne' hD1.1
    · exact hD1.2.1.ne' hvd
  have hnotC : ¬ (vMid = 0 ∧ 0 < vPlus) := fun h ↦ hD1.2.1.ne' h.1
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

private lemma perturbedRiemann_regimeD2_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hD2 : vMinus = 0 ∧ 0 ≤ vPlus ∧ vPlus < vMid) (ε : ℝ) :
    (∀ x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
      case7SolV σ vMid vPlus ε x t) ∧
    (∀ x t, perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
      case7SolWReg σ wMinus vMid wMid vPlus wPlus ε x t) ∧
    perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε =
      case7SolVMeasure hσ hvPlus hD2.2.2 ε ∧
    perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε =
      case7SolWMeasure hσ wMinus wMid wPlus hvPlus hD2.2.2 ε := by
  have hvd : 0 < vMid := hvPlus.trans_lt hD2.2.2
  have hnotA : ¬ (0 < vMinus ∧ 0 < vMid ∧ vMid < vPlus) := fun h ↦ h.1.ne' hD2.1
  have hnotB : ¬ ((0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨
      (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0)) := by
    rintro (⟨hvm, _, _⟩ | ⟨_, hvd0, _⟩)
    · exact hvm.ne' hD2.1
    · exact hvd.ne' hvd0
  have hnotC : ¬ (vMid = 0 ∧ 0 < vPlus) := fun h ↦ hvd.ne' h.1
  have hnotD1 : ¬ (vMinus = 0 ∧ 0 < vMid ∧ vMid ≤ vPlus) :=
    fun h ↦ not_lt_of_ge h.2.2 hD2.2.2
  refine ⟨fun x t ↦ ?_, fun x t ↦ ?_, ?_, ?_⟩
  · rw [perturbedRiemannSolV_def]; split_ifs; rfl
  · rw [perturbedRiemannSolWReg_def]; split_ifs; rfl
  · unfold perturbedRiemannSolVMeasure; split_ifs; rfl
  · unfold perturbedRiemannSolWMeasure; split_ifs; rfl

/-! ### 3. Theorem 3.1 and Remark 1 Stability Theorems -/

/-- **Global Cauchy Weak Solution Existence**: for every continuous damping rate `σ : ℝ → ℝ`,
all physical states `(vMinus, wMinus), (vMid, wMid), (vPlus, wPlus) ∈ [0, ∞) × ℝ`, and every
perturbation parameter `ε > 0`, `(perturbedRiemannSolV, perturbedRiemannSolWMeasure)` is a global
Cauchy weak solution of the nonautonomous Langmuir chromatography system with three-state perturbed
Riemann initial data `(perturbedInitV, perturbedInitW)`. -/
theorem isCauchyWeakSolution_perturbedRiemannSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus ε : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) (hε : 0 < ε) :
    IsCauchyWeakSolution σ (perturbedInitV vMinus vMid vPlus ε)
      (perturbedInitW wMinus wMid wPlus ε)
      (perturbedRiemannSolV σ vMinus vMid vPlus ε)
      (perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ε) := by
  rcases perturbed_riemann_regime_cases hvMinus hvMid hvPlus with
    hA | hB | ⟨_, rfl, hvp⟩ | hD1 | ⟨rfl, _, hlt⟩
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus hA ε
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_classicalShockSol hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2 hε
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus hB ε
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_classicalRareSol hσ wMinus wMid wPlus hB hε
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeC_eq hσ vMinus wMinus 0 wMid vPlus wPlus hvMinus hvMid hvPlus
        ⟨rfl, hvp⟩ ε
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_case5Sol hσ wMinus wMid wPlus hvMinus hvp hε
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeD1_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hD1 ε
    rcases hD1 with ⟨rfl, hvd, hle⟩
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_case6Sol hσ wMinus wMid wPlus hvd hle hε
  · obtain ⟨hV, _, _, hW⟩ :=
      perturbedRiemann_regimeD2_eq hσ 0 wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus
        ⟨rfl, hvPlus, hlt⟩ ε
    rw [funext fun x ↦ funext fun t ↦ hV x t, hW]
    exact isCauchyWeakSolution_case7Sol hσ wMinus wMid wPlus hvPlus hlt hε

/-- **Global Distributional Weak Solution Corollary**: `(perturbedRiemannSolV,
perturbedRiemannSolWMeasure)` satisfies `IsDistributionalWeakSolution` on the open upper half-plane
for all `0 ≤ vMinus, 0 ≤ vMid, 0 ≤ vPlus` and `0 < ε`. -/
theorem isDistributionalWeakSolution_perturbedRiemannSol {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus ε : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) (hε : 0 < ε) :
    IsDistributionalWeakSolution σ
      (perturbedRiemannSolV σ vMinus vMid vPlus ε)
      (perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ε) :=
  (isCauchyWeakSolution_perturbedRiemannSol hσ vMinus wMinus vMid wMid vPlus wPlus ε
    hvMinus hvMid hvPlus hε).isDistributionalWeakSolution

/-- **Vanishing-Perturbation Stability in `L¹_loc` and `M_loc`**: as `ε → 0⁺`, for every
continuous `σ : ℝ → ℝ` and all physical states `(vMinus, wMinus), (vMid, wMid),
(vPlus, wPlus) ∈ [0, ∞) × ℝ`:
1. `perturbedRiemannSolV` converges to `riemannSolV` in `L¹([-R, R] × [0, T])` for every
   `R ≥ 0, T ≥ 0`;
2. `perturbedRiemannSolVMeasure` converges to `riemannSolVMeasure` in
   `LocallyFiniteRadonMeasure ClosedUpperHalfPlane`;
3. `perturbedRiemannSolWMeasure` converges to `riemannSolWMeasure` in
   `LocallyFiniteRadonMeasure ClosedUpperHalfPlane`. -/
theorem tendsto_perturbedRiemannSol_as_eps_zero {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |perturbedRiemannSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolVMeasure hσ hvMinus hvPlus)) ∧
    Tendsto (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus)) := by
  rcases perturbed_riemann_regime_cases hvMinus hvMid hvPlus with
    hA | hB | ⟨_, rfl, hvp⟩ | hD1 | ⟨rfl, _, hlt⟩
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
        classicalShockSolV σ vMinus vMid vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hA ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ classicalShockSolVMeasure hσ hA.1 hA.2.1 hA.2.2 ε := funext fun ε ↦
      (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hA ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ classicalShockSolWMeasure hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2 ε :=
      funext fun ε ↦
        (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
          hvMinus hvMid hvPlus hA ε).2.2.2
    obtain ⟨h1, h2⟩ := tendsto_classicalShockSolV_L1_and_radon hσ hA.1 hA.2.1 hA.2.2
    obtain ⟨_, h3⟩ :=
      tendsto_classicalShockSolW_L1_and_radon hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
        classicalRareSolV σ vMinus vMid vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ classicalRareSolVMeasure hσ ε hB := funext fun ε ↦
      (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ classicalRareSolWMeasure hσ wMinus wMid wPlus ε hB := funext fun ε ↦
      (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).2.2.2
    obtain ⟨h1, h2⟩ := tendsto_classicalRareSolV_L1_and_radon hσ hB
    obtain ⟨_, h3⟩ := tendsto_classicalRareSolW_L1_and_radon hσ wMinus wMid wPlus hB
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ vMinus 0 vPlus ε x t =
        case5SolV σ vMinus vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeC_eq hσ vMinus wMinus 0 wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvp⟩ ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ vMinus 0 vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case5SolVMeasure hσ hvMinus hvp ε := funext fun ε ↦
      (perturbedRiemann_regimeC_eq hσ vMinus wMinus 0 wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvp⟩ ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus 0 wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case5SolWMeasure hσ wMinus wMid wPlus hvMinus hvp ε := funext fun ε ↦
      (perturbedRiemann_regimeC_eq hσ vMinus wMinus 0 wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvp⟩ ε).2.2.2
    obtain ⟨h1, h2, h3, _⟩ := tendsto_case5Sol_as_eps_zero hσ wMinus wMid wPlus hvMinus hvp
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ vMinus vMid vPlus ε x t =
        case6SolV σ vMid vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeD1_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hD1 ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case6SolVMeasure hσ hD1.2.1 hD1.2.2 ε := funext fun ε ↦
      (perturbedRiemann_regimeD1_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hD1 ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case6SolWMeasure hσ wMinus wMid wPlus hD1.2.1 hD1.2.2 ε := funext fun ε ↦
      (perturbedRiemann_regimeD1_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hD1 ε).2.2.2
    rcases hD1 with ⟨rfl, hvd, hle⟩
    obtain ⟨h1, h2, h3⟩ := tendsto_case6Sol_as_eps_zero hσ wMinus wMid wPlus hvd hle
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3
  · have hV_eq : ∀ ε x t, perturbedRiemannSolV σ 0 vMid vPlus ε x t =
        case7SolV σ vMid vPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeD2_eq hσ 0 wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvPlus, hlt⟩ ε).1
    have hVM_eq : (fun ε ↦
        perturbedRiemannSolVMeasure hσ 0 vMid vPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case7SolVMeasure hσ hvPlus hlt ε := funext fun ε ↦
      (perturbedRiemann_regimeD2_eq hσ 0 wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvPlus, hlt⟩ ε).2.2.1
    have hWM_eq : (fun ε ↦
        perturbedRiemannSolWMeasure hσ 0 wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε) =
        fun ε ↦ case7SolWMeasure hσ wMinus wMid wPlus hvPlus hlt ε := funext fun ε ↦
      (perturbedRiemann_regimeD2_eq hσ 0 wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus ⟨rfl, hvPlus, hlt⟩ ε).2.2.2
    obtain ⟨h1, h2, h3⟩ := tendsto_case7Sol_as_eps_zero hσ wMinus wMid wPlus hvPlus hlt
    refine ⟨fun R T hR hT ↦ ?_, ?_, ?_⟩
    · simpa only [hV_eq] using h1 R T hR hT
    · simpa only [hVM_eq] using h2
    · simpa only [hWM_eq] using h3

/-- **Unified Global Weak Solution and Stability**: combines global Cauchy/distributional
weak-solution existence for all `ε > 0` with `L¹_loc` and `M_loc(ClosedUpperHalfPlane)` stability
as `ε → 0⁺` for arbitrary step-like three-state perturbed Riemann initial data on `[0, ∞) × ℝ`. -/
theorem main_thm_global_weak_and_stability {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus) :
    (∀ ε : ℝ, 0 < ε →
      IsCauchyWeakSolution σ (perturbedInitV vMinus vMid vPlus ε)
        (perturbedInitW wMinus wMid wPlus ε)
        (perturbedRiemannSolV σ vMinus vMid vPlus ε)
        (perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus
          hvMinus hvMid hvPlus ε) ∧
      IsDistributionalWeakSolution σ
        (perturbedRiemannSolV σ vMinus vMid vPlus ε)
        (perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus
          hvMinus hvMid hvPlus ε)) ∧
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |perturbedRiemannSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ε ↦ perturbedRiemannSolVMeasure hσ vMinus vMid vPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolVMeasure hσ hvMinus hvPlus)) ∧
    Tendsto (fun ε ↦
        perturbedRiemannSolWMeasure hσ vMinus wMinus vMid wMid vPlus wPlus hvMinus hvMid hvPlus ε)
      (𝓝[>] 0) (𝓝 (riemannSolWMeasure hσ vMinus wMinus wPlus hvPlus)) :=
  ⟨fun ε hε ↦ ⟨isCauchyWeakSolution_perturbedRiemannSol hσ vMinus wMinus vMid wMid vPlus wPlus ε
      hvMinus hvMid hvPlus hε,
    isDistributionalWeakSolution_perturbedRiemannSol hσ vMinus wMinus vMid wMid vPlus wPlus ε
      hvMinus hvMid hvPlus hε⟩,
   tendsto_perturbedRiemannSol_as_eps_zero hσ vMinus wMinus vMid wMid vPlus wPlus
    hvMinus hvMid hvPlus⟩

/-- **Classical-Regime Joint `L¹_loc` Stability**: in every classical wave-interaction regime
(`isClassicalWaveInteraction`, covering Cases 1–4 and all classical boundaries), both components
`(perturbedRiemannSolV, perturbedRiemannSolWReg)` converge to `(riemannSolV, riemannSolWReg)` in
`L¹([-R, R] × [0, T])` for every `R ≥ 0, T ≥ 0` as `ε → 0⁺`. -/
theorem tendsto_perturbedRiemannSol_L1_classical {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hclass : isClassicalWaveInteraction vMinus vMid vPlus) :
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |perturbedRiemannSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x in Icc (-R) R,
        |perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t -
          riemannSolWReg σ vMinus wMinus vPlus wPlus x t|)
        (𝓝[>] 0) (𝓝 0)) := by
  refine ⟨(tendsto_perturbedRiemannSol_as_eps_zero hσ vMinus wMinus vMid wMid vPlus wPlus
    hvMinus hvMid hvPlus).1, fun R T hR hT ↦ ?_⟩
  rcases (isClassicalWaveInteraction_iff hvMinus hvMid hvPlus).mp hclass with hA | hB
  · have hW_eq : ∀ ε x t,
        perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
          classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hA ε).2.1
    simpa only [hW_eq] using
      (tendsto_classicalShockSolW_L1_and_radon hσ wMinus wMid wPlus hA.1 hA.2.1 hA.2.2).1 R T hR hT
  · have hW_eq : ∀ ε x t,
        perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
          classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t := fun ε ↦
      (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).2.1
    simpa only [hW_eq] using
      (tendsto_classicalRareSolW_L1_and_radon hσ wMinus wMid wPlus hB).1 R T hR hT

private lemma riemannSol_eq_outside {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vPlus ε t : ℝ} (wMinus wPlus x : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 ≤ vPlus) (hε : 0 < ε) (ht : 0 ≤ t) :
    (x < -ε → riemannSolV σ vMinus vPlus x t = dampingFactor σ t * vMinus ∧
      riemannSolWReg σ vMinus wMinus vPlus wPlus x t = dampingFactor σ t * wMinus) ∧
    (ε + rescaledTime σ t < x → riemannSolV σ vMinus vPlus x t = dampingFactor σ t * vPlus ∧
      riemannSolWReg σ vMinus wMinus vPlus wPlus x t = dampingFactor σ t * wPlus) := by
  set τ := rescaledTime σ t
  have hτ : 0 ≤ τ := (rescaledTime_nonneg_iff hσ).mpr ht
  have hc_m : 0 ≤ charCurve1 0 vMinus τ := by rw [charCurve1_def, zero_add]; positivity
  have hc_p : 0 ≤ charCurve1 0 vPlus τ := by rw [charCurve1_def, zero_add]; positivity
  have hs_0 : 0 ≤ shockCurve1 0 vMinus vPlus τ := by rw [shockCurve1_def, zero_add]; positivity
  have hj_0 : 0 ≤ contactCurve2 0 vPlus τ := by rw [contactCurve2_def, zero_add]; positivity
  have hc_m_le : charCurve1 0 vMinus τ ≤ τ := by
    rw [charCurve1_def, zero_add]; exact div_le_self hτ (by nlinarith)
  have hc_p_le : charCurve1 0 vPlus τ ≤ τ := by
    rw [charCurve1_def, zero_add]; exact div_le_self hτ (by nlinarith)
  have hs_le : shockCurve1 0 vMinus vPlus τ ≤ τ := by
    rw [shockCurve1_def, zero_add]; exact div_le_self hτ (by nlinarith)
  have hj_le : contactCurve2 0 vPlus τ ≤ τ := by
    rw [contactCurve2_def, zero_add]; exact div_le_self hτ (by linarith)
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [riemannSolV_def, riemannSolWReg_def]
    split_ifs <;> first | exact ⟨rfl, rfl⟩ | linarith
  · rw [riemannSolV_def, riemannSolWReg_def]
    split_ifs <;> first | exact ⟨rfl, rfl⟩ | linarith

private lemma classicalShockSol_eq_riemannSol_outside {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε x t : ℝ} (wMinus wMid wPlus : ℝ)
    (hvMinus : 0 < vMinus) (hvMid : 0 < vMid) (hvPlus : vMid < vPlus) (hε : 0 < ε) (ht : 0 ≤ t)
    (hx : x < -ε ∨ ε + rescaledTime σ t < x) :
    classicalShockSolV σ vMinus vMid vPlus ε x t = riemannSolV σ vMinus vPlus x t ∧
      classicalShockSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
        riemannSolWReg σ vMinus wMinus vPlus wPlus x t := by
  set τ := rescaledTime σ t
  have hτ : 0 ≤ τ := (rescaledTime_nonneg_iff hσ).mpr ht
  have hvp : 0 < vPlus := hvMid.trans hvPlus
  have hr := riemannSol_eq_outside hσ wMinus wPlus x hvMinus.le hvp.le hε ht
  have hs_l_ge : -ε ≤ shockCurve1 (-ε) vMinus vMid τ := by
    rw [shockCurve1_def]; linarith [show 0 ≤ τ / ((1 + vMinus) * (1 + vMid)) by positivity]
  have hs_l_le : shockCurve1 (-ε) vMinus vMid τ ≤ ε + τ := by
    rw [shockCurve1_def]
    have hdiv := div_le_self hτ (by nlinarith : 1 ≤ (1 + vMinus) * (1 + vMid))
    linarith [hdiv]
  have hs_r_ge : -ε ≤ shockCurve1 ε vMid vPlus τ := by
    rw [shockCurve1_def]
    linarith [show 0 ≤ τ / ((1 + vMid) * (1 + vPlus)) by positivity]
  have hs_r_le : shockCurve1 ε vMid vPlus τ ≤ ε + τ := by
    rw [shockCurve1_def]; linarith [div_le_self hτ (by nlinarith : 1 ≤ (1 + vMid) * (1 + vPlus))]
  have hc_l_ge : -ε ≤ contactCurve2 (-ε) vMid τ := by
    rw [contactCurve2_def]; linarith [show 0 ≤ τ / (1 + vMid) by positivity]
  have hc_l_le : contactCurve2 (-ε) vMid τ ≤ ε + τ := by
    rw [contactCurve2_def]; linarith [div_le_self hτ (by linarith : 1 ≤ 1 + vMid)]
  have hc_r_ge : -ε ≤ contactCurve2 ε vPlus τ := by
    rw [contactCurve2_def]; linarith [show 0 ≤ τ / (1 + vPlus) by positivity]
  have hc_r_le : contactCurve2 ε vPlus τ ≤ ε + τ := by
    rw [contactCurve2_def]; linarith [div_le_self hτ (by linarith : 1 ≤ 1 + vPlus)]
  have hj3_ge : shockRightTau1 vMid vPlus ε ≤ τ → -ε ≤ j2Star3Curve vMid vPlus ε τ := fun h ↦ by
    rw [j2Star3Curve_def, shockRightX1_def]
    have h1 : 0 ≤ ε * (2 + vPlus) / vPlus := by positivity
    have h2 : 0 ≤ (τ - shockRightTau1 vMid vPlus ε) / (1 + vPlus) :=
      div_nonneg (sub_nonneg.mpr h) (by linarith)
    linarith
  have hj3_le : j2Star3Curve vMid vPlus ε τ ≤ contactCurve2 ε vPlus τ :=
    (j2Star3Curve_lt_contactCurve2 τ hvMid hvp hε).le
  have hτ_eq : rescaledTime σ t = τ := rfl
  rw [classicalShockSolV_def, classicalShockSolW_def, classicalShockAuxV_def,
    classicalShockAuxW_def, hτ_eq]
  simp only [hε, ht, and_self, ↓reduceIte]
  rcases hx with hxl | hxr
  · obtain ⟨hrV, hrW⟩ := hr.1 hxl
    rw [hrV, hrW]
    have hx_sl : x < shockCurve1 (-ε) vMinus vMid τ := lt_of_lt_of_le hxl hs_l_ge
    have hx_sr : x < shockCurve1 ε vMid vPlus τ := lt_of_lt_of_le hxl hs_r_ge
    have hx_cl : x < contactCurve2 (-ε) vMid τ := lt_of_lt_of_le hxl hc_l_ge
    rcases lt_trichotomy vMinus vMid with hlt | rfl | hgt
    · have h13 : case1Tau2 vMinus vMid vPlus ε ≤ τ → -ε ≤ case1Shock3X vMinus vMid vPlus ε τ :=
        fun h ↦ by
          rw [case1Shock3X_def, case1X2_def]
          have hτ2 : 0 ≤ case1Tau2 vMinus vMid vPlus ε :=
            ((shockRightTau1_pos hvMid.le hvp hε).trans
              (shockRightTau1_lt_case1Tau2 hvMinus (by linarith) (hlt.trans hvPlus) hε)).le
          have h1 : 0 ≤ case1Tau2 vMinus vMid vPlus ε / ((1 + vMid) * (1 + vMinus)) := by
            positivity
          have h2 : 0 ≤ (τ - case1Tau2 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) :=
            div_nonneg (sub_nonneg.mpr h) (by nlinarith)
          linarith
      simp only [hlt, ↓reduceIte]
      constructor
      · by_cases h2 : τ < case1Tau2 vMinus vMid vPlus ε
        · simp [h2, hx_sl]
        · have hx13 : x < case1Shock3X vMinus vMid vPlus ε τ :=
            lt_of_lt_of_le hxl (h13 (not_lt.mp h2))
          simp [h2, hx13]
      · by_cases h1 : τ < shockRightTau1 vMid vPlus ε
        · simp [h1, hx_sl]
        · by_cases h2 : τ < case1Tau2 vMinus vMid vPlus ε
          · simp [h1, h2, hx_sl]
          · have hx13 : x < case1Shock3X vMinus vMid vPlus ε τ :=
              lt_of_lt_of_le hxl (h13 (not_lt.mp h2))
            simp [h1, h2, hx13]
    · simp only [lt_irrefl, ↓reduceIte]
      constructor
      · simp [hx_sr]
      · by_cases h1 : τ < shockRightTau1 vMinus vPlus ε
        · simp [h1, hx_cl]
        · simp [h1, hx_sr]
    · have hcL_ge : -ε ≤ case2LeftOfRareCurve vMinus vMid vPlus ε τ := by
        rw [case2LeftOfRareCurve_def, le_min_iff]
        refine ⟨by rw [charCurve1_def]; linarith [show 0 ≤ τ / (1 + vMinus) ^ 2 by positivity], ?_⟩
        rw [case2RightOfRareCurve_def]
        split_ifs with ht2 ht3
        · rw [charCurve1_def]; linarith [show 0 ≤ τ / (1 + vMid) ^ 2 by positivity]
        · rw [case2Shock3X_def, case2X3_def]
          have hτ3 : 0 ≤ case2Tau3 vMinus vMid vPlus ε :=
            (((shockRightTau1_pos hvMid.le hvp hε).trans
              (shockRightTau1_lt_case2Tau2 hvMid hvPlus hε)).trans
              (case2Tau2_lt_case2Tau3 hvMid hgt ht3.1 hε)).le
          have h1 : 0 ≤ case2Tau3 vMinus vMid vPlus ε / (1 + vMinus) ^ 2 := by positivity
          have h2 : 0 ≤ (τ - case2Tau3 vMinus vMid vPlus ε) / ((1 + vPlus) * (1 + vMinus)) :=
            div_nonneg (sub_nonneg.mpr ht3.2) (by nlinarith)
          linarith
        · exact (neg_eps_lt_case2PenetrationX τ (by linarith) hvPlus hε).le
      have hxL : x < case2LeftOfRareCurve vMinus vMid vPlus ε τ := lt_of_lt_of_le hxl hcL_ge
      simp [not_lt.mpr hgt.le, hgt.ne', hxL]
  · obtain ⟨hrV, hrW⟩ := hr.2 hxr
    rw [hrV, hrW]
    have hx_sl : ¬ x < shockCurve1 (-ε) vMinus vMid τ := not_lt.mpr (hs_l_le.trans hxr.le)
    have hx_sr : ¬ x < shockCurve1 ε vMid vPlus τ := not_lt.mpr (hs_r_le.trans hxr.le)
    have hx_cl : ¬ x < contactCurve2 (-ε) vMid τ := not_lt.mpr (hc_l_le.trans hxr.le)
    have hx_cr : ¬ x < contactCurve2 ε vPlus τ := not_lt.mpr (hc_r_le.trans hxr.le)
    have hx_j3 : ¬ x < j2Star3Curve vMid vPlus ε τ :=
      not_lt.mpr ((hj3_le.trans hc_r_le).trans hxr.le)
    rcases lt_trichotomy vMinus vMid with hlt | rfl | hgt
    · have h13_le : case1Tau2 vMinus vMid vPlus ε ≤ τ →
          case1Shock3X vMinus vMid vPlus ε τ ≤ ε + τ := fun h ↦
        ((case1Shock3X_lt_j2Star3Curve hvMinus hvMid (hlt.trans hvPlus) hε h).le.trans
          hj3_le).trans hc_r_le
      simp only [hlt, ↓reduceIte]
      constructor
      · by_cases h2 : τ < case1Tau2 vMinus vMid vPlus ε
        · simp [h2, hx_sl, hx_sr]
        · have hx13 : ¬ x < case1Shock3X vMinus vMid vPlus ε τ :=
            not_lt.mpr ((h13_le (not_lt.mp h2)).trans hxr.le)
          simp [h2, hx13]
      · by_cases h1 : τ < shockRightTau1 vMid vPlus ε
        · simp [h1, hx_sl, hx_cl, hx_sr, hx_cr]
        · by_cases h2 : τ < case1Tau2 vMinus vMid vPlus ε
          · simp [h1, h2, hx_sl, hx_sr, hx_j3, hx_cr]
          · have hx13 : ¬ x < case1Shock3X vMinus vMid vPlus ε τ :=
              not_lt.mpr ((h13_le (not_lt.mp h2)).trans hxr.le)
            simp [h1, h2, hx13, hx_j3, hx_cr]
    · simp only [lt_irrefl, ↓reduceIte]
      constructor
      · simp [hx_sr]
      · by_cases h1 : τ < shockRightTau1 vMinus vPlus ε
        · simp [h1, hx_cl, hx_sr, hx_cr]
        · simp [h1, hx_sr, hx_j3, hx_cr]
    · have hcR_le : case2RightOfRareCurve vMinus vMid vPlus ε τ ≤ ε + τ := by
        rw [case2RightOfRareCurve_def]
        split_ifs with ht2 ht3
        · rw [charCurve1_def]; linarith [div_le_self hτ (by nlinarith : 1 ≤ (1 + vMid) ^ 2)]
        · exact ((case2Shock3X_lt_j2Star3Curve hvMid hgt ht3.1 hε ht3.2).le.trans hj3_le).trans
            hc_r_le
        · exact ((case2PenetrationX_lt_j2Star3Curve hvMid hvPlus hε (not_lt.mp ht2)).le.trans
            hj3_le).trans hc_r_le
      have hcL_le : case2LeftOfRareCurve vMinus vMid vPlus ε τ ≤ ε + τ := by
        rw [case2LeftOfRareCurve_def]; exact (min_le_right _ _).trans hcR_le
      have hnL : ¬ x < case2LeftOfRareCurve vMinus vMid vPlus ε τ :=
        not_lt.mpr (hcL_le.trans hxr.le)
      have hnR : ¬ x < case2RightOfRareCurve vMinus vMid vPlus ε τ :=
        not_lt.mpr (hcR_le.trans hxr.le)
      simp only [not_lt.mpr hgt.le, hgt.ne', hnL, hnR, ↓reduceIte]
      constructor
      · simp [hx_sr]
      · split_ifs <;> rfl

private lemma classicalRareSol_eq_riemannSol_outside {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vMid vPlus ε x t : ℝ} (wMinus wMid wPlus : ℝ)
    (hB : (0 < vMinus ∧ 0 ≤ vPlus ∧ vPlus ≤ vMid) ∨ (vMinus = 0 ∧ vMid = 0 ∧ vPlus = 0))
    (hε : 0 < ε) (ht : 0 ≤ t) (hx : x < -ε ∨ ε + rescaledTime σ t < x) :
    classicalRareSolV σ vMinus vMid vPlus ε x t = riemannSolV σ vMinus vPlus x t ∧
      classicalRareSolW σ vMinus wMinus vMid wMid vPlus wPlus ε x t =
        riemannSolWReg σ vMinus wMinus vPlus wPlus x t := by
  set τ := rescaledTime σ t
  have hτ : 0 ≤ τ := (rescaledTime_nonneg_iff hσ).mpr ht
  have hvMinus := vMinus_nonneg_of_classicalRare hB
  have hvPlus := vPlus_nonneg_of_classicalRare hB
  have hvMid : 0 ≤ vMid := hvPlus.trans
    (by rcases hB with ⟨_, _, h⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith)
  have hr := riemannSol_eq_outside hσ wMinus wPlus x hvMinus hvPlus hε ht
  have hc_m_ge : -ε ≤ charCurve1 (-ε) vMinus τ := by
    rw [charCurve1_def]; linarith [show 0 ≤ τ / (1 + vMinus) ^ 2 by positivity]
  have hc_m_le : charCurve1 (-ε) vMinus τ ≤ ε + τ := by
    rw [charCurve1_def]; linarith [div_le_self hτ (by nlinarith : 1 ≤ (1 + vMinus) ^ 2)]
  have hc_dm_ge : -ε ≤ charCurve1 (-ε) vMid τ := by
    rw [charCurve1_def]; linarith [show 0 ≤ τ / (1 + vMid) ^ 2 by positivity]
  have hc_dm_le : charCurve1 (-ε) vMid τ ≤ ε + τ := by
    rw [charCurve1_def]; linarith [div_le_self hτ (by nlinarith : 1 ≤ (1 + vMid) ^ 2)]
  have hc_d_le : charCurve1 ε vMid τ ≤ ε + τ := by
    rw [charCurve1_def]; linarith [div_le_self hτ (by nlinarith : 1 ≤ (1 + vMid) ^ 2)]
  have hc_p_ge : -ε ≤ charCurve1 ε vPlus τ := by
    rw [charCurve1_def]; linarith [show 0 ≤ τ / (1 + vPlus) ^ 2 by positivity]
  have hc_p_le : charCurve1 ε vPlus τ ≤ ε + τ := by
    rw [charCurve1_def]; linarith [div_le_self hτ (by nlinarith : 1 ≤ (1 + vPlus) ^ 2)]
  have hj_le : contactCurve2 ε vPlus τ ≤ ε + τ := by
    rw [contactCurve2_def]; linarith [div_le_self hτ (by linarith : 1 ≤ 1 + vPlus)]
  have hL_ge : -ε ≤ leftContactCurve vMid vPlus ε τ := by
    rcases hB with ⟨_, hvP, hvpm⟩ | ⟨rfl, rfl, rfl⟩
    · exact hc_dm_ge.trans (charCurve1_neg_le_leftContactCurve hvP hvpm hε hτ)
    · simp only [leftContactCurve_def, lt_irrefl, ↓reduceIte, contactCurve2_def]
      linarith [show 0 ≤ τ / (1 + (0 : ℝ)) by positivity]
  have hL_le : leftContactCurve vMid vPlus ε τ ≤ ε + τ := by
    rcases hB with ⟨_, hvP, hvpm⟩ | ⟨rfl, rfl, rfl⟩
    · exact (leftContactCurve_lt_contactCurve2 hvP hvpm hε hτ).le.trans hj_le
    · simp only [leftContactCurve_def, lt_irrefl, ↓reduceIte, contactCurve2_def]
      linarith [div_le_self hτ (by norm_num : (1 : ℝ) ≤ 1 + 0)]
  have hc3_ge : vMinus < vMid → -ε ≤ case3ShockCurve vMinus vMid vPlus ε τ := fun hdm ↦ by
    rcases hB with ⟨hvM, hvP, hvpm⟩ | ⟨rfl, rfl, rfl⟩
    · rw [case3ShockCurve_def]
      split_ifs with h1 h2 h3
      · rw [shockCurve1_def]; linarith [show 0 ≤ τ / ((1 + vMinus) * (1 + vMid)) by positivity]
      · rcases eq_or_lt_of_le h3.2 with heq | hgt
        · rw [← heq, case3ShockAfterExitX_def, sub_self, zero_div, add_zero, case3ShockExitX_def,
            heq]
          linarith [show 0 ≤ τ / (1 + vPlus) ^ 2 by positivity]
        · exact hc_p_ge.trans (charCurve1_lt_case3ShockAfterExitX hvM h3.1 hgt).le
      · have hrad := (rad_lt_case3ShockEntryTau hvM hdm hε).trans_le (not_lt.mp h2)
        exact (by linarith : -ε ≤ ε).trans (eps_lt_case3ShockPenetrationX hvM hdm hε hrad).le
      · rw [shockCurve1_def]; linarith [show 0 ≤ τ / ((1 + vMinus) * (1 + vMid)) by positivity]
    · exact absurd hdm (lt_irrefl _)
  have hc3_le : vMinus < vMid → case3ShockCurve vMinus vMid vPlus ε τ ≤ ε + τ := fun hdm ↦ by
    rcases hB with ⟨hvM, hvP, hvpm⟩ | ⟨rfl, rfl, rfl⟩
    · rcases eq_or_lt_of_le hτ with hτ0 | hτp
      · rw [← hτ0, case3ShockCurve_zero hvM hdm hε]; linarith
      · exact (case3ShockCurve_lt_leftContactCurve hvM hdm hvP hvpm hε hτp).le.trans hL_le
    · exact absurd hdm (lt_irrefl _)
  have hτ_eq : rescaledTime σ t = τ := rfl
  have hV_eq : classicalRareSolV σ vMinus vMid vPlus ε x t = riemannSolV σ vMinus vPlus x t := by
    rw [classicalRareSolV_def, classicalRareAuxV_def, hτ_eq]
    rcases hx with hxl | hxr
    · rw [(hr.1 hxl).1]
      by_cases hlt : vMinus < vMid
      · have hx3 : x < case3ShockCurve vMinus vMid vPlus ε τ := lt_of_lt_of_le hxl (hc3_ge hlt)
        simp [hlt, hx3]
      · have hxm : x < charCurve1 (-ε) vMinus τ := lt_of_lt_of_le hxl hc_m_ge
        simp [hlt, hxm]
    · rw [(hr.2 hxr).1]
      have hnp : ¬ x < charCurve1 ε vPlus τ := not_lt.mpr (hc_p_le.trans hxr.le)
      have hnd : ¬ x < charCurve1 ε vMid τ := not_lt.mpr (hc_d_le.trans hxr.le)
      have hndm : ¬ x < charCurve1 (-ε) vMid τ := not_lt.mpr (hc_dm_le.trans hxr.le)
      have hnm : ¬ x < charCurve1 (-ε) vMinus τ := not_lt.mpr (hc_m_le.trans hxr.le)
      by_cases hlt : vMinus < vMid
      · have hn3 : ¬ x < case3ShockCurve vMinus vMid vPlus ε τ :=
          not_lt.mpr ((hc3_le hlt).trans hxr.le)
        simp [hlt, hn3, hnd, hnp]
      · simp [hlt, hnm, hndm, hnd, hnp]
  refine ⟨hV_eq, ?_⟩
  rw [classicalRareSolW_def, classicalRareAuxW_def, hτ_eq]
  dsimp only
  rcases hx with hxl | hxr
  · rw [(hr.1 hxl).2]
    have hxL : x < leftContactCurve vMid vPlus ε τ := lt_of_lt_of_le hxl hL_ge
    simp only [hxL, ↓reduceIte]
    rcases hB with ⟨hvM, _⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [hvM.ne', ↓reduceIte]
      have hV_val : dampingFactor σ t * classicalRareAuxV vMinus vMid vPlus ε x τ =
          dampingFactor σ t * vMinus := by
        rw [← hτ_eq, ← classicalRareSolV_def, hV_eq, (hr.1 hxl).1]
      calc dampingFactor σ t * (wMinus / vMinus * classicalRareAuxV vMinus vMid vPlus ε x τ)
          = (wMinus / vMinus) * (dampingFactor σ t *
              classicalRareAuxV vMinus vMid vPlus ε x τ) := by ring
        _ = (wMinus / vMinus) * (dampingFactor σ t * vMinus) := by rw [hV_val]
        _ = dampingFactor σ t * wMinus := by field_simp [hvM.ne']
    · simp
  · rw [(hr.2 hxr).2]
    have hnL : ¬ x < leftContactCurve vMid vPlus ε τ := not_lt.mpr (hL_le.trans hxr.le)
    have hnJ : ¬ x < contactCurve2 ε vPlus τ := not_lt.mpr (hj_le.trans hxr.le)
    simp [hnL, hnJ]

/-- **Classical-Regime Whole-Space Finite-Horizon `L¹(ℝ × [0, T])` Stability (Remark 1)**:
in every classical wave-interaction regime (`isClassicalWaveInteraction`), since the perturbation
remains supported in a bounded spatial interval `[-ε, ε + Λ(T)]` on `[0, T]`, both components
`(perturbedRiemannSolV, perturbedRiemannSolWReg)` converge to `(riemannSolV, riemannSolWReg)` in
`L¹(ℝ × [0, T])` for every `T ≥ 0` as `ε → 0⁺`. -/
theorem tendsto_perturbedRiemannSol_L1_slab_classical {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus wMinus vMid wMid vPlus wPlus : ℝ)
    (hvMinus : 0 ≤ vMinus) (hvMid : 0 ≤ vMid) (hvPlus : 0 ≤ vPlus)
    (hclass : isClassicalWaveInteraction vMinus vMid vPlus) :
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x : ℝ,
        |perturbedRiemannSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t|)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun ε ↦ ∫ t in Icc 0 T, ∫ x : ℝ,
        |perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t -
          riemannSolWReg σ vMinus wMinus vPlus wPlus x t|)
        (𝓝[>] 0) (𝓝 0)) := by
  obtain ⟨hlocV, hlocW⟩ := tendsto_perturbedRiemannSol_L1_classical hσ vMinus wMinus vMid wMid
    vPlus wPlus hvMinus hvMid hvPlus hclass
  have hsupp : ∀ {T ε t : ℝ}, 0 ≤ T → ε ∈ Ioc (0 : ℝ) 1 → t ∈ Icc 0 T →
      let R := 1 + rescaledTime σ T
      (∀ x ∉ Icc (-R) R,
        |perturbedRiemannSolV σ vMinus vMid vPlus ε x t - riemannSolV σ vMinus vPlus x t| = 0 ∧
        |perturbedRiemannSolWReg σ vMinus wMinus vMid wMid vPlus wPlus ε x t -
          riemannSolWReg σ vMinus wMinus vPlus wPlus x t| = 0) := by
    intro T ε t hT hε ht R x hx
    have hτT : 0 ≤ rescaledTime σ T := (rescaledTime_nonneg_iff hσ).mpr hT
    have hτ_le : rescaledTime σ t ≤ rescaledTime σ T :=
      (strictMono_rescaledTime hσ).monotone ht.2
    have h_out : x < -ε ∨ ε + rescaledTime σ t < x := by
      dsimp only [R] at hx
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hxl | hxr
      · left; linarith [hε.2]
      · right; linarith [hε.2, hτ_le]
    rcases (isClassicalWaveInteraction_iff hvMinus hvMid hvPlus).mp hclass with hA | hB
    · have h1 := (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hA ε).1 x t
      have h2 := (perturbedRiemann_regimeA_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hA ε).2.1 x t
      obtain ⟨hV, hW⟩ := classicalShockSol_eq_riemannSol_outside hσ wMinus wMid wPlus
        hA.1 hA.2.1 hA.2.2 hε.1 ht.1 h_out
      simp [h1, h2, hV, hW]
    · have h1 := (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).1 x t
      have h2 := (perturbedRiemann_regimeB_eq hσ vMinus wMinus vMid wMid vPlus wPlus
        hvMinus hvMid hvPlus hB ε).2.1 x t
      obtain ⟨hV, hW⟩ := classicalRareSol_eq_riemannSol_outside hσ wMinus wMid wPlus
        hB hε.1 ht.1 h_out
      simp [h1, h2, hV, hW]
  refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · let R := 1 + rescaledTime σ T
    have hR : 0 ≤ R := by linarith [(rescaledTime_nonneg_iff hσ).mpr hT]
    refine (hlocV R T hR hT).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      (hsupp hT hε ht x hx).1
  · let R := 1 + rescaledTime σ T
    have hR : 0 ≤ R := by linarith [(rescaledTime_nonneg_iff hσ).mpr hT]
    refine (hlocW R T hR hT).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
    refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      (hsupp hT hε ht x hx).2

/-- **Global Spacetime `L¹(ℝ × [0, ∞))` Counterexample (Remark 1)**: when `h(t)` does not decay
(for instance `σ(t) ≡ 0`, so `h(t) ≡ 1`), global spacetime `L¹(ℝ × [0, ∞))` integrability of
`v_ε - v` fails for every `ε > 0` on the Case 1 data `(vMinus, vMid, vPlus) = (1, 2, 4)`, because
after `t_{*2} = 20 ε` the perturbed and unperturbed shocks propagate in parallel at constant spatial
separation `ε / 3`. -/
theorem not_integrableOn_global_spacetime_L1_zero_sigma {ε : ℝ} (hε : 0 < ε) :
    ¬ IntegrableOn (fun p : ℝ × ℝ ↦
      |perturbedRiemannSolV (fun _ ↦ 0) 1 2 4 ε p.1 p.2 -
        riemannSolV (fun _ ↦ 0) 1 4 p.1 p.2|) (Set.univ ×ˢ Set.Ici 0) := by
  intro hint
  let σ : ℝ → ℝ := fun _ ↦ 0
  have hσ : Continuous σ := continuous_const
  have hh : ∀ t : ℝ, dampingFactor σ t = 1 := fun t ↦ by
    simp [σ, dampingFactor_def]
  have hΛ : ∀ t : ℝ, rescaledTime σ t = t := fun t ↦ by
    simp [rescaledTime_def, hh]
  let F : ℝ × ℝ → ℝ := fun p ↦
    |perturbedRiemannSolV σ 1 2 4 ε p.1 p.2 - riemannSolV σ 1 4 p.1 p.2|
  have hF_nn : ∀ p : ℝ × ℝ, 0 ≤ F p := fun p ↦ abs_nonneg _
  let C : ℝ := ∫ p in Set.univ ×ˢ Set.Ici (0 : ℝ), F p
  let T : ℝ := 20 * ε + 2 * (max C 0 + 1) / ε
  let R : ℝ := T + ε + 1
  have hT_ge : 20 * ε ≤ T := by
    have hT_nn : 0 ≤ 2 * (max C 0 + 1) / ε := by positivity
    linarith [hT_nn]
  have hT0 : 0 ≤ T := by linarith
  have hR0 : 0 ≤ R := by linarith
  let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
  have hbox_sub : box ⊆ Set.univ ×ˢ Set.Ici 0 :=
    Set.prod_mono (Set.subset_univ _) (fun t ht ↦ ht.1)
  have hint_box : IntegrableOn F box := hint.mono_set hbox_sub
  have hbox_le : ∫ p in box, F p ≤ C :=
    setIntegral_mono_set hint (Eventually.of_forall hF_nn) (Eventually.of_forall hbox_sub)
  have hF_strip : ∀ t ∈ Icc (20 * ε) T, ∀ x ∈ Ico (t / 10) (t / 10 + ε / 3), F (x, t) = 3 := by
    intro t ht x hx
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hτ2 : case1Tau2 1 2 4 ε = 20 * ε := by rw [case1Tau2_def]; ring
    have hpost := (classicalShockSol_case1_post σ 0 0 0 (vMinus := 1) (vMid := 2) (vPlus := 4)
      (x := x) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε ht0
      (by rw [hΛ, hτ2]; exact ht.1)).1
    have hV_eq : perturbedRiemannSolV σ 1 2 4 ε x t =
        classicalShockSolV σ 1 2 4 ε x t :=
      (perturbedRiemann_regimeA_eq hσ 1 0 2 0 4 0 (by norm_num) (by norm_num) (by norm_num)
        ⟨by norm_num, by norm_num, by norm_num⟩ ε).1 x t
    have hs3 : case1Shock3X 1 2 4 ε (rescaledTime σ t) = t / 10 + ε / 3 := by
      rw [hΛ, case1Shock3X_eq_shockCurve1_zero_add ε t (by norm_num) (by norm_num) (by norm_num),
        shockCurve1_def]
      ring
    have hr_eq : riemannSolV σ 1 4 x t = 4 := by
      simp only [riemannSolV_def, show ¬ (4 : ℝ) < 1 by norm_num, ↓reduceIte, hh, hΛ,
        shockCurve1_def, not_lt.mpr (by linarith [hx.1] : 0 + t / ((1 + 1) * (1 + 4)) ≤ x)]
      norm_num
    have hp_eq : perturbedRiemannSolV σ 1 2 4 ε x t = 1 := by
      simp only [hV_eq, hpost, hs3, hh, hx.2, ↓reduceIte]; norm_num
    change |perturbedRiemannSolV σ 1 2 4 ε x t - riemannSolV σ 1 4 x t| = 3
    rw [hp_eq, hr_eq]; norm_num
  have hint_prod : IntegrableOn F box ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (Measure.volume_eq_prod ℝ ℝ) ▸ hint_box
  have h_iter : ∫ p in box, F p = ∫ t in Icc 0 T, ∫ x in Icc (-R) R, F (x, t) := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← setIntegral_prod_swap (Icc (-R) R) (Icc 0 T) F]
    exact setIntegral_prod _ hint_prod.swap
  have h_lower : (T - 20 * ε) * ε ≤ ∫ t in Icc 0 T, ∫ x in Icc (-R) R, F (x, t) := by
    have hint_t : IntegrableOn (fun t ↦ ∫ x in Icc (-R) R, F (x, t)) (Icc 0 T) := by
      have h1 : Integrable F ((volume.restrict (Icc (-R) R)).prod (volume.restrict (Icc 0 T))) := by
        rw [Measure.prod_restrict]; exact hint_prod
      exact h1.integral_prod_right
    have h_sub_int : IntegrableOn (fun t ↦ ∫ x in Icc (-R) R, F (x, t)) (Icc (20 * ε) T) :=
      hint_t.mono_set (Icc_subset_Icc_left (by positivity))
    have h1 : ∫ t in Icc (20 * ε) T, ∫ x in Icc (-R) R, F (x, t) ≤
        ∫ t in Icc 0 T, ∫ x in Icc (-R) R, F (x, t) :=
      setIntegral_mono_set hint_t
        (Eventually.of_forall fun t ↦ integral_nonneg fun x ↦ hF_nn (x, t))
        (Eventually.of_forall fun _ h ↦ Icc_subset_Icc_left (by positivity) h)
    have h2 : ∫ t in Icc (20 * ε) T, ε ≤
        ∫ t in Icc (20 * ε) T, ∫ x in Icc (-R) R, F (x, t) := by
      refine setIntegral_mono_on (integrableOn_const (C := ε) measure_Icc_lt_top.ne)
        h_sub_int measurableSet_Icc fun t ht ↦ ?_
      have hsub_x : Ico (t / 10) (t / 10 + ε / 3) ⊆ Icc (-R) R := fun x hx ↦
        ⟨by linarith [hx.1, ht.1, ht.2], by linarith [hx.2, ht.2]⟩
      have hF_fun : (fun x ↦ F (x, t)) =
          fun x ↦ |classicalShockSolV σ 1 2 4 ε x t - riemannSolV σ 1 4 x t| :=
        funext fun x ↦ by
          dsimp [F]
          rw [(perturbedRiemann_regimeA_eq hσ 1 0 2 0 4 0 (by norm_num) (by norm_num)
            (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ ε).1 x t]
      have hF_meas : Measurable (fun x ↦ F (x, t)) := by
        rw [hF_fun]
        exact continuous_abs.measurable.comp
          (((isLocallyBoundedOnHalfPlane_classicalShockSolV hσ (by norm_num : (0 : ℝ) < 1)
            (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4) ε).1.comp
            (measurable_id.prodMk measurable_const)).sub
            ((measurable_uncurry_riemannSolV hσ 1 4).comp
              (measurable_id.prodMk measurable_const)))
      have hint_x : IntegrableOn (fun x ↦ F (x, t)) (Icc (-R) R) := by
        refine (integrableOn_const (C := 5 + 4) measure_Icc_lt_top.ne).mono'
          hF_meas.aestronglyMeasurable.restrict ?_
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun x _ ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          have hb1 : |perturbedRiemannSolV σ 1 2 4 ε x t| ≤ 5 := by
            rw [(perturbedRiemann_regimeA_eq hσ 1 0 2 0 4 0 (by norm_num) (by norm_num)
              (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ ε).1 x t]
            have hbd := (classicalShockSolV_bounds hσ (vMinus := 1) (vMid := 2) (vPlus := 4)
              (by norm_num) (by norm_num) (by norm_num) ε x t).2
            rw [hh] at hbd; norm_num at hbd; linarith
          have hb2 : |riemannSolV σ 1 4 x t| ≤ 4 := by
            have hbd := abs_riemannSolV_le σ (vMinus := 1) (vPlus := 4) (by norm_num)
              (by norm_num) x t
            rw [hh] at hbd; norm_num at hbd; exact hbd
          exact (abs_sub _ _).trans (add_le_add hb1 hb2)
      have h_x_strip : ε ≤ ∫ x in Ico (t / 10) (t / 10 + ε / 3), F (x, t) := by
        rw [setIntegral_congr_fun measurableSet_Ico (fun x hx ↦ hF_strip t ht x hx),
          setIntegral_const, smul_eq_mul, Real.volume_real_Ico_of_le (by linarith)]
        linarith
      exact h_x_strip.trans (setIntegral_mono_set hint_x
        (Eventually.of_forall fun x ↦ hF_nn (x, t)) (Eventually.of_forall fun _ h ↦ hsub_x h))
    have hconst : ∫ t in Icc (20 * ε) T, ε = (T - 20 * ε) * ε := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hT_ge]
    linarith
  have h_eq_T : (T - 20 * ε) * ε = 2 * (max C 0 + 1) := by
    dsimp only [T]; field_simp [hε.ne']; ring
  linarith [le_max_left C 0, le_max_right C 0]

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

/-- **Joint Intended-Domain Non-Vacuity Witness**: instantiates the bounded-growth chromatography
damping rate `numericalSigma` (`0.0880 / (1 + max t 0) ^ 2`) jointly on the Case 1 classical shock
benchmark `(1, 2), (2, 3), (4, 1)` and the Case 7 delta-shock benchmark `(0, 2), (3, 1), (1, 3)`,
verifying positive interaction times, global Cauchy weak-solution existence, `M_loc` / `L¹_loc`
convergence, and strict positivity of the delta-shock singular weight. -/
theorem exists_nondegenerate_perturbedRiemann_witness :
    Continuous numericalSigma ∧
    Tendsto (rescaledTime numericalSigma) atTop atTop ∧
    (∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
      rescaledTime numericalSigma t₁ = shockRightTau1 2 4 (1 / 2) ∧
      rescaledTime numericalSigma t₂ = case1Tau2 1 2 4 (1 / 2)) ∧
    IsCauchyWeakSolution numericalSigma (perturbedInitV 1 2 4 (1 / 2))
      (perturbedInitW 2 3 1 (1 / 2)) (perturbedRiemannSolV numericalSigma 1 2 4 (1 / 2))
      (perturbedRiemannSolWMeasure continuous_numericalSigma 1 2 2 3 4 1
        (by norm_num) (by norm_num) (by norm_num) (1 / 2)) ∧
    (∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧
      rescaledTime numericalSigma t₁ = contactEntryTau 3 (1 / 2) ∧
      rescaledTime numericalSigma t₂ = contactExitTau 3 1 (1 / 2) ∧
      0 < case7DeltaWeight numericalSigma 2 3 1 (1 / 2) t₂) ∧
    IsCauchyWeakSolution numericalSigma (perturbedInitV 0 3 1 (1 / 2))
      (perturbedInitW 2 1 3 (1 / 2)) (perturbedRiemannSolV numericalSigma 0 3 1 (1 / 2))
      (perturbedRiemannSolWMeasure continuous_numericalSigma 0 2 3 1 1 3
        le_rfl (by norm_num) (by norm_num) (1 / 2)) := by
  obtain ⟨⟨t₁, ht₁, _⟩, ⟨t₂, ht₂, _⟩, hord, _, _⟩ := case1_benchmark_profile_time_ordering
  obtain ⟨⟨s₁, hs₁, _⟩, ⟨s₂, hs₂, _⟩, hord7, _⟩ := case7_benchmark_profile_time_ordering
  have h1 := hord t₁ t₂ ht₁.1 ht₁.2 ht₂.1 ht₂.2
  have h7 := hord7 s₁ s₂ hs₁.1 hs₁.2 hs₂.1 hs₂.2
  refine ⟨continuous_numericalSigma, tendsto_rescaledTime_numericalSigma_atTop,
    ⟨t₁, t₂, by linarith, by linarith, ht₁.2, ht₂.2⟩,
    isCauchyWeakSolution_perturbedRiemannSol continuous_numericalSigma 1 2 2 3 4 1 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨s₁, s₂, by linarith, by linarith, hs₁.2, hs₂.2, ?_⟩,
    isCauchyWeakSolution_perturbedRiemannSol continuous_numericalSigma 0 2 3 1 1 3 (1 / 2)
      le_rfl (by norm_num) (by norm_num) (by norm_num)⟩
  rw [(case7_benchmark_weights (hs₂.2.trans case7_benchmark_invariants.2.2.1)).1]
  exact mul_pos (by norm_num) (dampingFactor_pos numericalSigma s₂)

end Papers.arxiv_2607_29029
