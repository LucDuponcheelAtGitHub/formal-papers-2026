module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb A. Shaw, Dmitriy Y. Anistratov,
   "Hybrid Two-Level Transport Method with Solution Decomposition in Macro and Micro
   Components", arXiv:2607.01346v2, https://arxiv.org/abs/2607.01346. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_01346.Algorithm
public import Papers.arxiv_2607_01346.Continuous
public import Papers.arxiv_2607_01346.Discretization

import Mathlib.Tactic.Ring

/-!
# Algorithm 1 Closure Iteration and Correlated Monte Carlo Interface

Formalizes the multi-step Algorithm 1 closure iteration loop and the correlated weighted Monte
Carlo particle-history interface from Section 4 of Shaw and Anistratov (*Hybrid Two-Level
Transport Method with Solution Decomposition in Macro and Micro Components*, `arXiv:2607.01346v2`,
lines 269--299):

1. **Algorithm 1 closure-state iteration** (`HMMTClosureState`, `IsAdmissibleClosures`,
   `initHMMTClosureState`, `stepClosures`, `hmmtIterateAux`, `hmmtIterateState`,
   `hmmtIterateStep`, `hmmtIterate_stabilizes_of_fixedPoint`).
2. **Correlated weighted Monte Carlo particle-history interface** (`CorrelatedMCParticleSystem`,
   `correlatedMCMicroSolve`, `correlatedMCHMMTStep`, `correlatedMCMicroSolve_edgeMoment`,
   `correlatedMCHMMTStep_fixedPoint_transport_balance`).

## Source correspondence

* `Shaw-Anistratov-HTLT-method-MM-decomposition-2026-arXiv-v2.tex`:
  Section 4 (Algorithm 1 loop and correlated MC sampling, lines 269--299).

## Formalization Notes

* Multi-step iteration `hmmtIterateState` / `hmmtIterateStep` initializes at the isotropic closure
  state `(1/3, 1/3, -1/2, 1/2)` and propagates LOQD admissibility (`0 < E`, `0 < EBar`,
  `C_L < 0 < C_R`) across steps; `CorrelatedMCParticleSystem` abstracts fixed-seed particle-history
  kernels `kernel k ω` with macro-dependent signed particle weights `weight ΦBar Φ J k ω`.
-/

public section

namespace Papers.arxiv_2607_01346

open MeasureTheory Set

/-! ### 1. Multi-Step Algorithm 1 Closure Iteration -/

section AlgorithmIteration

/-- Pure closure state `(E, EBar, C_L, C_R)` carried between Algorithm 1 iterations. -/
@[ext] structure HMMTClosureState (I : ℕ) where
  /-- Cell-edge Eddington factors $E_j$. -/
  edgeEddington : Fin (I + 1) → ℝ
  /-- Cell-average Eddington factors $\bar E_i$. -/
  cellEddington : Fin I → ℝ
  /-- Left half-range boundary closure factor $C_L$. -/
  leftBC : ℝ
  /-- Right half-range boundary closure factor $C_R$. -/
  rightBC : ℝ

/-- LOQD admissibility predicate for an `HMMTClosureState`: positive Eddington factors and
incoming/outgoing boundary signs $C_L < 0 < C_R$. -/
@[expose] def IsAdmissibleClosures {I : ℕ} (st : HMMTClosureState I) : Prop :=
  (∀ j, 0 < st.edgeEddington j) ∧ (∀ i, 0 < st.cellEddington i) ∧
    st.leftBC < 0 ∧ 0 < st.rightBC

/-- Definitional unfolding of `IsAdmissibleClosures`. -/
theorem isAdmissibleClosures_def {I : ℕ} (st : HMMTClosureState I) :
    IsAdmissibleClosures st =
      ((∀ j, 0 < st.edgeEddington j) ∧ (∀ i, 0 < st.cellEddington i) ∧
        st.leftBC < 0 ∧ 0 < st.rightBC) := rfl

/-- Initial isotropic closure state $E^{(0)} = 1/3$, $C_L^{(0)} = -1/2$, $C_R^{(0)} = 1/2$
from Algorithm 1. -/
@[expose] noncomputable def initHMMTClosureState (I : ℕ) : HMMTClosureState I where
  edgeEddington := fun _ ↦ initEddington
  cellEddington := fun _ ↦ initEddington
  leftBC := initCL
  rightBC := initCR

/-- Definitional unfolding of `initHMMTClosureState`. -/
theorem initHMMTClosureState_def (I : ℕ) :
    initHMMTClosureState I = ⟨fun _ ↦ initEddington, fun _ ↦ initEddington, initCL, initCR⟩ :=
  rfl

/-- `initHMMTClosureState I` satisfies LOQD closure admissibility. -/
theorem initHMMTClosureState_admissible (I : ℕ) :
    IsAdmissibleClosures (initHMMTClosureState I) :=
  ⟨fun _ ↦ initEddington_pos, fun _ ↦ initEddington_pos, initCL_neg, initCR_pos⟩

/-- Extract the updated `HMMTClosureState` from an `HMMTStepResult`. -/
@[expose] def stepClosures {I : ℕ} (res : HMMTStepResult I) : HMMTClosureState I where
  edgeEddington := res.edgeEddington
  cellEddington := res.cellEddington
  leftBC := res.leftBC
  rightBC := res.rightBC

/-- Closure-state formula for `stepClosures (hmmtStep ...)`. -/
theorem stepClosures_hmmtStep {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ) (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ)) :
    let res := hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR microSolve
    let δψ := microSolve res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
    stepClosures res =
      { edgeEddington := exactDiscreteEdgeEddington res.edgeFluxMacro
          (fun j ↦ microEdgeMoment x δψ 0 j) (fun j ↦ microEdgeMoment x δψ 2 j)
        cellEddington := exactDiscreteCellEddington res.cellFluxMacro
          (fun i ↦ microCellMoment x δψ 0 i) (fun i ↦ microCellMoment x δψ 2 i)
        leftBC := discreteLeftBoundaryFactor (res.edgeFluxMacro 0) (res.edgeCurrent 0)
          (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) (∫ μ in (-1 : ℝ)..0, μ * δψ (x 0) μ)
        rightBC := discreteRightBoundaryFactor (res.edgeFluxMacro (Fin.last I))
          (res.edgeCurrent (Fin.last I)) (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last I)) μ)
          (∫ μ in (0 : ℝ)..1, μ * δψ (x (Fin.last I)) μ) } := by
  dsimp only
  rw [hmmtStep_def]
  rfl

/-- Auxiliary subtype recursion pairing each Algorithm 1 closure iterate with its admissibility
witness. -/
@[expose] noncomputable def hmmtIterateAux {I : ℕ} (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hadm : ∀ st : HMMTClosureState I, (hst : IsAdmissibleClosures st) →
      IsAdmissibleClosures (stepClosures (hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve))) :
    ℕ → { st : HMMTClosureState I // IsAdmissibleClosures st }
  | 0 => ⟨initHMMTClosureState I, initHMMTClosureState_admissible I⟩
  | ℓ + 1 =>
    let prev := hmmtIterateAux x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ
    let res := hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
      prev.1.edgeEddington prev.1.cellEddington prev.1.leftBC prev.1.rightBC
      hdx hσt hσs prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2 microSolve
    ⟨stepClosures res, hadm prev.1 prev.2⟩

/-- Closure state $(E^{(\ell)}, \bar E^{(\ell)}, C_L^{(\ell)}, C_R^{(\ell)})$ at iteration
$\ell$ of Algorithm 1. -/
@[expose] noncomputable def hmmtIterateState {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hadm : ∀ st : HMMTClosureState I, (hst : IsAdmissibleClosures st) →
      IsAdmissibleClosures (stepClosures (hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve)))
    (ℓ : ℕ) : HMMTClosureState I :=
  (hmmtIterateAux x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ).1

/-- Every iterate `hmmtIterateState` satisfies LOQD closure admissibility. -/
theorem hmmtIterateState_admissible {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hadm : ∀ st : HMMTClosureState I, (hst : IsAdmissibleClosures st) →
      IsAdmissibleClosures (stepClosures (hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve)))
    (ℓ : ℕ) :
    IsAdmissibleClosures
      (hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ) :=
  (hmmtIterateAux x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ).2

/-- Step-$\ell$ HMMT iterate result $(\Phi^{(\ell+1)}, \bar\Phi^{(\ell+1)}, J^{(\ell+1)}, \dots)$
of Algorithm 1. -/
@[expose] noncomputable def hmmtIterateStep {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hadm : ∀ st : HMMTClosureState I, (hst : IsAdmissibleClosures st) →
      IsAdmissibleClosures (stepClosures (hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve)))
    (ℓ : ℕ) : HMMTStepResult I :=
  let st := hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ
  let hst :=
    hmmtIterateState_admissible x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ
  hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
    st.edgeEddington st.cellEddington st.leftBC st.rightBC
    hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve

/-- At `ℓ = 0`, `hmmtIterateState` equals `initHMMTClosureState I`. -/
theorem hmmtIterateState_zero {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hadm : ∀ st : HMMTClosureState I, (hst : IsAdmissibleClosures st) →
      IsAdmissibleClosures (stepClosures (hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve))) :
    hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm 0 =
      initHMMTClosureState I := rfl

/-- Step recurrence for `hmmtIterateState`. -/
theorem hmmtIterateState_succ {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hadm : ∀ st : HMMTClosureState I, (hst : IsAdmissibleClosures st) →
      IsAdmissibleClosures (stepClosures (hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve)))
    (ℓ : ℕ) :
    hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm (ℓ + 1) =
      stepClosures
        (hmmtIterateStep x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ) :=
  rfl

/-- Fixed-point stabilization: once `hmmtIterateState` reaches a fixed point at iteration `ℓ`,
all subsequent iterates remain identical and satisfy `hmmtConverged ε` for every `ε ≥ 0`. -/
theorem hmmtIterate_stabilizes_of_fixedPoint {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (hadm : ∀ st : HMMTClosureState I, (hst : IsAdmissibleClosures st) →
      IsAdmissibleClosures (stepClosures (hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve)))
    (ℓ : ℕ)
    (hfp :
      let st := hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ
      let hst := hmmtIterateState_admissible x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs microSolve hadm ℓ
      IsHMMTFixedPoint x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve) :
    (∀ m : ℕ,
      hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm (ℓ + m) =
        hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ) ∧
    (∀ ε : ℝ, hmmtConverged ε
      (hmmtIterateStep x σt σs q φInPos jInPos φInNeg jInNeg
        hdx hσt hσs microSolve hadm ℓ).edgeFluxMacro
      (hmmtIterateStep x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve
        hadm (ℓ + 1)).edgeFluxMacro) := by
  let st := hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm ℓ
  have hstep1 :
      hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm (ℓ + 1) =
        st := by
    rw [hmmtIterateState_succ]
    rw [isHMMTFixedPoint_iff] at hfp
    rcases hfp with ⟨h1, h2, h3, h4⟩
    ext <;> dsimp only [stepClosures, hmmtIterateStep, st]
    · exact congrFun h1 _
    · exact congrFun h2 _
    · exact h3
    · exact h4
  have hconst : ∀ m : ℕ,
      hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve hadm (ℓ + m) =
        st := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hsucc :
          hmmtIterateState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve
              hadm (ℓ + (m + 1)) =
            stepClosures (hmmtIterateStep x σt σs q φInPos jInPos φInNeg jInNeg
              hdx hσt hσs microSolve hadm (ℓ + m)) := rfl
      have hadm_eq :
          hmmtIterateStep x σt σs q φInPos jInPos φInNeg jInNeg
              hdx hσt hσs microSolve hadm (ℓ + m) =
            hmmtIterateStep x σt σs q φInPos jInPos φInNeg jInNeg
              hdx hσt hσs microSolve hadm ℓ := by
        simp only [hmmtIterateStep, ih]
        dsimp only [st]
      rw [hsucc, hadm_eq]
      exact hstep1
  refine ⟨hconst, fun ε ↦ ?_⟩
  have hstep_eq :
      hmmtIterateStep x σt σs q φInPos jInPos φInNeg jInNeg
          hdx hσt hσs microSolve hadm (ℓ + 1) =
        hmmtIterateStep x σt σs q φInPos jInPos φInNeg jInNeg
          hdx hσt hσs microSolve hadm ℓ := by
    simp only [hmmtIterateStep, hstep1]
    dsimp only [st]
  rw [hstep_eq]
  exact hmmtConverged_refl ε _

end AlgorithmIteration

/-! ### 2. Correlated Weighted Monte Carlo Particle-History Interface -/

section CorrelatedMC

/-- Correlated weighted Monte Carlo particle-history system (Section 4, lines 294--299):
for a fixed random seed `ω : Ω`, the `N` particle history kernels `kernel k ω` remain fixed
across iterations while the macro-dependent particle weights `weight ΦBar Φ J k ω` vary with
the LOQD iterate `(ΦBar, Φ, J)`. -/
structure CorrelatedMCParticleSystem (I N : ℕ) (Ω : Type*) where
  /-- Fixed-seed particle history estimator kernel on `[0, X] × [-1, 1]`. -/
  kernel : Fin N → Ω → ℝ → ℝ → ℝ
  /-- Signed particle weight assigned from the macro LOQD iterate `(ΦBar, Φ, J)`. -/
  weight : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → Fin N → Ω → ℝ

/-- Micro transport solver induced by a `CorrelatedMCParticleSystem` at fixed seed `ω`. -/
@[expose] noncomputable def correlatedMCMicroSolve {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) :
    (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ) :=
  fun ΦBar Φ J t μ ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, sys.weight ΦBar Φ J k ω * sys.kernel k ω t μ

/-- Definitional unfolding of `correlatedMCMicroSolve`. -/
theorem correlatedMCMicroSolve_def {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (ΦBar : Fin I → ℝ)
    (Φ J : Fin (I + 1) → ℝ) (t μ : ℝ) :
    correlatedMCMicroSolve sys ω ΦBar Φ J t μ =
      (N : ℝ)⁻¹ * ∑ k : Fin N, sys.weight ΦBar Φ J k ω * sys.kernel k ω t μ := rfl

/-- Single HMMT step driven by a correlated weighted Monte Carlo ensemble at seed `ω`. -/
@[expose] noncomputable def correlatedMCHMMTStep {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R) :
    HMMTStepResult I :=
  hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
    hdx hσt hσs hE hEBar hCL hCR (correlatedMCMicroSolve sys ω)

/-- Definitional unfolding of `correlatedMCHMMTStep`. -/
theorem correlatedMCHMMTStep_def {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R) :
    correlatedMCHMMTStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR =
      hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
        hdx hσt hσs hE hEBar hCL hCR (correlatedMCMicroSolve sys ω) := rfl

/-- Edge angular moment of `correlatedMCMicroSolve` equals the weighted sample average of the
individual particle-history edge moments. -/
theorem correlatedMCMicroSolve_edgeMoment {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (ΦBar : Fin I → ℝ) (Φ J : Fin (I + 1) → ℝ) (n : ℕ) (j : Fin (I + 1))
    (hint : ∀ k : Fin N,
      IntervalIntegrable (fun μ ↦ μ ^ n * sys.kernel k ω (x j) μ) volume (-1) 1) :
    microEdgeMoment x (correlatedMCMicroSolve sys ω ΦBar Φ J) n j =
      (N : ℝ)⁻¹ *
        ∑ k : Fin N, sys.weight ΦBar Φ J k ω * microEdgeMoment x (sys.kernel k ω) n j := by
  rw [microEdgeMoment_def]
  have hrew : (fun μ ↦ μ ^ n * correlatedMCMicroSolve sys ω ΦBar Φ J (x j) μ) =
      fun μ ↦ (N : ℝ)⁻¹ *
        ∑ k : Fin N, sys.weight ΦBar Φ J k ω * (μ ^ n * sys.kernel k ω (x j) μ) := by
    ext μ; rw [correlatedMCMicroSolve_def, mul_left_comm, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, microEdgeMoment_def]
  · intro k _; exact (hint k).const_mul _

/-- Fixed-point particle balance for `correlatedMCHMMTStep` at a fixed random seed `ω`. -/
theorem correlatedMCHMMTStep_fixedPoint_transport_balance {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) {X : ℝ} {x : Fin (I + 1) → ℝ}
    {σt σs q : Fin I → ℝ} {ψInPos ψInNeg : ℝ → ℝ}
    {E : Fin (I + 1) → ℝ} {EBar : Fin I → ℝ} {C_L C_R : ℝ} (hmesh : IsSlabMesh X x)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (hfp : IsHMMTFixedPoint x σt σs q (inflowFluxPos ψInPos) (inflowCurrentPos ψInPos)
      (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg) E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR (correlatedMCMicroSolve sys ω))
    (δψx : Fin I → ℝ → ℝ → ℝ)
    (hmicro :
      let res := correlatedMCHMMTStep sys ω x σt σs q (inflowFluxPos ψInPos)
        (inflowCurrentPos ψInPos) (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg)
        E EBar C_L C_R hdx hσt hσs hE hEBar hCL hCR
      IsDiscreteMicroSolution x σt σs q res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
        ψInPos ψInNeg (correlatedMCMicroSolve sys ω res.cellFluxMacro res.edgeFluxMacro
          res.edgeCurrent) δψx)
    (hL_ne :
      let res := correlatedMCHMMTStep sys ω x σt σs q (inflowFluxPos ψInPos)
        (inflowCurrentPos ψInPos) (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg)
        E EBar C_L C_R hdx hσt hσs hE hEBar hCL hCR
      let δψ := correlatedMCMicroSolve sys ω res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
      (1 / 2 : ℝ) * res.edgeFluxMacro 0 - (3 / 4 : ℝ) * res.edgeCurrent 0 +
        (∫ μ in (-1 : ℝ)..0, δψ (x 0) μ) ≠ 0)
    (hR_ne :
      let res := correlatedMCHMMTStep sys ω x σt σs q (inflowFluxPos ψInPos)
        (inflowCurrentPos ψInPos) (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg)
        E EBar C_L C_R hdx hσt hσs hE hEBar hCL hCR
      let δψ := correlatedMCMicroSolve sys ω res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
      (1 / 2 : ℝ) * res.edgeFluxMacro (Fin.last I) + (3 / 4 : ℝ) * res.edgeCurrent (Fin.last I) +
        (∫ μ in (0 : ℝ)..1, δψ (x (Fin.last I)) μ) ≠ 0) :
    let res := correlatedMCHMMTStep sys ω x σt σs q (inflowFluxPos ψInPos)
      (inflowCurrentPos ψInPos) (inflowFluxNeg ψInNeg) (inflowCurrentNeg ψInNeg)
      E EBar C_L C_R hdx hσt hσs hE hEBar hCL hCR
    let δψ := correlatedMCMicroSolve sys ω res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent
    let jTot := fun j ↦ res.edgeCurrent j + particleCurrent δψ (x j)
    (∀ i, jTot i.succ - jTot i.castSucc +
      (σt i * cellWidth x i * res.cellFluxTotal i -
        σs i * cellWidth x i * res.cellFluxMacro i) = q i * cellWidth x i) ∧
    (jTot (Fin.last I) - jTot 0 + ∑ i, (σt i * cellWidth x i * res.cellFluxTotal i -
      σs i * cellWidth x i * res.cellFluxMacro i) = ∑ i, q i * cellWidth x i) ∧
    (jTot 0 = C_L * (res.edgeFluxTotal 0 - inflowFluxPos ψInPos) + inflowCurrentPos ψInPos) ∧
    (jTot (Fin.last I) =
      C_R * (res.edgeFluxTotal (Fin.last I) - inflowFluxNeg ψInNeg) + inflowCurrentNeg ψInNeg) := by
  have hbal := hmmt_fixedPoint_transport_balance hmesh hdx hσt hσs hE hEBar hCL hCR
    (correlatedMCMicroSolve sys ω) hfp δψx hmicro hL_ne hR_ne
  exact ⟨hbal.1, hbal.2.1, hbal.2.2.1, hbal.2.2.2.1⟩

/-- Cell angular moment of `correlatedMCMicroSolve` equals the weighted sample average of the
individual particle-history cell moments. -/
theorem correlatedMCMicroSolve_cellMoment {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (ΦBar : Fin I → ℝ) (Φ J : Fin (I + 1) → ℝ) (n : ℕ) (i : Fin I)
    (hμ : ∀ k : Fin N, ∀ t ∈ Set.uIcc (x i.castSucc) (x i.succ),
      IntervalIntegrable (fun μ ↦ μ ^ n * sys.kernel k ω t μ) volume (-1) 1)
    (ht : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ n * sys.kernel k ω t μ) volume (x i.castSucc) (x i.succ)) :
    microCellMoment x (correlatedMCMicroSolve sys ω ΦBar Φ J) n i =
      (N : ℝ)⁻¹ *
        ∑ k : Fin N, sys.weight ΦBar Φ J k ω * microCellMoment x (sys.kernel k ω) n i := by
  rw [microCellMoment_def]
  have hinner : ∀ t ∈ Set.uIcc (x i.castSucc) (x i.succ),
      (∫ μ in (-1 : ℝ)..1, μ ^ n * correlatedMCMicroSolve sys ω ΦBar Φ J t μ) =
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          sys.weight ΦBar Φ J k ω * ∫ μ in (-1 : ℝ)..1, μ ^ n * sys.kernel k ω t μ := by
    intro t htmem
    have hrew : (fun μ ↦ μ ^ n * correlatedMCMicroSolve sys ω ΦBar Φ J t μ) =
        fun μ ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
          sys.weight ΦBar Φ J k ω * (μ ^ n * sys.kernel k ω t μ) := by
      ext μ; rw [correlatedMCMicroSolve_def, mul_left_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · intro k _; exact (hμ k t htmem).const_mul _
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, microCellMoment_def]
    rw [mul_left_comm, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · intro k _; exact (ht k).const_mul _

/-- Total cell-average flux reconstructed by `correlatedMCHMMTStep` equals its macro cell flux
plus the macro-weighted sample average of the `N` particle-history cell moments. -/
theorem correlatedMCHMMTStep_cellFluxTotal {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (E : Fin (I + 1) → ℝ) (EBar : Fin I → ℝ) (C_L C_R : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (hE : ∀ j, 0 < E j) (hEBar : ∀ i, 0 < EBar i) (hCL : C_L < 0) (hCR : 0 < C_R)
    (i : Fin I)
    (hμ : ∀ k : Fin N, ∀ t ∈ Set.uIcc (x i.castSucc) (x i.succ),
      IntervalIntegrable (fun μ ↦ μ ^ 0 * sys.kernel k ω t μ) volume (-1) 1)
    (ht : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * sys.kernel k ω t μ) volume (x i.castSucc) (x i.succ)) :
    let res := correlatedMCHMMTStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg E EBar C_L C_R
      hdx hσt hσs hE hEBar hCL hCR
    res.cellFluxTotal i = res.cellFluxMacro i +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent k ω *
          microCellMoment x (sys.kernel k ω) 0 i := by
  rw [correlatedMCHMMTStep_def, hmmtStep_def]
  dsimp only
  rw [totalCellScalarFlux_def]
  congr 1
  exact correlatedMCMicroSolve_cellMoment sys ω x _ _ _ 0 i hμ ht

end CorrelatedMC

/-! ### 3. Orbit-Admissible Multi-Step Algorithm 1 Iteration -/

section OrbitIteration

/-- Auxiliary recursion for Algorithm 1 initialized at `(1/3, 1/3, -1/2, 1/2)` that advances to
`stepClosures res` whenever the updated closures remain LOQD-admissible along the orbit. -/
@[expose] noncomputable def hmmtOrbitAux {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ)) :
    ℕ → { st : HMMTClosureState I // IsAdmissibleClosures st }
  | 0 => ⟨initHMMTClosureState I, initHMMTClosureState_admissible I⟩
  | ℓ + 1 =>
    let prev := hmmtOrbitAux x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ
    let res := hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
      prev.1.edgeEddington prev.1.cellEddington prev.1.leftBC prev.1.rightBC
      hdx hσt hσs prev.2.1 prev.2.2.1 prev.2.2.2.1 prev.2.2.2.2 microSolve
    @dite _ (IsAdmissibleClosures (stepClosures res)) (Classical.propDecidable _)
      (fun hnext ↦ ⟨stepClosures res, hnext⟩) (fun _ ↦ prev)

/-- Closure state at iteration `ℓ` of the orbit-guarded Algorithm 1 loop. -/
@[expose] noncomputable def hmmtOrbitState {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (ℓ : ℕ) : HMMTClosureState I :=
  (hmmtOrbitAux x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ).1

/-- Every `hmmtOrbitState` is LOQD-admissible. -/
theorem hmmtOrbitState_admissible {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (ℓ : ℕ) :
    IsAdmissibleClosures
      (hmmtOrbitState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ) :=
  (hmmtOrbitAux x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ).2

/-- Step-`ℓ` HMMT output of the orbit-guarded Algorithm 1 loop. -/
@[expose] noncomputable def hmmtOrbitStep {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (ℓ : ℕ) : HMMTStepResult I :=
  let st := hmmtOrbitState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ
  let hst := hmmtOrbitState_admissible x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs
    microSolve ℓ
  hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
    st.edgeEddington st.cellEddington st.leftBC st.rightBC
    hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve

/-- Definitional unfolding of `hmmtOrbitStep`. -/
theorem hmmtOrbitStep_def {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (ℓ : ℕ) :
    hmmtOrbitStep x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ =
      let st := hmmtOrbitState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ
      let hst := hmmtOrbitState_admissible x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs
        microSolve ℓ
      hmmtStep x σt σs q φInPos jInPos φInNeg jInNeg
        st.edgeEddington st.cellEddington st.leftBC st.rightBC
        hdx hσt hσs hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 microSolve := rfl

/-- At `ℓ = 0`, `hmmtOrbitState` starts at `(1/3, 1/3, -1/2, 1/2)`. -/
theorem hmmtOrbitState_zero {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ)) :
    hmmtOrbitState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve 0 =
      initHMMTClosureState I := rfl

/-- When the step-`ℓ` closures are admissible, `hmmtOrbitState (ℓ + 1)` advances to
`stepClosures (hmmtOrbitStep ... ℓ)`. -/
theorem hmmtOrbitState_succ_of_admissible {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (ℓ : ℕ)
    (hnext : IsAdmissibleClosures
      (stepClosures (hmmtOrbitStep x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs
        microSolve ℓ))) :
    hmmtOrbitState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve (ℓ + 1) =
      stepClosures (hmmtOrbitStep x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs
        microSolve ℓ) := by
  classical
  dsimp only [hmmtOrbitState, hmmtOrbitAux]
  split_ifs with h
  · rfl
  · exact absurd hnext h

/-- The macro fields produced by `hmmtOrbitStep ... ℓ` solve the discrete LOQD equations with
closures `hmmtOrbitState ... ℓ`. -/
theorem hmmtOrbitStep_isDiscreteLOQDSolution {I : ℕ} (x : Fin (I + 1) → ℝ) (σt σs q : Fin I → ℝ)
    (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (microSolve : (Fin I → ℝ) → (Fin (I + 1) → ℝ) → (Fin (I + 1) → ℝ) → (ℝ → ℝ → ℝ))
    (ℓ : ℕ) :
    let st := hmmtOrbitState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ
    let res := hmmtOrbitStep x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs microSolve ℓ
    IsDiscreteLOQDSolution x σt σs q st.cellEddington st.edgeEddington st.leftBC st.rightBC
      φInPos jInPos φInNeg jInNeg res.edgeFluxMacro res.edgeCurrent res.cellFluxMacro :=
  hmmtStep_isDiscreteLOQDSolution x σt σs q φInPos jInPos φInNeg jInNeg _ _ _ _ hdx hσt hσs
    _ _ _ _ microSolve

/-- Multi-step Algorithm 1 closure state driven by a `CorrelatedMCParticleSystem` at seed `ω`. -/
@[expose] noncomputable def correlatedMCHMMTOrbitState {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (ℓ : ℕ) : HMMTClosureState I :=
  hmmtOrbitState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs
    (correlatedMCMicroSolve sys ω) ℓ

/-- Definitional unfolding of `correlatedMCHMMTOrbitState`. -/
theorem correlatedMCHMMTOrbitState_def {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (ℓ : ℕ) :
    correlatedMCHMMTOrbitState sys ω x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ =
      hmmtOrbitState x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs
        (correlatedMCMicroSolve sys ω) ℓ := rfl

/-- Multi-step Algorithm 1 step result driven by a `CorrelatedMCParticleSystem` at seed `ω`. -/
@[expose] noncomputable def correlatedMCHMMTOrbitStep {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (ℓ : ℕ) : HMMTStepResult I :=
  hmmtOrbitStep x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs
    (correlatedMCMicroSolve sys ω) ℓ

/-- Definitional unfolding of `correlatedMCHMMTOrbitStep`. -/
theorem correlatedMCHMMTOrbitStep_def {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (ℓ : ℕ) :
    correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs ℓ =
      hmmtOrbitStep x σt σs q φInPos jInPos φInNeg jInNeg hdx hσt hσs
        (correlatedMCMicroSolve sys ω) ℓ := rfl

/-- Total cell-average scalar flux reconstructed at step `ℓ` of `correlatedMCHMMTOrbitStep`
equals the macro LOQD cell flux plus the macro-weighted sample average of the particle-history
cell moments. -/
theorem correlatedMCHMMTOrbitStep_cellFluxTotal {I N : ℕ} {Ω : Type*}
    (sys : CorrelatedMCParticleSystem I N Ω) (ω : Ω) (x : Fin (I + 1) → ℝ)
    (σt σs q : Fin I → ℝ) (φInPos jInPos φInNeg jInNeg : ℝ)
    (hdx : ∀ i, 0 < cellWidth x i) (hσt : ∀ i, 0 < σt i) (hσs : ∀ i, σs i ≤ σt i)
    (ℓ : ℕ) (i : Fin I)
    (hμ : ∀ k : Fin N, ∀ t ∈ Set.uIcc (x i.castSucc) (x i.succ),
      IntervalIntegrable (fun μ ↦ μ ^ 0 * sys.kernel k ω t μ) volume (-1) 1)
    (ht : ∀ k : Fin N, IntervalIntegrable
      (fun t ↦ ∫ μ in (-1 : ℝ)..1, μ ^ 0 * sys.kernel k ω t μ) volume (x i.castSucc) (x i.succ)) :
    let res := correlatedMCHMMTOrbitStep sys ω x σt σs q φInPos jInPos φInNeg jInNeg
      hdx hσt hσs ℓ
    res.cellFluxTotal i = res.cellFluxMacro i +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        sys.weight res.cellFluxMacro res.edgeFluxMacro res.edgeCurrent k ω *
          microCellMoment x (sys.kernel k ω) 0 i := by
  dsimp only [correlatedMCHMMTOrbitStep, hmmtOrbitStep]
  exact correlatedMCHMMTStep_cellFluxTotal sys ω x σt σs q φInPos jInPos φInNeg jInNeg _ _ _ _
    hdx hσt hσs _ _ _ _ i hμ ht

end OrbitIteration

end Papers.arxiv_2607_01346
