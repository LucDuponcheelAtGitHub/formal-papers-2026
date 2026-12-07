module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prateek Prateek, Giuseppe Capobianco, Kai
   Partmann, Kerstin Weinberg, Michael Ortiz, Sigrid Leyendecker, "A variational framework for
   bond-based peridynamics with spatially varying horizons and its asynchronous time
   integration", arXiv:2608.23121 (v2), https://arxiv.org/abs/2608.23121. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_23121.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forced Discrete Variational Mechanics and Synchronous Velocity–Verlet

Formalization of Section 4.1 (`\label{sec:discrete_variational_mechanics}`, Eqs. (31)–(41)) of
Prateek et al. (`arXiv:2608.23121v2`), built on
`PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator` and
`Papers.«arxiv-2608.23121».Defs`:
1. Forced discrete variational mechanics (step-indexed and autonomous Lagrange–d'Alembert
   principle `↔` forced DEL, forced discrete Legendre transforms, momentum matching, zero-force
   reduction).
2. Peridynamic body pairing and Fréchet derivatives of `kineticEnergy` and
   `internalPotentialEnergy`.
3. Synchronous trapezoidal discrete Lagrangian (Eq. (39)), quadrature/indexing convention lemmas
   for Eqs. (40)–(41), and equivalence (`↔`) with synchronous Velocity–Verlet.
4. Discrete linear and 3D angular momentum conservation for conservative synchronous Velocity–Verlet
   plus a non-vacuity witness on `barRefPos` / `barHorizon`.

Checked under standard Lean axioms.

## Source correspondence
- `chapter/vi_section.tex`
  (`\label{sec:discrete_variational_mechanics}`): Equations (31)–(41).
-/

public section

namespace Papers.arxiv_2608_23121

open scoped BigOperators

/-! ### 1. Forced Discrete Variational Mechanics and Legendre Transforms -/

section ForcedHelpers

private lemma sum_by_parts_fin_dm {N : ℕ} (a b : Fin (N + 1) → ℝ) :
    (∑ j : Fin (N + 1), (a j + b j)) =
      a 0 + b (Fin.last N) + ∑ k : Fin N, (b k.castSucc + a k.succ) := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Finset.sum_add_distrib]
  ring

private lemma exists_seq_of_match_dm {α : Type*} [Zero α] {N : ℕ} (mMinus mPlus : Fin N → α) :
    (∀ (j : Fin N) (hj : j.1 + 1 < N), mPlus j = mMinus ⟨j.1 + 1, hj⟩) ↔
      ∃ p : Fin (N + 1) → α,
        ∀ j : Fin N, p j.castSucc = mMinus j ∧ p j.succ = mPlus j := by
  constructor
  · intro hmatch
    refine ⟨fun i ↦ if hi : i.1 < N then mMinus ⟨i.1, hi⟩
      else if _ : 0 < N then mPlus ⟨N - 1, by omega⟩ else 0,
      fun j ↦ ⟨by simp only [Fin.val_castSucc, j.2, ↓reduceDIte], ?_⟩⟩
    by_cases hj : j.1 + 1 < N
    · simp only [Fin.val_succ, hj, ↓reduceDIte]; exact (hmatch j hj).symm
    · have hN : 0 < N := by omega
      have hjN : j.1 = N - 1 := by omega
      simp only [Fin.val_succ, hj, ↓reduceDIte, hN]; congr 1; exact Fin.ext hjN.symm
  · rintro ⟨p, hp⟩ j hj
    let j' : Fin N := ⟨j.1 + 1, hj⟩
    exact (hp j).2.symm.trans ((Fin.ext rfl : j'.castSucc = j.succ) ▸ (hp j').1)

private lemma sum_fin_single_succ_dm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℕ} (F : Fin M → StrongDual ℝ E) {j : Fin (M + 1)} (hj : j.1 + 1 < M + 1) (v : E) :
    (∑ k : Fin M, F k ((Pi.single j.succ v : Fin (M + 2) → E) k.castSucc.succ)) =
      F ⟨j.1, by omega⟩ v := by
  let k₀ : Fin M := ⟨j.1, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · rw [(Fin.ext rfl : k₀.castSucc.succ = j.succ), Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne (fun h ↦ hk (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))), map_zero]
  · intro hk0; exact absurd (Finset.mem_univ k₀) hk0

private lemma hasDerivAt_twoPoint_perturbation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ld : E → E → ℝ} {q₀ q₁ : E} (δq₀ δq₁ : E)
    (hLd : DifferentiableAt ℝ (Function.uncurry Ld) (q₀, q₁)) :
    HasDerivAt (fun ε : ℝ ↦ Ld (q₀ + ε • δq₀) (q₁ + ε • δq₁))
      (fderiv ℝ (fun x ↦ Ld x q₁) q₀ δq₀ + fderiv ℝ (fun y ↦ Ld q₀ y) q₁ δq₁) 0 := by
  let f : E × E → ℝ := Function.uncurry Ld
  have hL : HasFDerivAt f (fderiv ℝ f (q₀, q₁)) (q₀, q₁) := hLd.hasFDerivAt
  have h1 := hL.comp q₀ ((hasFDerivAt_id (𝕜 := ℝ) q₀).prodMk (hasFDerivAt_const q₁ q₀))
  have h2 := hL.comp q₁ ((hasFDerivAt_const q₀ q₁).prodMk (hasFDerivAt_id (𝕜 := ℝ) q₁))
  have hcurve : HasDerivAt (fun ε : ℝ ↦ (q₀ + ε • δq₀, q₁ + ε • δq₁)) (δq₀, δq₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δq₀, δq₁)).const_add (q₀, q₁)
  have hL' : HasFDerivAt f (fderiv ℝ f (q₀, q₁))
      ((fun ε : ℝ ↦ (q₀ + ε • δq₀, q₁ + ε • δq₁)) 0) := by simpa using hL
  have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hL' hcurve
  change HasDerivAt (fun ε : ℝ ↦ Ld (q₀ + ε • δq₀) (q₁ + ε • δq₁)) _ 0 at hcomp
  convert hcomp using 1
  have hf1 : fderiv ℝ (fun x ↦ Ld x q₁) q₀ = _ := h1.fderiv
  have hf2 : fderiv ℝ (fun y ↦ Ld q₀ y) q₁ = _ := h2.fderiv
  rw [hf1, hf2]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

end ForcedHelpers

section StepForcedVariational
variable {E : Type*}

/-- Step-indexed two-point discrete action sum $\sum_{k=0}^{N-1} L_{d,k}(q_k, q_{k+1})$. -/
def stepDiscreteActionSum (Ld : ℕ → E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) : ℝ :=
  ∑ j : Fin N, Ld j.1 (q j.castSucc) (q j.succ)
lemma stepDiscreteActionSum_def (Ld : ℕ → E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) :
    stepDiscreteActionSum Ld q = ∑ j : Fin N, Ld j.1 (q j.castSucc) (q j.succ) := by
  unfold stepDiscreteActionSum; rfl
@[simp, grind =] lemma stepDiscreteActionSum_zero (Ld : ℕ → E → E → ℝ) (q : Fin 1 → E) :
    stepDiscreteActionSum Ld q = 0 := by simp [stepDiscreteActionSum_def]
theorem stepDiscreteActionSum_const (Ld : E → E → ℝ) {N : ℕ} (q : Fin (N + 1) → E) :
    stepDiscreteActionSum (fun _ ↦ Ld) q = VariationalIntegrator.discreteActionSum Ld q := by
  rw [stepDiscreteActionSum_def, VariationalIntegrator.discreteActionSum_def]

section NormedForced
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Step-indexed discrete virtual work (Eq. (34)). -/
def stepForcedVirtualWork (fMinus fPlus : ℕ → E → E → StrongDual ℝ E) {N : ℕ}
    (q δq : Fin (N + 1) → E) : ℝ :=
  ∑ j : Fin N, (fMinus j.1 (q j.castSucc) (q j.succ) (δq j.castSucc) +
    fPlus j.1 (q j.castSucc) (q j.succ) (δq j.succ))
lemma stepForcedVirtualWork_def (fMinus fPlus : ℕ → E → E → StrongDual ℝ E) {N : ℕ}
    (q δq : Fin (N + 1) → E) : stepForcedVirtualWork fMinus fPlus q δq =
      ∑ j : Fin N, (fMinus j.1 (q j.castSucc) (q j.succ) (δq j.castSucc) +
        fPlus j.1 (q j.castSucc) (q j.succ) (δq j.succ)) := by
  unfold stepForcedVirtualWork; rfl
@[simp, grind =] lemma stepForcedVirtualWork_zero_forces {N : ℕ} (q δq : Fin (N + 1) → E) :
    stepForcedVirtualWork (0 : ℕ → E → E → StrongDual ℝ E) 0 q δq = 0 := by
  simp [stepForcedVirtualWork_def]

/-- Step-indexed forced discrete Euler–Lagrange equations (Eq. (36)). -/
def IsStepForcedDiscreteEulerLagrange (Ld : ℕ → E → E → ℝ)
    (fMinus fPlus : ℕ → E → E → StrongDual ℝ E) {N : ℕ} (q : Fin (N + 1) → E) : Prop :=
  ∀ (j : Fin N) (hj : j.1 + 1 < N),
    fderiv ℝ (fun y ↦ Ld j.1 (q j.castSucc) y) (q j.succ) +
      fderiv ℝ (fun x ↦ Ld (j.1 + 1) x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) +
      fPlus j.1 (q j.castSucc) (q j.succ) +
      fMinus (j.1 + 1) (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0
@[simp, grind =] lemma isStepForcedDiscreteEulerLagrange_iff {Ld : ℕ → E → E → ℝ}
    {fMinus fPlus : ℕ → E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E} :
    IsStepForcedDiscreteEulerLagrange Ld fMinus fPlus q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        fderiv ℝ (fun y ↦ Ld j.1 (q j.castSucc) y) (q j.succ) +
          fderiv ℝ (fun x ↦ Ld (j.1 + 1) x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) +
          fPlus j.1 (q j.castSucc) (q j.succ) +
          fMinus (j.1 + 1) (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0 := Iff.rfl

/-- Step-indexed forced left discrete Legendre transform (Eq. (37)). -/
noncomputable def stepForcedDiscreteMomentumMinus (Ld : ℕ → E → E → ℝ)
    (fMinus : ℕ → E → E → StrongDual ℝ E) (k : ℕ) (q₀ q₁ : E) : StrongDual ℝ E :=
  VariationalIntegrator.discreteMomentumMinus (Ld k) q₀ q₁ - fMinus k q₀ q₁
lemma stepForcedDiscreteMomentumMinus_def (Ld : ℕ → E → E → ℝ)
    (fMinus : ℕ → E → E → StrongDual ℝ E) (k : ℕ) (q₀ q₁ : E) :
    stepForcedDiscreteMomentumMinus Ld fMinus k q₀ q₁ =
      VariationalIntegrator.discreteMomentumMinus (Ld k) q₀ q₁ - fMinus k q₀ q₁ := by
  unfold stepForcedDiscreteMomentumMinus; rfl
@[simp, grind =] lemma stepForcedDiscreteMomentumMinus_apply (Ld : ℕ → E → E → ℝ)
    (fMinus : ℕ → E → E → StrongDual ℝ E) (k : ℕ) (q₀ q₁ v : E) :
    stepForcedDiscreteMomentumMinus Ld fMinus k q₀ q₁ v =
      -fderiv ℝ (fun x ↦ Ld k x q₁) q₀ v - fMinus k q₀ q₁ v := by
  rw [stepForcedDiscreteMomentumMinus_def, sub_apply,
    VariationalIntegrator.discreteMomentumMinus_apply]

/-- Step-indexed forced right discrete Legendre transform (Eq. (38)). -/
noncomputable def stepForcedDiscreteMomentumPlus (Ld : ℕ → E → E → ℝ)
    (fPlus : ℕ → E → E → StrongDual ℝ E) (k : ℕ) (q₀ q₁ : E) : StrongDual ℝ E :=
  VariationalIntegrator.discreteMomentumPlus (Ld k) q₀ q₁ + fPlus k q₀ q₁
lemma stepForcedDiscreteMomentumPlus_def (Ld : ℕ → E → E → ℝ)
    (fPlus : ℕ → E → E → StrongDual ℝ E) (k : ℕ) (q₀ q₁ : E) :
    stepForcedDiscreteMomentumPlus Ld fPlus k q₀ q₁ =
      VariationalIntegrator.discreteMomentumPlus (Ld k) q₀ q₁ + fPlus k q₀ q₁ := by
  unfold stepForcedDiscreteMomentumPlus; rfl
@[simp, grind =] lemma stepForcedDiscreteMomentumPlus_apply (Ld : ℕ → E → E → ℝ)
    (fPlus : ℕ → E → E → StrongDual ℝ E) (k : ℕ) (q₀ q₁ v : E) :
    stepForcedDiscreteMomentumPlus Ld fPlus k q₀ q₁ v =
      fderiv ℝ (fun y ↦ Ld k q₀ y) q₁ v + fPlus k q₀ q₁ v := by
  rw [stepForcedDiscreteMomentumPlus_def, add_apply,
    VariationalIntegrator.discreteMomentumPlus_apply]

/-- First variation of `stepDiscreteActionSum` plus `stepForcedVirtualWork` on `N + 1` panels. -/
theorem hasDerivAt_stepDiscreteActionSum_add_virtualWork {Ld : ℕ → E → E → ℝ}
    (fMinus fPlus : ℕ → E → E → StrongDual ℝ E) {N : ℕ} (q δq : Fin (N + 2) → E)
    (hLd : ∀ j : Fin (N + 1),
      DifferentiableAt ℝ (Function.uncurry (Ld j.1)) (q j.castSucc, q j.succ)) :
    HasDerivAt (fun ε : ℝ ↦ stepDiscreteActionSum Ld (fun i ↦ q i + ε • δq i) +
        ε * stepForcedVirtualWork fMinus fPlus q δq)
      (-stepForcedDiscreteMomentumMinus Ld fMinus 0 (q 0) (q 1) (δq 0) +
        stepForcedDiscreteMomentumPlus Ld fPlus N (q (Fin.last N).castSucc)
          (q (Fin.last (N + 1))) (δq (Fin.last (N + 1))) +
        ∑ k : Fin N, (fderiv ℝ (fun y ↦ Ld k.1 (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
          fderiv ℝ (fun x ↦ Ld (k.1 + 1) x (q k.succ.succ)) (q k.castSucc.succ) +
          fPlus k.1 (q k.castSucc.castSucc) (q k.castSucc.succ) +
          fMinus (k.1 + 1) (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ)) 0 := by
  have hS : HasDerivAt (fun ε : ℝ ↦ stepDiscreteActionSum Ld (fun i ↦ q i + ε • δq i))
      (∑ j : Fin (N + 1), (fderiv ℝ (fun x ↦ Ld j.1 x (q j.succ)) (q j.castSucc) (δq j.castSucc) +
        fderiv ℝ (fun y ↦ Ld j.1 (q j.castSucc) y) (q j.succ) (δq j.succ))) 0 := by
    simp only [stepDiscreteActionSum_def]
    exact HasDerivAt.fun_sum fun (j : Fin (N + 1)) _ ↦
      hasDerivAt_twoPoint_perturbation (δq j.castSucc) (δq j.succ) (hLd j)
  have hW : HasDerivAt (fun ε : ℝ ↦ ε * stepForcedVirtualWork fMinus fPlus q δq)
      (stepForcedVirtualWork fMinus fPlus q δq) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
  convert hS.fun_add hW using 1
  rw [stepForcedVirtualWork_def, ← Finset.sum_add_distrib]
  have hpair :
      (∑ j : Fin (N + 1),
        ((fderiv ℝ (fun x ↦ Ld j.1 x (q j.succ)) (q j.castSucc) (δq j.castSucc) +
            fderiv ℝ (fun y ↦ Ld j.1 (q j.castSucc) y) (q j.succ) (δq j.succ)) +
          (fMinus j.1 (q j.castSucc) (q j.succ) (δq j.castSucc) +
            fPlus j.1 (q j.castSucc) (q j.succ) (δq j.succ)))) =
      ∑ j : Fin (N + 1),
        ((fderiv ℝ (fun x ↦ Ld j.1 x (q j.succ)) (q j.castSucc) +
            fMinus j.1 (q j.castSucc) (q j.succ)) (δq j.castSucc) +
          (fderiv ℝ (fun y ↦ Ld j.1 (q j.castSucc) y) (q j.succ) +
            fPlus j.1 (q j.castSucc) (q j.succ)) (δq j.succ)) :=
    Finset.sum_congr rfl fun j _ ↦ by simp only [add_apply]; ring
  rw [hpair, sum_by_parts_fin_dm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun k _ ↦ ?_)
  · simp only [Fin.val_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      stepForcedDiscreteMomentumMinus_apply, add_apply]; ring
  · simp only [Fin.val_last, Fin.succ_last, stepForcedDiscreteMomentumPlus_apply, add_apply]
  · simp only [Fin.val_castSucc, Fin.val_succ, Fin.succ_castSucc, add_apply]; ring

/-- Step-indexed Forced Discrete Lagrange–d'Alembert Principle (Eq. (35) `↔` Eq. (36)). -/
theorem stepForcedDiscreteLagrangeDAlembert_iff {Ld : ℕ → E → E → ℝ}
    {fMinus fPlus : ℕ → E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N,
      DifferentiableAt ℝ (Function.uncurry (Ld j.1)) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → E, VariationalIntegrator.IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ stepDiscreteActionSum Ld (fun i ↦ q i + ε • δq i))
        (-stepForcedVirtualWork fMinus fPlus q δq) 0) ↔
      IsStepForcedDiscreteEulerLagrange Ld fMinus fPlus q := by
  cases N with
  | zero =>
    refine ⟨fun _ j _ ↦ Fin.elim0 j, fun _ _ _ ↦ ?_⟩
    simp only [stepDiscreteActionSum_zero, stepForcedVirtualWork_def, Finset.univ_eq_empty,
      Finset.sum_empty, neg_zero]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  | succ M =>
    have hvar : ∀ δq : Fin (M + 2) → E, VariationalIntegrator.IsFixedEndpointVariation δq →
        HasDerivAt (fun ε : ℝ ↦ stepDiscreteActionSum Ld (fun i ↦ q i + ε • δq i) +
            ε * stepForcedVirtualWork fMinus fPlus q δq)
          (∑ k : Fin M, (fderiv ℝ (fun y ↦ Ld k.1 (q k.castSucc.castSucc) y) (q k.castSucc.succ) +
            fderiv ℝ (fun x ↦ Ld (k.1 + 1) x (q k.succ.succ)) (q k.castSucc.succ) +
            fPlus k.1 (q k.castSucc.castSucc) (q k.castSucc.succ) +
            fMinus (k.1 + 1) (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ)) 0 :=
      fun δq hfix ↦ by
        have h := hasDerivAt_stepDiscreteActionSum_add_virtualWork fMinus fPlus q δq hLd
        rw [hfix.1, hfix.2, map_zero, map_zero, neg_zero, add_zero, zero_add] at h; exact h
    constructor
    · intro hstat j hj; ext v
      have hfix : VariationalIntegrator.IsFixedEndpointVariation
          (Pi.single j.succ v : Fin (M + 2) → E) :=
        VariationalIntegrator.isFixedEndpointVariation_single
          (by simp [Fin.val_succ]) (by simpa [Fin.val_succ] using hj) v
      have hW : HasDerivAt (fun ε : ℝ ↦ ε * stepForcedVirtualWork fMinus fPlus q
          (Pi.single j.succ v)) (stepForcedVirtualWork fMinus fPlus q (Pi.single j.succ v)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
      have heq := (hvar (Pi.single j.succ v) hfix).unique
        (by simpa only [neg_add_cancel] using (hstat (Pi.single j.succ v) hfix).fun_add hW)
      rw [sum_fin_single_succ_dm _ hj v] at heq
      simpa [(Fin.ext rfl : (⟨j.1, by omega⟩ : Fin M).castSucc = j),
        (Fin.ext rfl : (⟨j.1, by omega⟩ : Fin M).succ = (⟨j.1 + 1, hj⟩ : Fin (M + 1))),
        (Fin.ext rfl : (⟨j.1, by omega⟩ : Fin M).succ.succ = (⟨j.1 + 2, by omega⟩ : Fin (M + 2)))]
        using heq
    · intro hel δq hfix
      have h0 : (∑ k : Fin M, (fderiv ℝ (fun y ↦ Ld k.1 (q k.castSucc.castSucc) y)
          (q k.castSucc.succ) + fderiv ℝ (fun x ↦ Ld (k.1 + 1) x (q k.succ.succ))
          (q k.castSucc.succ) + fPlus k.1 (q k.castSucc.castSucc) (q k.castSucc.succ) +
          fMinus (k.1 + 1) (q k.castSucc.succ) (q k.succ.succ)) (δq k.castSucc.succ)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hk := k.isLt
          have hkel := hel k.castSucc (by simp only [Fin.val_castSucc]; omega)
          simp only [Fin.val_castSucc] at hkel
          rw [(Fin.ext rfl : (⟨k.1 + 2, by omega⟩ : Fin (M + 2)) = k.succ.succ)] at hkel
          rw [hkel, zero_apply]
      have hsum := hvar δq hfix; rw [h0] at hsum
      have hW : HasDerivAt (fun ε : ℝ ↦ ε * stepForcedVirtualWork fMinus fPlus q δq)
          (stepForcedVirtualWork fMinus fPlus q δq) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
      simpa [add_sub_cancel_right] using hsum.fun_sub hW

/-- Step-indexed forced DEL equations hold iff `p^{k,+} = p^{k,-}` at every interior node. -/
theorem isStepForcedDiscreteEulerLagrange_iff_momentum_match (Ld : ℕ → E → E → ℝ)
    (fMinus fPlus : ℕ → E → E → StrongDual ℝ E) {N : ℕ} (q : Fin (N + 1) → E) :
    IsStepForcedDiscreteEulerLagrange Ld fMinus fPlus q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        stepForcedDiscreteMomentumPlus Ld fPlus j.1 (q j.castSucc) (q j.succ) =
          stepForcedDiscreteMomentumMinus Ld fMinus (j.1 + 1)
            (q j.succ) (q ⟨j.1 + 2, by omega⟩) := by
  simp only [isStepForcedDiscreteEulerLagrange_iff, stepForcedDiscreteMomentumPlus_def,
    stepForcedDiscreteMomentumMinus_def, VariationalIntegrator.discreteMomentumPlus_def,
    VariationalIntegrator.discreteMomentumMinus_def]
  refine forall₂_congr fun j hj ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← sub_eq_zero]; convert h using 1; abel
  · rw [← sub_eq_zero] at h; convert h using 1; abel

/-- Step-indexed forced DEL equations hold iff there exists a matching momentum sequence. -/
theorem isStepForcedDiscreteEulerLagrange_iff_exists_momentum (Ld : ℕ → E → E → ℝ)
    (fMinus fPlus : ℕ → E → E → StrongDual ℝ E) {N : ℕ} (q : Fin (N + 1) → E) :
    IsStepForcedDiscreteEulerLagrange Ld fMinus fPlus q ↔
      ∃ p : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
        p j.castSucc = stepForcedDiscreteMomentumMinus Ld fMinus j.1 (q j.castSucc) (q j.succ) ∧
        p j.succ = stepForcedDiscreteMomentumPlus Ld fPlus j.1 (q j.castSucc) (q j.succ) :=
  (isStepForcedDiscreteEulerLagrange_iff_momentum_match Ld fMinus fPlus q).trans
    (exists_seq_of_match_dm
      (fun j ↦ stepForcedDiscreteMomentumMinus Ld fMinus j.1 (q j.castSucc) (q j.succ))
      (fun j ↦ stepForcedDiscreteMomentumPlus Ld fPlus j.1 (q j.castSucc) (q j.succ)))

end NormedForced
end StepForcedVariational

section AutonomousForcedVariational
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Autonomous discrete virtual work over all panels. -/
def forcedVirtualWork (fMinus fPlus : E → E → StrongDual ℝ E) {N : ℕ}
    (q δq : Fin (N + 1) → E) : ℝ :=
  stepForcedVirtualWork (fun _ ↦ fMinus) (fun _ ↦ fPlus) q δq
lemma forcedVirtualWork_def (fMinus fPlus : E → E → StrongDual ℝ E) {N : ℕ}
    (q δq : Fin (N + 1) → E) : forcedVirtualWork fMinus fPlus q δq =
      ∑ j : Fin N, (fMinus (q j.castSucc) (q j.succ) (δq j.castSucc) +
        fPlus (q j.castSucc) (q j.succ) (δq j.succ)) := by
  unfold forcedVirtualWork; rw [stepForcedVirtualWork_def]
@[simp, grind =] lemma forcedVirtualWork_zero_forces {N : ℕ} (q δq : Fin (N + 1) → E) :
    forcedVirtualWork (0 : E → E → StrongDual ℝ E) 0 q δq = 0 := by simp [forcedVirtualWork_def]

/-- Autonomous forced discrete Euler–Lagrange equations (Eq. (36)). -/
def IsForcedDiscreteEulerLagrange (Ld : E → E → ℝ) (fMinus fPlus : E → E → StrongDual ℝ E)
    {N : ℕ} (q : Fin (N + 1) → E) : Prop :=
  IsStepForcedDiscreteEulerLagrange (fun _ ↦ Ld) (fun _ ↦ fMinus) (fun _ ↦ fPlus) q
@[simp, grind =] lemma isForcedDiscreteEulerLagrange_iff {Ld : E → E → ℝ}
    {fMinus fPlus : E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E} :
    IsForcedDiscreteEulerLagrange Ld fMinus fPlus q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        fderiv ℝ (fun y ↦ Ld (q j.castSucc) y) (q j.succ) +
          fderiv ℝ (fun x ↦ Ld x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) +
          fPlus (q j.castSucc) (q j.succ) +
          fMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0 := Iff.rfl

/-- Autonomous forced left discrete Legendre transform (Eq. (37)). -/
noncomputable def forcedDiscreteMomentumMinus (Ld : E → E → ℝ)
    (fMinus : E → E → StrongDual ℝ E) (q₀ q₁ : E) : StrongDual ℝ E :=
  stepForcedDiscreteMomentumMinus (fun _ ↦ Ld) (fun _ ↦ fMinus) 0 q₀ q₁
lemma forcedDiscreteMomentumMinus_def (Ld : E → E → ℝ)
    (fMinus : E → E → StrongDual ℝ E) (q₀ q₁ : E) :
    forcedDiscreteMomentumMinus Ld fMinus q₀ q₁ =
      VariationalIntegrator.discreteMomentumMinus Ld q₀ q₁ - fMinus q₀ q₁ := by
  unfold forcedDiscreteMomentumMinus; rw [stepForcedDiscreteMomentumMinus_def]
@[simp, grind =] lemma forcedDiscreteMomentumMinus_apply (Ld : E → E → ℝ)
    (fMinus : E → E → StrongDual ℝ E) (q₀ q₁ v : E) :
    forcedDiscreteMomentumMinus Ld fMinus q₀ q₁ v =
      -fderiv ℝ (fun x ↦ Ld x q₁) q₀ v - fMinus q₀ q₁ v := by
  rw [forcedDiscreteMomentumMinus_def, sub_apply, VariationalIntegrator.discreteMomentumMinus_apply]

/-- Autonomous forced right discrete Legendre transform (Eq. (38)). -/
noncomputable def forcedDiscreteMomentumPlus (Ld : E → E → ℝ)
    (fPlus : E → E → StrongDual ℝ E) (q₀ q₁ : E) : StrongDual ℝ E :=
  stepForcedDiscreteMomentumPlus (fun _ ↦ Ld) (fun _ ↦ fPlus) 0 q₀ q₁
lemma forcedDiscreteMomentumPlus_def (Ld : E → E → ℝ)
    (fPlus : E → E → StrongDual ℝ E) (q₀ q₁ : E) :
    forcedDiscreteMomentumPlus Ld fPlus q₀ q₁ =
      VariationalIntegrator.discreteMomentumPlus Ld q₀ q₁ + fPlus q₀ q₁ := by
  unfold forcedDiscreteMomentumPlus; rw [stepForcedDiscreteMomentumPlus_def]
@[simp, grind =] lemma forcedDiscreteMomentumPlus_apply (Ld : E → E → ℝ)
    (fPlus : E → E → StrongDual ℝ E) (q₀ q₁ v : E) :
    forcedDiscreteMomentumPlus Ld fPlus q₀ q₁ v =
      fderiv ℝ (fun y ↦ Ld q₀ y) q₁ v + fPlus q₀ q₁ v := by
  rw [forcedDiscreteMomentumPlus_def, add_apply, VariationalIntegrator.discreteMomentumPlus_apply]

/-- Forced Discrete Lagrange–d'Alembert Principle (Eq. (35) `↔` Eq. (36)). -/
theorem forcedDiscreteLagrangeDAlembert_iff {Ld : E → E → ℝ}
    {fMinus fPlus : E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → E, VariationalIntegrator.IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ VariationalIntegrator.discreteActionSum Ld (fun i ↦ q i + ε • δq i))
        (-forcedVirtualWork fMinus fPlus q δq) 0) ↔
      IsForcedDiscreteEulerLagrange Ld fMinus fPlus q := by
  have hW : ∀ δq, forcedVirtualWork fMinus fPlus q δq =
      stepForcedVirtualWork (fun _ ↦ fMinus) (fun _ ↦ fPlus) q δq := fun _ ↦ by
    unfold forcedVirtualWork; rfl
  simp_rw [hW, ← stepDiscreteActionSum_const]
  exact stepForcedDiscreteLagrangeDAlembert_iff (Ld := fun _ ↦ Ld)
    (fMinus := fun _ ↦ fMinus) (fPlus := fun _ ↦ fPlus) hLd

/-- Derivative form of the Forced Discrete Lagrange–d'Alembert Principle. -/
theorem forcedDiscreteLagrangeDAlembert_deriv_iff {Ld : E → E → ℝ}
    {fMinus fPlus : E → E → StrongDual ℝ E} {N : ℕ} {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → E, VariationalIntegrator.IsFixedEndpointVariation δq →
      deriv (fun ε : ℝ ↦ VariationalIntegrator.discreteActionSum Ld (fun i ↦ q i + ε • δq i)) 0 +
        forcedVirtualWork fMinus fPlus q δq = 0) ↔
      IsForcedDiscreteEulerLagrange Ld fMinus fPlus q := by
  rw [← forcedDiscreteLagrangeDAlembert_iff hLd]
  refine forall₂_congr fun δq _ ↦ ⟨fun hderiv ↦ ?_, fun h ↦ by rw [h.deriv, neg_add_cancel]⟩
  have hdiff : DifferentiableAt ℝ
      (fun ε : ℝ ↦ VariationalIntegrator.discreteActionSum Ld (fun i ↦ q i + ε • δq i)) 0 := by
    simp_rw [← stepDiscreteActionSum_const, stepDiscreteActionSum_def]
    exact (HasDerivAt.fun_sum fun (j : Fin N) _ ↦
      hasDerivAt_twoPoint_perturbation (δq j.castSucc) (δq j.succ) (hLd j)).differentiableAt
  rw [← eq_neg_iff_add_eq_zero.mpr hderiv]; exact hdiff.hasDerivAt

/-- Momentum matching `p^{k,+} = p^{k,-}` for autonomous forced discrete mechanics. -/
theorem isForcedDiscreteEulerLagrange_iff_momentum_match (Ld : E → E → ℝ)
    (fMinus fPlus : E → E → StrongDual ℝ E) {N : ℕ} (q : Fin (N + 1) → E) :
    IsForcedDiscreteEulerLagrange Ld fMinus fPlus q ↔
      ∀ (j : Fin N) (hj : j.1 + 1 < N),
        forcedDiscreteMomentumPlus Ld fPlus (q j.castSucc) (q j.succ) =
          forcedDiscreteMomentumMinus Ld fMinus (q j.succ) (q ⟨j.1 + 2, by omega⟩) :=
  isStepForcedDiscreteEulerLagrange_iff_momentum_match
    (fun _ ↦ Ld) (fun _ ↦ fMinus) (fun _ ↦ fPlus) q

/-- Existence of matched discrete momenta for autonomous forced discrete mechanics. -/
theorem isForcedDiscreteEulerLagrange_iff_exists_momentum (Ld : E → E → ℝ)
    (fMinus fPlus : E → E → StrongDual ℝ E) {N : ℕ} (q : Fin (N + 1) → E) :
    IsForcedDiscreteEulerLagrange Ld fMinus fPlus q ↔
      ∃ p : Fin (N + 1) → StrongDual ℝ E, ∀ j : Fin N,
        p j.castSucc = forcedDiscreteMomentumMinus Ld fMinus (q j.castSucc) (q j.succ) ∧
        p j.succ = forcedDiscreteMomentumPlus Ld fPlus (q j.castSucc) (q j.succ) :=
  isStepForcedDiscreteEulerLagrange_iff_exists_momentum
    (fun _ ↦ Ld) (fun _ ↦ fMinus) (fun _ ↦ fPlus) q

theorem isForcedDiscreteEulerLagrange_zero_iff (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    IsForcedDiscreteEulerLagrange Ld 0 0 q ↔
      VariationalIntegrator.IsDiscreteEulerLagrange Ld q := by
  simp [isForcedDiscreteEulerLagrange_iff, VariationalIntegrator.isDiscreteEulerLagrange_iff]

theorem isForcedDiscreteEulerLagrange_zero_momentum_match_iff (Ld : E → E → ℝ) {N : ℕ}
    (q : Fin (N + 1) → E) :
    IsForcedDiscreteEulerLagrange Ld 0 0 q ↔ ∀ (j : Fin N) (hj : j.1 + 1 < N),
      VariationalIntegrator.discreteMomentumPlus Ld (q j.castSucc) (q j.succ) =
        VariationalIntegrator.discreteMomentumMinus Ld (q j.succ) (q ⟨j.1 + 2, by omega⟩) :=
  (isForcedDiscreteEulerLagrange_zero_iff Ld q).trans
    (VariationalIntegrator.isDiscreteEulerLagrange_iff_momentum_match Ld q)

@[simp] theorem forcedDiscreteMomentumMinus_zero (Ld : E → E → ℝ) (q₀ q₁ : E) :
    forcedDiscreteMomentumMinus Ld 0 q₀ q₁ =
      VariationalIntegrator.discreteMomentumMinus Ld q₀ q₁ := by
  simp [forcedDiscreteMomentumMinus_def]

@[simp] theorem forcedDiscreteMomentumPlus_zero (Ld : E → E → ℝ) (q₀ q₁ : E) :
    forcedDiscreteMomentumPlus Ld 0 q₀ q₁ =
      VariationalIntegrator.discreteMomentumPlus Ld q₀ q₁ := by
  simp [forcedDiscreteMomentumPlus_def]

/-- Consistency with
`VariationalIntegrator.isStationary_discreteActionSum_iff_isDiscreteEulerLagrange`. -/
theorem forcedDiscreteLagrangeDAlembert_zero_iff {Ld : E → E → ℝ} {N : ℕ} {q : Fin (N + 1) → E}
    (hLd : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry Ld) (q j.castSucc, q j.succ)) :
    (∀ δq : Fin (N + 1) → E, VariationalIntegrator.IsFixedEndpointVariation δq →
      HasDerivAt (fun ε : ℝ ↦ VariationalIntegrator.discreteActionSum Ld (fun i ↦ q i + ε • δq i))
        0 0) ↔ VariationalIntegrator.IsDiscreteEulerLagrange Ld q := by
  simpa [forcedVirtualWork_zero_forces, isForcedDiscreteEulerLagrange_zero_iff] using
    forcedDiscreteLagrangeDAlembert_iff (fMinus := 0) (fPlus := 0) hLd

end AutonomousForcedVariational

/-! ### 2. Peridynamic Body Pairing and Energy Gradients -/

section BodyPairingAndGradients
variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- Euclidean duality pairing `δx ↦ ∑ i, inner ℝ (F i) (δx i)`. -/
noncomputable def bodyPairing (F : ι → EuclideanSpace ℝ (Fin d)) :
    StrongDual ℝ (ι → EuclideanSpace ℝ (Fin d)) :=
  ∑ i : ι, (innerSL ℝ (F i)).comp (ContinuousLinearMap.proj i)
lemma bodyPairing_def (F : ι → EuclideanSpace ℝ (Fin d)) :
    bodyPairing F = ∑ i : ι, (innerSL ℝ (F i)).comp (ContinuousLinearMap.proj i) := by
  unfold bodyPairing; rfl
@[simp, grind =] lemma bodyPairing_apply (F δx : ι → EuclideanSpace ℝ (Fin d)) :
    bodyPairing F δx = ∑ i : ι, inner ℝ (F i) (δx i) := by
  simp [bodyPairing_def, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply]
lemma bodyPairing_zero : bodyPairing (0 : ι → EuclideanSpace ℝ (Fin d)) = 0 := by ext δx; simp
lemma bodyPairing_add (F G : ι → EuclideanSpace ℝ (Fin d)) :
    bodyPairing (F + G) = bodyPairing F + bodyPairing G := by
  ext δx; simp [inner_add_left, Finset.sum_add_distrib]
lemma bodyPairing_sub (F G : ι → EuclideanSpace ℝ (Fin d)) :
    bodyPairing (F - G) = bodyPairing F - bodyPairing G := by
  ext δx; simp [inner_sub_left, Finset.sum_sub_distrib]
lemma bodyPairing_neg (F : ι → EuclideanSpace ℝ (Fin d)) :
    bodyPairing (-F) = -bodyPairing F := by ext δx; simp [inner_neg_left, Finset.sum_neg_distrib]
lemma bodyPairing_smul (c : ℝ) (F : ι → EuclideanSpace ℝ (Fin d)) :
    bodyPairing (c • F) = c • bodyPairing F := by
  ext δx; simp [real_inner_smul_left, Finset.mul_sum]

theorem bodyPairing_eq_zero_iff {F : ι → EuclideanSpace ℝ (Fin d)} :
    bodyPairing F = 0 ↔ ∀ i, F i = 0 := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ by ext δx; simp [h]⟩
  have hi : bodyPairing F (Pi.single i (F i)) = 0 := by rw [h, zero_apply]
  rw [bodyPairing_apply, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, inner_zero_right])
    (fun hi' ↦ absurd (Finset.mem_univ i) hi'), Pi.single_eq_same,
    real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hi
  exact hi

theorem bodyPairing_inj {F G : ι → EuclideanSpace ℝ (Fin d)} :
    bodyPairing F = bodyPairing G ↔ F = G := by
  rw [← sub_eq_zero, ← bodyPairing_sub, bodyPairing_eq_zero_iff]; simp [sub_eq_zero, funext_iff]

/-- Volume-weighted body pairing `δx ↦ ∑ i, inner ℝ (V i • b i) (δx i)`. -/
noncomputable def voxelPairing (V : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin d)) :
    StrongDual ℝ (ι → EuclideanSpace ℝ (Fin d)) := bodyPairing (fun i ↦ V i • b i)
lemma voxelPairing_def (V : ι → ℝ) (b : ι → EuclideanSpace ℝ (Fin d)) :
    voxelPairing V b = bodyPairing (fun i ↦ V i • b i) := by unfold voxelPairing; rfl
@[simp, grind =] lemma voxelPairing_apply (V : ι → ℝ) (b δx : ι → EuclideanSpace ℝ (Fin d)) :
    voxelPairing V b δx = ∑ i : ι, V i * inner ℝ (b i) (δx i) := by
  simp [voxelPairing_def, real_inner_smul_left]

private lemma hasFDerivAt_norm_sq_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (w₀ : H) : HasFDerivAt (fun w : H ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ w₀) w₀ := by
  have h := HasFDerivAt.inner ℝ (hasFDerivAt_id w₀) (hasFDerivAt_id w₀)
  have hfun : (fun t : H ↦ inner ℝ (id t) (id t)) = fun w : H ↦ ‖w‖ ^ 2 :=
    funext fun w ↦ real_inner_self_eq_norm_sq w
  rw [hfun] at h; refine h.congr_fderiv ?_; ext δw
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
    id_eq, real_inner_comm δw w₀, smul_eq_mul]; ring

/-- Fréchet derivative of `kineticEnergy ϱ V`. -/
theorem hasFDerivAt_kineticEnergy_bodyPairing (ϱ V : ι → ℝ) (v : ι → EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (kineticEnergy ϱ V) (bodyPairing fun i ↦ (ϱ i * V i) • v i) v := by
  let proj : ι → (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.proj
  have hterm : ∀ i : ι, HasFDerivAt (fun w : ι → EuclideanSpace ℝ (Fin d) ↦ ϱ i * V i * ‖w i‖ ^ 2)
        ((2 * (ϱ i * V i)) • ((innerSL ℝ (v i)).comp (proj i))) v := fun i ↦ by
    refine (((hasFDerivAt_norm_sq_real (v i)).comp v (proj i).hasFDerivAt).const_mul
      (ϱ i * V i)).congr_fderiv ?_
    ext δv; simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      innerSL_apply_apply, smul_eq_mul, proj]; ring
  have hsum := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul (1 / 2 : ℝ)
  rw [(funext fun w ↦ (kineticEnergy_def ϱ V w).symm :
    (fun w : ι → EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ∑ i : ι, ϱ i * V i * ‖w i‖ ^ 2) =
      kineticEnergy ϱ V)] at hsum
  refine hsum.congr_fderiv ?_; ext δv
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply, bodyPairing_apply, smul_eq_mul, Finset.mul_sum, proj]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring

/-- Fréchet derivative of `internalPotentialEnergy` via `dualHorizonInternalForce`. -/
theorem hasFDerivAt_internalPotentialEnergy_bodyPairing
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ i, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond x i j) (refBond X i j)) (defBond x i j)) :
    HasFDerivAt (internalPotentialEnergy X V δ π)
      (bodyPairing fun i ↦ -(V i • dualHorizonInternalForce X V δ f x i)) x := by
  let proj : ι → (ι → EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.proj
  have hterm : ∀ i : ι, ∀ j ∈ horizonFamily X δ i,
      HasFDerivAt (fun y : ι → EuclideanSpace ℝ (Fin d) ↦
        π i j (defBond y i j) (refBond X i j) * V j * V i)
        ((V j * V i) • ((innerSL ℝ (f i j (defBond x i j) (refBond X i j))).comp
          (proj j - proj i))) x := fun i j hj ↦ by
    have hbond : HasFDerivAt (fun y : ι → EuclideanSpace ℝ (Fin d) ↦ defBond y i j)
        (proj j - proj i) x := by
      rw [(funext fun y ↦ defBond_def y i j :
        (fun y : ι → EuclideanSpace ℝ (Fin d) ↦ defBond y i j) = fun y ↦ y j - y i)]
      exact (proj j).hasFDerivAt.sub (proj i).hasFDerivAt
    refine ((((hasGradientAt_iff_hasFDerivAt.mp (hgrad i j hj)).comp x hbond).mul_const
      (V j)).mul_const (V i)).congr_fderiv ?_
    ext δx; simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
      ContinuousLinearMap.proj_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      smul_eq_mul, proj]; ring
  have hsum : HasFDerivAt (internalPotentialEnergy X V δ π)
      (∑ i : ι, ∑ j ∈ horizonFamily X δ i,
        (V j * V i) • ((innerSL ℝ (f i j (defBond x i j) (refBond X i j))).comp
          (proj j - proj i))) x := by
    have h0 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun j hj ↦ hterm i j hj
    rwa [(funext fun y ↦ (internalPotentialEnergy_def X V δ π y).symm :
      (fun y : ι → EuclideanSpace ℝ (Fin d) ↦
        ∑ i : ι, ∑ j ∈ horizonFamily X δ i, π i j (defBond y i j) (refBond X i j) * V j * V i) =
        internalPotentialEnergy X V δ π)] at h0
  refine hsum.congr_fderiv ?_; ext δx
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, inner_sub_right, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, bodyPairing_apply, inner_neg_left, real_inner_smul_left,
    dualHorizonInternalForce_def, inner_sub_left, sum_inner, Finset.sum_neg_distrib, proj]
  have hswap := sum_dualHorizon_swap X δ (fun a b ↦
    (V b * V a) * inner ℝ (f a b (defBond x a b) (refBond X a b)) (δx b))
  have h1 : (∑ i : ι, ∑ j ∈ horizonFamily X δ i,
      V j * V i * inner ℝ (f i j (defBond x i j) (refBond X i j)) (δx j)) =
      ∑ i : ι, V i * ∑ j ∈ dualHorizonFamily X δ i,
        V j * inner ℝ (f j i (defBond x j i) (refBond X j i)) (δx i) := by
    rw [← hswap]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : ι, ∑ j ∈ horizonFamily X δ i,
      V j * V i * inner ℝ (f i j (defBond x i j) (refBond X i j)) (δx i)) =
      ∑ i : ι, V i * ∑ j ∈ horizonFamily X δ i,
        V j * inner ℝ (f i j (defBond x i j) (refBond X i j)) (δx i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, neg_sub]

end BodyPairingAndGradients

/-! ### 3. Synchronous Trapezoidal Variational Integrator and Velocity–Verlet -/

section SyncTrapezoidalAndVV

/-- Convention lemma for Eq. (39) indexing (`∑_{i=0}^N` vs `∑_{i=1}^N`). -/
private lemma syncTrapezoidal_index_convention {N : ℕ} (g : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), g i) = g 0 + ∑ i : Fin N, g i.succ := Fin.sum_univ_succ g

variable {ι : Type*} {d : ℕ}

/-- Synchronous trapezoidal discrete Lagrangian:
$L_d(\mathbf{x}^k, \mathbf{x}^{k+1}) = h T((\mathbf{x}^{k+1}-\mathbf{x}^k)/h)
  - \frac{h}{2}(\Pi^{\mathrm{int}}(\mathbf{x}^{k+1}) + \Pi^{\mathrm{int}}(\mathbf{x}^k))$. -/
noncomputable def syncTrapezoidalDiscreteLagrangian [Fintype ι] (h : ℝ) (ϱ V : ι → ℝ)
    (PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x₀ x₁ : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  h * kineticEnergy ϱ V (h⁻¹ • (x₁ - x₀)) - (h / 2) * (PiInt x₁ + PiInt x₀)
lemma syncTrapezoidalDiscreteLagrangian_def [Fintype ι] (h : ℝ) (ϱ V : ι → ℝ)
    (PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ) (x₀ x₁ : ι → EuclideanSpace ℝ (Fin d)) :
    syncTrapezoidalDiscreteLagrangian h ϱ V PiInt x₀ x₁ =
      h * kineticEnergy ϱ V (h⁻¹ • (x₁ - x₀)) - (h / 2) * (PiInt x₁ + PiInt x₀) := by
  unfold syncTrapezoidalDiscreteLagrangian; rfl

/-- Expanded synchronous trapezoidal discrete action (Eq. (39)) over arbitrary `[Fintype ι]`. -/
theorem syncTrapezoidalDiscreteAction_eq [Fintype ι] (h : ℝ) (X : ι → EuclideanSpace ℝ (Fin d))
    (ϱ V δ : ι → ℝ)
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    {Nt : ℕ} (x : Fin (Nt + 1) → ι → EuclideanSpace ℝ (Fin d)) :
    VariationalIntegrator.discreteActionSum
        (syncTrapezoidalDiscreteLagrangian h ϱ V (internalPotentialEnergy X V δ π)) x =
      ∑ k : Fin Nt, ∑ i : ι,
        ((1 / 2 : ℝ) * ϱ i * V i * h * ‖h⁻¹ • (x k.succ i - x k.castSucc i)‖ ^ 2 -
          ∑ j ∈ horizonFamily X δ i,
            h * ((π i j (defBond (x k.succ) i j) (refBond X i j) +
              π i j (defBond (x k.castSucc) i j) (refBond X i j)) / 2) * V i * V j) := by
  rw [VariationalIntegrator.discreteActionSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [syncTrapezoidalDiscreteLagrangian_def, kineticEnergy_def, internalPotentialEnergy_def,
    internalPotentialEnergy_def, ← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, Pi.sub_apply]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Left partial Fréchet derivative of `syncTrapezoidalDiscreteLagrangian`. -/
theorem hasFDerivAt_syncTrapezoidal_left [Fintype ι] {h : ℝ} (hh : h ≠ 0) (ϱ V : ι → ℝ)
    {PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ}
    {Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    {x₀ : ι → EuclideanSpace ℝ (Fin d)} (x₁ : ι → EuclideanSpace ℝ (Fin d))
    (hPi : HasFDerivAt PiInt (bodyPairing fun i ↦ -(V i • Fint x₀ i)) x₀) :
    HasFDerivAt (fun x ↦ syncTrapezoidalDiscreteLagrangian h ϱ V PiInt x x₁)
      (bodyPairing fun i ↦
        -((ϱ i * V i / h) • (x₁ i - x₀ i)) + (h / 2) • (V i • Fint x₀ i)) x₀ := by
  have hvel := ((hasFDerivAt_const x₁ x₀).fun_sub (hasFDerivAt_id (𝕜 := ℝ) x₀)).const_smul h⁻¹
  have hkin := ((hasFDerivAt_kineticEnergy_bodyPairing ϱ V (h⁻¹ • (x₁ - x₀))).comp
    x₀ hvel).const_mul h
  have hpot := ((hasFDerivAt_const (PiInt x₁) x₀).fun_add hPi).const_mul (h / 2)
  convert hkin.fun_sub hpot using 1
  · funext x; simp [syncTrapezoidalDiscreteLagrangian_def]
  · ext δx
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, bodyPairing_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply,
      real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_neg_left,
      inner_neg_right, smul_eq_mul, zero_add, zero_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hh]; ring

/-- Right partial Fréchet derivative of `syncTrapezoidalDiscreteLagrangian`. -/
theorem hasFDerivAt_syncTrapezoidal_right [Fintype ι] {h : ℝ} (hh : h ≠ 0) (ϱ V : ι → ℝ)
    {PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ}
    {Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    (x₀ : ι → EuclideanSpace ℝ (Fin d)) {x₁ : ι → EuclideanSpace ℝ (Fin d)}
    (hPi : HasFDerivAt PiInt (bodyPairing fun i ↦ -(V i • Fint x₁ i)) x₁) :
    HasFDerivAt (fun y ↦ syncTrapezoidalDiscreteLagrangian h ϱ V PiInt x₀ y)
      (bodyPairing fun i ↦
        (ϱ i * V i / h) • (x₁ i - x₀ i) + (h / 2) • (V i • Fint x₁ i)) x₁ := by
  have hvel := ((hasFDerivAt_id (𝕜 := ℝ) x₁).fun_sub (hasFDerivAt_const x₀ x₁)).const_smul h⁻¹
  have hkin := ((hasFDerivAt_kineticEnergy_bodyPairing ϱ V (h⁻¹ • (x₁ - x₀))).comp
    x₁ hvel).const_mul h
  have hpot := (hPi.fun_add (hasFDerivAt_const (PiInt x₀) x₁)).const_mul (h / 2)
  convert hkin.fun_sub hpot using 1
  · funext y; simp [syncTrapezoidalDiscreteLagrangian_def]
  · ext δx
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      bodyPairing_apply, Pi.smul_apply, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_neg_left, smul_eq_mul, add_zero, sub_zero, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hh]; ring

/-- Joint differentiability of `syncTrapezoidalDiscreteLagrangian` at `(x₀, x₁)`. -/
theorem differentiableAt_syncTrapezoidal [Fintype ι] (h : ℝ) (ϱ V : ι → ℝ)
    {PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ} {x₀ x₁ : ι → EuclideanSpace ℝ (Fin d)}
    (h₀ : DifferentiableAt ℝ PiInt x₀) (h₁ : DifferentiableAt ℝ PiInt x₁) :
    DifferentiableAt ℝ (Function.uncurry (syncTrapezoidalDiscreteLagrangian h ϱ V PiInt))
      (x₀, x₁) := by
  let fstL := ContinuousLinearMap.fst ℝ (ι → EuclideanSpace ℝ (Fin d))
    (ι → EuclideanSpace ℝ (Fin d))
  let sndL := ContinuousLinearMap.snd ℝ (ι → EuclideanSpace ℝ (Fin d))
    (ι → EuclideanSpace ℝ (Fin d))
  have hvel := ((sndL.hasFDerivAt (x := (x₀, x₁))).differentiableAt.fun_sub
    (fstL.hasFDerivAt (x := (x₀, x₁))).differentiableAt).const_smul h⁻¹
  have hkin := ((hasFDerivAt_kineticEnergy_bodyPairing ϱ V (h⁻¹ • (x₁ - x₀))).differentiableAt.comp
    (x₀, x₁) hvel).const_mul h
  have hpot := ((h₁.comp (x₀, x₁) (sndL.hasFDerivAt (x := (x₀, x₁))).differentiableAt).fun_add
    (h₀.comp (x₀, x₁) (fstL.hasFDerivAt (x := (x₀, x₁))).differentiableAt)).const_mul (h / 2)
  exact (hkin.fun_sub hpot).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
    simp [Function.uncurry_def, syncTrapezoidalDiscreteLagrangian_def, fstL, sndL])

/-- Standard trapezoidal left discrete external force density on `[t^k, t^{k+1}]`. -/
noncomputable def syncTrapezoidalExtForceMinus (h : ℝ) (b : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : ι) : EuclideanSpace ℝ (Fin d) := (h / 2) • b k i
/-- Standard trapezoidal right discrete external force density on `[t^k, t^{k+1}]`. -/
noncomputable def syncTrapezoidalExtForcePlus (h : ℝ) (b : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : ι) : EuclideanSpace ℝ (Fin d) := (h / 2) • b (k + 1) i
/-- Literal left discrete external force from Eq. (40) (`vi_section.tex` line 84; identifier
retains draft numbering `46_47`). -/
noncomputable def paperEqs46_47ExtForceMinus (h : ℝ) (b : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : ι) : EuclideanSpace ℝ (Fin d) := (h / 2) • b (k + 1) i
/-- Literal right discrete external force from Eq. (41) (`vi_section.tex` line 85; identifier
retains draft numbering `46_47`). -/
noncomputable def paperEqs46_47ExtForcePlus (h : ℝ) (b : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : ι) : EuclideanSpace ℝ (Fin d) := (h / 2) • b (k + 1) i

/-- Standard trapezoidal DEL external force sum at interior node `k + 1` equals
`h • b (k + 1) i`. -/
theorem syncTrapezoidalExtForce_del_sum (h : ℝ) (b : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : ι) :
    syncTrapezoidalExtForcePlus h b k i + syncTrapezoidalExtForceMinus h b (k + 1) i =
      h • b (k + 1) i := by
  unfold syncTrapezoidalExtForcePlus syncTrapezoidalExtForceMinus; rw [← add_smul]; congr 1; ring

/-- Literal Eqs. (40)–(41) DEL external force sum at interior node `k + 1`. -/
theorem paperEqs46_47ExtForce_del_sum (h : ℝ) (b : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : ι) :
    paperEqs46_47ExtForcePlus h b k i + paperEqs46_47ExtForceMinus h b (k + 1) i =
      (h / 2) • (b (k + 1) i + b (k + 2) i) := by
  unfold paperEqs46_47ExtForcePlus paperEqs46_47ExtForceMinus; rw [smul_add]

/-- Comparison between literal Eqs. (40)–(41) and standard trapezoidal DEL external forcing. -/
theorem paperEqs46_47ExtForce_eq_trapezoidal_iff (h : ℝ) (b : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (i : ι) :
    paperEqs46_47ExtForcePlus h b k i + paperEqs46_47ExtForceMinus h b (k + 1) i =
        syncTrapezoidalExtForcePlus h b k i + syncTrapezoidalExtForceMinus h b (k + 1) i ↔
      h = 0 ∨ b (k + 2) i = b (k + 1) i := by
  rw [paperEqs46_47ExtForce_del_sum, syncTrapezoidalExtForce_del_sum]
  have hdiff : (h / 2) • (b (k + 1) i + b (k + 2) i) - h • b (k + 1) i =
      (h / 2) • (b (k + 2) i - b (k + 1) i) := by
    rw [smul_add, smul_sub]
    have hsplit : h • b (k + 1) i = (h / 2) • b (k + 1) i + (h / 2) • b (k + 1) i := by
      rw [← add_smul]; congr 1; ring
    rw [hsplit]; abel
  rw [← sub_eq_zero, hdiff, smul_eq_zero, div_eq_zero_iff, sub_eq_zero]; simp

/-- One-step synchronous Velocity–Verlet relation. -/
def IsSyncVVStep (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bMinus bPlus x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  let vHalf : ι → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ v₀ i + (h / (2 * ϱ i)) • Fint x₀ i + (ϱ i)⁻¹ • bMinus i
  x₁ = x₀ + h • vHalf ∧
  v₁ = fun i ↦ vHalf i + (h / (2 * ϱ i)) • Fint x₁ i + (ϱ i)⁻¹ • bPlus i
@[simp, grind =] lemma isSyncVVStep_iff (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bMinus bPlus x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) :
    IsSyncVVStep h ϱ Fint bMinus bPlus x₀ v₀ x₁ v₁ ↔
      let vHalf : ι → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ v₀ i + (h / (2 * ϱ i)) • Fint x₀ i + (ϱ i)⁻¹ • bMinus i
      x₁ = x₀ + h • vHalf ∧
      v₁ = fun i ↦ vHalf i + (h / (2 * ϱ i)) • Fint x₁ i + (ϱ i)⁻¹ • bPlus i := Iff.rfl

/-- Explicit one-step synchronous Velocity–Verlet propagator `(x₀, v₀) ↦ (x₁, v₁)`. -/
noncomputable def syncVVStep (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bMinus bPlus x₀ v₀ : ι → EuclideanSpace ℝ (Fin d)) :
    (ι → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d)) :=
  let vHalf : ι → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ v₀ i + (h / (2 * ϱ i)) • Fint x₀ i + (ϱ i)⁻¹ • bMinus i
  let x₁ := x₀ + h • vHalf
  (x₁, fun i ↦ vHalf i + (h / (2 * ϱ i)) • Fint x₁ i + (ϱ i)⁻¹ • bPlus i)
lemma syncVVStep_def (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bMinus bPlus x₀ v₀ : ι → EuclideanSpace ℝ (Fin d)) :
    syncVVStep h ϱ Fint bMinus bPlus x₀ v₀ =
      let vHalf : ι → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ v₀ i + (h / (2 * ϱ i)) • Fint x₀ i + (ϱ i)⁻¹ • bMinus i
      let x₁ := x₀ + h • vHalf
      (x₁, fun i ↦ vHalf i + (h / (2 * ϱ i)) • Fint x₁ i + (ϱ i)⁻¹ • bPlus i) := by
  unfold syncVVStep; rfl
lemma isSyncVVStep_iff_eq_syncVVStep (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bMinus bPlus x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) :
    IsSyncVVStep h ϱ Fint bMinus bPlus x₀ v₀ x₁ v₁ ↔
      (x₁, v₁) = syncVVStep h ϱ Fint bMinus bPlus x₀ v₀ := by
  rw [isSyncVVStep_iff, syncVVStep_def, Prod.ext_iff]
  constructor <;> rintro ⟨hx, hv⟩ <;> refine ⟨hx, ?_⟩ <;> [subst hx; subst hx] <;> exact hv

private lemma forcedMomentum_syncTrap_minus [Fintype ι] {h : ℝ} (hh : h ≠ 0) (ϱ V : ι → ℝ)
    {PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ}
    {Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    (bMinus x₀ x₁ : ι → EuclideanSpace ℝ (Fin d))
    (hPi₀ : HasFDerivAt PiInt (bodyPairing fun i ↦ -(V i • Fint x₀ i)) x₀) :
    forcedDiscreteMomentumMinus (syncTrapezoidalDiscreteLagrangian h ϱ V PiInt)
        (fun _ _ ↦ voxelPairing V bMinus) x₀ x₁ =
      bodyPairing fun i ↦
        (ϱ i * V i / h) • (x₁ i - x₀ i) - (h / 2) • (V i • Fint x₀ i) - V i • bMinus i := by
  rw [forcedDiscreteMomentumMinus_def, VariationalIntegrator.discreteMomentumMinus_def,
    (hasFDerivAt_syncTrapezoidal_left hh ϱ V x₁ hPi₀).fderiv, voxelPairing_def,
    ← bodyPairing_neg, ← bodyPairing_sub]
  congr 1; ext i k
  simp only [Pi.sub_apply, Pi.neg_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

private lemma forcedMomentum_syncTrap_plus [Fintype ι] {h : ℝ} (hh : h ≠ 0) (ϱ V : ι → ℝ)
    {PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ}
    {Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    (bPlus x₀ x₁ : ι → EuclideanSpace ℝ (Fin d))
    (hPi₁ : HasFDerivAt PiInt (bodyPairing fun i ↦ -(V i • Fint x₁ i)) x₁) :
    forcedDiscreteMomentumPlus (syncTrapezoidalDiscreteLagrangian h ϱ V PiInt)
        (fun _ _ ↦ voxelPairing V bPlus) x₀ x₁ =
      bodyPairing fun i ↦
        (ϱ i * V i / h) • (x₁ i - x₀ i) + (h / 2) • (V i • Fint x₁ i) + V i • bPlus i := by
  rw [forcedDiscreteMomentumPlus_def, VariationalIntegrator.discreteMomentumPlus_def,
    (hasFDerivAt_syncTrapezoidal_right hh ϱ V x₀ hPi₁).fderiv, voxelPairing_def,
    ← bodyPairing_add]
  congr 1

private lemma vv_scalar_equiv {h ϱ V : ℝ} (hh : h ≠ 0) (hϱ : ϱ ≠ 0) (hV : V ≠ 0)
    (x₀ v₀ x₁ v₁ F₀ F₁ b₀ b₁ : ℝ) :
    (x₁ = x₀ + h * (v₀ + h / (2 * ϱ) * F₀ + ϱ⁻¹ * b₀) ∧
      v₁ = v₀ + h / (2 * ϱ) * F₀ + ϱ⁻¹ * b₀ + h / (2 * ϱ) * F₁ + ϱ⁻¹ * b₁) ↔
    (ϱ * V * v₀ = ϱ * V / h * (x₁ - x₀) - h / 2 * (V * F₀) - V * b₀ ∧
      ϱ * V * v₁ = ϱ * V / h * (x₁ - x₀) + h / 2 * (V * F₁) + V * b₁) := by
  constructor <;> rintro ⟨hx, hv⟩
  · exact ⟨by rw [hx]; field_simp [hh, hϱ, hV]; ring,
      by rw [hv, hx]; field_simp [hh, hϱ, hV]; ring⟩
  · have hx' : x₁ = x₀ + h * (v₀ + h / (2 * ϱ) * F₀ + ϱ⁻¹ * b₀) := by
      calc x₁ = x₀ + (h / (ϱ * V)) * (ϱ * V / h * (x₁ - x₀)) := by
            field_simp [hh, hϱ, hV]; ring
        _ = x₀ + (h / (ϱ * V)) * (ϱ * V * v₀ + h / 2 * (V * F₀) + V * b₀) := by
            congr 2; linarith
        _ = _ := by field_simp [hh, hϱ, hV]
    refine ⟨hx', ?_⟩
    calc v₁ = (ϱ * V)⁻¹ * (ϱ * V * v₁) := by field_simp [hϱ, hV]
      _ = (ϱ * V)⁻¹ * (ϱ * V / h * (x₁ - x₀) + h / 2 * (V * F₁) + V * b₁) := by rw [hv]
      _ = _ := by rw [hx']; field_simp [hh, hϱ, hV]; ring

/-- Single-panel equivalence (`↔`): `IsSyncVVStep` holds iff conjugate momenta
`bodyPairing ((ϱ · * V ·) • v ·)` satisfy the forced discrete Legendre transforms (Eqs. (37)–(38))
of `syncTrapezoidalDiscreteLagrangian`. -/
theorem isSyncVVStep_iff_forcedLegendre [Fintype ι] {h : ℝ} (hh : h ≠ 0) {ϱ V : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (hV : ∀ i, V i ≠ 0)
    {PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ}
    {Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    {bMinus bPlus x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)}
    (hPi₀ : HasFDerivAt PiInt (bodyPairing fun i ↦ -(V i • Fint x₀ i)) x₀)
    (hPi₁ : HasFDerivAt PiInt (bodyPairing fun i ↦ -(V i • Fint x₁ i)) x₁) :
    IsSyncVVStep h ϱ Fint bMinus bPlus x₀ v₀ x₁ v₁ ↔
      bodyPairing (fun i ↦ (ϱ i * V i) • v₀ i) =
        forcedDiscreteMomentumMinus (syncTrapezoidalDiscreteLagrangian h ϱ V PiInt)
          (fun _ _ ↦ voxelPairing V bMinus) x₀ x₁ ∧
      bodyPairing (fun i ↦ (ϱ i * V i) • v₁ i) =
        forcedDiscreteMomentumPlus (syncTrapezoidalDiscreteLagrangian h ϱ V PiInt)
          (fun _ _ ↦ voxelPairing V bPlus) x₀ x₁ := by
  rw [forcedMomentum_syncTrap_minus hh ϱ V bMinus x₀ x₁ hPi₀,
    forcedMomentum_syncTrap_plus hh ϱ V bPlus x₀ x₁ hPi₁,
    bodyPairing_inj, bodyPairing_inj, isSyncVVStep_iff]
  dsimp only
  constructor <;> rintro ⟨hx, hv⟩ <;> refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> ext k <;>
    have hxk := congrArg (fun f ↦ (f i : EuclideanSpace ℝ (Fin d)) k) hx <;>
    have hvk := congrArg (fun f ↦ (f i : EuclideanSpace ℝ (Fin d)) k) hv <;>
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at hxk hvk ⊢
  · exact ((vv_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _ _ _).mp ⟨hxk, hvk⟩).1
  · exact ((vv_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _ _ _).mp ⟨hxk, hvk⟩).2
  · exact ((vv_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _ _ _).mpr ⟨hxk, hvk⟩).1
  · exact ((vv_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _ _ _).mpr ⟨hxk, hvk⟩).2

/-- Multi-step equivalence (`↔`): `IsStepForcedDiscreteEulerLagrange` for the synchronous
trapezoidal discrete Lagrangian holds iff there exists a synchronous Velocity–Verlet velocity
trajectory on every panel. -/
theorem isStepForcedDEL_syncTrapezoidal_iff_exists_syncVV [Fintype ι] {h : ℝ} (hh : h ≠ 0)
    {ϱ V : ι → ℝ} (hϱ : ∀ i, ϱ i ≠ 0) (hV : ∀ i, V i ≠ 0)
    {PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ}
    {Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    {bMinus bPlus : ℕ → ι → EuclideanSpace ℝ (Fin d)}
    {N : ℕ} {x : Fin (N + 1) → ι → EuclideanSpace ℝ (Fin d)}
    (hPi : ∀ k : Fin (N + 1),
      HasFDerivAt PiInt (bodyPairing fun i ↦ -(V i • Fint (x k) i)) (x k)) :
    IsStepForcedDiscreteEulerLagrange
        (fun _ ↦ syncTrapezoidalDiscreteLagrangian h ϱ V PiInt)
        (fun k _ _ ↦ voxelPairing V (bMinus k))
        (fun k _ _ ↦ voxelPairing V (bPlus k)) x ↔
      ∃ v : Fin (N + 1) → ι → EuclideanSpace ℝ (Fin d), ∀ k : Fin N,
        IsSyncVVStep h ϱ Fint (bMinus k.1) (bPlus k.1)
          (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ) := by
  rw [isStepForcedDiscreteEulerLagrange_iff_exists_momentum]
  constructor
  · rintro ⟨p, hp⟩
    let v₀ : Fin N → ι → EuclideanSpace ℝ (Fin d) := fun k i ↦
      h⁻¹ • (x k.succ i - x k.castSucc i) - (h / (2 * ϱ i)) • Fint (x k.castSucc) i -
        (ϱ i)⁻¹ • bMinus k.1 i
    let v₁ : Fin N → ι → EuclideanSpace ℝ (Fin d) := fun k i ↦
      v₀ k i + (h / (2 * ϱ i)) • Fint (x k.castSucc) i + (ϱ i)⁻¹ • bMinus k.1 i +
        (h / (2 * ϱ i)) • Fint (x k.succ) i + (ϱ i)⁻¹ • bPlus k.1 i
    have hM : ∀ k : Fin N, p k.castSucc = bodyPairing (fun i ↦ (ϱ i * V i) • v₀ k i) :=
      fun k ↦ by
        have hm := (hp k).1; rw [stepForcedDiscreteMomentumMinus_def] at hm
        change p k.castSucc = forcedDiscreteMomentumMinus
          (syncTrapezoidalDiscreteLagrangian h ϱ V PiInt)
          (fun _ _ ↦ voxelPairing V (bMinus k.1)) (x k.castSucc) (x k.succ) at hm
        rw [forcedMomentum_syncTrap_minus hh ϱ V _ _ _ (hPi k.castSucc)] at hm
        refine hm.trans (congrArg bodyPairing (funext fun i ↦ ?_))
        ext c; simp only [v₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hh, hϱ i, hV i]
    have hP : ∀ k : Fin N, p k.succ = bodyPairing (fun i ↦ (ϱ i * V i) • v₁ k i) := fun k ↦ by
      have hpl := (hp k).2; rw [stepForcedDiscreteMomentumPlus_def] at hpl
      change p k.succ = forcedDiscreteMomentumPlus
        (syncTrapezoidalDiscreteLagrangian h ϱ V PiInt)
        (fun _ _ ↦ voxelPairing V (bPlus k.1)) (x k.castSucc) (x k.succ) at hpl
      rw [forcedMomentum_syncTrap_plus hh ϱ V _ _ _ (hPi k.succ)] at hpl
      refine hpl.trans (congrArg bodyPairing (funext fun i ↦ ?_))
      ext c; simp only [v₁, v₀, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hh, hϱ i, hV i]; ring
    refine ⟨fun i ↦ if hi : i.1 < N then v₀ ⟨i.1, hi⟩
      else if _ : 0 < N then v₁ ⟨N - 1, by omega⟩ else 0, fun k ↦ ?_⟩
    dsimp only
    have hcast : (if hk : k.castSucc.1 < N then v₀ ⟨k.castSucc.1, hk⟩
        else if _ : 0 < N then v₁ ⟨N - 1, by omega⟩ else 0) = v₀ k := by
      simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
    have hsucc : (if hk : k.succ.1 < N then v₀ ⟨k.succ.1, hk⟩
        else if _ : 0 < N then v₁ ⟨N - 1, by omega⟩ else 0) = v₁ k := by
      by_cases hk : k.1 + 1 < N
      · simp only [Fin.val_succ, hk, ↓reduceDIte]
        have hpeq : bodyPairing (fun i ↦ (ϱ i * V i) • v₀ ⟨k.1 + 1, hk⟩ i) =
            bodyPairing (fun i ↦ (ϱ i * V i) • v₁ k i) := by
          rw [← hM ⟨k.1 + 1, hk⟩, ← hP k]; congr 1
        rw [bodyPairing_inj] at hpeq; ext i c
        exact mul_left_cancel₀ (mul_ne_zero (hϱ i) (hV i))
          (by simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun f ↦ f i c) hpeq)
      · have hN : 0 < N := by omega
        have hkN : k.1 = N - 1 := by omega
        simp only [Fin.val_succ, hk, ↓reduceDIte, hN]; congr 1; exact Fin.ext hkN.symm
    rw [hcast, hsucc, isSyncVVStep_iff_forcedLegendre hh hϱ hV (hPi k.castSucc) (hPi k.succ)]
    refine ⟨?_, ?_⟩
    · rw [← hM k]; convert (hp k).1 using 1
      simp only [forcedDiscreteMomentumMinus_def, stepForcedDiscreteMomentumMinus_def]
    · rw [← hP k]; convert (hp k).2 using 1
      simp only [forcedDiscreteMomentumPlus_def, stepForcedDiscreteMomentumPlus_def]
  · rintro ⟨v, hv⟩
    refine ⟨fun i ↦ bodyPairing (fun n ↦ (ϱ n * V n) • v i n), fun k ↦ ?_⟩
    have hk := (isSyncVVStep_iff_forcedLegendre hh hϱ hV (hPi k.castSucc) (hPi k.succ)).mp (hv k)
    simpa only [stepForcedDiscreteMomentumMinus_def, stepForcedDiscreteMomentumPlus_def,
      forcedDiscreteMomentumMinus_def, forcedDiscreteMomentumPlus_def] using hk

/-- Dual-horizon bond-based peridynamics specialization of
`isStepForcedDEL_syncTrapezoidal_iff_exists_syncVV`. -/
theorem isStepForcedDEL_syncTrapezoidal_dhbbpd_iff_exists_syncVV [Fintype ι]
    {h : ℝ} (hh : h ≠ 0) (X : ι → EuclideanSpace ℝ (Fin d)) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (hV : ∀ i, V i ≠ 0)
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {bMinus bPlus : ℕ → ι → EuclideanSpace ℝ (Fin d)}
    {N : ℕ} {x : Fin (N + 1) → ι → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ k : Fin (N + 1), ∀ i, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond (x k) i j) (refBond X i j)) (defBond (x k) i j)) :
    IsStepForcedDiscreteEulerLagrange
        (fun _ ↦ syncTrapezoidalDiscreteLagrangian h ϱ V (internalPotentialEnergy X V δ π))
        (fun k _ _ ↦ voxelPairing V (bMinus k))
        (fun k _ _ ↦ voxelPairing V (bPlus k)) x ↔
      ∃ v : Fin (N + 1) → ι → EuclideanSpace ℝ (Fin d), ∀ k : Fin N,
        IsSyncVVStep h ϱ (dualHorizonInternalForce X V δ f) (bMinus k.1) (bPlus k.1)
          (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ) :=
  isStepForcedDEL_syncTrapezoidal_iff_exists_syncVV hh hϱ hV
    (fun k ↦ hasFDerivAt_internalPotentialEnergy_bodyPairing X V δ (hgrad k))

/-- Under standard trapezoidal external-force quadrature, `IsSyncVVStep` reduces to the
half-step/position/half-step Velocity–Verlet equations matching the synchronous limit of Eq. (48).
-/
theorem isSyncVVStep_trapezoidal_iff (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (b : ℕ → ι → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) :
    IsSyncVVStep h ϱ Fint (syncTrapezoidalExtForceMinus h b k)
        (syncTrapezoidalExtForcePlus h b k) x₀ v₀ x₁ v₁ ↔
      let vHalf : ι → EuclideanSpace ℝ (Fin d) :=
        fun i ↦ v₀ i + (h / (2 * ϱ i)) • (Fint x₀ i + b k i)
      x₁ = x₀ + h • vHalf ∧
      v₁ = fun i ↦ vHalf i + (h / (2 * ϱ i)) • (Fint x₁ i + b (k + 1) i) := by
  unfold syncTrapezoidalExtForceMinus syncTrapezoidalExtForcePlus
  simp only [isSyncVVStep_iff]
  refine and_congr ?_ ?_
  · refine ⟨fun h1 ↦ h1.trans ?_, fun h1 ↦ h1.trans ?_⟩ <;>
      · congr 1; funext i; ext k'
        simp only [Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · refine ⟨fun h1 ↦ h1.trans ?_, fun h1 ↦ h1.trans ?_⟩ <;>
      · funext i; ext k'
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Recursive synchronous Velocity–Verlet trajectory `(x, v)` generated from `(x₀, v₀)`. -/
noncomputable def syncVVTrajectory (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bMinus bPlus : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (x₀ v₀ : ι → EuclideanSpace ℝ (Fin d)) :
    ℕ → (ι → EuclideanSpace ℝ (Fin d)) × (ι → EuclideanSpace ℝ (Fin d))
  | 0 => (x₀, v₀)
  | k + 1 =>
    let prev := syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ k
    syncVVStep h ϱ Fint (bMinus k) (bPlus k) prev.1 prev.2
@[simp] lemma syncVVTrajectory_zero (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bMinus bPlus : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (x₀ v₀ : ι → EuclideanSpace ℝ (Fin d)) :
    syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ 0 = (x₀, v₀) := by
  unfold syncVVTrajectory; rfl
lemma syncVVTrajectory_succ (h : ℝ) (ϱ : ι → ℝ)
    (Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d))
    (bMinus bPlus : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (x₀ v₀ : ι → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ (k + 1) =
      syncVVStep h ϱ Fint (bMinus k) (bPlus k)
        (syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ k).1
        (syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ k).2 := by
  rw [syncVVTrajectory]

/-- Any finite prefix of `syncVVTrajectory` solves the forced discrete Euler–Lagrange equations for
`syncTrapezoidalDiscreteLagrangian`. -/
theorem syncVVTrajectory_isStepForcedDEL [Fintype ι] {h : ℝ} (hh : h ≠ 0) {ϱ V : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (hV : ∀ i, V i ≠ 0)
    {PiInt : (ι → EuclideanSpace ℝ (Fin d)) → ℝ}
    {Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    (bMinus bPlus : ℕ → ι → EuclideanSpace ℝ (Fin d))
    (x₀ v₀ : ι → EuclideanSpace ℝ (Fin d)) (N : ℕ)
    (hPi : ∀ k : Fin (N + 1),
      HasFDerivAt PiInt
        (bodyPairing fun i ↦ -(V i • Fint (syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ k.1).1 i))
        (syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ k.1).1) :
    IsStepForcedDiscreteEulerLagrange
      (fun _ ↦ syncTrapezoidalDiscreteLagrangian h ϱ V PiInt)
      (fun k _ _ ↦ voxelPairing V (bMinus k))
      (fun k _ _ ↦ voxelPairing V (bPlus k))
      (fun k : Fin (N + 1) ↦ (syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ k.1).1) := by
  rw [isStepForcedDEL_syncTrapezoidal_iff_exists_syncVV hh hϱ hV hPi]
  refine ⟨fun k ↦ (syncVVTrajectory h ϱ Fint bMinus bPlus x₀ v₀ k.1).2, fun k ↦ ?_⟩
  rw [isSyncVVStep_iff_eq_syncVVStep]
  exact (syncVVTrajectory_succ h ϱ Fint bMinus bPlus x₀ v₀ k.1).symm

end SyncTrapezoidalAndVV

/-! ### 4. Discrete Momentum Conservation for Conservative Synchronous Velocity–Verlet -/

section MomentumConservation
variable {ι : Type*} [Fintype ι]

/-- One-step discrete linear momentum conservation for conservative (`b = 0`) synchronous
Velocity–Verlet under total internal force balance `∑ i, V i • Fint x i = 0`. -/
theorem linearMomentum_eq_of_isSyncVVStep {d : ℕ} {h : ℝ} {ϱ V : ι → ℝ} (hϱ : ∀ i, ϱ i ≠ 0)
    {Fint : (ι → EuclideanSpace ℝ (Fin d)) → ι → EuclideanSpace ℝ (Fin d)}
    {x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)}
    (hvv : IsSyncVVStep h ϱ Fint 0 0 x₀ v₀ x₁ v₁)
    (hbal₀ : (∑ i : ι, V i • Fint x₀ i) = 0) (hbal₁ : (∑ i : ι, V i • Fint x₁ i) = 0) :
    linearMomentum ϱ V v₁ = linearMomentum ϱ V v₀ := by
  rcases hvv with ⟨_, hv₁⟩; rw [linearMomentum_def, linearMomentum_def, hv₁]
  simp only [Pi.zero_apply, smul_zero, add_zero, smul_add, smul_smul, Finset.sum_add_distrib]
  have hterm : ∀ (a : ι → EuclideanSpace ℝ (Fin d)),
      (∑ i : ι, (ϱ i * V i * (h / (2 * ϱ i))) • a i) = (h / 2) • ∑ i : ι, V i • a i := fun a ↦ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; field_simp [hϱ i]
  rw [hterm (Fint x₀), hterm (Fint x₁), hbal₀, hbal₁, smul_zero, add_zero, add_zero]

/-- One-step discrete 3D angular momentum conservation for conservative (`b = 0`) synchronous
Velocity–Verlet under total internal torque balance `∑ i, V i • cross3 (x i) (Fint x i) = 0`. -/
theorem angularMomentum_eq_of_isSyncVVStep {h : ℝ} {ϱ V : ι → ℝ} (hϱ : ∀ i, ϱ i ≠ 0)
    {Fint : (ι → EuclideanSpace ℝ (Fin 3)) → ι → EuclideanSpace ℝ (Fin 3)}
    {x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin 3)}
    (hvv : IsSyncVVStep h ϱ Fint 0 0 x₀ v₀ x₁ v₁)
    (htor₀ : (∑ i : ι, V i • cross3 (x₀ i) (Fint x₀ i)) = 0)
    (htor₁ : (∑ i : ι, V i • cross3 (x₁ i) (Fint x₁ i)) = 0) :
    angularMomentum ϱ V x₁ v₁ = angularMomentum ϱ V x₀ v₀ := by
  rcases hvv with ⟨hx₁, hv₁⟩
  let vHalf : ι → EuclideanSpace ℝ (Fin 3) := fun i ↦ v₀ i + (h / (2 * ϱ i)) • Fint x₀ i
  have hx₁' : ∀ i, x₁ i = x₀ i + h • vHalf i := fun i ↦ by
    simpa [vHalf] using congrArg (fun f ↦ f i) hx₁
  have hv₁' : ∀ i, v₁ i = vHalf i + (h / (2 * ϱ i)) • Fint x₁ i := fun i ↦ by
    simpa [vHalf] using congrArg (fun f ↦ f i) hv₁
  have htorKill : ∀ (x a : ι → EuclideanSpace ℝ (Fin 3)),
      (∑ i : ι, V i • cross3 (x i) (a i)) = 0 →
      (∑ i : ι, (ϱ i * V i * (h / (2 * ϱ i))) • cross3 (x i) (a i)) = 0 := fun x a htor ↦ by
    calc (∑ i : ι, (ϱ i * V i * (h / (2 * ϱ i))) • cross3 (x i) (a i))
        = ∑ i : ι, (h / 2) • (V i • cross3 (x i) (a i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; field_simp [hϱ i]
      _ = (h / 2) • ∑ i : ι, V i • cross3 (x i) (a i) := Finset.smul_sum.symm
      _ = 0 := by rw [htor, smul_zero]
  rw [angularMomentum_def, angularMomentum_def]
  have step1 : (∑ i : ι, (ϱ i * V i) • cross3 (x₁ i) (v₁ i)) =
      ∑ i : ι, (ϱ i * V i) • cross3 (x₁ i) (vHalf i) := by
    simp_rw [hv₁', map_add, LinearMap.map_smul, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [htorKill x₁ (Fint x₁) htor₁, add_zero]
  have step2 : (∑ i : ι, (ϱ i * V i) • cross3 (x₁ i) (vHalf i)) =
      ∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (vHalf i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hx₁', LinearMap.map_add cross3 (x₀ i) (h • vHalf i), LinearMap.add_apply,
        LinearMap.map_smul cross3 h (vHalf i), LinearMap.smul_apply, cross3_self, smul_zero,
        add_zero]
  have step3 : (∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (vHalf i)) =
      ∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (v₀ i) := by
    simp_rw [vHalf, map_add, LinearMap.map_smul, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [htorKill x₀ (Fint x₀) htor₀, add_zero]
  exact step1.trans (step2.trans step3)

/-- Exact discrete linear momentum conservation along any conservative synchronous Velocity–Verlet
trajectory in dual-horizon bond-based peridynamics. -/
theorem linearMomentum_eq_of_syncVV_dhbbpd {d : ℕ} {h : ℝ} (X : ι → EuclideanSpace ℝ (Fin d))
    {ϱ V δ : ι → ℝ} (hϱ : ∀ i, ϱ i ≠ 0)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {N : ℕ} {x v : Fin (N + 1) → ι → EuclideanSpace ℝ (Fin d)}
    (hvv : ∀ k : Fin N, IsSyncVVStep h ϱ (dualHorizonInternalForce X V δ f) 0 0
      (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ)) (k : Fin (N + 1)) :
    linearMomentum ϱ V (v k) = linearMomentum ϱ V (v 0) := by
  have hind : ∀ n (hn : n < N + 1),
      linearMomentum ϱ V (v ⟨n, hn⟩) = linearMomentum ϱ V (v 0) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      exact (linearMomentum_eq_of_isSyncVVStep hϱ (hvv ⟨m, by omega⟩)
        (sum_dualHorizonInternalForce_eq_zero X V δ f (x ⟨m, by omega⟩))
        (sum_dualHorizonInternalForce_eq_zero X V δ f (x ⟨m + 1, hm⟩))).trans (ih (by omega))
  exact hind k.1 k.2

/-- Exact discrete 3D angular momentum conservation along any conservative synchronous
Velocity–Verlet trajectory in dual-horizon bond-based peridynamics with central pairwise forces. -/
theorem angularMomentum_eq_of_syncVV_dhbbpd {h : ℝ} (X : ι → EuclideanSpace ℝ (Fin 3))
    {ϱ V δ : ι → ℝ} (hϱ : ∀ i, ϱ i ≠ 0)
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {N : ℕ} {x v : Fin (N + 1) → ι → EuclideanSpace ℝ (Fin 3)}
    (hcentral : ∀ k : Fin (N + 1), ∀ i j,
      ∃ φ : ℝ, f i j (defBond (x k) i j) (refBond X i j) = φ • defBond (x k) i j)
    (hvv : ∀ k : Fin N, IsSyncVVStep h ϱ (dualHorizonInternalForce X V δ f) 0 0
      (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ)) (k : Fin (N + 1)) :
    angularMomentum ϱ V (x k) (v k) = angularMomentum ϱ V (x 0) (v 0) := by
  have hind : ∀ n (hn : n < N + 1),
      angularMomentum ϱ V (x ⟨n, hn⟩) (v ⟨n, hn⟩) = angularMomentum ϱ V (x 0) (v 0) := fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      exact (angularMomentum_eq_of_isSyncVVStep hϱ (hvv ⟨m, by omega⟩)
        (sum_cross_dualHorizonInternalForce_eq_zero X V δ (x ⟨m, by omega⟩)
          (hcentral ⟨m, by omega⟩))
        (sum_cross_dualHorizonInternalForce_eq_zero X V δ (x ⟨m + 1, hm⟩)
          (hcentral ⟨m + 1, hm⟩))).trans (ih (by omega))
  exact hind k.1 k.2

end MomentumConservation

section Witness

/-- Non-vacuity witness on the non-uniform 8-point bar (`barRefPos`, `barHorizon` from
`Defs.lean`). -/
theorem nonUniformBar_syncVV_witness (v₀ : Fin 8 → EuclideanSpace ℝ (Fin 3)) :
    let π : Fin 8 → Fin 8 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun _ _ u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let f : Fin 8 → Fin 8 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun _ _ u _ ↦ u
    let traj := syncVVTrajectory 1 (fun _ ↦ 1)
      (dualHorizonInternalForce barRefPos (fun _ ↦ 1) barHorizon f) 0 0 barRefPos v₀
    let x : Fin 3 → Fin 8 → EuclideanSpace ℝ (Fin 3) := fun k ↦ (traj k.1).1
    let v : Fin 3 → Fin 8 → EuclideanSpace ℝ (Fin 3) := fun k ↦ (traj k.1).2
    IsForcedDiscreteEulerLagrange
      (syncTrapezoidalDiscreteLagrangian 1 (fun _ ↦ 1) (fun _ ↦ 1)
        (internalPotentialEnergy barRefPos (fun _ ↦ 1) barHorizon π)) 0 0 x ∧
    (∀ k : Fin 3,
      linearMomentum (fun _ ↦ 1) (fun _ ↦ 1) (v k) =
        linearMomentum (fun _ ↦ 1) (fun _ ↦ 1) (v 0) ∧
      angularMomentum (fun _ ↦ 1) (fun _ ↦ 1) (x k) (v k) =
        angularMomentum (fun _ ↦ 1) (fun _ ↦ 1) (x 0) (v 0)) := by
  intro π f traj x v
  have hgrad : ∀ w : EuclideanSpace ℝ (Fin 3),
      HasGradientAt (fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) w w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasFDerivAt_norm_sq_real w).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext δw; simp [InnerProductSpace.toDual_apply_apply]
  have hdel := syncVVTrajectory_isStepForcedDEL (h := 1) one_ne_zero (ϱ := fun _ ↦ 1)
    (V := fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)
    (PiInt := internalPotentialEnergy barRefPos (fun _ ↦ 1) barHorizon π)
    (Fint := dualHorizonInternalForce barRefPos (fun _ ↦ 1) barHorizon f)
    0 0 barRefPos v₀ 2 fun k ↦
      hasFDerivAt_internalPotentialEnergy_bodyPairing barRefPos (fun _ ↦ 1) barHorizon
        fun i j _ ↦ hgrad (defBond (x k) i j)
  have hvv : ∀ k : Fin 2,
      IsSyncVVStep 1 (fun _ ↦ 1)
        (dualHorizonInternalForce barRefPos (fun _ ↦ 1) barHorizon f) 0 0
        (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ) := fun k ↦ by
    rw [isSyncVVStep_iff_eq_syncVVStep]
    exact (syncVVTrajectory_succ 1 (fun _ ↦ 1)
      (dualHorizonInternalForce barRefPos (fun _ ↦ 1) barHorizon f) 0 0 barRefPos v₀ k.1).symm
  have hb0 : voxelPairing (fun _ : Fin 8 ↦ (1 : ℝ))
      (0 : Fin 8 → EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [voxelPairing_def]; simp_rw [Pi.zero_apply, smul_zero]; exact bodyPairing_zero
  refine ⟨?_, fun k ↦ ⟨linearMomentum_eq_of_syncVV_dhbbpd barRefPos (fun _ ↦ one_ne_zero) f hvv k,
    angularMomentum_eq_of_syncVV_dhbbpd barRefPos (fun _ ↦ one_ne_zero)
      (fun _ _ _ ↦ ⟨1, by simp [f]⟩) hvv k⟩⟩
  rw [isForcedDiscreteEulerLagrange_iff]
  rw [isStepForcedDiscreteEulerLagrange_iff] at hdel
  intro j hj
  have hj' := hdel j hj
  simp only [Pi.zero_apply, hb0, add_zero] at hj' ⊢
  exact hj'

end Witness

end Papers.arxiv_2608_23121
