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

public import Papers.arxiv_2608_23121.AsynchronousVI

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asynchronous Symplectic Euler and Priority-Queue Impulse Accumulation

Formalization of Section 4.2.2 (Eqs. (50)–(53), Algorithm 2, and Figure 8) together with the
priority-queue pairwise impulse accumulation analysis for Algorithms 1–2 of Prateek et al.
(`arXiv:2608.23121v2`):
1. Asynchronous Symplectic Euler (ASE): global left-endpoint action (Eqs. (50)–(51)) decomposition
   into stepwise discrete Lagrangians (Eq. (53)), equivalence (`↔`) with the ASE scheme
   (Eq. (52)), and exact discrete linear and 3D angular momentum conservation on arbitrary
   asynchronous grids.
2. Priority-queue (PQ) pairwise impulse accumulation equivalence for Algorithms 1–2 and a
   counterexample showing that the printed $V_j$ factor (in place of $V_i$) in the dual-horizon
   accumulation step violates total internal force balance.

Checked under standard Lean axioms.

## Source correspondence
- `chapter/vi_section.tex` (Section 4.2.2): Equations (50)–(53), Algorithms 1–2, and Figure 8.

## Formalization notes
- In `chapter/vi_section.tex`, Algorithm 1 (lines 262–265 and 277–280) and Algorithm 2
  (lines 486–489) multiply the dual-horizon force contribution to $\mathbf{F}_j^\pm$ by $V_j$
  instead of $V_i$, disagreeing with the governing update equations (Eq. (48) and Eq. (52))
  whenever $V_i \neq V_j$. `pqAccumulatedImpulse_eq_avvInternalImpulsePlus` proves exact
  agreement with weight $V_i$, and `sum_pqErratumImpulse_twoPoint_ne_zero` proves that using
  $V_j$ violates total internal force balance.
-/

public section

namespace Papers.arxiv_2608_23121

open scoped BigOperators

/-! ### 1. Asynchronous Symplectic Euler (ASE, Section 4.2.2) -/

section AsynchronousSymplecticEuler

variable {ι : Type*} [Fintype ι] {M d : ℕ}

/-- Global asynchronous Symplectic Euler discrete action (Equations (50)–(51)):
kinetic energy integrated over global intervals $[\theta^k, \theta^{k+1}]$ minus left-endpoint
quadrature of each local potential $\pi_i^{\mathrm{int}}$ over $[t_i^\tau, t_i^{\tau+1}]$. -/
noncomputable def aseDiscreteAction (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k : Fin M, g.globalStep k *
      kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (x k.succ - x k.castSucc))) -
    ∑ i : ι, ∑ τ : Fin (g.M_loc i), g.localStep i τ *
      localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.castSucc)) * V i

/-- Stepwise ASE discrete Lagrangian $L_d^{\mathrm{ASE}, k}(\mathbf{x}^k, \mathbf{x}^{k+1})$ on
the global interval $[\theta^k, \theta^{k+1}]$ (Equation (53)). -/
noncomputable def aseStepDiscreteLagrangian (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (x₀ x₁ : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hk : k < M then
    let kFin : Fin M := ⟨k, hk⟩
    g.globalStep kFin * kineticEnergy ϱ V ((g.globalStep kFin)⁻¹ • (x₁ - x₀)) -
      ∑ i ∈ activePotentials g kFin.castSucc,
        forwardLocalStep g kFin.castSucc i * localPotentialEnergy X V δ π i x₀ * V i
  else 0

theorem aseStepDiscreteLagrangian_eq_of_lt (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin M) (x₀ x₁ : ι → EuclideanSpace ℝ (Fin d)) :
    aseStepDiscreteLagrangian g ϱ V δ X π k.1 x₀ x₁ =
      g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (x₁ - x₀)) -
        ∑ i ∈ activePotentials g k.castSucc,
          forwardLocalStep g k.castSucc i * localPotentialEnergy X V δ π i x₀ * V i := by
  unfold aseStepDiscreteLagrangian
  simp only [k.2, ↓reduceDIte]

/-- **ASE Discrete Action Decomposition** (Equations (50)–(51) = sum of Equation (53)):
summing $L_d^{\mathrm{ASE}, k}(\mathbf{x}^k, \mathbf{x}^{k+1})$ over $k = 0, \dots, M - 1$ equals
$\mathcal{S}_d^{\mathrm{ASE}}[\mathbf{x}_d]$ identically. -/
theorem aseDiscreteAction_eq_stepDiscreteActionSum (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d)) :
    stepDiscreteActionSum (aseStepDiscreteLagrangian g ϱ V δ X π) x =
      aseDiscreteAction g ϱ V δ X π x := by
  classical
  rw [stepDiscreteActionSum_def]
  simp_rw [aseStepDiscreteLagrangian_eq_of_lt, Finset.sum_sub_distrib]
  unfold aseDiscreteAction
  congr 1
  have h1 : ∀ m : Fin (M + 1),
      (∑ i ∈ activePotentials g m,
        forwardLocalStep g m i * localPotentialEnergy X V δ π i (x m) * V i) =
      ∑ i : ι, if i ∈ activePotentials g m then
        forwardLocalStep g m i * localPotentialEnergy X V δ π i (x m) * V i else 0 :=
    fun m ↦ by
      rw [← Finset.univ_inter (activePotentials g m), ← Finset.sum_ite_mem, Finset.univ_inter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hleft := sum_localStep_mul_left_eq_sum_forward g i
    (fun τ ↦ localPotentialEnergy X V δ π i (x (g.localToGlobal i τ)) * V i)
  have hloc : (∑ τ : Fin (g.M_loc i), g.localStep i τ *
        localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.castSucc)) * V i) =
      ∑ τ : Fin (g.M_loc i), g.localStep i τ *
        (localPotentialEnergy X V δ π i (x (g.localToGlobal i τ.castSucc)) * V i) :=
    Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [hloc, hleft]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk0 : i ∈ activePotentials g k.castSucc
  · simp only [hk0, ↓reduceIte, ↓reduceDIte]
    have hg0 : g.localToGlobal i ⟨localIndex g k.castSucc i, localIndex_lt hk0⟩ = k.castSucc :=
      localToGlobal_localIndex hk0
    rw [hg0]
    ring
  · simp only [hk0, ↓reduceIte, ↓reduceDIte]

/-- **Asynchronous Symplectic Euler (ASE) step relation** (Equation (52)):
explicit full-step velocity kick from active potentials at $\theta^k$, followed by symplectic
position update using $\mathbf{v}^{k+1}$. -/
def IsASEStep (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin M) (bExt x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) : Prop :=
  v₁ = (fun i ↦
    v₀ i + (g.globalStep k / ϱ i) • bExt i +
      (ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i) ∧
  x₁ = x₀ + g.globalStep k • v₁

@[simp, grind =]
lemma isASEStep_iff (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin M) (bExt x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)) :
    IsASEStep g ϱ V δ X f k bExt x₀ v₀ x₁ v₁ ↔
      v₁ = (fun i ↦
        v₀ i + (g.globalStep k / ϱ i) • bExt i +
          (ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i) ∧
      x₁ = x₀ + g.globalStep k • v₁ := Iff.rfl

private theorem forcedMomentum_ase_minus (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (X : ι → EuclideanSpace ℝ (Fin d))
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (k : Fin M) (bExt x₀ x₁ : ι → EuclideanSpace ℝ (Fin d))
    (hgrad₀ : ∀ i ∈ activePotentials g k.castSucc, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond x₀ i j) (refBond X i j)) (defBond x₀ i j)) :
    forcedDiscreteMomentumMinus (aseStepDiscreteLagrangian g ϱ V δ X π k.1)
        (fun _ _ ↦ voxelPairing V (fun i ↦ g.globalStep k • bExt i)) x₀ x₁ =
      bodyPairing fun i ↦
        (ϱ i * V i / g.globalStep k) • (x₁ i - x₀ i) -
          V i • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i -
          (g.globalStep k * V i) • bExt i := by
  have hL : (fun x ↦ aseStepDiscreteLagrangian g ϱ V δ X π k.1 x x₁) =
      fun x ↦ g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (x₁ - x)) -
        (2 : ℝ) * ∑ i ∈ activePotentials g k.castSucc,
          (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x * V i := by
    funext x
    rw [aseStepDiscreteLagrangian_eq_of_lt, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hvel := ((hasFDerivAt_const x₁ x₀).fun_sub (hasFDerivAt_id (𝕜 := ℝ) x₀)).const_smul
    (g.globalStep k)⁻¹
  have hkin := ((hasFDerivAt_kineticEnergy_bodyPairing ϱ V ((g.globalStep k)⁻¹ • (x₁ - x₀))).comp
    x₀ hvel).const_mul (g.globalStep k)
  have hpot := (hasFDerivAt_activePotentialSum g X V δ k.castSucc
    (forwardLocalStep g k.castSucc) hgrad₀).const_mul (2 : ℝ)
  have htot : HasFDerivAt
      (fun x ↦ g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (x₁ - x)) -
        (2 : ℝ) * ∑ i ∈ activePotentials g k.castSucc,
          (forwardLocalStep g k.castSucc i / 2) * localPotentialEnergy X V δ π i x * V i)
      _ x₀ := hkin.fun_sub hpot
  rw [forcedDiscreteMomentumMinus_def, VariationalIntegrator.discreteMomentumMinus_def,
    hL, htot.fderiv]
  ext δx
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, bodyPairing_apply, voxelPairing_apply,
    Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_neg_left, smul_eq_mul, zero_sub, neg_sub,
    Finset.mul_sum, avvInternalImpulsePlus_def]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  rw [inner_neg_right, inner_neg_right]
  have hh := g.globalStep_ne_zero k
  field_simp [hh]
  ring

private theorem forcedMomentum_ase_plus (g : AsyncTimeGrid ι M) (ϱ V δ : ι → ℝ)
    (X : ι → EuclideanSpace ℝ (Fin d))
    (π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k : Fin M) (x₀ x₁ : ι → EuclideanSpace ℝ (Fin d)) :
    forcedDiscreteMomentumPlus (aseStepDiscreteLagrangian g ϱ V δ X π k.1) 0 x₀ x₁ =
      bodyPairing fun i ↦ (ϱ i * V i / g.globalStep k) • (x₁ i - x₀ i) := by
  have hL : (fun y ↦ aseStepDiscreteLagrangian g ϱ V δ X π k.1 x₀ y) =
      fun y ↦ g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (y - x₀)) -
        ∑ i ∈ activePotentials g k.castSucc,
          forwardLocalStep g k.castSucc i * localPotentialEnergy X V δ π i x₀ * V i := by
    funext y; exact aseStepDiscreteLagrangian_eq_of_lt g ϱ V δ X π k x₀ y
  have hvel := ((hasFDerivAt_id (𝕜 := ℝ) x₁).fun_sub (hasFDerivAt_const x₀ x₁)).const_smul
    (g.globalStep k)⁻¹
  have hkin := ((hasFDerivAt_kineticEnergy_bodyPairing ϱ V ((g.globalStep k)⁻¹ • (x₁ - x₀))).comp
    x₁ hvel).const_mul (g.globalStep k)
  have htot : HasFDerivAt
      (fun y ↦ g.globalStep k * kineticEnergy ϱ V ((g.globalStep k)⁻¹ • (y - x₀)) -
        ∑ i ∈ activePotentials g k.castSucc,
          forwardLocalStep g k.castSucc i * localPotentialEnergy X V δ π i x₀ * V i)
      _ x₁ := hkin.fun_sub
    (hasFDerivAt_const (∑ i ∈ activePotentials g k.castSucc,
      forwardLocalStep g k.castSucc i * localPotentialEnergy X V δ π i x₀ * V i) x₁)
  rw [forcedDiscreteMomentumPlus_def, VariationalIntegrator.discreteMomentumPlus_def,
    hL, htot.fderiv]
  ext δx
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, bodyPairing_apply, Pi.zero_apply,
    Pi.smul_apply, Pi.sub_apply, real_inner_smul_left, real_inner_smul_right,
    smul_eq_mul, sub_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
  have hh := g.globalStep_ne_zero k
  field_simp [hh]

private lemma ase_scalar_equiv {h ϱ V : ℝ} (hh : h ≠ 0) (hϱ : ϱ ≠ 0) (hV : V ≠ 0)
    (x₀ v₀ x₁ v₁ I₀ b₀ : ℝ) :
    (v₁ = v₀ + (h / ϱ) * b₀ + ϱ⁻¹ * I₀ ∧ x₁ = x₀ + h * v₁) ↔
    (ϱ * V * v₀ = ϱ * V / h * (x₁ - x₀) - V * I₀ - (h * V) * b₀ ∧
      ϱ * V * v₁ = ϱ * V / h * (x₁ - x₀)) := by
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by rw [h2, h1]; field_simp [hh, hϱ, hV]; ring,
      by rw [h2]; field_simp [hh, hϱ, hV]; ring⟩
  · have hv₁ : v₁ = v₀ + (h / ϱ) * b₀ + ϱ⁻¹ * I₀ := by
      calc v₁ = (ϱ * V)⁻¹ * (ϱ * V * v₁) := by field_simp [hϱ, hV]
        _ = (ϱ * V)⁻¹ * (ϱ * V / h * (x₁ - x₀)) := by rw [h2]
        _ = (ϱ * V)⁻¹ * (ϱ * V * v₀ + V * I₀ + (h * V) * b₀) := by congr 1; linarith
        _ = _ := by field_simp [hh, hϱ, hV]; ring
    refine ⟨hv₁, ?_⟩
    calc x₁ = x₀ + (h / (ϱ * V)) * (ϱ * V / h * (x₁ - x₀)) := by
          field_simp [hh, hϱ, hV]; ring
      _ = x₀ + (h / (ϱ * V)) * (ϱ * V * v₁) := by rw [h2]
      _ = _ := by field_simp [hh, hϱ, hV]

/-- Single-panel equivalence (`↔`): `IsASEStep` holds iff the conjugate momenta satisfy the
forced discrete Legendre transforms of `aseStepDiscreteLagrangian`. -/
theorem isASEStep_iff_forcedLegendre (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (hV : ∀ i, V i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin d))
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (k : Fin M) {bExt x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)}
    (hgrad₀ : ∀ i ∈ activePotentials g k.castSucc, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond x₀ i j) (refBond X i j)) (defBond x₀ i j)) :
    IsASEStep g ϱ V δ X f k bExt x₀ v₀ x₁ v₁ ↔
      bodyPairing (fun i ↦ (ϱ i * V i) • v₀ i) =
        forcedDiscreteMomentumMinus (aseStepDiscreteLagrangian g ϱ V δ X π k.1)
          (fun _ _ ↦ voxelPairing V (fun i ↦ g.globalStep k • bExt i)) x₀ x₁ ∧
      bodyPairing (fun i ↦ (ϱ i * V i) • v₁ i) =
        forcedDiscreteMomentumPlus (aseStepDiscreteLagrangian g ϱ V δ X π k.1) 0 x₀ x₁ := by
  rw [forcedMomentum_ase_minus g X k bExt x₀ x₁ hgrad₀,
    forcedMomentum_ase_plus g ϱ V δ X π k x₀ x₁,
    bodyPairing_inj, bodyPairing_inj, isASEStep_iff]
  have hh := g.globalStep_ne_zero k
  constructor <;> rintro ⟨hv, hx⟩ <;> refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> ext c <;>
    have hvk := congrArg (fun fn ↦ (fn i : EuclideanSpace ℝ (Fin d)) c) hv <;>
    have hxk := congrArg (fun fn ↦ (fn i : EuclideanSpace ℝ (Fin d)) c) hx <;>
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at hvk hxk ⊢
  · exact ((ase_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _).mp ⟨hvk, hxk⟩).1
  · exact ((ase_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _).mp ⟨hvk, hxk⟩).2
  · exact ((ase_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _).mpr ⟨hvk, hxk⟩).1
  · exact ((ase_scalar_equiv hh (hϱ i) (hV i) _ _ _ _ _ _).mpr ⟨hvk, hxk⟩).2

/-- **Variational derivation of ASE** (Equation (52) `↔` Equation (36) for Equation (53)):
the step-indexed forced discrete Euler–Lagrange equations for `aseStepDiscreteLagrangian` hold iff
there exists a velocity trajectory satisfying `IsASEStep` on every global interval. -/
theorem isStepForcedDEL_ase_iff_exists_ase (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (hV : ∀ i, V i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin d))
    {π : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {bExt : ℕ → ι → EuclideanSpace ℝ (Fin d)}
    {x : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ k : Fin (M + 1), ∀ i ∈ activePotentials g k, ∀ j ∈ horizonFamily X δ i,
      HasGradientAt (fun u ↦ π i j u (refBond X i j))
        (f i j (defBond (x k) i j) (refBond X i j)) (defBond (x k) i j)) :
    IsStepForcedDiscreteEulerLagrange
        (aseStepDiscreteLagrangian g ϱ V δ X π)
        (fun k _ _ ↦ if hk : k < M then
          voxelPairing V (fun i ↦ g.globalStep ⟨k, hk⟩ • bExt k i) else 0)
        0 x ↔
      ∃ v : Fin (M + 1) → ι → EuclideanSpace ℝ (Fin d), ∀ k : Fin M,
        IsASEStep g ϱ V δ X f k (bExt k.1)
          (x k.castSucc) (v k.castSucc) (x k.succ) (v k.succ) := by
  rw [isStepForcedDiscreteEulerLagrange_iff_exists_momentum]
  constructor
  · rintro ⟨p, hp⟩
    let v₁ : Fin M → ι → EuclideanSpace ℝ (Fin d) := fun k i ↦
      (g.globalStep k)⁻¹ • (x k.succ i - x k.castSucc i)
    let v₀ : Fin M → ι → EuclideanSpace ℝ (Fin d) := fun k i ↦
      v₁ k i - (g.globalStep k / ϱ i) • bExt k.1 i -
        (ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc (x k.castSucc) i
    have hM : ∀ k : Fin M, p k.castSucc = bodyPairing (fun i ↦ (ϱ i * V i) • v₀ k i) :=
      fun k ↦ by
        have hm := (hp k).1
        have hfM : (if hk : k.1 < M then
              voxelPairing V (fun i ↦ g.globalStep ⟨k.1, hk⟩ • bExt k.1 i) else 0) =
            voxelPairing V (fun i ↦ g.globalStep k • bExt k.1 i) := by
          simp only [k.isLt, ↓reduceDIte]
        rw [stepForcedDiscreteMomentumMinus_def, hfM,
          ← forcedDiscreteMomentumMinus_def (fMinus := fun _ _ ↦
            voxelPairing V (fun i ↦ g.globalStep k • bExt k.1 i)),
          forcedMomentum_ase_minus g X k (bExt k.1) _ _ (hgrad k.castSucc)] at hm
        refine hm.trans (congrArg bodyPairing (funext fun i ↦ ?_))
        ext c; simp only [v₀, v₁, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hh := g.globalStep_ne_zero k
        field_simp [hh, hϱ i, hV i]; ring
    have hP : ∀ k : Fin M, p k.succ = bodyPairing (fun i ↦ (ϱ i * V i) • v₁ k i) := fun k ↦ by
      have hpl := (hp k).2
      simp only [stepForcedDiscreteMomentumPlus_def, Pi.zero_apply, add_zero] at hpl
      have hfp : forcedDiscreteMomentumPlus (aseStepDiscreteLagrangian g ϱ V δ X π k.1)
          0 (x k.castSucc) (x k.succ) =
          VariationalIntegrator.discreteMomentumPlus
            (aseStepDiscreteLagrangian g ϱ V δ X π k.1) (x k.castSucc) (x k.succ) := by
        simp only [forcedDiscreteMomentumPlus_def, Pi.zero_apply, add_zero]
      rw [← hfp, forcedMomentum_ase_plus g ϱ V δ X π k _ _] at hpl
      refine hpl.trans (congrArg bodyPairing (funext fun i ↦ ?_))
      ext c; simp only [v₁, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      have hh := g.globalStep_ne_zero k
      field_simp [hh, hϱ i, hV i]
    refine ⟨fun i ↦ if hi : i.1 < M then v₀ ⟨i.1, hi⟩
      else if _ : 0 < M then v₁ ⟨M - 1, by omega⟩ else 0, fun k ↦ ?_⟩
    dsimp only
    have hcast : (if hk : k.castSucc.1 < M then v₀ ⟨k.castSucc.1, hk⟩
        else if _ : 0 < M then v₁ ⟨M - 1, by omega⟩ else 0) = v₀ k := by
      simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte]
    have hsucc : (if hk : k.succ.1 < M then v₀ ⟨k.succ.1, hk⟩
        else if _ : 0 < M then v₁ ⟨M - 1, by omega⟩ else 0) = v₁ k := by
      by_cases hk : k.1 + 1 < M
      · simp only [Fin.val_succ, hk, ↓reduceDIte]
        have hpeq : bodyPairing (fun i ↦ (ϱ i * V i) • v₀ ⟨k.1 + 1, hk⟩ i) =
            bodyPairing (fun i ↦ (ϱ i * V i) • v₁ k i) := by
          rw [← hM ⟨k.1 + 1, hk⟩, ← hP k]; congr 1
        rw [bodyPairing_inj] at hpeq; ext i c
        exact mul_left_cancel₀ (mul_ne_zero (hϱ i) (hV i))
          (by simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun fn ↦ fn i c) hpeq)
      · have hM0 : 0 < M := by omega
        have hkM : k.1 = M - 1 := by omega
        simp only [Fin.val_succ, hk, ↓reduceDIte, hM0]; congr 1; exact Fin.ext hkM.symm
    rw [hcast, hsucc, isASEStep_iff_forcedLegendre g hϱ hV X k (hgrad k.castSucc)]
    refine ⟨?_, ?_⟩
    · rw [← hM k]; convert (hp k).1 using 1
      have hfM : (if hk : k.1 < M then
            voxelPairing V (fun i ↦ g.globalStep ⟨k.1, hk⟩ • bExt k.1 i) else 0) =
          voxelPairing V (fun i ↦ g.globalStep k • bExt k.1 i) := by
        simp only [k.isLt, ↓reduceDIte]
      simp only [forcedDiscreteMomentumMinus_def, stepForcedDiscreteMomentumMinus_def, hfM]
    · rw [← hP k]; convert (hp k).2 using 1
      simp only [forcedDiscreteMomentumPlus_def, stepForcedDiscreteMomentumPlus_def,
        Pi.zero_apply, add_zero]
  · rintro ⟨v, hv⟩
    refine ⟨fun i ↦ bodyPairing (fun n ↦ (ϱ n * V n) • v i n), fun k ↦ ?_⟩
    have hk := (isASEStep_iff_forcedLegendre g hϱ hV X k (hgrad k.castSucc)).mp (hv k)
    have hfM : (if hk : k.1 < M then
          voxelPairing V (fun i ↦ g.globalStep ⟨k.1, hk⟩ • bExt k.1 i) else 0) =
        voxelPairing V (fun i ↦ g.globalStep k • bExt k.1 i) := by
      simp only [k.isLt, ↓reduceDIte]
    simpa only [stepForcedDiscreteMomentumMinus_def, stepForcedDiscreteMomentumPlus_def,
      forcedDiscreteMomentumMinus_def, forcedDiscreteMomentumPlus_def, hfM,
      Pi.zero_apply, add_zero] using hk

/-- **Exact discrete linear momentum conservation for conservative ASE**: across any global step
$[\theta^k, \theta^{k+1}]$ with zero external forces, total linear momentum is preserved
identically on arbitrary asynchronous time grids. -/
theorem linearMomentum_eq_of_isASEStep (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin d))
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin M) {x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin d)}
    (hase : IsASEStep g ϱ V δ X f k 0 x₀ v₀ x₁ v₁) :
    linearMomentum ϱ V v₁ = linearMomentum ϱ V v₀ := by
  rcases hase with ⟨hv₁, _⟩
  rw [linearMomentum_def, linearMomentum_def, hv₁]
  simp only [Pi.zero_apply, smul_zero, add_zero, smul_add, smul_smul, Finset.sum_add_distrib]
  have hterm : (∑ i : ι, (ϱ i * V i * (ϱ i)⁻¹) •
      avvInternalImpulsePlus g X V δ f k.castSucc x₀ i) = 0 := by
    calc (∑ i : ι, (ϱ i * V i * (ϱ i)⁻¹) •
          avvInternalImpulsePlus g X V δ f k.castSucc x₀ i)
        = ∑ i : ι, V i • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i :=
          Finset.sum_congr rfl fun i _ ↦ by congr 1; field_simp [hϱ i]
      _ = 0 := sum_avvInternalImpulsePlus_eq_zero g X V δ f k.castSucc x₀
  rw [hterm, add_zero]

/-- **Exact discrete 3D angular momentum conservation for conservative ASE**: across any global
step $[\theta^k, \theta^{k+1}]$ with central pairwise forces and zero external forces, total
angular momentum $\mathbf{J}$ is preserved identically on arbitrary asynchronous time grids. -/
theorem angularMomentum_eq_of_isASEStep (g : AsyncTimeGrid ι M) {ϱ V δ : ι → ℝ}
    (hϱ : ∀ i, ϱ i ≠ 0) (X : ι → EuclideanSpace ℝ (Fin 3))
    {f : ι → ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (k : Fin M) {x₀ v₀ x₁ v₁ : ι → EuclideanSpace ℝ (Fin 3)}
    (hase : IsASEStep g ϱ V δ X f k 0 x₀ v₀ x₁ v₁)
    (hcentral₀ : ∀ i j, ∃ φ : ℝ, f i j (defBond x₀ i j) (refBond X i j) = φ • defBond x₀ i j) :
    angularMomentum ϱ V x₁ v₁ = angularMomentum ϱ V x₀ v₀ := by
  rcases hase with ⟨hv₁, hx₁⟩
  have hx₁' : ∀ i, x₁ i = x₀ i + g.globalStep k • v₁ i := fun i ↦ by
    simpa using congrArg (fun fn ↦ fn i) hx₁
  have hv₁' : ∀ i, v₁ i =
      v₀ i + (ϱ i)⁻¹ • avvInternalImpulsePlus g X V δ f k.castSucc x₀ i := fun i ↦ by
    simpa using congrArg (fun fn ↦ fn i) hv₁
  rw [angularMomentum_def, angularMomentum_def]
  have step1 : (∑ i : ι, (ϱ i * V i) • cross3 (x₁ i) (v₁ i)) =
      ∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (v₁ i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hx₁', LinearMap.map_add cross3 (x₀ i) (g.globalStep k • v₁ i), LinearMap.add_apply,
        LinearMap.map_smul cross3 (g.globalStep k) (v₁ i), LinearMap.smul_apply, cross3_self,
        smul_zero, add_zero]
  have step2 : (∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (v₁ i)) =
      ∑ i : ι, (ϱ i * V i) • cross3 (x₀ i) (v₀ i) := by
    simp_rw [hv₁', map_add, LinearMap.map_smul, smul_add, Finset.sum_add_distrib, smul_smul]
    have htor : (∑ i : ι, (ϱ i * V i * (ϱ i)⁻¹) •
        cross3 (x₀ i) (avvInternalImpulsePlus g X V δ f k.castSucc x₀ i)) = 0 := by
      calc (∑ i : ι, (ϱ i * V i * (ϱ i)⁻¹) •
            cross3 (x₀ i) (avvInternalImpulsePlus g X V δ f k.castSucc x₀ i))
          = ∑ i : ι, V i • cross3 (x₀ i) (avvInternalImpulsePlus g X V δ f k.castSucc x₀ i) :=
            Finset.sum_congr rfl fun i _ ↦ by congr 1; field_simp [hϱ i]
        _ = 0 := sum_cross_avvInternalImpulsePlus_eq_zero g X V δ k.castSucc x₀ hcentral₀
    rw [htor, add_zero]
  exact step1.trans step2

end AsynchronousSymplecticEuler

/-! ### 2. Priority-Queue Accumulation Equivalence and Algorithm 1–2 Volume Erratum -/

section PriorityQueueAccumulation

variable {ι : Type*} [Fintype ι] {M d : ℕ}

/-- Priority-queue pairwise impulse accumulation at global node `k` over all active potentials
`i ∈ activePotentials g k` and neighbours `j ∈ activeFamily g X δ k i` with step weight `w i`:
each active pair `(i, j)` contributes `+ (w i * V j) • f i j` to node `i` and
`- (w i * V i) • f i j` to node `j` (matching the commented draft at `vi_section.tex` lines 361
and 380). -/
noncomputable def pqAccumulatedImpulse (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (n : ι) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact
    (∑ i ∈ activePotentials g k, ∑ j ∈ activeFamily g X δ k i,
      if i = n then (w i * V j) • f i j (defBond x i j) (refBond X i j) else 0) -
    (∑ i ∈ activePotentials g k, ∑ j ∈ activeFamily g X δ k i,
      if j = n then (w i * V i) • f i j (defBond x i j) (refBond X i j) else 0)

/-- **Priority-Queue Accumulation Equivalence** (Algorithms 1–2 vs Equations (48) and (52)):
accumulating `+ (w i * V j) • f i j` onto `i` and `- (w i * V i) • f i j` onto `j` across active
potentials `i ∈ activePotentials g k` reproduces the dual-horizon asynchronous internal impulse
identically. -/
theorem pqAccumulatedImpulse_eq_avvInternalImpulsePlus (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (x : ι → EuclideanSpace ℝ (Fin d)) (n : ι) :
    pqAccumulatedImpulse g X V δ f k (forwardLocalStep g k) x n =
      avvInternalImpulsePlus g X V δ f k x n := by
  classical
  unfold pqAccumulatedImpulse
  rw [avvInternalImpulsePlus_def]
  congr 1
  · by_cases hn : n ∈ activePotentials g k
    · rw [Finset.sum_eq_single n (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
        (fun h ↦ absurd hn h)]
      have haf : activeFamily g X δ k n = horizonFamily X δ n :=
        Finset.ext fun j ↦ by simp [mem_activeFamily_iff, hn]
      rw [haf, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [↓reduceIte, smul_smul]
    · have haf : activeFamily g X δ k n = ∅ :=
        Finset.ext fun j ↦ by simp [mem_activeFamily_iff, hn]
      rw [haf, Finset.sum_empty, smul_zero]
      exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by
        simp [show i ≠ n by rintro rfl; exact hn hi]
  · have hleft : (∑ i ∈ activePotentials g k, ∑ j ∈ activeFamily g X δ k i,
        if j = n then (forwardLocalStep g k i * V i) •
          f i j (defBond x i j) (refBond X i j) else 0) =
        ∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i,
          if j = n then (forwardLocalStep g k i * V i) •
            f i j (defBond x i j) (refBond X i j) else 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have haf : activeFamily g X δ k i = horizonFamily X δ i :=
        Finset.ext fun j ↦ by simp [mem_activeFamily_iff, hi]
      rw [haf]
    have hright : (∑ j ∈ activeDualFamily g X δ k n,
        (forwardLocalStep g k j * V j) • f j n (defBond x j n) (refBond X j n)) =
        ∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i,
          if j = n then (forwardLocalStep g k i * V i) •
            f i j (defBond x i j) (refBond X i j) else 0 := by
      have hswap := sum_activeDualFamily_swap g X δ k (fun a b ↦
        if b = n then (forwardLocalStep g k a * V a) •
          f a b (defBond x a b) (refBond X a b) else 0)
      have hcoll : (∑ i : ι, ∑ j ∈ activeDualFamily g X δ k i,
          if i = n then (forwardLocalStep g k j * V j) •
            f j i (defBond x j i) (refBond X j i) else 0) =
          ∑ j ∈ activeDualFamily g X δ k n,
            (forwardLocalStep g k j * V j) • f j n (defBond x j n) (refBond X j n) := by
        rw [Finset.sum_eq_single n (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
          (fun h ↦ absurd (Finset.mem_univ n) h)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [↓reduceIte]
      rw [← hcoll, hswap]
    rw [hleft, hright]

/-- Printed Algorithm 1–2 impulse accumulation using `V j` instead of `V i` on the dual-horizon
contribution (`vi_section.tex` lines 264, 280, and 488). -/
noncomputable def pqErratumImpulse (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (n : ι) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact
    (∑ i ∈ activePotentials g k, ∑ j ∈ activeFamily g X δ k i,
      if i = n then (w i * V j) • f i j (defBond x i j) (refBond X i j) else 0) -
    (∑ i ∈ activePotentials g k, ∑ j ∈ activeFamily g X δ k i,
      if j = n then (w i * V j) • f i j (defBond x i j) (refBond X i j) else 0)

/-- **Algorithm 1–2 Volume-Weight Erratum Theorem**: using `V j` instead of `V i` on the
dual-horizon update produces a net volume-weighted internal impulse error
$\sum_{i \in \mathcal{K}(k)} \sum_{j \in \mathscr{H}_i} w_i V_j (V_i - V_j) \mathbf{f}_{ij}$,
violating total momentum conservation whenever voxel volumes are non-uniform ($V_i \neq V_j$). -/
theorem sum_pqErratumImpulse_eq (g : AsyncTimeGrid ι M)
    (X : ι → EuclideanSpace ℝ (Fin d)) (V δ : ι → ℝ)
    (f : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin (M + 1)) (w : ι → ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    (∑ n : ι, V n • pqErratumImpulse g X V δ f k w x n) =
      ∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i,
        (w i * V j * (V i - V j)) • f i j (defBond x i j) (refBond X i j) := by
  classical
  unfold pqErratumImpulse
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  have hcollapse (idx : ι → ι → ι) (F : ι → ι → EuclideanSpace ℝ (Fin d)) :
      (∑ n : ι, ∑ i ∈ activePotentials g k, ∑ j ∈ activeFamily g X δ k i,
        V n • (if idx i j = n then F i j else 0)) =
      ∑ i ∈ activePotentials g k, ∑ j ∈ horizonFamily X δ i, (V (idx i j)) • F i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have haf : activeFamily g X δ k i = horizonFamily X δ i :=
      Finset.ext fun j ↦ by simp [mem_activeFamily_iff, hi]
    rw [haf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (idx i j) (fun n _ hn ↦ by simp [hn.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte]
  rw [hcollapse (fun i _ ↦ i), hcollapse (fun _ j ↦ j), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1
  ring

/-- Concrete two-point counterexample on `twoPotentialGrid` at global step `k = 0` with non-uniform
volumes `V 0 = 1`, `V 1 = 2`, horizons `δ 0 = 1`, `δ 1 = 0`, and nonzero bond force: the printed
Algorithm 1–2 `V j` accumulation fails total internal force balance
(`∑ n, V n • pqErratumImpulse ≠ 0`), whereas `pqAccumulatedImpulse` gives `0`. -/
theorem sum_pqErratumImpulse_twoPoint_ne_zero :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦
      WithLp.toLp 2 ![if i = 0 then (0 : ℝ) else 1, 0, 0]
    let V : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let δ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let f : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun _ _ _ Y ↦ Y
    (∑ n : Fin 2, V n • pqErratumImpulse twoPotentialGrid X V δ f 0
      (forwardLocalStep twoPotentialGrid 0) X n) ≠ 0 := by
  classical
  intro X V δ f
  rw [sum_pqErratumImpulse_eq]
  have href01 : refBond X 0 1 = WithLp.toLp 2 ![1, 0, 0] := by
    ext c; fin_cases c <;> simp [refBond_def, X]
  have hnorm01 : ‖refBond X 0 1‖ = 1 := by
    rw [href01, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  have hact0 : (0 : Fin 2) ∈ activePotentials twoPotentialGrid 0 :=
    zero_mem_activePotentials twoPotentialGrid 0
  have hact1 : (1 : Fin 2) ∈ activePotentials twoPotentialGrid 0 :=
    zero_mem_activePotentials twoPotentialGrid 1
  have huniv : activePotentials twoPotentialGrid 0 = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ by fin_cases i <;> assumption
  have hfam0 : horizonFamily X δ 0 = Finset.univ := by
    refine Finset.eq_univ_of_forall fun j ↦ ?_
    fin_cases j
    · change (0 : Fin 2) ∈ horizonFamily X δ 0
      rw [mem_horizonFamily_iff, refBond_self, norm_zero]; simp [δ]
    · change (1 : Fin 2) ∈ horizonFamily X δ 0
      rw [mem_horizonFamily_iff, hnorm01]; simp [δ]
  have hfam1 : horizonFamily X δ 1 = {1} := by
    ext j
    fin_cases j
    · change (0 : Fin 2) ∈ horizonFamily X δ 1 ↔ (0 : Fin 2) ∈ ({1} : Finset (Fin 2))
      rw [mem_horizonFamily_iff, refBond_swap, norm_neg, hnorm01]; simp [δ]
    · change (1 : Fin 2) ∈ horizonFamily X δ 1 ↔ (1 : Fin 2) ∈ ({1} : Finset (Fin 2))
      rw [mem_horizonFamily_iff, refBond_self, norm_zero]; simp [δ]
  have hfwd0 : forwardLocalStep twoPotentialGrid 0 0 = 3 :=
    (twoPotentialGrid_node_three X δ).2.2.2.2.2.2
  rw [huniv, Fin.sum_univ_two, hfam0, hfam1, Fin.sum_univ_two, Finset.sum_singleton]
  simp only [refBond_self, defBond_self, f, smul_zero, zero_add, add_zero, hfwd0]
  intro hzero
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
  simp [V, href01] at hcoord
  norm_num at hcoord

end PriorityQueueAccumulation

end Papers.arxiv_2608_23121
