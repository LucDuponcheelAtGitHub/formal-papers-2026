module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Schmelzer and Martin Stoll,
   "Goldfarb-Idnani Revisited: Invariants, Certificates, and the Limits of Guessing",
   arXiv:2608.30933, https://arxiv.org/abs/2608.30933. Original paper copyright (c) 2026
   Thomas Schmelzer and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30933.Termination
public import Papers.arxiv_2608_30933.Updates

import Mathlib.Algebra.Order.Star.Real

/-!
# Parametric Linear-Term Sweep: Factor Recovery, Certification, and Repair

Formalization of compiled Section 8 (`sections/s9_sweep.tex`) of
Thomas Schmelzer and Martin Stoll, *Goldfarb-Idnani Revisited: Invariants, Certificates, and
the Limits of Guessing* (`arXiv:2608.30933v1`): recovery of working-set subproblem solutions from
cached $(J, R)$ under varying linear terms `a` (Proposition 8.1), hit KKT certification, recursive
downdate repair to a dual-feasible resumable state (Proposition 8.2), cold-versus-warm solution
invariance, and concrete `Fin 2` hit and repair-miss sweep witnesses.

## Main declarations

- **Factor recovery (Proposition 8.1)**:
  `Papers.arxiv_2608_30933.sweepUnconstrainedMin`, `sweepRho`, `sweepY`, `sweepX`, `sweepU`,
  `sweepUnconstrainedMin_eq`, `sweepY_mulVec`, `sweepU_mulVec`, `sweepU_eq_subproblemMultipliers`,
  `sweepX_eq_subproblemPrimal`, `sweepRecover_isSubproblemSol`, `isSubproblemSol_of_recover_rels`.
- **Hit optimality certificate & cold-solve agreement**: `sweepHit_isKKTGI`,
  `sweepHit_eq_cold_optimal`.
- **Recursive repair & resumed solve (Proposition 8.2)**: `SweepRepairOutcome`, `sweepBad`,
  `sweepRepair`, `sweepRepair_zero`, `sweepRepair_eq_ready`, `sweepRepair_succ_of_nonempty`,
  `sweepRepair_passes_le`, `sweepRepair_invariant`, `sweepRepair_resume_terminates`,
  `sweepRepair_resume_eq_cold_optimal`, `sweepRepair_resume_infeasible_iff`.
- **Concrete witnesses**: `sweep_hit_nonvacuity_witness`, `sweep_repair_resume_witness`.

## Source correspondence

Anchored to Section 8 (`sections/s9_sweep.tex`):
- Section 8.1, Proposition 8.1: `sweepUnconstrainedMin`, `sweepRho`, `sweepY`,
  `sweepX`, `sweepU`, `sweepUnconstrainedMin_eq`, `sweepU_eq_subproblemMultipliers`,
  `sweepX_eq_subproblemPrimal`, `sweepRecover_isSubproblemSol`, `isSubproblemSol_of_recover_rels`,
  `sweepHit_isKKTGI`, `sweepHit_eq_cold_optimal`.
- Section 8.2, Proposition 8.2, Remark 8.1: `SweepRepairOutcome`,
  `sweepRepair`, `sweepRepair_passes_le`, `sweepRepair_invariant`, `sweepRepair_resume_terminates`,
  `sweepRepair_resume_eq_cold_optimal`, `sweepRepair_resume_infeasible_iff`.
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2608_30933

section Helpers
private lemma isUnit_det_sweep {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ} (hR : IsUnit R) :
    IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
private lemma isUnit_transpose_sweep {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ} (hR : IsUnit R) :
    IsUnit Rᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]; exact isUnit_det_sweep hR
private lemma inv_transpose_mul_self_sweep {k : ℕ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR : IsUnit R) : (Rᵀ * R)⁻¹ = R⁻¹ * Rᵀ⁻¹ := by
  have hdetR : IsUnit R.det := isUnit_det_sweep hR
  have hdetRT : IsUnit Rᵀ.det := by rw [Matrix.det_transpose]; exact hdetR
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R, Matrix.mul_nonsing_inv R hdetR,
      Matrix.one_mul, Matrix.mul_nonsing_inv Rᵀ hdetRT])
end Helpers

/-! ### 1. Factor Recovery (`eq:recover`, `prop:recover`) -/

section FactorRecovery
variable {n k : ℕ}

/-- Cached unconstrained minimizer recovery $x_u = J (J^\top a)$ (`eq:recover`). -/
noncomputable def sweepUnconstrainedMin (J : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    Fin n → ℝ := J *ᵥ (Jᵀ *ᵥ a)
lemma sweepUnconstrainedMin_def (J : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    sweepUnconstrainedMin J a = J *ᵥ (Jᵀ *ᵥ a) := by rfl
@[simp, grind =] lemma sweepUnconstrainedMin_zero (J : Matrix (Fin n) (Fin n) ℝ) :
    sweepUnconstrainedMin J 0 = 0 := by simp [sweepUnconstrainedMin_def]

/-- Working-set constraint residual $\rho = b_{\mathcal{A}} - A^\top x_u$ (`eq:recover`). -/
def sweepRho (A : Matrix (Fin n) (Fin k) ℝ) (bAct : Fin k → ℝ) (xu : Fin n → ℝ) : Fin k → ℝ :=
  bAct - Aᵀ *ᵥ xu
lemma sweepRho_def (A : Matrix (Fin n) (Fin k) ℝ) (bAct : Fin k → ℝ) (xu : Fin n → ℝ) :
    sweepRho A bAct xu = bAct - Aᵀ *ᵥ xu := by rfl

/-- Intermediate triangular solve $y = R^{-\top} \rho$ (`Rᵀ *ᵥ y = ρ`) in `eq:recover`. -/
noncomputable def sweepY (R : Matrix (Fin k) (Fin k) ℝ) (rho : Fin k → ℝ) : Fin k → ℝ :=
  Rᵀ⁻¹ *ᵥ rho
lemma sweepY_def (R : Matrix (Fin k) (Fin k) ℝ) (rho : Fin k → ℝ) :
    sweepY R rho = Rᵀ⁻¹ *ᵥ rho := by rfl
@[simp, grind =] lemma sweepY_zero (R : Matrix (Fin k) (Fin k) ℝ) : sweepY R 0 = 0 := by
  simp [sweepY_def]

/-- Recovered working-set primal iterate $x = x_u + J_1 y$ (`eq:recover`). -/
noncomputable def sweepX (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (xu : Fin n → ℝ)
    (y : Fin k → ℝ) : Fin n → ℝ := xu + splitJ1 hkn J *ᵥ y
lemma sweepX_def (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ) (xu : Fin n → ℝ)
    (y : Fin k → ℝ) : sweepX hkn J xu y = xu + splitJ1 hkn J *ᵥ y := by rfl
@[simp, grind =] lemma sweepX_zero_y (hkn : k ≤ n) (J : Matrix (Fin n) (Fin n) ℝ)
    (xu : Fin n → ℝ) : sweepX hkn J xu 0 = xu := by simp [sweepX_def]

/-- Recovered working-set multipliers $u = R^{-1} y$ (`R *ᵥ u = y`) in `eq:recover`. -/
noncomputable def sweepU (R : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) : Fin k → ℝ := R⁻¹ *ᵥ y
lemma sweepU_def (R : Matrix (Fin k) (Fin k) ℝ) (y : Fin k → ℝ) : sweepU R y = R⁻¹ *ᵥ y := by rfl
@[simp, grind =] lemma sweepU_zero (R : Matrix (Fin k) (Fin k) ℝ) : sweepU R 0 = 0 := by
  simp [sweepU_def]

section RecoveryProofs
variable {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ} {A : Matrix (Fin n) (Fin k) ℝ}
  {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}

/-- Under `IsGIInvariant`, `sweepUnconstrainedMin J a = unconstrainedMinGI G a`. -/
theorem sweepUnconstrainedMin_eq (h : IsGIInvariant hkn G A J R) (a : Fin n → ℝ) :
    sweepUnconstrainedMin J a = unconstrainedMinGI G a := by
  rw [sweepUnconstrainedMin_def, mulVec_mulVec, h.mul_transpose_eq_inv, unconstrainedMinGI_def]

/-- When `IsUnit R`, `sweepY R rho` solves `Rᵀ *ᵥ y = rho`. -/
theorem sweepY_mulVec (hR : IsUnit R) (rho : Fin k → ℝ) : Rᵀ *ᵥ sweepY R rho = rho := by
  rw [sweepY_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv Rᵀ ((Matrix.isUnit_iff_isUnit_det Rᵀ).mp (isUnit_transpose_sweep hR)),
    one_mulVec]

/-- When `IsUnit R`, `sweepU R y` solves `R *ᵥ u = y`. -/
theorem sweepU_mulVec (hR : IsUnit R) (y : Fin k → ℝ) : R *ᵥ sweepU R y = y := by
  rw [sweepU_def, mulVec_mulVec, Matrix.mul_nonsing_inv R (isUnit_det_sweep hR), one_mulVec]

/-- Under `IsGIInvariant` and `IsUnit R`, `sweepU` recovers `subproblemMultipliers G a A bAct`. -/
theorem sweepU_eq_subproblemMultipliers (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (a : Fin n → ℝ) (bAct : Fin k → ℝ) :
    let xu := sweepUnconstrainedMin J a
    let rho := sweepRho A bAct xu
    let y := sweepY R rho
    sweepU R y = subproblemMultipliers G a A bAct := by
  dsimp only
  rw [sweepU_def, sweepY_def, mulVec_mulVec, ← inv_transpose_mul_self_sweep hR,
    R_transpose_mul_R_eq_dualHessian h, sweepRho_def, sweepUnconstrainedMin_eq h a,
    subproblemMultipliers_def]

/-- Under `IsGIInvariant` and `IsUnit R`, `sweepX` recovers `subproblemPrimal G a A bAct`. -/
theorem sweepX_eq_subproblemPrimal (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (a : Fin n → ℝ) (bAct : Fin k → ℝ) :
    let xu := sweepUnconstrainedMin J a
    let rho := sweepRho A bAct xu
    let y := sweepY R rho
    sweepX hkn J xu y = subproblemPrimal G a A bAct := by
  dsimp only
  let xu := sweepUnconstrainedMin J a
  let rho := sweepRho A bAct xu
  let y := sweepY R rho
  have hy : y = R *ᵥ sweepU R y := (sweepU_mulVec hR y).symm
  have hJ1R : splitJ1 hkn J * R = G⁻¹ * A := by
    rw [splitJ1_eq_inv_mul_A_mul_inv h hR, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul R (isUnit_det_sweep hR), Matrix.mul_one]
  calc sweepX hkn J xu y = xu + splitJ1 hkn J *ᵥ (R *ᵥ sweepU R y) := by
        rw [sweepX_def, ← hy]
    _ = unconstrainedMinGI G a + (G⁻¹ * A) *ᵥ subproblemMultipliers G a A bAct := by
        dsimp only [xu]
        rw [sweepUnconstrainedMin_eq h a, mulVec_mulVec, hJ1R,
          sweepU_eq_subproblemMultipliers h hR a bAct]
    _ = subproblemPrimal G a A bAct := by
        rw [subproblemPrimal_def, mulVec_mulVec]

/-- **Proposition `prop:recover` (functional form)**: recovering `(x, u)` via `eq:recover` yields
the unique solution pair `IsSubproblemSol G a A bAct x u`. -/
theorem sweepRecover_isSubproblemSol (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (a : Fin n → ℝ) (bAct : Fin k → ℝ) :
    let xu := sweepUnconstrainedMin J a
    let rho := sweepRho A bAct xu
    let y := sweepY R rho
    let x := sweepX hkn J xu y
    let u := sweepU R y
    IsSubproblemSol G a A bAct x u := by
  dsimp only
  rw [sweepX_eq_subproblemPrimal h hR a bAct, sweepU_eq_subproblemMultipliers h hR a bAct]
  exact subproblemPrimal_isSubproblemSol h.posDef a (h.isUnit_R_iff_injective.mp hR) bAct

/-- **Proposition `prop:recover` (relational form)**: any vectors `(xu, rho, y, x, u)` satisfying
the defining equations of `eq:recover` satisfy `IsSubproblemSol G a A bAct x u` and coincide with
`subproblemPrimal` and `subproblemMultipliers`. -/
theorem isSubproblemSol_of_recover_rels (h : IsGIInvariant hkn G A J R) (hR : IsUnit R)
    (a : Fin n → ℝ) (bAct : Fin k → ℝ) {xu x : Fin n → ℝ} {rho y u : Fin k → ℝ}
    (hxu : xu = J *ᵥ (Jᵀ *ᵥ a)) (hrho : rho = bAct - Aᵀ *ᵥ xu) (hy : Rᵀ *ᵥ y = rho)
    (hx : x = xu + splitJ1 hkn J *ᵥ y) (hu : R *ᵥ u = y) :
    IsSubproblemSol G a A bAct x u ∧
      x = subproblemPrimal G a A bAct ∧ u = subproblemMultipliers G a A bAct := by
  have hy' : y = sweepY R rho := by
    have hmul := congrArg (Rᵀ⁻¹ *ᵥ ·) hy
    rw [mulVec_mulVec,
      Matrix.nonsing_inv_mul Rᵀ ((Matrix.isUnit_iff_isUnit_det Rᵀ).mp (isUnit_transpose_sweep hR)),
      one_mulVec] at hmul
    rw [sweepY_def]; exact hmul
  have hu' : u = sweepU R y := by
    have hmul := congrArg (R⁻¹ *ᵥ ·) hu
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul R (isUnit_det_sweep hR), one_mulVec] at hmul
    rw [sweepU_def]; exact hmul
  subst hxu hrho hy' hx hu'
  exact ⟨sweepRecover_isSubproblemSol h hR a bAct,
    sweepX_eq_subproblemPrimal h hR a bAct,
    sweepU_eq_subproblemMultipliers h hR a bAct⟩

end RecoveryProofs
end FactorRecovery

/-! ### 2. Hit Optimality Certificate and Cold-Solve Agreement (`s9_sweep.tex` lines 62–69) -/

section HitCertificate
variable {n m k : ℕ}

/-- **Hit optimality certificate (`s9_sweep.tex` lines 62–69)**: when `(x, u)` recovered from
cached `(J, R)` has nonnegative inequality multipliers on the working set and zero violation on
every constraint outside `Set.range act`, `(x, extendMultipliers act u)` satisfies `IsKKTGI` and
`IsOptimalGI` (all constraints in `Set.range act` hold with equality by subproblem recovery). -/
theorem sweepHit_isKKTGI {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ} {mEq : ℕ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {act : Fin k → Fin m}
    {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R) (a : Fin n → ℝ)
    (hu : let xu := sweepUnconstrainedMin J a
      let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
      let u := sweepU R y
      ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p)
    (hfeas_out : let xu := sweepUnconstrainedMin J a
      let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
      let x := sweepX hkn J xu y
      ∀ i : Fin m, i ∉ Set.range act → constraintViolation mEq C b x i ≤ 0) :
    let xu := sweepUnconstrainedMin J a
    let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
    let x := sweepX hkn J xu y
    let u := sweepU R y
    IsDualActiveState mEq G a C b act x u ∧
      IsKKTGI G a mEq C b x (extendMultipliers act u) ∧ IsOptimalGI G a mEq C b x := by
  dsimp only
  let xu := sweepUnconstrainedMin J a
  let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
  let x := sweepX hkn J xu y
  let u := sweepU R y
  have hsol : IsSubproblemSol G a (C.submatrix id act) (b ∘ act) x u :=
    sweepRecover_isSubproblemSol h hR a (b ∘ act)
  have hstate : IsDualActiveState mEq G a C b act x u := (isDualActiveState_iff).mpr ⟨hsol, hu⟩
  have hfeas : IsFeasibleGI mEq C b x := by
    rw [isFeasibleGI_iff_forall_constraintViolation_le_zero]
    intro i
    by_cases hi : i ∈ Set.range act
    · obtain ⟨p, rfl⟩ := hi; rw [constraintViolation_act_eq_zero hsol p]
    · exact hfeas_out i hi
  exact ⟨hstate, hstate.isKKTGI_of_isFeasibleGI hfeas,
    hstate.isOptimalGI_of_isFeasibleGI h.posDef hfeas⟩

/-- Any hit point certified by `sweepHit_isKKTGI` agrees identically with any cold optimal
solution `xCold` (`eq_of_isKKTGI`). -/
theorem sweepHit_eq_cold_optimal {hkn : k ≤ n} {G : Matrix (Fin n) (Fin n) ℝ} {mEq : ℕ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {act : Fin k → Fin m}
    {J : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (h : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R) (a : Fin n → ℝ)
    (hu : let xu := sweepUnconstrainedMin J a
      let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
      let u := sweepU R y
      ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ u p)
    (hfeas_out : let xu := sweepUnconstrainedMin J a
      let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
      let x := sweepX hkn J xu y
      ∀ i : Fin m, i ∉ Set.range act → constraintViolation mEq C b x i ≤ 0)
    {xCold : Fin n → ℝ} (hcold : IsOptimalGI G a mEq C b xCold) :
    let xu := sweepUnconstrainedMin J a
    let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
    sweepX hkn J xu y = xCold := by
  have hcert := sweepHit_isKKTGI h hR a hu hfeas_out
  exact (eq_of_isKKTGI h.posDef hcert.2.1 hcold).symm

end HitCertificate

/-! ### 3. Recursive Downdate Repair to a Resumable State (`prop:repair`) -/

section SweepRepair
variable {n m : ℕ}

/-- Outcome of `sweepRepair`: carries the pruned working set, downdated factors `(J', R')`,
recovered subproblem pair `(x', u')`, and drop count `passes`. -/
inductive SweepRepairOutcome (n m : ℕ) where
  | ready (k' : ℕ) (hk' : k' ≤ n) (act' : Fin k' → Fin m)
      (J' : Matrix (Fin n) (Fin n) ℝ) (R' : Matrix (Fin k') (Fin k') ℝ)
      (x' : Fin n → ℝ) (u' : Fin k' → ℝ) (passes : ℕ)

/-- Indices of working-set inequality constraints with strictly negative recovered multiplier. -/
noncomputable def sweepBad {m k : ℕ} (mEq : ℕ) (act : Fin k → Fin m) (u : Fin k → ℝ) :
    Finset (Fin k) :=
  Finset.univ.filter fun p : Fin k ↦ mEq ≤ (act p : ℕ) ∧ u p < 0

lemma sweepBad_def {m k : ℕ} (mEq : ℕ) (act : Fin k → Fin m) (u : Fin k → ℝ) :
    sweepBad mEq act u =
      Finset.univ.filter (fun p : Fin k ↦ mEq ≤ (act p : ℕ) ∧ u p < 0) := by rfl

@[simp, grind =] lemma mem_sweepBad {m k : ℕ} {mEq : ℕ} {act : Fin k → Fin m} {u : Fin k → ℝ}
    {p : Fin k} : p ∈ sweepBad mEq act u ↔ mEq ≤ (act p : ℕ) ∧ u p < 0 :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

@[simp, grind =] lemma sweepBad_zero {m : ℕ} (mEq : ℕ) (act : Fin 0 → Fin m) (u : Fin 0 → ℝ) :
    sweepBad mEq act u = ∅ := by
  ext p; exact Fin.elim0 p

/-- Constructive factor repair (`prop:repair`): recovers `(x, u)` by `eq:recover`; stops when all
working-set inequality multipliers are nonnegative, and otherwise drops one inequality index with
negative multiplier and downdates `(J, R)` via `deleteChaseJ` and `deleteChaseR`. -/
noncomputable def sweepRepair (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (a : Fin n → ℝ) :
    ∀ k : ℕ, k ≤ n → (Fin k → Fin m) → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ →
      SweepRepairOutcome n m
  | 0, hkn, act, J, R =>
    let xu := sweepUnconstrainedMin J a
    let rho := sweepRho (C.submatrix id act) (b ∘ act) xu
    let y := sweepY R rho
    SweepRepairOutcome.ready 0 hkn act J R (sweepX hkn J xu y) (sweepU R y) 0
  | k₀ + 1, hkn, act, J, R =>
    let xu := sweepUnconstrainedMin J a
    let rho := sweepRho (C.submatrix id act) (b ∘ act) xu
    let y := sweepY R rho
    let x := sweepX hkn J xu y
    let u := sweepU R y
    let bad := sweepBad mEq act u
    if hbad : bad.Nonempty then
      let pDrop : Fin (k₀ + 1) := bad.min' hbad
      match sweepRepair mEq C b a k₀ (Nat.le_of_succ_le hkn) (act ∘ pDrop.succAbove)
          (deleteChaseJ hkn J R pDrop) (deleteChaseR R pDrop) with
      | SweepRepairOutcome.ready k' hk' act' J' R' x' u' passes =>
        SweepRepairOutcome.ready k' hk' act' J' R' x' u' (passes + 1)
    else SweepRepairOutcome.ready (k₀ + 1) hkn act J R x u 0

/-- Empty working set (`k = 0`) requires zero repair passes. -/
@[simp] theorem sweepRepair_zero (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (a : Fin n → ℝ) (hkn : 0 ≤ n) (act : Fin 0 → Fin m) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin 0) (Fin 0) ℝ) :
    sweepRepair mEq C b a 0 hkn act J R = SweepRepairOutcome.ready 0 hkn act J R
      (sweepX hkn J (sweepUnconstrainedMin J a)
        (sweepY R (sweepRho (C.submatrix id act) (b ∘ act) (sweepUnconstrainedMin J a))))
      (sweepU R (sweepY R (sweepRho (C.submatrix id act) (b ∘ act)
        (sweepUnconstrainedMin J a)))) 0 := by rfl

/-- When every recovered working-set inequality multiplier is nonnegative, `sweepRepair` stops
immediately in `0` passes. -/
theorem sweepRepair_eq_ready (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (a : Fin n → ℝ) {k : ℕ} (hkn : k ≤ n) (act : Fin k → Fin m) (J : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ)
    (hnn : let xu := sweepUnconstrainedMin J a
      let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
      ∀ p : Fin k, mEq ≤ (act p : ℕ) → 0 ≤ sweepU R y p) :
    let xu := sweepUnconstrainedMin J a
    let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
    sweepRepair mEq C b a k hkn act J R =
      SweepRepairOutcome.ready k hkn act J R (sweepX hkn J xu y) (sweepU R y) 0 := by
  cases k with
  | zero => rfl
  | succ k₀ =>
    rw [sweepRepair]; dsimp only
    have hbad : ¬ (sweepBad mEq act (sweepU R (sweepY R (sweepRho (C.submatrix id act)
        (b ∘ act) (sweepUnconstrainedMin J a))))).Nonempty := by
      intro ⟨p, hp⟩
      rw [mem_sweepBad] at hp
      exact absurd (hnn p hp.1) (not_le_of_gt hp.2)
    rw [dite_eq_right hbad]

/-- Step reduction of `sweepRepair` at `k₀ + 1` when `sweepBad` is nonempty. -/
theorem sweepRepair_succ_of_nonempty (mEq : ℕ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (a : Fin n → ℝ) {k₀ : ℕ} (hkn : k₀ + 1 ≤ n) (act : Fin (k₀ + 1) → Fin m)
    (J : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin (k₀ + 1)) (Fin (k₀ + 1)) ℝ)
    (hbad : (sweepBad mEq act (sweepU R (sweepY R (sweepRho (C.submatrix id act) (b ∘ act)
      (sweepUnconstrainedMin J a))))).Nonempty) :
    let xu := sweepUnconstrainedMin J a
    let y := sweepY R (sweepRho (C.submatrix id act) (b ∘ act) xu)
    let pDrop := (sweepBad mEq act (sweepU R y)).min' hbad
    sweepRepair mEq C b a (k₀ + 1) hkn act J R =
      match sweepRepair mEq C b a k₀ (Nat.le_of_succ_le hkn) (act ∘ pDrop.succAbove)
          (deleteChaseJ hkn J R pDrop) (deleteChaseR R pDrop) with
      | SweepRepairOutcome.ready k' hk' act' J' R' x' u' passes =>
        SweepRepairOutcome.ready k' hk' act' J' R' x' u' (passes + 1) := by
  rw [sweepRepair]; dsimp only; rw [dite_eq_left hbad]

private lemma sweepRepair_spec {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {a : Fin n → ℝ} :
    ∀ (k : ℕ) (hkn : k ≤ n) (act : Fin k → Fin m) (J : Matrix (Fin n) (Fin n) ℝ)
      (R : Matrix (Fin k) (Fin k) ℝ),
      IsGIInvariant hkn G (C.submatrix id act) J R → IsUnit R →
      match sweepRepair mEq C b a k hkn act J R with
      | SweepRepairOutcome.ready k' hk' act' J' R' x' u' passes =>
        k' + passes = k ∧ passes ≤ k ∧
          IsGIInvariant hk' G (C.submatrix id act') J' R' ∧ IsUnit R' ∧
          Function.Injective (C.submatrix id act').mulVec ∧
          IsDualActiveState mEq G a C b act' x' u' ∧
          Set.range act' ⊆ Set.range act
  | 0, hkn, act, J, R, hinv, hR => by
    rw [sweepRepair_zero]
    exact ⟨Nat.add_zero 0, le_rfl, hinv, hR, hinv.isUnit_R_iff_injective.mp hR,
      (isDualActiveState_iff).mpr
        ⟨sweepRecover_isSubproblemSol hinv hR a (b ∘ act), fun p _ ↦ Fin.elim0 p⟩,
      Set.Subset.rfl⟩
  | k₀ + 1, hkn, act, J, R, hinv, hR => by
    let xu := sweepUnconstrainedMin J a
    let rho := sweepRho (C.submatrix id act) (b ∘ act) xu
    let y := sweepY R rho
    let x := sweepX hkn J xu y
    let u := sweepU R y
    by_cases hbad : (sweepBad mEq act u).Nonempty
    · rw [sweepRepair_succ_of_nonempty mEq C b a hkn act J R hbad]
      dsimp only
      let pDrop : Fin (k₀ + 1) := (sweepBad mEq act u).min' hbad
      have hinv' := isGIInvariant_delete hkn hinv pDrop
      rw [deleteCol_def] at hinv'
      have hR' := isUnit_deleteChaseR hkn hinv hR pDrop
      have ih := sweepRepair_spec (mEq := mEq) (b := b) (a := a) k₀ (Nat.le_of_succ_le hkn)
        (act ∘ pDrop.succAbove) (deleteChaseJ hkn J R pDrop) (deleteChaseR R pDrop) hinv' hR'
      cases hrec : sweepRepair mEq C b a k₀ (Nat.le_of_succ_le hkn) (act ∘ pDrop.succAbove)
          (deleteChaseJ hkn J R pDrop) (deleteChaseR R pDrop) with
      | ready k' hk' act' J' R' x' u' passes =>
        rw [hrec] at ih; dsimp only at ih ⊢
        rcases ih with ⟨hsum, hle, hi1, hi2, hi3, hi4, hsub⟩
        refine ⟨by omega, by omega, hi1, hi2, hi3, hi4, hsub.trans ?_⟩
        rintro _ ⟨q, rfl⟩; exact ⟨pDrop.succAbove q, rfl⟩
    · have hu_nn : ∀ p : Fin (k₀ + 1), mEq ≤ (act p : ℕ) → 0 ≤ u p := fun p hp ↦ by
        by_contra hlt; push Not at hlt
        exact hbad ⟨p, mem_sweepBad.mpr ⟨hp, hlt⟩⟩
      rw [sweepRepair_eq_ready mEq C b a hkn act J R hu_nn]
      exact ⟨Nat.add_zero (k₀ + 1), Nat.zero_le _, hinv, hR,
        hinv.isUnit_R_iff_injective.mp hR,
        (isDualActiveState_iff).mpr ⟨sweepRecover_isSubproblemSol hinv hR a (b ∘ act), hu_nn⟩,
        Set.Subset.rfl⟩

/-- **Proposition `prop:repair` (pass-count bound)**: `sweepRepair` stops after at most `k`
downdate passes (with exact count `k' + passes = k`). -/
theorem sweepRepair_passes_le {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {a : Fin n → ℝ}
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R) :
    match sweepRepair mEq C b a k hkn act J R with
    | SweepRepairOutcome.ready k' _ _ _ _ _ _ passes => k' + passes = k ∧ passes ≤ k := by
  have hspec := sweepRepair_spec (mEq := mEq) (b := b) (a := a) k hkn act J R hinv hR
  cases hres : sweepRepair mEq C b a k hkn act J R with
  | ready => rw [hres] at hspec; exact ⟨hspec.1, hspec.2.1⟩

/-- **Proposition `prop:repair` (resumable dual-feasible invariant)**: on exit from `sweepRepair`,
`(J', R')` preserves `IsGIInvariant` and nonsingularity (`IsUnit R'`), `C_{·act'}` retains full
column rank, and `(x', u')` satisfies `IsDualActiveState` (`eq:invariant`). -/
theorem sweepRepair_invariant {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {a : Fin n → ℝ}
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R) :
    match sweepRepair mEq C b a k hkn act J R with
    | SweepRepairOutcome.ready _ hk' act' J' R' x' u' _ =>
      IsGIInvariant hk' G (C.submatrix id act') J' R' ∧ IsUnit R' ∧
        Function.Injective (C.submatrix id act').mulVec ∧
        IsDualActiveState mEq G a C b act' x' u' ∧ Set.range act' ⊆ Set.range act := by
  have hspec := sweepRepair_spec (mEq := mEq) (b := b) (a := a) k hkn act J R hinv hR
  cases hres : sweepRepair mEq C b a k hkn act J R with
  | ready => rw [hres] at hspec; exact hspec.2.2

/-- **Resumed Goldfarb–Idnani termination (`prop:repair` + `prop:ascent`)**: resuming `runGIFrom`
from the repaired state returned by `sweepRepair` terminates in at most `2^m` outer iterations with
`.optimal` (certifying `IsKKTGI` and `IsOptimalGI`) or `.infeasible` (`feasibleSetGI = ∅`). -/
theorem sweepRepair_resume_terminates {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ} {a : Fin n → ℝ}
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R) :
    match sweepRepair mEq C b a k hkn act J R with
    | SweepRepairOutcome.ready k' hk' act' J' R' x' u' _ =>
      match runGIFrom mEq G a C b k' hk' act' J' R' x' u' with
      | GIOuterOutcome.step _ _ _ _ _ _ _ _ => False
      | GIOuterOutcome.optimal _ actF xF uF =>
        IsDualActiveState mEq G a C b actF xF uF ∧
          IsKKTGI G a mEq C b xF (extendMultipliers actF uF) ∧ IsOptimalGI G a mEq C b xF
      | GIOuterOutcome.infeasible => feasibleSetGI mEq C b = ∅ := by
  have hrep := sweepRepair_invariant (mEq := mEq) (b := b) (a := a) hkn hinv hR
  cases hres : sweepRepair mEq C b a k hkn act J R with
  | ready k' hk' act' J' R' x' u' passes =>
    rw [hres] at hrep
    exact runGIFrom_terminates hk' hrep.1 hrep.2.1 hrep.2.2.2.1

/-- **Cold-vs-resumed optimality agreement (`s9_sweep.tex` Remark *Why this cannot change the
answer*)**: whenever a cold `runGI` solve produces optimal `xCold`, resuming `runGIFrom` from the
repaired cached factors necessarily returns `.optimal` with the exact same solution `xWarm = xCold`.
-/
theorem sweepRepair_resume_eq_cold_optimal {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (a : Fin n → ℝ) {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R)
    {kCold : ℕ} {actCold : Fin kCold → Fin m} {xCold : Fin n → ℝ} {uCold : Fin kCold → ℝ}
    (hcold : runGI mEq G hG a C b = GIOuterOutcome.optimal kCold actCold xCold uCold) :
    match sweepRepair mEq C b a k hkn act J R with
    | SweepRepairOutcome.ready k' hk' act' J' R' x' u' _ =>
      ∃ kWarm actWarm xWarm uWarm,
        runGIFrom mEq G a C b k' hk' act' J' R' x' u' =
          GIOuterOutcome.optimal kWarm actWarm xWarm uWarm ∧ xWarm = xCold := by
  have hcold_term := runGI_terminates (mEq := mEq) hG a C b
  rw [hcold] at hcold_term
  have hres_term := sweepRepair_resume_terminates (mEq := mEq) (b := b) (a := a) hkn hinv hR
  cases hrep : sweepRepair mEq C b a k hkn act J R with
  | ready k' hk' act' J' R' x' u' passes =>
    rw [hrep] at hres_term; dsimp only at hres_term ⊢
    cases hrun : runGIFrom mEq G a C b k' hk' act' J' R' x' u' with
    | step => rw [hrun] at hres_term; exact False.elim hres_term
    | infeasible =>
      rw [hrun] at hres_term
      have hmem : xCold ∈ feasibleSetGI mEq C b :=
        (mem_feasibleSetGI_iff).mpr hcold_term.2.2.feasible
      rw [hres_term] at hmem; exact False.elim hmem
    | optimal kWarm actWarm xWarm uWarm =>
      rw [hrun] at hres_term
      exact ⟨kWarm, actWarm, xWarm, uWarm, rfl,
        eq_of_isKKTGI hG hcold_term.2.1 hres_term.2.2⟩

/-- **Cold-vs-resumed infeasibility agreement**: resuming from `sweepRepair` returns `.infeasible`
iff `feasibleSetGI mEq C b = ∅` iff cold `runGI` returns `.infeasible`. -/
theorem sweepRepair_resume_infeasible_iff {mEq : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.PosDef) (a : Fin n → ℝ) {C : Matrix (Fin n) (Fin m) ℝ} {b : Fin m → ℝ}
    {k : ℕ} (hkn : k ≤ n) {act : Fin k → Fin m} {J : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ}
    (hinv : IsGIInvariant hkn G (C.submatrix id act) J R) (hR : IsUnit R) :
    match sweepRepair mEq C b a k hkn act J R with
    | SweepRepairOutcome.ready k' hk' act' J' R' x' u' _ =>
      (runGIFrom mEq G a C b k' hk' act' J' R' x' u' = GIOuterOutcome.infeasible ↔
        feasibleSetGI mEq C b = ∅) ∧
      (runGIFrom mEq G a C b k' hk' act' J' R' x' u' = GIOuterOutcome.infeasible ↔
        runGI mEq G hG a C b = GIOuterOutcome.infeasible) := by
  have hcold_term := runGI_terminates (mEq := mEq) hG a C b
  have hres_term := sweepRepair_resume_terminates (mEq := mEq) (b := b) (a := a) hkn hinv hR
  have hcold_iff : runGI mEq G hG a C b = GIOuterOutcome.infeasible ↔
      feasibleSetGI mEq C b = ∅ := by
    cases hrun : runGI mEq G hG a C b with
    | step => rw [hrun] at hcold_term; exact False.elim hcold_term
    | infeasible => rw [hrun] at hcold_term; simp [hcold_term]
    | optimal kC actC xC uC =>
      rw [hrun] at hcold_term
      simp only [reduceCtorEq, false_iff]
      intro hemp
      have hmem : xC ∈ feasibleSetGI mEq C b :=
        (mem_feasibleSetGI_iff).mpr hcold_term.2.2.feasible
      rw [hemp] at hmem; exact hmem
  cases hrep : sweepRepair mEq C b a k hkn act J R with
  | ready k' hk' act' J' R' x' u' passes =>
    rw [hrep] at hres_term; dsimp only at hres_term ⊢
    have hwarm_iff : runGIFrom mEq G a C b k' hk' act' J' R' x' u' = GIOuterOutcome.infeasible ↔
        feasibleSetGI mEq C b = ∅ := by
      cases hrun : runGIFrom mEq G a C b k' hk' act' J' R' x' u' with
      | step => rw [hrun] at hres_term; exact False.elim hres_term
      | infeasible => rw [hrun] at hres_term; simp [hres_term]
      | optimal kW actW xW uW =>
        rw [hrun] at hres_term
        simp only [reduceCtorEq, false_iff]
        intro hemp
        have hmem : xW ∈ feasibleSetGI mEq C b :=
          (mem_feasibleSetGI_iff).mpr hres_term.2.2.feasible
        rw [hemp] at hmem; exact hmem
    exact ⟨hwarm_iff, hwarm_iff.trans hcold_iff.symm⟩

end SweepRepair

/-! ### 4. Concrete `Fin 2` Hit and Repair-Resume Witnesses -/

section ConcreteWitnesses

/-- **Concrete `Fin 2` sweep-hit witness**: cached factors `(act = ![0, 1], J = 1, R = 1)` from
linear term `a₁ = 0` immediately certify optimality at `a₂ = ![-1, -2]` in zero repair passes via
`sweepHit_isKKTGI`. -/
theorem sweep_hit_nonvacuity_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (act : Fin 2 → Fin 2) (J : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ)
      (a₂ : Fin 2 → ℝ),
      IsGIInvariant le_rfl G (C.submatrix id act) J R ∧ IsUnit R ∧
        sweepRepair 0 C b a₂ 2 le_rfl act J R =
          SweepRepairOutcome.ready 2 le_rfl act J R ![1, 1] ![2, 3] 0 ∧
        IsKKTGI G a₂ 0 C b ![1, 1] (extendMultipliers act ![2, 3]) ∧
        IsOptimalGI G a₂ 0 C b ![1, 1] := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := ![1, 1]
  let act : Fin 2 → Fin 2 := ![0, 1]
  let J : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let a₂ : Fin 2 → ℝ := ![-1, -2]
  have hact_id : act = id := by ext i; fin_cases i <;> rfl
  have hinv : IsGIInvariant le_rfl G (C.submatrix id act) J R := by
    rw [isGIInvariant_def, hact_id, Matrix.submatrix_id_id]
    exact ⟨by simp [G, J], Matrix.blockTriangular_one, by simp [J, C, R, splitJ1_def],
      by ext i; exact Fin.elim0 i⟩
  have hxu : sweepUnconstrainedMin J a₂ = ![-1, -2] := by
    simp [sweepUnconstrainedMin_def, J, a₂]
  have hrho : sweepRho (C.submatrix id act) (b ∘ act) (sweepUnconstrainedMin J a₂) = ![2, 3] := by
    rw [hxu, hact_id, Matrix.submatrix_id_id, Function.comp_id]
    ext i; fin_cases i <;> norm_num [sweepRho_def, C, b]
  have hy : sweepY R (sweepRho (C.submatrix id act) (b ∘ act) (sweepUnconstrainedMin J a₂)) =
      ![2, 3] := by
    rw [hrho]; simp [sweepY_def, R]
  have hx : sweepX le_rfl J (sweepUnconstrainedMin J a₂)
      (sweepY R (sweepRho (C.submatrix id act) (b ∘ act) (sweepUnconstrainedMin J a₂))) =
      ![1, 1] := by
    rw [hy, hxu]; ext i; fin_cases i <;> norm_num [sweepX_def, splitJ1_def, J, mulVec, dotProduct]
  have hu : sweepU R (sweepY R (sweepRho (C.submatrix id act) (b ∘ act)
      (sweepUnconstrainedMin J a₂))) = ![2, 3] := by
    rw [hy]; simp [sweepU_def, R]
  have hrep : sweepRepair 0 C b a₂ 2 le_rfl act J R =
      SweepRepairOutcome.ready 2 le_rfl act J R ![1, 1] ![2, 3] 0 := by
    have hnn : ∀ p : Fin 2, 0 ≤ sweepU R (sweepY R (sweepRho (C.submatrix id act) (b ∘ act)
        (sweepUnconstrainedMin J a₂))) p := fun p ↦ by rw [hu]; fin_cases p <;> norm_num
    simpa only [hx, hu] using
      sweepRepair_eq_ready 0 C b a₂ le_rfl act J R (fun p _ ↦ hnn p)
  have hcert := sweepHit_isKKTGI (mEq := 0) (C := C) (b := b) hinv isUnit_one a₂
    (fun p _ ↦ by rw [hu]; fin_cases p <;> norm_num)
    (fun i hi ↦ False.elim (hi ⟨i, by fin_cases i <;> rfl⟩))
  dsimp only at hcert
  rw [hx, hu] at hcert
  exact ⟨G, C, b, act, J, R, a₂, hinv, isUnit_one, hrep, hcert.2.1, hcert.2.2⟩

/-- **Concrete `Fin 2` sweep-miss repair & resume witness**: cached active set `act = ![0]`
becomes stale when shifting to `a₂ = ![2, 0]` (`u₀ = -1 < 0`). `sweepRepair` drops index `0` in
`1` pass (`![2, 0]`, `k' = 0`), and resuming `giOuterStep` reaches the unique minimizer `![2, 1]`
agreeing with cold `runGI`. -/
theorem sweep_repair_resume_witness :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
      (act : Fin 1 → Fin 2) (J : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (a₂ : Fin 2 → ℝ),
      IsGIInvariant (Nat.le_succ 1) G (C.submatrix id act) J R ∧ IsUnit R ∧
        (match sweepRepair 0 C b a₂ 1 (Nat.le_succ 1) act J R with
          | SweepRepairOutcome.ready k' hk' act' J' R' x' u' passes =>
            k' = 0 ∧ passes = 1 ∧ x' = ![2, 0] ∧
              IsDualActiveState 0 G a₂ C b act' x' u' ∧
              match runGIFrom 0 G a₂ C b k' hk' act' J' R' x' u' with
              | GIOuterOutcome.optimal _ _ xW _ => xW = ![2, 1] ∧ IsOptimalGI G a₂ 0 C b xW
              | _ => False) := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : Fin 2 → ℝ := ![1, 1]
  let act : Fin 1 → Fin 2 := ![0]
  let J : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let a₂ : Fin 2 → ℝ := ![2, 0]
  have hinv : IsGIInvariant (Nat.le_succ 1) G (C.submatrix id act) J R := by
    rw [isGIInvariant_def]; refine ⟨by simp [G, J], Matrix.blockTriangular_one, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simp [J, C, act, R, splitJ1_def, Matrix.mul_apply, Matrix.one_apply]
    · ext i j; fin_cases i; fin_cases j
      simp [J, C, act, splitJ2_def, Matrix.mul_apply, Matrix.one_apply]
  have hxu : sweepUnconstrainedMin J a₂ = ![2, 0] := by simp [sweepUnconstrainedMin_def, J, a₂]
  have hrho : sweepRho (C.submatrix id act) (b ∘ act) (sweepUnconstrainedMin J a₂) = ![-1] := by
    rw [hxu]; ext i; fin_cases i
    norm_num [sweepRho_def, C, act, b, mulVec, dotProduct, Matrix.one_apply]
  have hy : sweepY R (sweepRho (C.submatrix id act) (b ∘ act) (sweepUnconstrainedMin J a₂)) =
      ![-1] := by
    rw [hrho]; simp [sweepY_def, R]
  have hu : sweepU R (sweepY R (sweepRho (C.submatrix id act) (b ∘ act)
      (sweepUnconstrainedMin J a₂))) = ![-1] := by
    rw [hy]; simp [sweepU_def, R]
  have hx_fin : ∀ (act0 : Fin 0 → Fin 2) (J0 : Matrix (Fin 2) (Fin 2) ℝ)
      (R0 : Matrix (Fin 0) (Fin 0) ℝ),
      IsGIInvariant (Nat.zero_le 2) G (C.submatrix id act0) J0 R0 →
      sweepX (Nat.zero_le 2) J0 (sweepUnconstrainedMin J0 a₂)
        (sweepY R0 (sweepRho (C.submatrix id act0) (b ∘ act0)
          (sweepUnconstrainedMin J0 a₂))) = ![2, 0] := by
    intro act0 J0 R0 hinv0
    have h0 := sweepX_eq_subproblemPrimal hinv0 (isUnit_of_subsingleton R0) a₂ (b ∘ act0)
    rw [h0, subproblemPrimal_def, unconstrainedMinGI_def]
    have hmul : (C.submatrix id act0) *ᵥ
        subproblemMultipliers G a₂ (C.submatrix id act0) (b ∘ act0) = 0 := by
      ext r; simp [mulVec, dotProduct]
    rw [hmul, mulVec_zero, add_zero]; simp [G, a₂]
  have hrep_step : ∃ (act' : Fin 0 → Fin 2) (J' : Matrix (Fin 2) (Fin 2) ℝ)
      (R' : Matrix (Fin 0) (Fin 0) ℝ) (u' : Fin 0 → ℝ),
      sweepRepair 0 C b a₂ 1 (Nat.le_succ 1) act J R =
        SweepRepairOutcome.ready 0 (Nat.zero_le 2) act' J' R' ![2, 0] u' 1 := by
    let bad := sweepBad 0 act (sweepU R (sweepY R (sweepRho (C.submatrix id act) (b ∘ act)
      (sweepUnconstrainedMin J a₂))))
    have hbad : bad.Nonempty := ⟨0, mem_sweepBad.mpr ⟨Nat.zero_le _, by rw [hu]; norm_num⟩⟩
    let pDrop := bad.min' hbad
    have hstep := sweepRepair_succ_of_nonempty 0 C b a₂ (Nat.le_succ 1) act J R hbad
    have hdel_inv := isGIInvariant_delete (Nat.le_succ 1) hinv pDrop
    rw [deleteCol_def] at hdel_inv
    have hsub := hx_fin (act ∘ pDrop.succAbove) (deleteChaseJ (Nat.le_succ 1) J R pDrop)
      (deleteChaseR R pDrop) hdel_inv
    have h0 := sweepRepair_zero 0 C b a₂ (Nat.zero_le 2) (act ∘ pDrop.succAbove)
      (deleteChaseJ (Nat.le_succ 1) J R pDrop) (deleteChaseR R pDrop)
    dsimp only at hstep h0
    dsimp only [pDrop, bad] at h0 hsub
    rw [h0, hsub] at hstep
    exact ⟨_, _, _, _, hstep⟩
  obtain ⟨act', J', R', u', hrep⟩ := hrep_step
  have hrep_inv :=
    sweepRepair_invariant (mEq := 0) (b := b) (a := a₂) (Nat.le_succ 1) hinv isUnit_one
  rw [hrep] at hrep_inv
  have hres_term := sweepRepair_resume_terminates (mEq := 0) (b := b) (a := a₂) (Nat.le_succ 1)
    hinv isUnit_one
  rw [hrep] at hres_term
  dsimp only at hrep_inv hres_term
  have hopt_target : IsKKTGI G a₂ 0 C b ![2, 1] ![0, 1] := by
    rw [isKKTGI_iff, isFeasibleGI_iff, isStationaryGI_iff, isDualFeasibleGI_iff,
      isCompSlackGI_iff]
    refine ⟨⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun i _ ↦ ?_⟩, ?_, fun i _ ↦ ?_,
      fun i _ ↦ ?_⟩
    · fin_cases i <;> norm_num [C, b, mulVec, dotProduct]
    · ext i; fin_cases i <;> norm_num [G, a₂, C, mulVec, dotProduct]
    · fin_cases i <;> norm_num
    · fin_cases i <;> norm_num [C, b, mulVec, dotProduct]
  refine ⟨G, C, b, act, J, R, a₂, hinv, isUnit_one, ?_⟩
  rw [hrep]; dsimp only
  refine ⟨rfl, rfl, rfl, hrep_inv.2.2.2.1, ?_⟩
  cases hrun : runGIFrom 0 G a₂ C b 0 (Nat.zero_le 2) act' J' R' ![2, 0] u' with
  | step => rw [hrun] at hres_term; exact False.elim hres_term
  | infeasible =>
    rw [hrun] at hres_term
    have hmem : (![(2 : ℝ), 1]) ∈ feasibleSetGI 0 C b :=
      (mem_feasibleSetGI_iff).mpr hopt_target.feasible
    rw [hres_term] at hmem; exact False.elim hmem
  | optimal kW actW xW uW =>
    rw [hrun] at hres_term
    exact ⟨eq_of_isKKTGI Matrix.PosDef.one hopt_target hres_term.2.2, hres_term.2.2⟩

end ConcreteWitnesses

end Papers.arxiv_2608_30933
