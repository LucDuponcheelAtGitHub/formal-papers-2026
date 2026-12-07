module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki,
   "Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free
   Optimization Problems in High Dimensions", arXiv:2606.20304,
   https://arxiv.org/abs/2606.20304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2606_20304.Defs
public import Papers.arxiv_2606_20304.OperationalCost

import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2606_20304.ConjugacyModel

/-!
# General Higher-Order Conjugacy Update, Bisection Solver, and Linear Complexity

Formalization of the general higher-order diagonal Hessian conjugacy update (`arXiv:2606.20304`,
Section 2.3 and Section 4): scalar conjugacy reduction, existence and uniqueness of the positive
scalar root and signed scalar solution, one-dimensional monotone bisection with
dimension-independent convergence rate, the closed-form two-branch diagonal matrix update and its
convergence from bisection approximations, global optimality and uniqueness among diagonal matrices
for all admissible penalty parameters, the twelve experimental `DMADFO1..12` order schedules,
operational `O(n)` arithmetic and storage complexity via `OpProg`, and a concrete non-degenerate
quartic `Fin 2` witness.

## Main declarations

* `Papers.arxiv_2606_20304.generalScalarEta`, `Papers.arxiv_2606_20304.generalScalarFn`,
  `continuous_generalScalarFn`, `strictMono_generalScalarFn`,
  `generalScalarPosFn`, `continuous_generalScalarPosFn`,
  `strictMonoOn_generalScalarPosFn`, `generalScalarPosFn_zero`,
  `le_generalScalarPosFn`, `generalScalarPosFn_eq_generalScalarFn`:
  scalar conjugacy coefficient and monotone left-hand-side maps.
* `existsUnique_generalScalarPosRoot`, `generalPosRoot`,
  `Papers.arxiv_2606_20304.generalPosRoot_spec`, `Papers.arxiv_2606_20304.generalPosRoot_eq`,
  `Papers.arxiv_2606_20304.generalPosRoot_nonneg`, `Papers.arxiv_2606_20304.generalPosRoot_le`,
  `generalPosRoot_pos`, `generalPosRoot_eq_zero_iff`,
  `Papers.arxiv_2606_20304.generalScalarPosFn_generalPosRoot`:
  existence, uniqueness, and bounds for the nonnegative scalar conjugacy root.
* `generalGammaSol`, `generalGammaSol_solves_equation`,
  `existsUnique_generalGammaSol`, `sign_generalGammaSol_eq`,
  `generalGammaSol_eq_zero_iff`, `abs_generalGammaSol_le`:
  unique signed scalar conjugacy solution and sign-preservation law.
* `Papers.arxiv_2606_20304.generalBisectStep`, `Papers.arxiv_2606_20304.generalBisectIter`,
  `generalBisectMidpoint`, `generalBisectIter_invariant`,
  `generalBisectIter_width`, `abs_generalBisectMidpoint_sub_le`,
  `Papers.arxiv_2606_20304.tendsto_generalBisectMidpoint`,
  `Papers.arxiv_2606_20304.exists_generalBisect_iter_bound_indep`,
  `Papers.arxiv_2606_20304.exists_generalBisect_iter_bound_indep_space`:
  one-dimensional monotone bisection with `O(2^(-k))` error and dimension-independent iteration
  complexity.
* `Papers.arxiv_2606_20304.generalUpdateVec`, `Papers.arxiv_2606_20304.generalUpdateBisectVec`,
  `Papers.arxiv_2606_20304.tendsto_generalUpdateBisectVec`,
  `Papers.arxiv_2606_20304.generalUpdateMat`,
  `generalUpdateMat_eq_diagonal`, `isDiag_generalUpdateMat`,
  `Papers.arxiv_2606_20304.generalUpdateVec_of_inner_eq_zero`,
  `Papers.arxiv_2606_20304.generalUpdateMat_of_inner_eq_zero`,
  `inner_tau_generalUpdateVec_eq`, `generalUpdateVec_solves_generalFOC`,
  `Papers.arxiv_2606_20304.isMinOn_penaltyObj_generalUpdateVec`,
  `Papers.arxiv_2606_20304.eq_generalUpdateVec_of_isMinOn`,
  `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_generalUpdateMat`,
  `Papers.arxiv_2606_20304.eq_generalUpdateMat_of_isDiag_isMinOn`:
  two-branch general diagonal Hessian update, bisection convergence, first-order optimality
  satisfaction, and unique global diagonal optimality for arbitrary admissible penalty parameters.
* `Papers.arxiv_2606_20304.dmadfoVariantP`, `Papers.arxiv_2606_20304.one_le_dmadfoVariantP`,
  `Papers.arxiv_2606_20304.isAdmissible_dmadfoVariantP`,
  `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_dmadfoVariantP`:
  the twelve `DMADFO1..12` penalty-order parameters `p ∈ {1, ..., 10, 15, 20}` and their
  admissibility and optimality.
* `Papers.arxiv_2606_20304.generalUpdateBisectProg`,
  `Papers.arxiv_2606_20304.generalUpdateArithOps`,
  `Papers.arxiv_2606_20304.generalUpdateStorage`, `generalUpdateArithOps_eq_affine`,
  `generalUpdateStorage_eq_affine`, `generalUpdateArithOps_isBigO`,
  `generalUpdateStorage_isBigO`:
  operational `OpProg` implementation of the bisected general update, exact affine operation and
  storage counts, and asymptotic `O(n)` complexity.
* `finTwoQuarticParams`, `finTwo_quartic_generalUpdate_witness`,
  `Papers.arxiv_2606_20304.finTwo_quartic_bisect_witness`:
  concrete non-degenerate quartic `(p, z) = (2, 0)` witness on `Fin 2`.

## Source correspondence

* `DMADFO.tex`, Section 2.3 (lines 646–730) and Section 4 (lines 1076–1087):
  - Eq. (2.22) (lines 650–657) -> `Papers.arxiv_2606_20304.generalUpdateVec_solves_generalFOC`
  - Eq. (2.23) (lines 660–668) -> `generalScalarEta`, `generalScalarFn`,
    `generalGammaSol_solves_equation`, `existsUnique_generalGammaSol`
  - Eq. (2.18) (lines 617–619, 670) -> `Papers.arxiv_2606_20304.sign_generalGammaSol_eq`
  - Eq. (2.24) (lines 673–681) -> `Papers.arxiv_2606_20304.generalScalarPosFn`,
    `existsUnique_generalScalarPosRoot`, `generalPosRoot`
  - Monotone bisection (lines 684–687) -> `Papers.arxiv_2606_20304.generalBisectStep`,
    `Papers.arxiv_2606_20304.generalBisectIter`, `Papers.arxiv_2606_20304.generalBisectMidpoint`,
    `generalBisectIter_invariant`, `generalBisectIter_width`,
    `abs_generalBisectMidpoint_sub_le`, `tendsto_generalBisectMidpoint`,
    `Papers.arxiv_2606_20304.exists_generalBisect_iter_bound_indep`
  - Eq. (2.25), Eq. (2.26) (lines 688–717) -> `Papers.arxiv_2606_20304.generalUpdateVec`,
    `Papers.arxiv_2606_20304.generalUpdateBisectVec`, `generalUpdateMat`,
    `generalUpdateMat_eq_diagonal`,
    `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_generalUpdateMat`,
    `Papers.arxiv_2606_20304.eq_generalUpdateMat_of_isDiag_isMinOn`
  - Remark 2 (lines 727–729) -> `Papers.arxiv_2606_20304.generalUpdateBisectProg`,
    `Papers.arxiv_2606_20304.generalUpdateArithOps`, `generalUpdateStorage`,
    `generalUpdateArithOps_isBigO`, `Papers.arxiv_2606_20304.generalUpdateStorage_isBigO`
  - `DMADFO1..12` variants (lines 1076–1086) -> `Papers.arxiv_2606_20304.dmadfoVariantP`,
    `Papers.arxiv_2606_20304.isAdmissible_dmadfoVariantP`,
    `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_dmadfoVariantP`
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_20304

/-! ### General scalar conjugacy equation -/

section GeneralScalarEta

variable {ι : Type*} [Fintype ι]

/-- Scalar conjugacy coefficient `(μ / (1 + ρ)) * ‖τ‖ ^ 2` appearing in the reduced
one-dimensional conjugacy equation. -/
@[expose] noncomputable def generalScalarEta (prm : PenaltyParams) (tau : EuclideanSpace ℝ ι) : ℝ :=
  (prm.mu / (1 + prm.rho)) * ‖tau‖ ^ 2

/-- Definitional unfolding of `generalScalarEta`. -/
theorem generalScalarEta_def (prm : PenaltyParams) (tau : EuclideanSpace ℝ ι) :
    generalScalarEta prm tau = (prm.mu / (1 + prm.rho)) * ‖tau‖ ^ 2 :=
  rfl

/-- Nonnegativity of `generalScalarEta` for admissible penalty parameters. -/
theorem generalScalarEta_nonneg {prm : PenaltyParams} (h : prm.IsAdmissible)
    (tau : EuclideanSpace ℝ ι) :
    0 ≤ generalScalarEta prm tau := by
  rw [generalScalarEta_def]
  have hmu : 0 < prm.mu := h.mu_pos
  have hrho : 0 < 1 + prm.rho := PenaltyParams.one_add_rho_pos h
  positivity

end GeneralScalarEta

section ScalarRoot

/-- Signed scalar conjugacy map `γ ↦ γ + η * |γ| ^ (m - 2) * γ`. -/
@[expose] noncomputable def generalScalarFn (eta : ℝ) (m : ℕ) (gamma : ℝ) : ℝ :=
  gamma + eta * |gamma| ^ (m - 2) * gamma

/-- Definitional unfolding of `generalScalarFn`. -/
theorem generalScalarFn_def (eta : ℝ) (m : ℕ) (gamma : ℝ) :
    generalScalarFn eta m gamma = gamma + eta * |gamma| ^ (m - 2) * gamma :=
  rfl

/-- Value of `generalScalarFn` at `0`. -/
@[simp]
theorem generalScalarFn_zero (eta : ℝ) (m : ℕ) :
    generalScalarFn eta m 0 = 0 := by
  rw [generalScalarFn_def]
  ring

/-- Odd symmetry of `generalScalarFn` under negation. -/
@[simp]
theorem generalScalarFn_neg (eta : ℝ) (m : ℕ) (gamma : ℝ) :
    generalScalarFn eta m (-gamma) = -generalScalarFn eta m gamma := by
  rw [generalScalarFn_def, generalScalarFn_def, abs_neg]
  ring

/-- Continuity of `generalScalarFn eta m` on `ℝ`. -/
theorem continuous_generalScalarFn (eta : ℝ) (m : ℕ) :
    Continuous (generalScalarFn eta m) := by
  change Continuous fun gamma : ℝ ↦ gamma + eta * |gamma| ^ (m - 2) * gamma
  fun_prop

/-- Strict monotonicity of `generalScalarFn eta m` when `0 ≤ eta` and `2 ≤ m`. -/
theorem strictMono_generalScalarFn {eta : ℝ} {m : ℕ} (heta : 0 ≤ eta) (hm : 2 ≤ m) :
    StrictMono (generalScalarFn eta m) := by
  have hmono : Monotone fun gamma : ℝ ↦ eta * (|gamma| ^ (m - 2) * gamma) :=
    (monotone_abs_pow_deriv m hm).const_mul heta
  have hfun : generalScalarFn eta m =
      fun gamma : ℝ ↦ gamma + eta * (|gamma| ^ (m - 2) * gamma) := by
    ext gamma
    rw [generalScalarFn_def, mul_assoc]
  rw [hfun]
  exact strictMono_id.add_monotone hmono

/-- Vanishing characterization `generalScalarFn eta m gamma = 0 ↔ gamma = 0` when `0 ≤ eta` and
`2 ≤ m`. -/
theorem generalScalarFn_eq_zero_iff {eta : ℝ} {m : ℕ} (heta : 0 ≤ eta) (hm : 2 ≤ m)
    {gamma : ℝ} :
    generalScalarFn eta m gamma = 0 ↔ gamma = 0 := by
  constructor
  · intro h
    rw [← generalScalarFn_zero eta m] at h
    exact (strictMono_generalScalarFn heta hm).injective h
  · rintro rfl
    exact generalScalarFn_zero eta m

/-- Sign preservation `Real.sign (generalScalarFn eta m gamma) = Real.sign gamma` when `0 ≤ eta`
and `2 ≤ m`. -/
theorem sign_generalScalarFn {eta : ℝ} {m : ℕ} (heta : 0 ≤ eta) (hm : 2 ≤ m) (gamma : ℝ) :
    Real.sign (generalScalarFn eta m gamma) = Real.sign gamma := by
  have hsm := strictMono_generalScalarFn heta hm
  rcases lt_trichotomy gamma 0 with hlt | rfl | hgt
  · have hf : generalScalarFn eta m gamma < 0 := by
      simpa only [generalScalarFn_zero] using hsm hlt
    rw [Real.sign_of_neg hf, Real.sign_of_neg hlt]
  · simp
  · have hf : 0 < generalScalarFn eta m gamma := by
      simpa only [generalScalarFn_zero] using hsm hgt
    rw [Real.sign_of_pos hf, Real.sign_of_pos hgt]

/-- Nonnegative scalar conjugacy map `u ↦ u + η * u ^ (m - 1)`. -/
@[expose] noncomputable def generalScalarPosFn (eta : ℝ) (m : ℕ) (u : ℝ) : ℝ :=
  u + eta * u ^ (m - 1)

/-- Definitional unfolding of `generalScalarPosFn`. -/
theorem generalScalarPosFn_def (eta : ℝ) (m : ℕ) (u : ℝ) :
    generalScalarPosFn eta m u = u + eta * u ^ (m - 1) :=
  rfl

/-- Evaluation of `generalScalarPosFn eta m` at `0` for `2 ≤ m`. -/
@[simp]
theorem generalScalarPosFn_zero (eta : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    generalScalarPosFn eta m 0 = 0 := by
  have hm1 : m - 1 ≠ 0 := by omega
  rw [generalScalarPosFn_def, zero_pow hm1, mul_zero, add_zero]

/-- Continuity of `generalScalarPosFn eta m` on `ℝ`. -/
theorem continuous_generalScalarPosFn (eta : ℝ) (m : ℕ) :
    Continuous (generalScalarPosFn eta m) := by
  change Continuous fun u : ℝ ↦ u + eta * u ^ (m - 1)
  fun_prop

/-- Lower bound `u ≤ generalScalarPosFn eta m u` for `0 ≤ eta` and `0 ≤ u`. -/
theorem le_generalScalarPosFn {eta : ℝ} (heta : 0 ≤ eta) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ≤ generalScalarPosFn eta m u := by
  rw [generalScalarPosFn_def]
  exact le_add_of_nonneg_right (mul_nonneg heta (pow_nonneg hu _))

/-- Agreement of `generalScalarPosFn eta m` and `generalScalarFn eta m` on `0 ≤ u` when
`2 ≤ m`. -/
theorem generalScalarPosFn_eq_generalScalarFn (eta : ℝ) {m : ℕ} (hm : 2 ≤ m) {u : ℝ}
    (hu : 0 ≤ u) :
    generalScalarPosFn eta m u = generalScalarFn eta m u := by
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  rw [generalScalarPosFn_def, generalScalarFn_def, abs_of_nonneg hu, hm1, pow_succ]
  ring

/-- Strict monotonicity of `generalScalarPosFn eta m` on `Set.Ici 0` when `0 ≤ eta` and
`2 ≤ m`. -/
theorem strictMonoOn_generalScalarPosFn {eta : ℝ} {m : ℕ} (heta : 0 ≤ eta) (hm : 2 ≤ m) :
    StrictMonoOn (generalScalarPosFn eta m) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [generalScalarPosFn_eq_generalScalarFn eta hm hx,
    generalScalarPosFn_eq_generalScalarFn eta hm hy]
  exact strictMono_generalScalarFn heta hm hxy

/-- Existence and uniqueness of a solution to `generalScalarPosFn eta m u = rhs` in
`Set.Icc 0 rhs` when `0 ≤ eta`, `2 ≤ m`, and `0 ≤ rhs`. -/
theorem existsUnique_generalScalarPosRoot {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 ≤ rhs) :
    ∃! u : ℝ, u ∈ Set.Icc 0 rhs ∧ generalScalarPosFn eta m u = rhs := by
  have hcont : ContinuousOn (generalScalarPosFn eta m) (Set.Icc 0 rhs) :=
    (continuous_generalScalarPosFn eta m).continuousOn
  have hivt := intermediate_value_Icc hrhs hcont
  have hmem : rhs ∈ Set.Icc (generalScalarPosFn eta m 0) (generalScalarPosFn eta m rhs) := by
    rw [generalScalarPosFn_zero eta hm]
    exact ⟨hrhs, le_generalScalarPosFn heta m hrhs⟩
  obtain ⟨u, hu_mem, hu_eq⟩ := hivt hmem
  refine ⟨u, ⟨hu_mem, hu_eq⟩, ?_⟩
  rintro v ⟨hv_mem, hv_eq⟩
  exact (strictMonoOn_generalScalarPosFn heta hm).injOn hv_mem.1 hu_mem.1 (hv_eq.trans hu_eq.symm)

/-- Unique nonnegative root `u ∈ [0, rhs]` of `u + η * u ^ (m - 1) = rhs` when `0 ≤ η`,
`2 ≤ m`, and `0 ≤ rhs`, defaulting to `0` outside this domain. -/
noncomputable def generalPosRoot (eta : ℝ) (m : ℕ) (rhs : ℝ) : ℝ :=
  if h : 0 ≤ eta ∧ 2 ≤ m ∧ 0 ≤ rhs then
    Classical.choose (existsUnique_generalScalarPosRoot h.1 h.2.1 h.2.2).exists
  else 0

/-- Specification of `generalPosRoot`: membership in `Set.Icc 0 rhs` and equation
satisfaction when `0 ≤ eta`, `2 ≤ m`, and `0 ≤ rhs`. -/
theorem generalPosRoot_spec {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 ≤ rhs) :
    generalPosRoot eta m rhs ∈ Set.Icc 0 rhs ∧
      generalScalarPosFn eta m (generalPosRoot eta m rhs) = rhs := by
  have h : 0 ≤ eta ∧ 2 ≤ m ∧ 0 ≤ rhs := ⟨heta, hm, hrhs⟩
  rw [generalPosRoot, dite_eq_left h]
  exact Classical.choose_spec (existsUnique_generalScalarPosRoot heta hm hrhs).exists

/-- Equation satisfaction `generalScalarPosFn eta m (generalPosRoot eta m rhs) = rhs` when
`0 ≤ eta`, `2 ≤ m`, and `0 ≤ rhs`. -/
theorem generalScalarPosFn_generalPosRoot {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 ≤ rhs) :
    generalScalarPosFn eta m (generalPosRoot eta m rhs) = rhs :=
  (generalPosRoot_spec heta hm hrhs).2

/-- Uniqueness characterization of `generalPosRoot`: any nonnegative solution `u` of
`generalScalarPosFn eta m u = rhs` equals `generalPosRoot eta m rhs` when `0 ≤ eta`, `2 ≤ m`, and
`0 ≤ rhs`. -/
theorem generalPosRoot_eq {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 ≤ rhs)
    {u : ℝ} (hu : 0 ≤ u) (hu_eq : generalScalarPosFn eta m u = rhs) :
    generalPosRoot eta m rhs = u := by
  have hspec := generalPosRoot_spec heta hm hrhs
  exact (strictMonoOn_generalScalarPosFn heta hm).injOn hspec.1.1 hu
    (hspec.2.trans hu_eq.symm)

/-- Nonnegativity of `generalPosRoot`. -/
theorem generalPosRoot_nonneg (eta rhs : ℝ) (m : ℕ) :
    0 ≤ generalPosRoot eta m rhs := by
  by_cases h : 0 ≤ eta ∧ 2 ≤ m ∧ 0 ≤ rhs
  · exact (generalPosRoot_spec h.1 h.2.1 h.2.2).1.1
  · rw [generalPosRoot, dite_eq_right h]

/-- Upper bound `generalPosRoot eta m rhs ≤ rhs` when `0 ≤ rhs`. -/
theorem generalPosRoot_le {eta rhs : ℝ} {m : ℕ} (hrhs : 0 ≤ rhs) :
    generalPosRoot eta m rhs ≤ rhs := by
  by_cases h : 0 ≤ eta ∧ 2 ≤ m ∧ 0 ≤ rhs
  · exact (generalPosRoot_spec h.1 h.2.1 h.2.2).1.2
  · rw [generalPosRoot, dite_eq_right h]
    exact hrhs

/-- At `rhs = 0`, `generalPosRoot eta m 0 = 0`. -/
@[simp]
theorem generalPosRoot_zero (eta : ℝ) (m : ℕ) :
    generalPosRoot eta m 0 = 0 :=
  le_antisymm (generalPosRoot_le le_rfl) (generalPosRoot_nonneg eta 0 m)

/-- Vanishing characterization `generalPosRoot eta m rhs = 0 ↔ rhs = 0` when `0 ≤ eta`, `2 ≤ m`,
and `0 ≤ rhs`. -/
theorem generalPosRoot_eq_zero_iff {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 ≤ rhs) :
    generalPosRoot eta m rhs = 0 ↔ rhs = 0 := by
  constructor
  · intro h0
    have hsat := generalScalarPosFn_generalPosRoot heta hm hrhs
    rw [h0, generalScalarPosFn_zero eta hm] at hsat
    exact hsat.symm
  · rintro rfl
    exact generalPosRoot_zero eta m

/-- Strict positivity of `generalPosRoot eta m rhs` when `0 ≤ eta`, `2 ≤ m`, and `0 < rhs`. -/
theorem generalPosRoot_pos {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 < rhs) :
    0 < generalPosRoot eta m rhs :=
  lt_of_le_of_ne (generalPosRoot_nonneg eta rhs m)
    (Ne.symm (mt (generalPosRoot_eq_zero_iff heta hm hrhs.le).mp hrhs.ne'))

end ScalarRoot

section SignedScalarSolution

variable {ι : Type*} [Fintype ι]

/-- Signed solution
`Real.sign ⟪τ, b⟫_ℝ * generalPosRoot (generalScalarEta prm τ) prm.order |⟪τ, b⟫_ℝ|`
of the scalar conjugacy equation. -/
@[expose]
noncomputable def generalGammaSol (prm : PenaltyParams) (tau b : EuclideanSpace ℝ ι) : ℝ :=
  Real.sign ⟪tau, b⟫_ℝ * generalPosRoot (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ|

/-- Definitional unfolding of `generalGammaSol`. -/
theorem generalGammaSol_def (prm : PenaltyParams) (tau b : EuclideanSpace ℝ ι) :
    generalGammaSol prm tau b =
      Real.sign ⟪tau, b⟫_ℝ *
        generalPosRoot (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| :=
  rfl

/-- Upper bound `|generalGammaSol prm tau b| ≤ |⟪tau, b⟫_ℝ|`. -/
theorem abs_generalGammaSol_le (prm : PenaltyParams) (tau b : EuclideanSpace ℝ ι) :
    |generalGammaSol prm tau b| ≤ |⟪tau, b⟫_ℝ| := by
  rw [generalGammaSol_def, abs_mul]
  have hsign : |Real.sign ⟪tau, b⟫_ℝ| ≤ 1 := by
    rcases Real.sign_apply_eq ⟪tau, b⟫_ℝ with h | h | h <;> rw [h] <;> norm_num
  have hroot_nn : 0 ≤ generalPosRoot (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| :=
    generalPosRoot_nonneg _ _ _
  have hroot_le :
      generalPosRoot (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| ≤ |⟪tau, b⟫_ℝ| :=
    generalPosRoot_le (abs_nonneg _)
  calc
    |Real.sign ⟪tau, b⟫_ℝ| *
        |generalPosRoot (generalScalarEta prm tau) prm.order (|⟪tau, b⟫_ℝ|)|
        = |Real.sign ⟪tau, b⟫_ℝ| *
            generalPosRoot (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| := by
          rw [abs_of_nonneg hroot_nn]
    _ ≤ 1 * |⟪tau, b⟫_ℝ| := mul_le_mul hsign hroot_le hroot_nn zero_le_one
    _ = |⟪tau, b⟫_ℝ| := one_mul _

/-- For admissible penalty parameters, `generalGammaSol prm tau b` solves the signed scalar
conjugacy equation `generalScalarFn (generalScalarEta prm tau) prm.order γ = ⟪tau, b⟫_ℝ`. -/
theorem generalGammaSol_solves_equation {prm : PenaltyParams} (h : prm.IsAdmissible)
    (tau b : EuclideanSpace ℝ ι) :
    generalScalarFn (generalScalarEta prm tau) prm.order (generalGammaSol prm tau b) =
      ⟪tau, b⟫_ℝ := by
  have heta : 0 ≤ generalScalarEta prm tau := generalScalarEta_nonneg h tau
  have hm : 2 ≤ prm.order := PenaltyParams.two_le_order h
  have hroot := generalScalarPosFn_generalPosRoot heta hm (abs_nonneg ⟪tau, b⟫_ℝ)
  have hroot_nn : 0 ≤ generalPosRoot (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| :=
    generalPosRoot_nonneg _ _ _
  rw [generalGammaSol_def]
  rcases lt_trichotomy ⟪tau, b⟫_ℝ 0 with hlt | heq | hgt
  · rw [Real.sign_of_neg hlt, neg_one_mul, generalScalarFn_neg,
      ← generalScalarPosFn_eq_generalScalarFn _ hm hroot_nn, hroot, abs_of_neg hlt, neg_neg]
  · rw [heq, Real.sign_zero, zero_mul, generalScalarFn_zero]
  · rw [Real.sign_of_pos hgt, one_mul, ← generalScalarPosFn_eq_generalScalarFn _ hm hroot_nn,
      hroot, abs_of_pos hgt]

/-- Existence and uniqueness of the solution to the signed scalar conjugacy equation for
admissible penalty parameters. -/
theorem existsUnique_generalGammaSol {prm : PenaltyParams} (h : prm.IsAdmissible)
    (tau b : EuclideanSpace ℝ ι) :
    ∃! gamma : ℝ,
      generalScalarFn (generalScalarEta prm tau) prm.order gamma = ⟪tau, b⟫_ℝ := by
  refine ⟨generalGammaSol prm tau b, generalGammaSol_solves_equation h tau b, fun g hg ↦ ?_⟩
  exact (strictMono_generalScalarFn (generalScalarEta_nonneg h tau)
    (PenaltyParams.two_le_order h)).injective
    (hg.trans (generalGammaSol_solves_equation h tau b).symm)

/-- Uniqueness characterization identifying any solution of the signed scalar conjugacy equation
with `generalGammaSol prm tau b` when `prm` is admissible. -/
theorem generalGammaSol_eq {prm : PenaltyParams} (h : prm.IsAdmissible)
    {tau b : EuclideanSpace ℝ ι} {gamma : ℝ}
    (hroot : generalScalarFn (generalScalarEta prm tau) prm.order gamma = ⟪tau, b⟫_ℝ) :
    generalGammaSol prm tau b = gamma :=
  (strictMono_generalScalarFn (generalScalarEta_nonneg h tau)
    (PenaltyParams.two_le_order h)).injective
    ((generalGammaSol_solves_equation h tau b).trans hroot.symm)

/-- Sign identity `Real.sign (generalGammaSol prm tau b) = Real.sign ⟪tau, b⟫_ℝ` for admissible
penalty parameters. -/
theorem sign_generalGammaSol_eq {prm : PenaltyParams} (h : prm.IsAdmissible)
    (tau b : EuclideanSpace ℝ ι) :
    Real.sign (generalGammaSol prm tau b) = Real.sign ⟪tau, b⟫_ℝ := by
  rw [← sign_generalScalarFn (generalScalarEta_nonneg h tau) (PenaltyParams.two_le_order h)
      (generalGammaSol prm tau b),
    generalGammaSol_solves_equation h tau b]

/-- Vanishing characterization `generalGammaSol prm tau b = 0 ↔ ⟪tau, b⟫_ℝ = 0` for admissible
penalty parameters. -/
theorem generalGammaSol_eq_zero_iff {prm : PenaltyParams} (h : prm.IsAdmissible)
    (tau b : EuclideanSpace ℝ ι) :
    generalGammaSol prm tau b = 0 ↔ ⟪tau, b⟫_ℝ = 0 := by
  rw [← Real.sign_eq_zero_iff, sign_generalGammaSol_eq h tau b, Real.sign_eq_zero_iff]

end SignedScalarSolution

/-! ### One-dimensional monotone bisection -/

section MonotoneBisection

/-- One step of one-dimensional bisection for `generalScalarPosFn eta m u = rhs` on a
bracketing interval `(a, b)`. -/
@[expose] noncomputable def generalBisectStep (eta : ℝ) (m : ℕ) (rhs : ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  let c := (ab.1 + ab.2) / 2
  if generalScalarPosFn eta m c < rhs then (c, ab.2) else (ab.1, c)

/-- Definitional unfolding of `generalBisectStep`. -/
theorem generalBisectStep_def (eta : ℝ) (m : ℕ) (rhs : ℝ) (ab : ℝ × ℝ) :
    generalBisectStep eta m rhs ab =
      let c := (ab.1 + ab.2) / 2
      if generalScalarPosFn eta m c < rhs then (c, ab.2) else (ab.1, c) :=
  rfl

/-- `k`-th bisection bracketing pair `(a_k, b_k)` initialized at `(0, rhs)`. -/
@[expose] noncomputable def generalBisectIter (eta : ℝ) (m : ℕ) (rhs : ℝ) (k : ℕ) : ℝ × ℝ :=
  (generalBisectStep eta m rhs)^[k] (0, rhs)

/-- Definitional unfolding of `generalBisectIter`. -/
theorem generalBisectIter_def (eta : ℝ) (m : ℕ) (rhs : ℝ) (k : ℕ) :
    generalBisectIter eta m rhs k = (generalBisectStep eta m rhs)^[k] (0, rhs) :=
  rfl

/-- Zero-iteration base value of `generalBisectIter`. -/
@[simp]
theorem generalBisectIter_zero (eta : ℝ) (m : ℕ) (rhs : ℝ) :
    generalBisectIter eta m rhs 0 = (0, rhs) :=
  rfl

/-- Successor recurrence for `generalBisectIter`. -/
theorem generalBisectIter_succ (eta : ℝ) (m : ℕ) (rhs : ℝ) (k : ℕ) :
    generalBisectIter eta m rhs (k + 1) =
      generalBisectStep eta m rhs (generalBisectIter eta m rhs k) :=
  Function.iterate_succ_apply' (generalBisectStep eta m rhs) k (0, rhs)

/-- Midpoint `(a_k + b_k) / 2` of the `k`-th bisection bracket `generalBisectIter eta m rhs k`. -/
@[expose] noncomputable def generalBisectMidpoint (eta : ℝ) (m : ℕ) (rhs : ℝ) (k : ℕ) : ℝ :=
  let ab := generalBisectIter eta m rhs k
  (ab.1 + ab.2) / 2

/-- Definitional unfolding of `generalBisectMidpoint`. -/
theorem generalBisectMidpoint_def (eta : ℝ) (m : ℕ) (rhs : ℝ) (k : ℕ) :
    generalBisectMidpoint eta m rhs k =
      ((generalBisectIter eta m rhs k).1 + (generalBisectIter eta m rhs k).2) / 2 :=
  rfl

/-- Bracketing invariant `0 ≤ a_k ≤ generalPosRoot eta m rhs ≤ b_k ≤ rhs` for every bisection
iterate when `0 ≤ eta`, `2 ≤ m`, and `0 ≤ rhs`. -/
theorem generalBisectIter_invariant {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 ≤ rhs) (k : ℕ) :
    0 ≤ (generalBisectIter eta m rhs k).1 ∧
      (generalBisectIter eta m rhs k).1 ≤ generalPosRoot eta m rhs ∧
      generalPosRoot eta m rhs ≤ (generalBisectIter eta m rhs k).2 ∧
      (generalBisectIter eta m rhs k).2 ≤ rhs := by
  induction k with
  | zero =>
    exact ⟨le_rfl, (generalPosRoot_spec heta hm hrhs).1.1,
      (generalPosRoot_spec heta hm hrhs).1.2, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨h0a, hau, hub, hbr⟩
    rw [generalBisectIter_succ, generalBisectStep_def]
    dsimp only
    let c := ((generalBisectIter eta m rhs k).1 + (generalBisectIter eta m rhs k).2) / 2
    have h0c : 0 ≤ c := by dsimp [c]; linarith
    have hcr : c ≤ rhs := by dsimp [c]; linarith
    have hu0 : 0 ≤ generalPosRoot eta m rhs := generalPosRoot_nonneg _ _ _
    have hu_eq : generalScalarPosFn eta m (generalPosRoot eta m rhs) = rhs :=
      generalScalarPosFn_generalPosRoot heta hm hrhs
    by_cases hlt : generalScalarPosFn eta m c < rhs
    · rw [ite_eq_left hlt]
      have hcu : c ≤ generalPosRoot eta m rhs := le_of_not_gt fun huc ↦ by
        have hlt_fn := strictMonoOn_generalScalarPosFn heta hm hu0 h0c huc
        linarith
      exact ⟨h0c, hcu, hub, hbr⟩
    · rw [ite_eq_right hlt]
      have huc : generalPosRoot eta m rhs ≤ c := le_of_not_gt fun hcu ↦ by
        have hlt_fn := strictMonoOn_generalScalarPosFn heta hm h0c hu0 hcu
        linarith
      exact ⟨h0a, hau, huc, hcr⟩

/-- Exact interval width `b_k - a_k = rhs / 2 ^ k` after `k` bisection iterations. -/
theorem generalBisectIter_width (eta : ℝ) (m : ℕ) (rhs : ℝ) (k : ℕ) :
    (generalBisectIter eta m rhs k).2 - (generalBisectIter eta m rhs k).1 = rhs / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [generalBisectIter_succ]
    let ab := generalBisectIter eta m rhs k
    have hstep :
        (generalBisectStep eta m rhs ab).2 - (generalBisectStep eta m rhs ab).1 =
          (ab.2 - ab.1) / 2 := by
      rw [generalBisectStep_def]
      dsimp only
      split_ifs <;> ring
    change (generalBisectStep eta m rhs ab).2 - (generalBisectStep eta m rhs ab).1 = _
    rw [hstep, ih, pow_succ]
    ring

/-- Midpoint error bound `|generalBisectMidpoint eta m rhs k - generalPosRoot eta m rhs| ≤
rhs / 2 ^ (k + 1)` when `0 ≤ eta`, `2 ≤ m`, and `0 ≤ rhs`. -/
theorem abs_generalBisectMidpoint_sub_le {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 ≤ rhs) (k : ℕ) :
    |generalBisectMidpoint eta m rhs k - generalPosRoot eta m rhs| ≤ rhs / 2 ^ (k + 1) := by
  obtain ⟨_, hau, hub, _⟩ := generalBisectIter_invariant heta hm hrhs k
  have hw := generalBisectIter_width eta m rhs k
  rw [generalBisectMidpoint_def, abs_le]
  have hhalf : ((generalBisectIter eta m rhs k).2 - (generalBisectIter eta m rhs k).1) / 2 =
      rhs / 2 ^ (k + 1) := by
    rw [hw, pow_succ]
    ring
  constructor <;> linarith

private lemma tendsto_rhs_mul_half_pow (rhs : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ rhs * (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hshift : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hpow
  simpa only [mul_zero] using tendsto_const_nhds.mul hshift

/-- Convergence of the bisection midpoint sequence `generalBisectMidpoint eta m rhs` to
`generalPosRoot eta m rhs` when `0 ≤ eta`, `2 ≤ m`, and `0 ≤ rhs`. -/
theorem tendsto_generalBisectMidpoint {eta rhs : ℝ} {m : ℕ}
    (heta : 0 ≤ eta) (hm : 2 ≤ m) (hrhs : 0 ≤ rhs) :
    Filter.Tendsto (generalBisectMidpoint eta m rhs) Filter.atTop
      (nhds (generalPosRoot eta m rhs)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_rhs_mul_half_pow rhs) (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_generalBisectMidpoint_sub_le heta hm hrhs k).trans_eq ?_
  rw [div_eq_mul_inv, ← inv_pow, ← one_div]

/-- Dimension-independent bisection iteration bound: given `0 ≤ rhs` and `0 < δ`, there exists
`K : ℕ` depending only on `rhs` and `δ` (independent of `eta ≥ 0`, `m ≥ 2`, and any ambient
dimension) such that all `k ≥ K` achieve bisection midpoint error strictly below `δ`. -/
theorem exists_generalBisect_iter_bound_indep (rhs : ℝ) (hrhs : 0 ≤ rhs) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ (eta : ℝ), 0 ≤ eta → ∀ (m : ℕ), 2 ≤ m → ∀ k : ℕ, K ≤ k →
      |generalBisectMidpoint eta m rhs k - generalPosRoot eta m rhs| < δ := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_rhs_mul_half_pow rhs).eventually (gt_mem_nhds hδ))
  refine ⟨K, fun eta heta m hm k hk ↦ ?_⟩
  have hle := abs_generalBisectMidpoint_sub_le heta hm hrhs k
  have hbound : rhs / 2 ^ (k + 1) = rhs * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [div_eq_mul_inv, ← inv_pow, ← one_div]
  exact lt_of_le_of_lt (hle.trans_eq hbound) (hK k hk)

/-- Dimension-independent bisection iteration bound over Euclidean spaces of arbitrary finite
index type `ι`: given `R : ℝ` and `0 < δ`, a single `K : ℕ` depending only on `R` and `δ`
suffices whenever `|⟪tau, b⟫_ℝ| ≤ R`. -/
theorem exists_generalBisect_iter_bound_indep_space {R δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ (ι : Type*) [Fintype ι] (prm : PenaltyParams), prm.IsAdmissible →
      ∀ (tau b : EuclideanSpace ℝ ι), |⟪tau, b⟫_ℝ| ≤ R → ∀ k : ℕ, K ≤ k →
        |generalBisectMidpoint (generalScalarEta prm tau) prm.order (|⟪tau, b⟫_ℝ|) k -
          generalPosRoot (generalScalarEta prm tau) prm.order (|⟪tau, b⟫_ℝ|)| < δ := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((tendsto_rhs_mul_half_pow R).eventually (gt_mem_nhds hδ))
  refine ⟨K, fun ι _ prm hprm tau b htb k hk ↦ ?_⟩
  have hle := abs_generalBisectMidpoint_sub_le (generalScalarEta_nonneg hprm tau)
    (PenaltyParams.two_le_order hprm) (abs_nonneg ⟪tau, b⟫_ℝ) k
  have hdiv : |⟪tau, b⟫_ℝ| / 2 ^ (k + 1) ≤ R * (1 / 2 : ℝ) ^ (k + 1) := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    calc
      |⟪tau, b⟫_ℝ| / 2 ^ (k + 1) ≤ R / 2 ^ (k + 1) := div_le_div_of_nonneg_right htb hpow.le
      _ = R * (1 / 2 : ℝ) ^ (k + 1) := by rw [div_eq_mul_inv, ← inv_pow, ← one_div]
  exact lt_of_le_of_lt (hle.trans hdiv) (hK k hk)

end MonotoneBisection

/-! ### General conjugacy update and unique global diagonal optimality -/

section GeneralUpdate

variable {ι : Type*} [Fintype ι]

/-- General conjugacy vector update
`b_k - ((μ / (1 + ρ)) * |γ_k|^(2p + z - 2) * γ_k) • τ_k`. -/
@[expose] noncomputable def generalUpdateVec (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let b := bVec prm.rho pCurr
  let gamma := generalGammaSol prm tau b
  b - ((prm.mu / (1 + prm.rho)) * |gamma| ^ (prm.order - 2) * gamma) • tau

/-- Definitional unfolding of `generalUpdateVec`. -/
theorem generalUpdateVec_def (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι) :
    generalUpdateVec prm pCurr tau =
      bVec prm.rho pCurr -
        ((prm.mu / (1 + prm.rho)) *
          |generalGammaSol prm tau (bVec prm.rho pCurr)| ^ (prm.order - 2) *
          generalGammaSol prm tau (bVec prm.rho pCurr)) • tau :=
  rfl

/-- Evaluates the `i`-th coordinate of `generalUpdateVec prm pCurr tau`. -/
@[simp, grind =]
theorem generalUpdateVec_apply (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι)
    (i : ι) :
    generalUpdateVec prm pCurr tau i =
      bVec prm.rho pCurr i -
        ((prm.mu / (1 + prm.rho)) *
          |generalGammaSol prm tau (bVec prm.rho pCurr)| ^ (prm.order - 2) *
          generalGammaSol prm tau (bVec prm.rho pCurr)) * tau i :=
  rfl

/-- Bisection-approximated general conjugacy vector update using `k` bisection iterations on
`[0, |⟪τ_k, b_k⟫_ℝ|]` for Eq. (2.24)–(2.25). -/
@[expose] noncomputable def generalUpdateBisectVec (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  let b := bVec prm.rho pCurr
  let uMid := generalBisectMidpoint (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| k
  let gammaApprox := Real.sign ⟪tau, b⟫_ℝ * uMid
  b - ((prm.mu / (1 + prm.rho)) * |gammaApprox| ^ (prm.order - 2) * gammaApprox) • tau

/-- Definitional unfolding of `generalUpdateBisectVec`. -/
theorem generalUpdateBisectVec_def (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι)
    (k : ℕ) :
    generalUpdateBisectVec prm pCurr tau k =
      let b := bVec prm.rho pCurr
      let uMid := generalBisectMidpoint (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| k
      let gammaApprox := Real.sign ⟪tau, b⟫_ℝ * uMid
      b - ((prm.mu / (1 + prm.rho)) * |gammaApprox| ^ (prm.order - 2) * gammaApprox) • tau :=
  rfl

/-- Coordinate evaluation of `generalUpdateBisectVec prm pCurr tau k`. -/
@[simp, grind =]
theorem generalUpdateBisectVec_apply (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι)
    (k : ℕ) (i : ι) :
    generalUpdateBisectVec prm pCurr tau k i =
      let b := bVec prm.rho pCurr
      let uMid := generalBisectMidpoint (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| k
      let gammaApprox := Real.sign ⟪tau, b⟫_ℝ * uMid
      b i - ((prm.mu / (1 + prm.rho)) * |gammaApprox| ^ (prm.order - 2) * gammaApprox) * tau i :=
  rfl

/-- As the bisection step count `k → ∞`, `generalUpdateBisectVec prm pCurr tau k` converges in
`EuclideanSpace ℝ ι` to the exact minimizer `generalUpdateVec prm pCurr tau`. -/
theorem tendsto_generalUpdateBisectVec {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau : EuclideanSpace ℝ ι) :
    Filter.Tendsto (fun k ↦ generalUpdateBisectVec prm pCurr tau k) Filter.atTop
      (nhds (generalUpdateVec prm pCurr tau)) := by
  let b := bVec prm.rho pCurr
  have hmid :
      Filter.Tendsto
        (fun k ↦ generalBisectMidpoint (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| k)
        Filter.atTop
        (nhds (generalPosRoot (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ|)) :=
    tendsto_generalBisectMidpoint (generalScalarEta_nonneg h tau)
      (PenaltyParams.two_le_order h) (abs_nonneg _)
  have hgamma :
      Filter.Tendsto
        (fun k ↦ Real.sign ⟪tau, b⟫_ℝ *
          generalBisectMidpoint (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| k)
        Filter.atTop (nhds (generalGammaSol prm tau b)) := by
    simpa [generalGammaSol_def] using hmid.const_mul (Real.sign ⟪tau, b⟫_ℝ)
  have hcoeff :
      Filter.Tendsto
        (fun k ↦
          let gammaApprox := Real.sign ⟪tau, b⟫_ℝ *
            generalBisectMidpoint (generalScalarEta prm tau) prm.order |⟪tau, b⟫_ℝ| k
          (prm.mu / (1 + prm.rho)) * |gammaApprox| ^ (prm.order - 2) * gammaApprox)
        Filter.atTop
        (nhds ((prm.mu / (1 + prm.rho)) * |generalGammaSol prm tau b| ^ (prm.order - 2) *
          generalGammaSol prm tau b)) := by
    have hcont : Continuous (fun t : ℝ ↦
        (prm.mu / (1 + prm.rho)) * |t| ^ (prm.order - 2) * t) := by
      fun_prop
    exact (hcont.tendsto (generalGammaSol prm tau b)).comp hgamma
  have hsmul := hcoeff.smul_const tau
  simpa [generalUpdateBisectVec_def, generalUpdateVec_def, b] using
    tendsto_const_nhds.sub hsmul

/-- For admissible penalty parameters, the inner product `⟪tau, generalUpdateVec prm pCurr tau⟫_ℝ`
equals `generalGammaSol prm tau (bVec prm.rho pCurr)`. -/
theorem inner_tau_generalUpdateVec_eq {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau : EuclideanSpace ℝ ι) :
    ⟪tau, generalUpdateVec prm pCurr tau⟫_ℝ = generalGammaSol prm tau (bVec prm.rho pCurr) := by
  rw [generalUpdateVec_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hsol := generalGammaSol_solves_equation h tau (bVec prm.rho pCurr)
  rw [generalScalarFn_def, generalScalarEta_def] at hsol
  rw [← hsol]
  ring

/-- For admissible penalty parameters, `generalUpdateVec prm pCurr tau` solves the first-order
optimality system `pNext + ((μ / (1 + ρ)) * |⟪τ, pNext⟫_ℝ|^(m - 2) * ⟪τ, pNext⟫_ℝ) • τ = b_k`. -/
theorem generalUpdateVec_solves_generalFOC {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau : EuclideanSpace ℝ ι) :
    generalUpdateVec prm pCurr tau +
        ((prm.mu / (1 + prm.rho)) *
          |⟪tau, generalUpdateVec prm pCurr tau⟫_ℝ| ^ (prm.order - 2) *
          ⟪tau, generalUpdateVec prm pCurr tau⟫_ℝ) • tau =
      bVec prm.rho pCurr := by
  rw [inner_tau_generalUpdateVec_eq h pCurr tau, generalUpdateVec_def]
  abel

/-- For admissible penalty parameters, `generalUpdateVec prm pCurr tau` globally minimizes
`penaltyObj prm pCurr tau` on `Set.univ`. -/
theorem isMinOn_penaltyObj_generalUpdateVec {prm : PenaltyParams} (h : prm.IsAdmissible)
    (pCurr tau : EuclideanSpace ℝ ι) :
    IsMinOn (penaltyObj prm pCurr tau) Set.univ (generalUpdateVec prm pCurr tau) :=
  (isMinOn_penaltyObj_iff_foc h pCurr tau (generalUpdateVec prm pCurr tau)).mpr
    (generalUpdateVec_solves_generalFOC h pCurr tau)

/-- For admissible penalty parameters, any global minimizer of `penaltyObj prm pCurr tau` equals
`generalUpdateVec prm pCurr tau`. -/
theorem eq_generalUpdateVec_of_isMinOn {prm : PenaltyParams} (h : prm.IsAdmissible)
    {pCurr tau pNext : EuclideanSpace ℝ ι}
    (hpNext : IsMinOn (penaltyObj prm pCurr tau) Set.univ pNext) :
    pNext = generalUpdateVec prm pCurr tau := by
  obtain ⟨pStar, _, hpStar_uniq⟩ := existsUnique_isMinOn_penaltyObj h pCurr tau
  exact (hpStar_uniq pNext hpNext).trans
    (hpStar_uniq _ (isMinOn_penaltyObj_generalUpdateVec h pCurr tau)).symm

/-- Two-branch general conjugacy diagonal matrix update:
`B_k - ((μ / (1 + ρ)) * |γ_k|^(2p + z - 2) * γ_k) • T_k` when `⟪b_k, τ_k⟫_ℝ ≠ 0`, and `B_k`
otherwise. -/
@[expose] noncomputable def generalUpdateMat [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let b := bVec prm.rho pCurr
  let gamma := generalGammaSol prm tau b
  if ⟪b, tau⟫_ℝ ≠ 0 then
    bDiag prm.rho pCurr -
      ((prm.mu / (1 + prm.rho)) * |gamma| ^ (prm.order - 2) * gamma) • tDiag tau
  else
    bDiag prm.rho pCurr

/-- Definitional unfolding of `generalUpdateMat`. -/
theorem generalUpdateMat_def [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) :
    generalUpdateMat prm pCurr tau =
      let b := bVec prm.rho pCurr
      let gamma := generalGammaSol prm tau b
      if ⟪b, tau⟫_ℝ ≠ 0 then
        bDiag prm.rho pCurr -
          ((prm.mu / (1 + prm.rho)) * |gamma| ^ (prm.order - 2) * gamma) • tDiag tau
      else
        bDiag prm.rho pCurr :=
  rfl

/-- Unconditional identification `generalUpdateMat prm pCurr tau = Matrix.diagonal (fun i ↦
generalUpdateVec prm pCurr tau i)` across both branches. -/
theorem generalUpdateMat_eq_diagonal [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) :
    generalUpdateMat prm pCurr tau =
      Matrix.diagonal (fun i ↦ generalUpdateVec prm pCurr tau i) := by
  rw [generalUpdateMat_def]
  by_cases hbt : ⟪bVec prm.rho pCurr, tau⟫_ℝ ≠ 0
  · rw [ite_eq_left hbt]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [generalUpdateVec_apply]
    · simp [hij]
  · rw [ite_eq_right hbt]
    have htb : ⟪tau, bVec prm.rho pCurr⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact not_ne_iff.mp hbt
    have hgamma : generalGammaSol prm tau (bVec prm.rho pCurr) = 0 := by
      rw [generalGammaSol_def, htb, Real.sign_zero, zero_mul]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [generalUpdateVec_apply, hgamma]
    · simp [hij]

/-- When `⟪tau, bVec prm.rho pCurr⟫_ℝ = 0`, `generalUpdateVec prm pCurr tau` reduces to
`bVec prm.rho pCurr`. -/
theorem generalUpdateVec_of_inner_eq_zero (prm : PenaltyParams) (pCurr tau : EuclideanSpace ℝ ι)
    (h0 : ⟪tau, bVec prm.rho pCurr⟫_ℝ = 0) :
    generalUpdateVec prm pCurr tau = bVec prm.rho pCurr := by
  have hgamma : generalGammaSol prm tau (bVec prm.rho pCurr) = 0 := by
    rw [generalGammaSol_def, h0, Real.sign_zero, zero_mul]
  rw [generalUpdateVec_def, hgamma, mul_zero, zero_smul, sub_zero]

/-- Every `generalUpdateMat prm pCurr tau` is a diagonal matrix. -/
theorem isDiag_generalUpdateMat [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) :
    (generalUpdateMat prm pCurr tau).IsDiag := by
  rw [generalUpdateMat_eq_diagonal]
  exact Matrix.isDiag_diagonal _

/-- When `⟪bVec prm.rho pCurr, tau⟫_ℝ = 0`, `generalUpdateMat prm pCurr tau` reduces to
`bDiag prm.rho pCurr`. -/
theorem generalUpdateMat_of_inner_eq_zero [DecidableEq ι] (prm : PenaltyParams)
    (pCurr tau : EuclideanSpace ℝ ι) (h0 : ⟪bVec prm.rho pCurr, tau⟫_ℝ = 0) :
    generalUpdateMat prm pCurr tau = bDiag prm.rho pCurr := by
  rw [generalUpdateMat_def, ite_eq_right (not_not.mpr h0)]

/-- For any admissible penalty parameters and `pCurr` with nonzero entries,
`generalUpdateMat prm pCurr (hadamardProd dPrev dCurr)` globally minimizes `matrixPenaltyObj` over
all diagonal matrices `{Q : Matrix ι ι ℝ | Q.IsDiag}`. -/
theorem isMinOn_matrixPenaltyObj_diag_generalUpdateMat [DecidableEq ι]
    {prm : PenaltyParams} (h : prm.IsAdmissible)
    {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr : EuclideanSpace ℝ ι) :
    IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr) {Q : Matrix ι ι ℝ | Q.IsDiag}
      (generalUpdateMat prm pCurr (hadamardProd dPrev dCurr)) := by
  rw [generalUpdateMat_eq_diagonal]
  exact isMinOn_matrixPenaltyObj_diag_of_foc h hp dPrev dCurr
    (generalUpdateVec prm pCurr (hadamardProd dPrev dCurr))
    (generalUpdateVec_solves_generalFOC h pCurr (hadamardProd dPrev dCurr))

/-- For any admissible penalty parameters and `pCurr` with nonzero entries, any diagonal minimizer
of `matrixPenaltyObj` equals `generalUpdateMat prm pCurr (hadamardProd dPrev dCurr)`. -/
theorem eq_generalUpdateMat_of_isDiag_isMinOn [DecidableEq ι]
    {prm : PenaltyParams} (h : prm.IsAdmissible)
    {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    {dPrev dCurr : EuclideanSpace ℝ ι} {Q : Matrix ι ι ℝ}
    (hQ_diag : Q.IsDiag)
    (hQ_min : IsMinOn (matrixPenaltyObj prm pCurr dPrev dCurr)
      {R : Matrix ι ι ℝ | R.IsDiag} Q) :
    Q = generalUpdateMat prm pCurr (hadamardProd dPrev dCurr) := by
  obtain ⟨P0, _, hP0_uniq⟩ := existsUnique_isDiag_isMinOn_matrixPenaltyObj h hp dPrev dCurr
  have hQ_eq : Q = P0 := hP0_uniq Q ⟨hQ_diag, hQ_min⟩
  have hU_eq : generalUpdateMat prm pCurr (hadamardProd dPrev dCurr) = P0 :=
    hP0_uniq _ ⟨isDiag_generalUpdateMat prm pCurr _,
      isMinOn_matrixPenaltyObj_diag_generalUpdateMat h hp dPrev dCurr⟩
  exact hQ_eq.trans hU_eq.symm

end GeneralUpdate

section DmadfoVariants

/-- Penalty half-order parameters `p ∈ {1, ..., 10, 15, 20}` for the twelve experimental variants
`DMADFO1..12`. -/
@[expose] def dmadfoVariantP : Fin 12 → ℕ :=
  ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 20]

/-- Definitional unfolding of `dmadfoVariantP`. -/
theorem dmadfoVariantP_def :
    dmadfoVariantP = ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 20] :=
  rfl

/-- Lower bound `1 ≤ dmadfoVariantP j` for all twelve `DMADFO1..12` variants. -/
theorem one_le_dmadfoVariantP (j : Fin 12) : 1 ≤ dmadfoVariantP j := by
  rw [dmadfoVariantP_def]
  fin_cases j <;> decide

/-- Admissibility of `⟨rho, mu, dmadfoVariantP j, z⟩` for `0 ≤ rho`, `0 < mu`, and
`z = 0 ∨ z = 1`. -/
theorem isAdmissible_dmadfoVariantP {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu)
    {z : ℕ} (hz : z = 0 ∨ z = 1) (j : Fin 12) :
    PenaltyParams.IsAdmissible ⟨rho, mu, dmadfoVariantP j, z⟩ :=
  ⟨hrho, hmu, one_le_dmadfoVariantP j, hz⟩

/-- The `DMADFO12` variant (`j = 11`) has penalty parameter `p = 20`. -/
@[simp]
theorem dmadfoVariantP_last : dmadfoVariantP 11 = 20 := by
  rw [dmadfoVariantP_def]
  decide

/-- Global diagonal optimality of `generalUpdateMat` for each of the twelve `DMADFO1..12`
variants. -/
theorem isMinOn_matrixPenaltyObj_diag_dmadfoVariantP {ι : Type*} [Fintype ι] [DecidableEq ι]
    {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu) {z : ℕ} (hz : z = 0 ∨ z = 1) (j : Fin 12)
    {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0) (dPrev dCurr : EuclideanSpace ℝ ι) :
    IsMinOn (matrixPenaltyObj ⟨rho, mu, dmadfoVariantP j, z⟩ pCurr dPrev dCurr)
      {Q : Matrix ι ι ℝ | Q.IsDiag}
      (generalUpdateMat ⟨rho, mu, dmadfoVariantP j, z⟩ pCurr (hadamardProd dPrev dCurr)) :=
  isMinOn_matrixPenaltyObj_diag_generalUpdateMat
    (isAdmissible_dmadfoVariantP hrho hmu hz j) hp dPrev dCurr

end DmadfoVariants

/-! ### Operational `O(n)` arithmetic and storage complexity (`OpProg`) -/

section LinearCost

/-- Operational `LoopProg` encoding one bisection step on bracket `ab = (a, b)`:
computes midpoint `c = (a + b) / 2` (`2` ops), evaluates `c + η * c ^ (m - 1)` via explicit
repeated multiplications (`(m - 1) + 2` ops), and tests `< rhs` (`1` op), reusing `2` scalar
slots. -/
@[expose] noncomputable def generalBisectStepProg (eta : ℝ) (m : ℕ) (rhs : ℝ) (ab : ℝ × ℝ) :
    LoopProg (ℝ × ℝ) :=
  .step (.scalarEval (.div (.add (.arg 0) (.arg 1)) (.lit 2)) ![ab.1, ab.2]) fun c ↦
  .step (.scalarEval (.add (.arg 1) (.mul (.arg 0) (.pow (.arg 1) (m - 1)))) ![eta, c])
    fun lhs ↦
  .step (.scalarLt lhs rhs) fun lt ↦
  .pure (if lt then (c, ab.2) else (ab.1, c))

/-- Exact operational execution semantics of `generalBisectStepProg`. -/
theorem generalBisectStepProg_run (eta : ℝ) (m : ℕ) (rhs : ℝ) (ab : ℝ × ℝ) :
    (generalBisectStepProg eta m rhs ab).run =
      (generalBisectStep eta m rhs ab, (m - 1) + 5, 2, 0) := by
  simp only [generalBisectStepProg, LoopProg.run_step, LoopProg.run_pure, BaseOp.run_scalarEval,
    BaseOp.run_scalarLt, ScalarTerm.eval_arg, ScalarTerm.eval_lit, ScalarTerm.eval_add,
    ScalarTerm.eval_mul, ScalarTerm.eval_div, ScalarTerm.eval_pow, ScalarTerm.ops_arg,
    ScalarTerm.ops_lit, ScalarTerm.ops_add, ScalarTerm.ops_mul, ScalarTerm.ops_div,
    ScalarTerm.ops_pow, Matrix.cons_val_zero, Matrix.cons_val_one, generalBisectStep_def,
    generalScalarPosFn_def, decide_eq_true_eq]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl rfl))
  dsimp only
  omega

/-- Operational `OpProg` core for the general conjugacy update (without re-allocating the three
input vectors `pCurr`, `dPrev`, `dCurr`), computing `τ = dPrev ⊙ dCurr`, `b_k`, `⟨τ, b⟩`,
`‖τ‖ ^ 2`, `k` bisection steps for Eq. (2.24), the recovery coefficient
`(μ / (1 + ρ)) * |γ| ^ (m - 2) * γ`, and `p_{k+1} = b_k - coeff • τ`. -/
@[expose] noncomputable def generalUpdateBisectCoreProg (m : ℕ) (rho mu : ℝ) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    OpProg (EuclideanSpace ℝ (Fin n)) :=
  .step (.vecMap2 (.mul (.arg 0) (.arg 1)) dPrev dCurr) fun tau ↦
  .step (.scalarEval (.add (.lit 1) (.lit rho)) Fin.elim0) fun onePlusRho ↦
  .step (.vecMap1 (.div (.add (.arg 0) (.div (.lit rho) (.arg 0))) (.lit onePlusRho)) pCurr)
    fun b ↦
  .step (.vecDot tau b) fun tb ↦
  .step (.vecDot tau tau) fun tauNormSq ↦
  .step (.scalarEval (.mul (.div (.lit mu) (.lit onePlusRho)) (.arg 0)) ![tauNormSq])
    fun eta ↦
  .step (.scalarEval (.abs (.arg 0)) ![tb]) fun rhs ↦
  .repeatLoop k (generalBisectStepProg eta m rhs) (0, rhs) fun ab ↦
  .step (.scalarEval (.div (.add (.arg 0) (.arg 1)) (.lit 2)) ![ab.1, ab.2]) fun uMid ↦
  .step (.scalarEval (.mul (.sign (.arg 0)) (.arg 1)) ![tb, uMid]) fun gammaApprox ↦
  .step (.scalarEval
    (.mul (.mul (.div (.lit mu) (.lit onePlusRho)) (.pow (.abs (.arg 0)) (m - 2))) (.arg 0))
    ![gammaApprox]) fun coeff ↦
  .step (.vecMap2 (.sub (.arg 0) (.mul (.lit coeff) (.arg 1))) b tau) fun pNext ↦
  .pure pNext

/-- Standalone operational `OpProg` for the general diagonal conjugacy update, accounting for input
storage of `(pCurr, dPrev, dCurr)` (`3 * n` entries) followed by `generalUpdateBisectCoreProg`. -/
@[expose] noncomputable def generalUpdateBisectProg (prm : PenaltyParams) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    OpProg (EuclideanSpace ℝ (Fin n)) :=
  .step (.readVec pCurr) fun p' ↦
  .step (.readVec dPrev) fun dp' ↦
  .step (.readVec dCurr) fun dc' ↦
  generalUpdateBisectCoreProg prm.order prm.rho prm.mu p' dp' dc' k

/-- Exact operational execution semantics of `generalUpdateBisectCoreProg`: evaluates to
`generalUpdateBisectVec ⟨rho, mu, 0, m⟩ pCurr (hadamardProd dPrev dCurr) k` in
`10 * n + k * ((m - 1) + 5) + (m - 2) + 12` arithmetic operations, `≤ 3 * n + 10` storage entries
(`= 3 * n + 10` when `0 < k`), and `0` oracle calls. -/
theorem generalUpdateBisectCoreProg_run (m : ℕ) (rho mu : ℝ) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let tau := hadamardProd dPrev dCurr
    let b := bVec rho pCurr
    let eta := (mu / (1 + rho)) * ‖tau‖ ^ 2
    let uMid := generalBisectMidpoint eta m |⟪tau, b⟫_ℝ| k
    let gammaApprox := Real.sign ⟪tau, b⟫_ℝ * uMid
    let pOut := b - ((mu / (1 + rho)) * |gammaApprox| ^ (m - 2) * gammaApprox) • tau
    (generalUpdateBisectCoreProg m rho mu pCurr dPrev dCurr k).run.1 = pOut ∧
      (generalUpdateBisectCoreProg m rho mu pCurr dPrev dCurr k).run.2.1 =
        10 * n + k * ((m - 1) + 5) + (m - 2) + 12 ∧
      (generalUpdateBisectCoreProg m rho mu pCurr dPrev dCurr k).run.2.2.1 ≤ 3 * n + 10 ∧
      (0 < k → (generalUpdateBisectCoreProg m rho mu pCurr dPrev dCurr k).run.2.2.1 = 3 * n + 10) ∧
      (generalUpdateBisectCoreProg m rho mu pCurr dPrev dCurr k).run.2.2.2 = 0 := by
  intro tau b eta uMid gammaApprox pOut
  have hrep := LoopProg.repeatRun_spec k
    (generalBisectStepProg ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|)
    (generalBisectStep ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|) ((m - 1) + 5) 2
    (generalBisectStepProg_run ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|)
    (0, |⟪tau, b⟫_ℝ|)
  have htau : WithLp.toLp 2 (fun i : Fin n ↦ dPrev i * dCurr i) = tau := rfl
  have hb : WithLp.toLp 2 (fun i : Fin n ↦ (pCurr i + rho / pCurr i) / (1 + rho)) = b := rfl
  have hnorm : ⟪tau, tau⟫_ℝ = ‖tau‖ ^ 2 := real_inner_self_eq_norm_sq tau
  have hp : WithLp.toLp 2 (fun i : Fin n ↦
      b i - (mu / (1 + rho) * |gammaApprox| ^ (m - 2) * gammaApprox) * tau i) = pOut := rfl
  have hmid : (LoopProg.repeatRun k
      (generalBisectStepProg ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|)
      (0, |⟪tau, b⟫_ℝ|)).1 = generalBisectIter eta m |⟪tau, b⟫_ℝ| k := hrep.1
  have hops : (LoopProg.repeatRun k
      (generalBisectStepProg ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|)
      (0, |⟪tau, b⟫_ℝ|)).2.1 = k * ((m - 1) + 5) := hrep.2.1
  have hst_le : (LoopProg.repeatRun k
      (generalBisectStepProg ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|)
      (0, |⟪tau, b⟫_ℝ|)).2.2.1 ≤ 2 := hrep.2.2.1
  have hst_pos : 0 < k → (LoopProg.repeatRun k
      (generalBisectStepProg ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|)
      (0, |⟪tau, b⟫_ℝ|)).2.2.1 = 2 := hrep.2.2.2.1
  have horc : (LoopProg.repeatRun k
      (generalBisectStepProg ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|)
      (0, |⟪tau, b⟫_ℝ|)).2.2.2 = 0 := hrep.2.2.2.2
  simp only [generalUpdateBisectCoreProg, OpProg.run_step, OpProg.run_repeatLoop, OpProg.run_pure,
    BaseOp.run_vecMap2, BaseOp.run_scalarEval, BaseOp.run_vecMap1, BaseOp.run_vecDot,
    ScalarTerm.eval_arg, ScalarTerm.eval_lit, ScalarTerm.eval_add, ScalarTerm.eval_sub,
    ScalarTerm.eval_mul, ScalarTerm.eval_div, ScalarTerm.eval_abs, ScalarTerm.eval_sign,
    ScalarTerm.eval_pow, ScalarTerm.ops_arg, ScalarTerm.ops_lit, ScalarTerm.ops_add,
    ScalarTerm.ops_sub, ScalarTerm.ops_mul, ScalarTerm.ops_div, ScalarTerm.ops_abs,
    ScalarTerm.ops_sign, ScalarTerm.ops_pow, Matrix.cons_val_zero, Matrix.cons_val_one, htau, hb,
    hnorm]
  change (
    let r1 := LoopProg.repeatRun k
      (generalBisectStepProg ((mu / (1 + rho)) * ‖tau‖ ^ 2) m |⟪tau, b⟫_ℝ|) (0, |⟪tau, b⟫_ℝ|)
    let uM := (r1.1.1 + r1.1.2) / 2
    let gA := Real.sign ⟪tau, b⟫_ℝ * uM
    let c := mu / (1 + rho) * |gA| ^ (m - 2) * gA
    (WithLp.toLp 2 fun i ↦ b i - c * tau i,
     n * (0 + 0 + 1) + (1 + (n * (0 + (0 + 0 + 1) + 1 + 0 + 1) +
       (2 * n + (2 * n + (2 + (1 + (r1.2.1 + (2 + (2 + (0 + 0 + 1 + (0 + (m - 2)) + 1 + 1 +
         (n * (0 + (0 + 0 + 1) + 1) + 0))))))))))),
     n + (1 + (n + (1 + (1 + (1 + (1 + (r1.2.2.1 + (1 + (1 + (1 + (n + 0))))))))))),
     0)).1 = pOut ∧ _
  dsimp only
  rw [hmid, hops, horc]
  have huMid' : ((generalBisectIter eta m |⟪tau, b⟫_ℝ| k).1 +
      (generalBisectIter eta m |⟪tau, b⟫_ℝ| k).2) / 2 = uMid := rfl
  refine ⟨?_, by omega, by omega, fun hk ↦ by rw [hst_pos hk]; omega, rfl⟩
  simpa only [huMid'] using hp

/-- Exact semantic correctness of `generalUpdateBisectProg`: its evaluated vector equals
`generalUpdateBisectVec prm pCurr (hadamardProd dPrev dCurr) k`. -/
theorem generalUpdateBisectProg_eval (prm : PenaltyParams) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (generalUpdateBisectProg prm pCurr dPrev dCurr k).eval =
      generalUpdateBisectVec prm pCurr (hadamardProd dPrev dCurr) k := by
  have haux := generalUpdateBisectCoreProg_run prm.order prm.rho prm.mu pCurr dPrev dCurr k
  simpa [generalUpdateBisectProg, OpProg.eval_def, OpProg.run_step, BaseOp.run_readVec,
    generalUpdateBisectVec_def, generalScalarEta_def] using haux.1

/-- Arithmetic operation count for the general diagonal conjugacy update of order `m` in dimension
`n` with `k` bisection steps, defined directly from `OpProg.arithOps` of
`generalUpdateBisectProg`. -/
@[expose] noncomputable def generalUpdateArithOps (m n k : ℕ) : ℕ :=
  (generalUpdateBisectProg ⟨0, 1, 0, m⟩ (0 : EuclideanSpace ℝ (Fin n)) 0 0 k).arithOps

/-- Definitional unfolding of `generalUpdateArithOps`. -/
theorem generalUpdateArithOps_def (m n k : ℕ) :
    generalUpdateArithOps m n k =
      (generalUpdateBisectProg ⟨0, 1, 0, m⟩ (0 : EuclideanSpace ℝ (Fin n)) 0 0 k).arithOps :=
  rfl

/-- Exact operation-count agreement: for every parameter record `prm` and vectors `pCurr`, `dPrev`,
`dCurr`, `(generalUpdateBisectProg prm pCurr dPrev dCurr k).arithOps` equals
`generalUpdateArithOps prm.order n k`. -/
theorem generalUpdateBisectProg_arithOps (prm : PenaltyParams) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (generalUpdateBisectProg prm pCurr dPrev dCurr k).arithOps =
      generalUpdateArithOps prm.order n k := by
  have h1 := (generalUpdateBisectCoreProg_run prm.order prm.rho prm.mu pCurr dPrev dCurr k).2.1
  have h2 := (generalUpdateBisectCoreProg_run (PenaltyParams.order ⟨0, 1, 0, prm.order⟩)
    0 1 (0 : EuclideanSpace ℝ (Fin n)) 0 0 k).2.1
  have hord : PenaltyParams.order ⟨0, 1, 0, prm.order⟩ = prm.order := by
    simp [PenaltyParams.order_def]
  simp only [generalUpdateArithOps_def, generalUpdateBisectProg, OpProg.arithOps_def,
    OpProg.run_step, BaseOp.run_readVec, Nat.zero_add]
  rw [hord] at h2 ⊢
  rw [h1, h2]

/-- Exact affine-in-`n` formula for `(generalUpdateArithOps m n k : ℝ)`, showing explicit linear
dependence on both the bisection step count `k` and the exponentiation order `m`. -/
theorem generalUpdateArithOps_eq_affine (m n k : ℕ) :
    (generalUpdateArithOps m n k : ℝ) =
      10 * (n : ℝ) + ((k : ℝ) * (((m - 1 : ℕ) : ℝ) + 5) + ((m - 2 : ℕ) : ℝ) + 12) := by
  have h := (generalUpdateBisectCoreProg_run (PenaltyParams.order ⟨0, 1, 0, m⟩)
    0 1 (0 : EuclideanSpace ℝ (Fin n)) 0 0 k).2.1
  have hord : PenaltyParams.order ⟨0, 1, 0, m⟩ = m := by simp [PenaltyParams.order_def]
  rw [generalUpdateArithOps_def]
  simp only [generalUpdateBisectProg, OpProg.arithOps_def, OpProg.run_step, BaseOp.run_readVec,
    Nat.zero_add]
  rw [h, hord]
  push_cast
  ring

/-- Scalar-entry storage count in dimension `n` for the general diagonal conjugacy update, defined
directly from `OpProg.storage` of `generalUpdateBisectProg` (`6 * n + 10` entries). -/
@[expose] noncomputable def generalUpdateStorage (n : ℕ) : ℕ :=
  (generalUpdateBisectProg ⟨0, 1, 1, 0⟩ (0 : EuclideanSpace ℝ (Fin n)) 0 0 1).storage

/-- Definitional unfolding of `generalUpdateStorage`. -/
theorem generalUpdateStorage_def (n : ℕ) :
    generalUpdateStorage n =
      (generalUpdateBisectProg ⟨0, 1, 1, 0⟩ (0 : EuclideanSpace ℝ (Fin n)) 0 0 1).storage :=
  rfl

/-- Exact affine-in-`n` formula for `(generalUpdateStorage n : ℝ)`. -/
theorem generalUpdateStorage_eq_affine (n : ℕ) :
    (generalUpdateStorage n : ℝ) = 6 * (n : ℝ) + 10 := by
  have h := (generalUpdateBisectCoreProg_run (PenaltyParams.order ⟨0, 1, 1, 0⟩)
    0 1 (0 : EuclideanSpace ℝ (Fin n)) 0 0 1).2.2.2.1 Nat.one_pos
  rw [generalUpdateStorage_def]
  simp only [generalUpdateBisectProg, OpProg.storage_def, OpProg.run_step, BaseOp.run_readVec]
  rw [h]
  push_cast
  ring

/-- Storage upper bound: `(generalUpdateBisectProg prm pCurr dPrev dCurr k).storage ≤
generalUpdateStorage n` for all `prm`, inputs, and `k`, with equality for `0 < k`. -/
theorem generalUpdateBisectProg_storage_le (prm : PenaltyParams) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    (generalUpdateBisectProg prm pCurr dPrev dCurr k).storage ≤ generalUpdateStorage n := by
  have h1 := (generalUpdateBisectCoreProg_run prm.order prm.rho prm.mu
    pCurr dPrev dCurr k).2.2.1
  have h2 := (generalUpdateBisectCoreProg_run (PenaltyParams.order ⟨0, 1, 1, 0⟩)
    0 1 (0 : EuclideanSpace ℝ (Fin n)) 0 0 1).2.2.2.1 Nat.one_pos
  rw [generalUpdateStorage_def]
  simp only [generalUpdateBisectProg, OpProg.storage_def, OpProg.run_step, BaseOp.run_readVec]
  omega

/-- Linear `O(n)` arithmetic complexity of `generalUpdateArithOps m n k` for fixed penalty order
`m` and bisection step count `k`. -/
theorem generalUpdateArithOps_isBigO (m k : ℕ) :
    (fun n : ℕ ↦ (generalUpdateArithOps m n k : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨10 + ((k : ℝ) * (((m - 1 : ℕ) : ℝ) + 5) + ((m - 2 : ℕ) : ℝ) + 12),
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (((m - 1 : ℕ) : ℝ) + 5) + ((m - 2 : ℕ) : ℝ) + 12 := by
    positivity
  rw [generalUpdateArithOps_eq_affine, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- Linear `O(n)` storage complexity of `generalUpdateStorage n`. -/
theorem generalUpdateStorage_isBigO :
    (fun n : ℕ ↦ (generalUpdateStorage n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨16, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [generalUpdateStorage_eq_affine, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  linarith

end LinearCost

/-! ### Concrete non-degenerate quartic `Fin 2` witness -/

section Witness

/-- Concrete quartic (`p = 2, z = 0`, `order = 4`) penalty parameters `(rho, mu) = (2, 9 / 4)`
matching the `DMADFO2` variant `dmadfoVariantP 1 = 2`. -/
@[expose] noncomputable def finTwoQuarticParams : PenaltyParams :=
  ⟨2, 9 / 4, 2, 0⟩

/-- Admissibility and order evaluation of `finTwoQuarticParams`. -/
theorem finTwoQuarticParams_isAdmissible :
    finTwoQuarticParams.IsAdmissible ∧
      finTwoQuarticParams.order = 4 ∧
      finTwoQuarticParams.p = dmadfoVariantP 1 := by
  refine ⟨⟨?_, ?_, by decide, Or.inl rfl⟩, ?_, ?_⟩
  · rw [finTwoQuarticParams]
    norm_num
  · rw [finTwoQuarticParams]
    norm_num
  · rw [PenaltyParams.order_def, finTwoQuarticParams]
    norm_num
  · rw [finTwoQuarticParams, dmadfoVariantP_def]
    decide

/-- Concrete non-degenerate `Fin 2` witness for the quartic (`(p, z) = (2, 0)`, `order = 4`)
general conjugacy update with `rho = 2`, `mu = 9 / 4`, `pCurr = ![4, 2]`, `dPrev = ![1, -1]`,
and `dCurr = ![1, -1]`: verifies `tau = ![1, 1]`, `bVec = ![3 / 2, 1]`, `⟪tau, bVec⟫_ℝ = 5 / 2`,
`eta = 3 / 2`, `generalPosRoot = 1`, `generalGammaSol = 1`, strictly positive diagonal update
`generalUpdateMat = Matrix.diagonal ![3 / 4, 1 / 4]`, first-order optimality satisfaction, and
unique global diagonal minimality over `{Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag}`. -/
theorem finTwo_quartic_generalUpdate_witness :
    let pCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 2]
    let dPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let dCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let tau := hadamardProd dPrev dCurr
    let b := bVec finTwoQuarticParams.rho pCurr
    let PStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 4, 1 / 4]
    tau = WithLp.toLp 2 ![1, 1] ∧
      b = WithLp.toLp 2 ![3 / 2, 1] ∧
      ⟪tau, b⟫_ℝ = 5 / 2 ∧
      generalScalarEta finTwoQuarticParams tau = 3 / 2 ∧
      generalPosRoot (generalScalarEta finTwoQuarticParams tau)
        finTwoQuarticParams.order |⟪tau, b⟫_ℝ| = 1 ∧
      generalGammaSol finTwoQuarticParams tau b = 1 ∧
      generalUpdateVec finTwoQuarticParams pCurr tau = WithLp.toLp 2 ![3 / 4, 1 / 4] ∧
      generalUpdateMat finTwoQuarticParams pCurr tau = PStar ∧
      (∀ i : Fin 2, 0 < PStar i i) ∧
      (generalUpdateVec finTwoQuarticParams pCurr tau +
          ((finTwoQuarticParams.mu / (1 + finTwoQuarticParams.rho)) *
            |⟪tau, generalUpdateVec finTwoQuarticParams pCurr tau⟫_ℝ| ^
              (finTwoQuarticParams.order - 2) *
            ⟪tau, generalUpdateVec finTwoQuarticParams pCurr tau⟫_ℝ) • tau = b) ∧
      PStar.IsDiag ∧
      IsMinOn (matrixPenaltyObj finTwoQuarticParams pCurr dPrev dCurr)
        {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PStar ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsDiag →
        IsMinOn (matrixPenaltyObj finTwoQuarticParams pCurr dPrev dCurr)
          {R : Matrix (Fin 2) (Fin 2) ℝ | R.IsDiag} Q →
        Q = PStar) := by
  intro pCurr dPrev dCurr tau b PStar
  obtain ⟨hprm, hord, _⟩ := finTwoQuarticParams_isAdmissible
  have htau : tau = WithLp.toLp 2 ![1, 1] := by
    ext i
    fin_cases i <;> simp [tau, hadamardProd_apply, dPrev, dCurr]
  have hb : b = WithLp.toLp 2 ![3 / 2, 1] := by
    ext i
    fin_cases i <;>
      norm_num [b, bVec_apply, finTwoQuarticParams, pCurr]
  have hinner : ⟪tau, b⟫_ℝ = 5 / 2 := by
    rw [htau, hb, PiLp.inner_apply]
    simp [Fin.sum_univ_two]
    norm_num
  have htau_norm : ‖tau‖ ^ 2 = 2 := by
    rw [htau, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have heta : generalScalarEta finTwoQuarticParams tau = 3 / 2 := by
    rw [generalScalarEta_def, htau_norm, finTwoQuarticParams]
    norm_num
  have hpos_val : generalScalarPosFn (3 / 2) 4 1 = 5 / 2 := by
    rw [generalScalarPosFn_def]
    norm_num
  have hroot :
      generalPosRoot (generalScalarEta finTwoQuarticParams tau)
        finTwoQuarticParams.order |⟪tau, b⟫_ℝ| = 1 := by
    rw [heta, hord, hinner, abs_of_pos (by norm_num)]
    exact generalPosRoot_eq (by norm_num) (by decide) (by norm_num) (by norm_num) hpos_val
  have hgamma : generalGammaSol finTwoQuarticParams tau b = 1 := by
    rw [generalGammaSol_def, hroot, hinner, Real.sign_of_pos (by norm_num), one_mul]
  have huvec :
      generalUpdateVec finTwoQuarticParams pCurr tau = WithLp.toLp 2 ![3 / 4, 1 / 4] := by
    ext i
    rw [generalUpdateVec_apply]
    change b i - ((finTwoQuarticParams.mu / (1 + finTwoQuarticParams.rho)) *
      |generalGammaSol finTwoQuarticParams tau b| ^ (finTwoQuarticParams.order - 2) *
      generalGammaSol finTwoQuarticParams tau b) * tau i = _
    rw [hgamma, hord, hb, htau]
    fin_cases i <;> norm_num [finTwoQuarticParams]
  have humat : generalUpdateMat finTwoQuarticParams pCurr tau = PStar := by
    rw [generalUpdateMat_eq_diagonal, huvec]
  have hpos_diag : ∀ i : Fin 2, 0 < PStar i i := by
    intro i
    fin_cases i <;> norm_num [PStar]
  have hp : ∀ i : Fin 2, pCurr i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [pCurr]
  have hfoc := generalUpdateVec_solves_generalFOC hprm pCurr tau
  have hmin : IsMinOn (matrixPenaltyObj finTwoQuarticParams pCurr dPrev dCurr)
      {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PStar := by
    rw [← humat]
    exact isMinOn_matrixPenaltyObj_diag_generalUpdateMat hprm hp dPrev dCurr
  have huniq : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsDiag →
      IsMinOn (matrixPenaltyObj finTwoQuarticParams pCurr dPrev dCurr)
        {R : Matrix (Fin 2) (Fin 2) ℝ | R.IsDiag} Q →
      Q = PStar := by
    intro Q hQ_diag hQ_min
    rw [← humat]
    exact eq_generalUpdateMat_of_isDiag_isMinOn hprm hp hQ_diag hQ_min
  exact ⟨htau, hb, hinner, heta, hroot, hgamma, huvec, humat, hpos_diag, hfoc,
    Matrix.isDiag_diagonal _, hmin, huniq⟩

/-- Concrete bisection verification for the `Fin 2` quartic witness (`η = 3 / 2`, `m = 4`,
`rhs = 5 / 2`, exact root `1`) after `k = 4` iterations: the bracket is `(15 / 16, 35 / 32)`,
the midpoint is `65 / 64`, and its error `1 / 64` satisfies the `O(2^(-(4 + 1)))` bound `5 / 64`. -/
theorem finTwo_quartic_bisect_witness :
    generalBisectIter (3 / 2) 4 (5 / 2) 4 = (15 / 16, 35 / 32) ∧
      generalBisectMidpoint (3 / 2) 4 (5 / 2) 4 = 65 / 64 ∧
      |generalBisectMidpoint (3 / 2) 4 (5 / 2) 4 - generalPosRoot (3 / 2) 4 (5 / 2)| = 1 / 64 ∧
      |generalBisectMidpoint (3 / 2) 4 (5 / 2) 4 - generalPosRoot (3 / 2) 4 (5 / 2)| ≤
        (5 / 2) / 2 ^ (4 + 1) := by
  have hstep1 : generalBisectIter (3 / 2) 4 (5 / 2) 1 = (0, 5 / 4) := by
    rw [generalBisectIter_succ, generalBisectIter_zero, generalBisectStep_def]
    have hgt : ¬generalScalarPosFn (3 / 2) 4 ((0 + 5 / 2) / 2) < 5 / 2 := by
      rw [generalScalarPosFn_def]
      norm_num
    rw [ite_eq_right hgt]
    norm_num
  have hstep2 : generalBisectIter (3 / 2) 4 (5 / 2) 2 = (5 / 8, 5 / 4) := by
    rw [generalBisectIter_succ, hstep1, generalBisectStep_def]
    have hlt : generalScalarPosFn (3 / 2) 4 ((0 + 5 / 4) / 2) < 5 / 2 := by
      rw [generalScalarPosFn_def]
      norm_num
    rw [ite_eq_left hlt]
    norm_num
  have hstep3 : generalBisectIter (3 / 2) 4 (5 / 2) 3 = (15 / 16, 5 / 4) := by
    rw [generalBisectIter_succ, hstep2, generalBisectStep_def]
    have hlt : generalScalarPosFn (3 / 2) 4 ((5 / 8 + 5 / 4) / 2) < 5 / 2 := by
      rw [generalScalarPosFn_def]
      norm_num
    rw [ite_eq_left hlt]
    norm_num
  have hstep4 : generalBisectIter (3 / 2) 4 (5 / 2) 4 = (15 / 16, 35 / 32) := by
    rw [generalBisectIter_succ, hstep3, generalBisectStep_def]
    have hgt : ¬generalScalarPosFn (3 / 2) 4 ((15 / 16 + 5 / 4) / 2) < 5 / 2 := by
      rw [generalScalarPosFn_def]
      norm_num
    rw [ite_eq_right hgt]
    norm_num
  have hmid : generalBisectMidpoint (3 / 2) 4 (5 / 2) 4 = 65 / 64 := by
    rw [generalBisectMidpoint_def, hstep4]
    norm_num
  have hroot : generalPosRoot (3 / 2) 4 (5 / 2) = 1 :=
    generalPosRoot_eq (by norm_num) (by decide) (by norm_num) (by norm_num)
      (by rw [generalScalarPosFn_def]; norm_num)
  have herr :
      |generalBisectMidpoint (3 / 2) 4 (5 / 2) 4 - generalPosRoot (3 / 2) 4 (5 / 2)| = 1 / 64 := by
    rw [hmid, hroot]
    norm_num
  refine ⟨hstep4, hmid, herr, ?_⟩
  rw [herr]
  norm_num

end Witness

end Papers.arxiv_2606_20304
