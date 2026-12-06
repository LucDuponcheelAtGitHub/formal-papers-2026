module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Mazouz, Luca Laurenti, Morteza
   Lahijanian, "Time-Varying Reach-Avoid Control Certificates for Stochastic Systems",
   arXiv:2603.25816 (v1), https://arxiv.org/abs/2603.25816. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_25816.Defs
public import Papers.arxiv_2603_25816.NonnegPolynomials
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Polynomial Stochastic Dynamics and Closed-Form Conditional Expectations

Formalizes polynomial discrete-time stochastic control systems, polynomial state-feedback
controllers, semialgebraic control admissibility certificates, closed-form polynomial one-step
conditional expectations, open-loop bivariate synthesis expectation polynomials, and disturbance
moment integrability criteria under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_25816.evalPolyDynamics`, `Papers.arxiv_2603_25816.evalPolyController`,
  `Papers.arxiv_2603_25816.isMeasurableDynamics_evalPolyDynamics`,
  `Papers.arxiv_2603_25816.measurable_closedLoopStep_evalPoly`,
  `Papers.arxiv_2603_25816.evalPolyController_mem_basicClosedSet_of_sub_sosDot_isSumSq`.
* `Papers.arxiv_2603_25816.closedLoopStepPoly`, `Papers.arxiv_2603_25816.polyNextExpectation`,
  `Papers.arxiv_2603_25816.eval_polyNextExpectation`,
  `Papers.arxiv_2603_25816.totalDegree_polyNextExpectation_le`.
* `Papers.arxiv_2603_25816.openLoopStepPoly`,
  `Papers.arxiv_2603_25816.openLoopNextExpectation`,
  `Papers.arxiv_2603_25816.synthesisStepPoly`, `Papers.arxiv_2603_25816.substControllerPoly`,
  `Papers.arxiv_2603_25816.eval_synthesisStepPoly`,
  `Papers.arxiv_2603_25816.substControllerPoly_synthesisStepPoly`.
* `Papers.arxiv_2603_25816.integrable_eval_monomial_dirac`,
  `Papers.arxiv_2603_25816.integrable_eval_monomial_add_smul`,
  `Papers.arxiv_2603_25816.integrable_eval_monomial_of_compact_tsupport`.

## Source correspondence

* `arXiv:2603.25816v1`, `TAC/sections/2_problem.tex` (Eq. (1), lines 9–13) and
  `TAC/sections/5_sos.tex` (lines 27–29, 180, 219–220): `evalPolyDynamics`, `evalPolyController`,
  `evalPolyController_mem_basicClosedSet_of_sub_sosDot_isSumSq`.
* `arXiv:2603.25816v1`, `TAC/sections/5_sos.tex` (Theorem 6, lines 42, 54, 88):
  `closedLoopStepPoly`, `polyNextExpectation`, `eval_polyNextExpectation`.
* `arXiv:2603.25816v1`, `TAC/sections/5_sos.tex` (Lemma 8, lines 191, 229, 369):
  `openLoopNextExpectation`,
  `synthesisStepPoly`, `eval_synthesisStepPoly`, `substControllerPoly_synthesisStepPoly`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2603_25816
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped ENNReal

section PolyDynamicsAndControllers
variable {n m w : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
  (P : Fin m → MvPolynomial (Fin n) ℝ)

/-- Evaluation of polynomial dynamics `F` at state `x`, control `u`, and disturbance `v`. -/
@[nolint defsWithUnderscore]
noncomputable def evalPolyDynamics (x : Fin n → ℝ) (u : Fin m → ℝ) (v : Fin w → ℝ) :
    Fin n → ℝ := fun j ↦ eval (Sum.elim x (Sum.elim u v)) (F j)
theorem evalPolyDynamics_def :
    evalPolyDynamics F = fun x u v j ↦ eval (Sum.elim x (Sum.elim u v)) (F j) := by rfl
@[simp, grind =] theorem evalPolyDynamics_apply (x : Fin n → ℝ) (u : Fin m → ℝ)
    (v : Fin w → ℝ) (j : Fin n) :
    evalPolyDynamics F x u v j = eval (Sum.elim x (Sum.elim u v)) (F j) := by rfl

/-- Joint continuity of `(x, u, v) ↦ evalPolyDynamics F x u v`. -/
theorem continuous_evalPolyDynamics :
    Continuous fun q : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) ↦
      evalPolyDynamics F q.1 q.2.1 q.2.2 := by
  have helim : Continuous fun q : (Fin n → ℝ) × (Fin m → ℝ) × (Fin w → ℝ) ↦
      Sum.elim q.1 (Sum.elim q.2.1 q.2.2) := continuous_pi fun
    | Sum.inl i => (continuous_apply i).comp continuous_fst
    | Sum.inr (Sum.inl k) => (continuous_apply k).comp (continuous_fst.comp continuous_snd)
    | Sum.inr (Sum.inr r) => (continuous_apply r).comp (continuous_snd.comp continuous_snd)
  exact continuous_pi fun j ↦ (MvPolynomial.continuous_eval (F j)).comp helim

/-- Every polynomial dynamics family `evalPolyDynamics F` satisfies `IsMeasurableDynamics`. -/
theorem isMeasurableDynamics_evalPolyDynamics : IsMeasurableDynamics (evalPolyDynamics F) :=
  isMeasurableDynamics_of_continuous (continuous_evalPolyDynamics F)

/-- Evaluation of a polynomial state-feedback controller `P` at state `x : Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def evalPolyController (x : Fin n → ℝ) : Fin m → ℝ := fun k ↦ eval x (P k)
theorem evalPolyController_def : evalPolyController P = fun x k ↦ eval x (P k) := by rfl
@[simp, grind =] theorem evalPolyController_apply (x : Fin n → ℝ) (k : Fin m) :
    evalPolyController P x k = eval x (P k) := by rfl

/-- Continuity of the polynomial feedback controller `evalPolyController P`. -/
theorem continuous_evalPolyController : Continuous (evalPolyController P) :=
  continuous_pi fun k ↦ MvPolynomial.continuous_eval (P k)

/-- Borel measurability of the polynomial feedback controller `evalPolyController P`. -/
theorem measurable_evalPolyController : Measurable (evalPolyController P) :=
  (continuous_evalPolyController P).measurable

/-- Borel measurability of `closedLoopStep (evalPolyDynamics F) (evalPolyController P)`. -/
theorem measurable_closedLoopStep_evalPoly :
    Measurable (closedLoopStep (evalPolyDynamics F) (evalPolyController P)) :=
  measurable_closedLoopStep (isMeasurableDynamics_evalPolyDynamics F)
    (measurable_evalPolyController P)

/-- Evaluating `aeval P q` at state `x` equals evaluating `q` at `evalPolyController P x`. -/
theorem eval_aeval_polyController (q : MvPolynomial (Fin m) ℝ) (x : Fin n → ℝ) :
    eval x (aeval P q) = eval (evalPolyController P x) q := by
  have hhom : (eval x).comp (aeval P).toRingHom = eval (evalPolyController P x) :=
    MvPolynomial.ringHom_ext' (by ext; simp) fun _ ↦ by simp
  exact DFunLike.congr_fun hhom q

/-- Membership of `evalPolyController P x` in `basicClosedSet (Set.range hU)` via `aeval P`. -/
theorem evalPolyController_mem_basicClosedSet_iff {lu : ℕ}
    (hU : Fin lu → MvPolynomial (Fin m) ℝ) (x : Fin n → ℝ) :
    evalPolyController P x ∈ basicClosedSet (Set.range hU) ↔
      ∀ j : Fin lu, 0 ≤ eval x (aeval P (hU j)) := by
  rw [mem_basicClosedSet_range_iff]; simp_rw [eval_aeval_polyController]

/-- Pointwise non-negativity of `aeval P (hU j)` on `X` implies control admissibility on `X`. -/
theorem evalPolyController_mem_basicClosedSet_of_nonneg {lu : ℕ}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {hU : Fin lu → MvPolynomial (Fin m) ℝ}
    {X : Set (Fin n → ℝ)} (hnonneg : ∀ j : Fin lu, ∀ x ∈ X, 0 ≤ eval x (aeval P (hU j))) :
    ∀ x ∈ X, evalPolyController P x ∈ basicClosedSet (Set.range hU) := fun x hx ↦
  (evalPolyController_mem_basicClosedSet_iff P hU x).mpr fun j ↦ hnonneg j x hx

/-- SOS multiplier certificate for control admissibility on `basicClosedSet (Set.range hX)`. -/
theorem evalPolyController_mem_basicClosedSet_of_sub_sosDot_isSumSq {lx lu : ℕ}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {hX : Fin lx → MvPolynomial (Fin n) ℝ}
    {hU : Fin lu → MvPolynomial (Fin m) ℝ} {LU : Fin lu → Fin lx → MvPolynomial (Fin n) ℝ}
    (hLU : ∀ j : Fin lu, ∀ i : Fin lx, IsSumSq (LU j i))
    (hsos : ∀ j : Fin lu, IsSumSq (aeval P (hU j) - sosDot (LU j) hX)) :
    ∀ x ∈ basicClosedSet (Set.range hX),
      evalPolyController P x ∈ basicClosedSet (Set.range hU) :=
  evalPolyController_mem_basicClosedSet_of_nonneg fun j ↦
    eval_nonneg_of_sub_sosDot_isSumSq (hLU j) (hsos j)

/-- Global SOS certificate for semialgebraic control admissibility on `Fin n → ℝ`. -/
theorem evalPolyController_mem_basicClosedSet_of_isSumSq {lu : ℕ}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {hU : Fin lu → MvPolynomial (Fin m) ℝ}
    (hsos : ∀ j : Fin lu, IsSumSq (aeval P (hU j))) (x : Fin n → ℝ) :
    evalPolyController P x ∈ basicClosedSet (Set.range hU) :=
  (evalPolyController_mem_basicClosedSet_iff P hU x).mpr fun j ↦ sos_eval_nonneg (hsos j) x
end PolyDynamicsAndControllers

section MarginalHelpers
variable {σ : Type*} {w : ℕ}
private noncomputable def marginalPolyExpectation (μw : Measure (Fin w → ℝ))
    (q : MvPolynomial (σ ⊕ Fin w) ℝ) : MvPolynomial σ ℝ :=
  let Q := sumAlgEquiv ℝ (Fin w) σ (rename Sum.swap q)
  ∑ β ∈ Q.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β
private lemma sum_moment_smul_coeff_subset (μw : Measure (Fin w → ℝ))
    (Q : MvPolynomial (Fin w) (MvPolynomial σ ℝ)) {S : Finset (Fin w →₀ ℕ)} (hS : Q.support ⊆ S) :
    (∑ β ∈ Q.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β) =
      ∑ β ∈ S, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β :=
  Finset.sum_subset hS fun _ _ hnot ↦ by simp [MvPolynomial.notMem_support_iff.mp hnot]
private lemma marginalPolyExpectation_zero (μw : Measure (Fin w → ℝ)) :
    marginalPolyExpectation μw (0 : MvPolynomial (σ ⊕ Fin w) ℝ) = 0 := by
  simp [marginalPolyExpectation]
private lemma marginalPolyExpectation_C (μw : Measure (Fin w → ℝ))
    [IsProbabilityMeasure μw] (c : ℝ) :
    marginalPolyExpectation μw (C c : MvPolynomial (σ ⊕ Fin w) ℝ) = C c := by
  classical
  simp only [marginalPolyExpectation, algHom_C, algebraMap_eq, sumAlgEquiv_C_inl]
  have hsub : (C (C c) : MvPolynomial (Fin w) (MvPolynomial σ ℝ)).support ⊆ {0} := by
    intro β hβ; rw [MvPolynomial.mem_support_iff, coeff_C] at hβ
    by_contra hne; simp [Ne.symm (Finset.notMem_singleton.mp hne)] at hβ
  rw [sum_moment_smul_coeff_subset μw (C (C c)) hsub, Finset.sum_singleton]; simp
private lemma marginalPolyExpectation_add (μw : Measure (Fin w → ℝ))
    (q₁ q₂ : MvPolynomial (σ ⊕ Fin w) ℝ) : marginalPolyExpectation μw (q₁ + q₂) =
      marginalPolyExpectation μw q₁ + marginalPolyExpectation μw q₂ := by
  classical
  let Q₁ := sumAlgEquiv ℝ (Fin w) σ (rename Sum.swap q₁)
  let Q₂ := sumAlgEquiv ℝ (Fin w) σ (rename Sum.swap q₂)
  simp only [marginalPolyExpectation]
  rw [map_add, map_add, sum_moment_smul_coeff_subset μw (Q₁ + Q₂) MvPolynomial.support_add,
    sum_moment_smul_coeff_subset μw Q₁ Finset.subset_union_left,
    sum_moment_smul_coeff_subset μw Q₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_add]
private lemma marginalPolyExpectation_smul (μw : Measure (Fin w → ℝ))
    (c : ℝ) (q : MvPolynomial (σ ⊕ Fin w) ℝ) :
    marginalPolyExpectation μw (c • q) = c • marginalPolyExpectation μw q := by
  let Q := sumAlgEquiv ℝ (Fin w) σ (rename Sum.swap q)
  have hsmul : sumAlgEquiv ℝ (Fin w) σ (rename Sum.swap (c • q)) = c • Q := by
    rw [AlgHom.map_smul_of_tower, Algebra.smul_def, map_mul, AlgEquiv.commutes,
      ← Algebra.smul_def]
  simp only [marginalPolyExpectation]; rw [hsmul,
    sum_moment_smul_coeff_subset μw (c • Q) MvPolynomial.support_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_smul, smul_comm]
private lemma marginalPolyExpectation_sub (μw : Measure (Fin w → ℝ))
    (q₁ q₂ : MvPolynomial (σ ⊕ Fin w) ℝ) : marginalPolyExpectation μw (q₁ - q₂) =
      marginalPolyExpectation μw q₁ - marginalPolyExpectation μw q₂ := by
  have hneg : marginalPolyExpectation μw (-q₂) = -marginalPolyExpectation μw q₂ := by
    simpa using marginalPolyExpectation_smul μw (-1 : ℝ) q₂
  rw [sub_eq_add_neg, marginalPolyExpectation_add, hneg, sub_eq_add_neg]
private lemma eval_sum_elim_eq_sum_outer (q : MvPolynomial (σ ⊕ Fin w) ℝ)
    (s : σ → ℝ) (v : Fin w → ℝ) : eval (Sum.elim s v) q =
      let Q := sumAlgEquiv ℝ (Fin w) σ (rename Sum.swap q)
      ∑ β ∈ Q.support, eval s (Q.coeff β) * eval v (monomial β (1 : ℝ)) := by
  let φ : MvPolynomial (σ ⊕ Fin w) ℝ →+* ℝ := (eval₂Hom (eval s) v).comp
    ((sumAlgEquiv ℝ (Fin w) σ).toRingHom.comp (rename Sum.swap).toRingHom)
  have hhom : (eval (Sum.elim s v) : MvPolynomial (σ ⊕ Fin w) ℝ →+* ℝ) = φ := by
    refine MvPolynomial.ringHom_ext' (by ext; simp [φ]) ?_; rintro (a | r) <;> simp [φ]
  rw [DFunLike.congr_fun hhom q]; dsimp [φ]; rw [eval₂_eq]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [eval_monomial, one_mul]; rfl
private lemma integrable_eval_marginalPolyExpectation {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (q : MvPolynomial (σ ⊕ Fin w) ℝ) (s : σ → ℝ) :
    Integrable (fun v ↦ eval (Sum.elim s v) q) μw := by
  rw [show (fun v ↦ eval (Sum.elim s v) q) = _ from funext (eval_sum_elim_eq_sum_outer q s)]
  exact integrable_finsetSum _ fun β _ ↦ (hmom β).const_mul _
private lemma eval_marginalPolyExpectation {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (q : MvPolynomial (σ ⊕ Fin w) ℝ) (s : σ → ℝ) :
    eval s (marginalPolyExpectation μw q) = ∫ v, eval (Sum.elim s v) q ∂μw := by
  rw [show (fun v ↦ eval (Sum.elim s v) q) = _ from funext (eval_sum_elim_eq_sum_outer q s),
    integral_finsetSum _ fun β _ ↦ (hmom β).const_mul _]
  simp only [marginalPolyExpectation, map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [integral_const_mul, Algebra.smul_def, algebraMap_eq, map_mul, eval_C, mul_comm]
private lemma totalDegree_coeff_mul_X_pow_le (Q : MvPolynomial (Fin w) (MvPolynomial σ ℝ))
    (i : Fin w) {d : ℕ} (hQ : ∀ β, (Q.coeff β).totalDegree ≤ d) :
    ∀ k β, ((Q * X i ^ k).coeff β).totalDegree ≤ d
  | 0, β => by simpa using hQ β
  | k + 1, β => by
    classical
    rw [pow_succ, ← mul_assoc]; set P := Q * X i ^ k
    have hP := totalDegree_coeff_mul_X_pow_le Q i hQ k
    conv_lhs => rw [P.as_sum]
    rw [Finset.sum_mul, coeff_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun δ _ ↦ ?_
    have hmul : monomial δ (P.coeff δ) * X i = monomial (δ + Finsupp.single i 1) (P.coeff δ) := by
      rw [monomial_add_single, pow_one]
    rw [hmul, coeff_monomial]; split_ifs <;> [exact hP δ; simp]
private lemma totalDegree_coeff_mul_C_X_pow_le (Q : MvPolynomial (Fin w) (MvPolynomial σ ℝ))
    (s : σ) {d : ℕ} (hQ : ∀ β, (Q.coeff β).totalDegree ≤ d) :
    ∀ k β, ((Q * C (X s) ^ k).coeff β).totalDegree ≤ d + k
  | 0, β => by simpa using hQ β
  | k + 1, β => by
    rw [pow_succ, ← mul_assoc]
    have hP := totalDegree_coeff_mul_C_X_pow_le Q s hQ k β
    have hmul : (Q * C (X s) ^ k * C (X s)).coeff β = X s * (Q * C (X s) ^ k).coeff β := by
      rw [mul_comm _ (C (X s)), C_mul', coeff_smul, smul_eq_mul]
    rw [hmul]; have hXs : (X s : MvPolynomial σ ℝ).totalDegree ≤ 1 := by simp
    have hle := (MvPolynomial.totalDegree_mul (X s) ((Q * C (X s) ^ k).coeff β)).trans
      (Nat.add_le_add hXs hP)
    omega
private lemma totalDegree_coeff_sumAlgEquiv_monomial (γ : Fin w ⊕ σ →₀ ℕ) (c : ℝ) :
    ∀ β, ((sumAlgEquiv ℝ (Fin w) σ (monomial γ c)).coeff β).totalDegree ≤ γ.sum fun _ e ↦ e := by
  classical
  refine Finsupp.induction γ (fun β ↦ ?_) (fun idx k γ' _ _ ih β ↦ ?_)
  · simp only [monomial_zero', sumAlgEquiv_C_inl, Finsupp.sum_zero_index]
    rw [coeff_C]; split_ifs <;> simp
  · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl,
      add_comm (Finsupp.single idx k) γ', monomial_add_single, map_mul, map_pow]
    rcases idx with i | s
    · rw [sumAlgEquiv_X_inl]
      exact (totalDegree_coeff_mul_X_pow_le _ i ih k β).trans (Nat.le_add_left _ k)
    · rw [sumAlgEquiv_X_inr, Nat.add_comm k]; exact totalDegree_coeff_mul_C_X_pow_le _ s ih k β
private lemma totalDegree_marginalPolyExpectation_le (μw : Measure (Fin w → ℝ))
    (q : MvPolynomial (σ ⊕ Fin w) ℝ) :
    (marginalPolyExpectation μw q).totalDegree ≤ q.totalDegree := by
  simp only [marginalPolyExpectation]; refine MvPolynomial.totalDegree_finsetSum_le fun β _ ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (?_ : ((sumAlgEquiv ℝ (Fin w) σ (rename Sum.swap q)).coeff β).totalDegree ≤
    (rename Sum.swap q).totalDegree).trans (MvPolynomial.totalDegree_rename_le Sum.swap q)
  conv_lhs => rw [(rename Sum.swap q).as_sum]
  rw [map_sum, coeff_sum]; exact MvPolynomial.totalDegree_finsetSum_le fun γ hγ ↦
    (totalDegree_coeff_sumAlgEquiv_monomial γ _ β).trans (MvPolynomial.le_totalDegree hγ)
private lemma totalDegree_aeval_le {ι τ : Type*} (g : ι → MvPolynomial τ ℝ)
    (p : MvPolynomial ι ℝ) {d : ℕ} (hg : ∀ j : ι, (g j).totalDegree ≤ d) :
    (aeval g p).totalDegree ≤ p.totalDegree * d := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; refine MvPolynomial.totalDegree_finsetSum_le fun α hα ↦ ?_
  rw [aeval_monomial, algebraMap_eq]; refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hpow : (∑ j ∈ α.support, ((g j) ^ α j).totalDegree) ≤ ∑ j ∈ α.support, α j * d :=
    Finset.sum_le_sum fun j _ ↦
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (α j) (hg j))
  exact hpow.trans ((Finset.sum_mul _ _ d).symm ▸ Nat.mul_le_mul_right d
    (MvPolynomial.le_totalDegree hα))
end MarginalHelpers

section PolyConditionalExpectation
variable {n m w : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
  (P : Fin m → MvPolynomial (Fin n) ℝ)
/-- Closed-loop one-step polynomial map substituting state, controller `P`, and disturbance. -/
@[nolint defsWithUnderscore]
noncomputable def closedLoopStepPoly : Fin n → MvPolynomial (Fin n ⊕ Fin w) ℝ :=
  fun j ↦ aeval (Sum.elim (fun i ↦ X (Sum.inl i))
    (Sum.elim (fun k ↦ rename Sum.inl (P k)) (fun r ↦ X (Sum.inr r)))) (F j)
theorem closedLoopStepPoly_def : closedLoopStepPoly F P = fun j ↦ aeval
    (Sum.elim (fun i ↦ X (Sum.inl i))
      (Sum.elim (fun k ↦ rename Sum.inl (P k)) (fun r ↦ X (Sum.inr r)))) (F j) := by rfl
theorem closedLoopStepPoly_apply (j : Fin n) : closedLoopStepPoly F P j = aeval
    (Sum.elim (fun i ↦ X (Sum.inl i))
      (Sum.elim (fun k ↦ rename Sum.inl (P k)) (fun r ↦ X (Sum.inr r)))) (F j) := by rfl
/-- Evaluation of `closedLoopStepPoly F P j` agrees with closed-loop `evalPolyDynamics`. -/
@[simp, grind =] theorem eval_closedLoopStepPoly (x : Fin n → ℝ) (v : Fin w → ℝ) (j : Fin n) :
    eval (Sum.elim x v) (closedLoopStepPoly F P j) =
      evalPolyDynamics F x (evalPolyController P x) v j := by
  rw [closedLoopStepPoly_apply, evalPolyDynamics_apply]
  have hhom : (eval (Sum.elim x v)).comp (aeval (Sum.elim (fun i ↦ X (Sum.inl i))
      (Sum.elim (fun k ↦ rename Sum.inl (P k)) (fun r ↦ X (Sum.inr r))))).toRingHom =
      eval (Sum.elim x (Sum.elim (evalPolyController P x) v)) := by
    refine MvPolynomial.ringHom_ext' (by ext; simp) ?_
    rintro (i | (k | r)) <;> simp [eval_rename]
  exact DFunLike.congr_fun hhom (F j)
theorem fun_eval_closedLoopStepPoly (x : Fin n → ℝ) (v : Fin w → ℝ) :
    (fun j ↦ eval (Sum.elim x v) (closedLoopStepPoly F P j)) =
      evalPolyDynamics F x (evalPolyController P x) v :=
  funext (eval_closedLoopStepPoly F P x v)
theorem eval_aeval_closedLoopStepPoly (p : MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) (v : Fin w → ℝ) : eval (Sum.elim x v) (aeval (closedLoopStepPoly F P) p) =
      eval (evalPolyDynamics F x (evalPolyController P x) v) p := by
  have hhom : (eval (Sum.elim x v)).comp (aeval (closedLoopStepPoly F P)).toRingHom =
      eval (evalPolyDynamics F x (evalPolyController P x) v) :=
    MvPolynomial.ringHom_ext' (by ext; simp) fun _ ↦ by simp
  exact DFunLike.congr_fun hhom p
/-- Closed-form polynomial conditional expectation `x ↦ E[p(f(x, π(x), w))]`. -/
@[nolint defsWithUnderscore]
noncomputable def polyNextExpectation (μw : Measure (Fin w → ℝ))
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  let Q := sumAlgEquiv ℝ (Fin w) (Fin n) (rename Sum.swap (aeval (closedLoopStepPoly F P) p))
  ∑ β ∈ Q.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β
theorem polyNextExpectation_def (μw : Measure (Fin w → ℝ)) :
    polyNextExpectation F P μw = fun p ↦
      let Q := sumAlgEquiv ℝ (Fin w) (Fin n) (rename Sum.swap (aeval (closedLoopStepPoly F P) p))
      ∑ β ∈ Q.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β := by rfl
theorem polyNextExpectation_apply (μw : Measure (Fin w → ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    polyNextExpectation F P μw p =
      let Q := sumAlgEquiv ℝ (Fin w) (Fin n) (rename Sum.swap (aeval (closedLoopStepPoly F P) p))
      ∑ β ∈ Q.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β := by rfl
private lemma polyNextExpectation_eq_marginal (μw : Measure (Fin w → ℝ))
    (p : MvPolynomial (Fin n) ℝ) : polyNextExpectation F P μw p =
      marginalPolyExpectation μw (aeval (closedLoopStepPoly F P) p) := rfl
/-- Integrability of the composed next-state polynomial observable under finite moments. -/
theorem integrable_eval_polyNextStep {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Integrable (fun v ↦ eval (evalPolyDynamics F x (evalPolyController P x) v) p) μw := by
  rw [show (fun v ↦ eval (evalPolyDynamics F x (evalPolyController P x) v) p) = _ from
    funext fun v ↦ (eval_aeval_closedLoopStepPoly F P p x v).symm]
  exact integrable_eval_marginalPolyExpectation hmom (aeval (closedLoopStepPoly F P) p) x
/-- Pointwise evaluation of `polyNextExpectation F P μw p` equals `nextStateExpectation`. -/
theorem eval_polyNextExpectation {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (polyNextExpectation F P μw p) =
      nextStateExpectation (evalPolyDynamics F) μw (evalPolyController P)
        (fun x' ↦ eval x' p) x := by
  rw [polyNextExpectation_eq_marginal, eval_marginalPolyExpectation hmom,
    nextStateExpectation_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall (eval_aeval_closedLoopStepPoly F P p x))
/-- Combined integrability and conditional-expectation bridge for `polyNextExpectation`. -/
theorem integrable_and_eval_polyNextExpectation {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    Integrable (fun v ↦ eval (evalPolyDynamics F x (evalPolyController P x) v) p) μw ∧
      eval x (polyNextExpectation F P μw p) =
        nextStateExpectation (evalPolyDynamics F) μw (evalPolyController P)
          (fun x' ↦ eval x' p) x :=
  ⟨integrable_eval_polyNextStep F P hmom p x, eval_polyNextExpectation F P hmom p x⟩
@[simp] theorem polyNextExpectation_zero (μw : Measure (Fin w → ℝ)) :
    polyNextExpectation F P μw 0 = 0 := by
  simpa [polyNextExpectation_eq_marginal] using marginalPolyExpectation_zero (σ := Fin n) μw
@[simp] theorem polyNextExpectation_C (μw : Measure (Fin w → ℝ)) [IsProbabilityMeasure μw]
    (c : ℝ) : polyNextExpectation F P μw (C c) = C c := by
  simpa [polyNextExpectation_eq_marginal] using marginalPolyExpectation_C (σ := Fin n) μw c
theorem polyNextExpectation_add (μw : Measure (Fin w → ℝ)) (p₁ p₂ : MvPolynomial (Fin n) ℝ) :
    polyNextExpectation F P μw (p₁ + p₂) =
      polyNextExpectation F P μw p₁ + polyNextExpectation F P μw p₂ := by
  simp only [polyNextExpectation_eq_marginal, map_add, marginalPolyExpectation_add]
theorem polyNextExpectation_sub (μw : Measure (Fin w → ℝ)) (p₁ p₂ : MvPolynomial (Fin n) ℝ) :
    polyNextExpectation F P μw (p₁ - p₂) =
      polyNextExpectation F P μw p₁ - polyNextExpectation F P μw p₂ := by
  simp only [polyNextExpectation_eq_marginal, map_sub, marginalPolyExpectation_sub]
theorem polyNextExpectation_smul (μw : Measure (Fin w → ℝ)) (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    polyNextExpectation F P μw (c • p) = c • polyNextExpectation F P μw p := by
  rw [polyNextExpectation_eq_marginal, AlgHom.map_smul_of_tower, marginalPolyExpectation_smul]
  rfl
/-- Total-degree bound `(polyNextExpectation F P μw p).totalDegree ≤ p.totalDegree * dF`. -/
theorem totalDegree_polyNextExpectation_le (μw : Measure (Fin w → ℝ))
    (p : MvPolynomial (Fin n) ℝ) {dF : ℕ}
    (hdF : ∀ j : Fin n, (closedLoopStepPoly F P j).totalDegree ≤ dF) :
    (polyNextExpectation F P μw p).totalDegree ≤ p.totalDegree * dF :=
  (totalDegree_marginalPolyExpectation_le μw _).trans (totalDegree_aeval_le _ p hdF)
end PolyConditionalExpectation

section OpenLoopSynthesisExpectation
private noncomputable def liftAlgHomDisturbance {σ₁ σ₂ : Type*} {w : ℕ}
    (φ : MvPolynomial σ₁ ℝ →ₐ[ℝ] MvPolynomial σ₂ ℝ) :
    MvPolynomial (σ₁ ⊕ Fin w) ℝ →ₐ[ℝ] MvPolynomial (σ₂ ⊕ Fin w) ℝ :=
  aeval (Sum.elim (fun s ↦ rename Sum.inl (φ (X s))) (fun r ↦ X (Sum.inr r)))
private lemma map_marginalPolyExpectation {σ₁ σ₂ : Type*} {w : ℕ}
    (φ : MvPolynomial σ₁ ℝ →ₐ[ℝ] MvPolynomial σ₂ ℝ) (μw : Measure (Fin w → ℝ))
    (q : MvPolynomial (σ₁ ⊕ Fin w) ℝ) :
    φ (marginalPolyExpectation μw q) =
      marginalPolyExpectation μw (liftAlgHomDisturbance φ q) := by
  let Q₁ := sumAlgEquiv ℝ (Fin w) σ₁ (rename Sum.swap q)
  let Q₂ := sumAlgEquiv ℝ (Fin w) σ₂ (rename Sum.swap (liftAlgHomDisturbance φ q))
  have hQ₂ : Q₂ = MvPolynomial.map φ.toRingHom Q₁ := by
    have hhom : ((sumAlgEquiv ℝ (Fin w) σ₂).toAlgHom.comp
        ((rename Sum.swap).comp (liftAlgHomDisturbance φ))) = (MvPolynomial.mapAlgHom φ).comp
          ((sumAlgEquiv ℝ (Fin w) σ₁).toAlgHom.comp (rename Sum.swap)) := by
      refine MvPolynomial.algHom_ext ?_; rintro (s | r)
      · have hlhs : sumAlgEquiv ℝ (Fin w) σ₂
            (rename Sum.swap (liftAlgHomDisturbance (w := w) φ (X (Sum.inl s)))) =
            C (φ (X s)) := by
          have h1 : liftAlgHomDisturbance (w := w) φ (X (Sum.inl s)) =
              rename Sum.inl (φ (X s)) := by simp [liftAlgHomDisturbance]
          have h2 : rename Sum.swap (rename (Sum.inl : σ₂ → σ₂ ⊕ Fin w) (φ (X s))) =
              rename Sum.inr (φ (X s)) := by rw [rename_rename]; rfl
          rw [h1, h2]; simpa using DFunLike.congr_fun
            (sumAlgEquiv_comp_rename_inr (R := ℝ) (S₁ := Fin w) (S₂ := σ₂)) (φ (X s))
        exact hlhs.trans (by simp [mapAlgHom_apply])
      · simp [liftAlgHomDisturbance, mapAlgHom_apply]
    exact DFunLike.congr_fun hhom q
  simp only [marginalPolyExpectation]
  change φ (∑ β ∈ Q₁.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q₁.coeff β) =
    ∑ β ∈ Q₂.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q₂.coeff β
  rw [map_sum, hQ₂, sum_moment_smul_coeff_subset μw (MvPolynomial.map φ.toRingHom Q₁)
    (MvPolynomial.support_map_subset φ.toRingHom Q₁)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [AlgHom.map_smul_of_tower, coeff_map]; rfl

variable {n m w : ℕ} (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
/-- Open-loop polynomial dynamics reindexed into `((Fin m ⊕ Fin n) ⊕ Fin w)`. -/
@[nolint defsWithUnderscore]
noncomputable def openLoopStepPoly : Fin n → MvPolynomial ((Fin m ⊕ Fin n) ⊕ Fin w) ℝ :=
  fun j ↦ rename (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) (F j)
theorem openLoopStepPoly_def : openLoopStepPoly F = fun j ↦ rename
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) (F j) := by rfl
theorem openLoopStepPoly_apply (j : Fin n) : openLoopStepPoly F j = rename
    (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) (F j) := by rfl
/-- Evaluation of `openLoopStepPoly F j` at `((u, x), v)` agrees with `evalPolyDynamics`. -/
@[simp, grind =] theorem eval_openLoopStepPoly (u : Fin m → ℝ) (x : Fin n → ℝ)
    (v : Fin w → ℝ) (j : Fin n) :
    eval (Sum.elim (Sum.elim u x) v) (openLoopStepPoly F j) = evalPolyDynamics F x u v j := by
  rw [openLoopStepPoly_apply, eval_rename, evalPolyDynamics_apply]
  have helim : (Sum.elim (Sum.elim u x) v ∘
      Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr)) =
      Sum.elim x (Sum.elim u v) := by ext (i | (k | r)) <;> rfl
  rw [helim]
private lemma eval_aeval_openLoopStepPoly (p : MvPolynomial (Fin n) ℝ)
    (u : Fin m → ℝ) (x : Fin n → ℝ) (v : Fin w → ℝ) :
    eval (Sum.elim (Sum.elim u x) v) (aeval (openLoopStepPoly F) p) =
      eval (evalPolyDynamics F x u v) p := by
  have hhom : (eval (Sum.elim (Sum.elim u x) v)).comp (aeval (openLoopStepPoly F)).toRingHom =
      eval (evalPolyDynamics F x u v) :=
    MvPolynomial.ringHom_ext' (by ext; simp) fun _ ↦ by simp
  exact DFunLike.congr_fun hhom p
/-- Open-loop bivariate polynomial expectation `(u, x) ↦ ∫ v, eval (F(x, u, v)) p ∂μw`. -/
@[nolint defsWithUnderscore]
noncomputable def openLoopNextExpectation (μw : Measure (Fin w → ℝ))
    (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin m ⊕ Fin n) ℝ :=
  let Q := sumAlgEquiv ℝ (Fin w) (Fin m ⊕ Fin n)
    (rename Sum.swap (aeval (openLoopStepPoly F) p))
  ∑ β ∈ Q.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β
theorem openLoopNextExpectation_def (μw : Measure (Fin w → ℝ)) :
    openLoopNextExpectation F μw = fun p ↦
      let Q := sumAlgEquiv ℝ (Fin w) (Fin m ⊕ Fin n)
        (rename Sum.swap (aeval (openLoopStepPoly F) p))
      ∑ β ∈ Q.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β := by rfl
theorem openLoopNextExpectation_apply (μw : Measure (Fin w → ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    openLoopNextExpectation F μw p =
      let Q := sumAlgEquiv ℝ (Fin w) (Fin m ⊕ Fin n)
        (rename Sum.swap (aeval (openLoopStepPoly F) p))
      ∑ β ∈ Q.support, (∫ v, eval v (monomial β (1 : ℝ)) ∂μw) • Q.coeff β := by rfl
private lemma openLoopNextExpectation_eq_marginal (μw : Measure (Fin w → ℝ))
    (p : MvPolynomial (Fin n) ℝ) : openLoopNextExpectation F μw p =
      marginalPolyExpectation μw (aeval (openLoopStepPoly F) p) := rfl
/-- Integrability of `v ↦ eval (evalPolyDynamics F x u v) p` under finite disturbance moments. -/
theorem integrable_eval_openLoopNextStep {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (p : MvPolynomial (Fin n) ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    Integrable (fun v ↦ eval (evalPolyDynamics F x u v) p) μw := by
  rw [show (fun v ↦ eval (evalPolyDynamics F x u v) p) = _ from
    funext fun v ↦ (eval_aeval_openLoopStepPoly F p u x v).symm]
  exact integrable_eval_marginalPolyExpectation hmom (aeval (openLoopStepPoly F) p) (Sum.elim u x)
/-- Pointwise evaluation of `openLoopNextExpectation F μw p` equals the Bochner integral. -/
theorem eval_openLoopNextExpectation {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (p : MvPolynomial (Fin n) ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    eval (Sum.elim u x) (openLoopNextExpectation F μw p) =
      ∫ v, eval (evalPolyDynamics F x u v) p ∂μw := by
  rw [openLoopNextExpectation_eq_marginal, eval_marginalPolyExpectation hmom]
  exact integral_congr_ae (Filter.Eventually.of_forall (eval_aeval_openLoopStepPoly F p u x))
/-- Total-degree bound for `openLoopNextExpectation` in terms of the total degrees of `F`. -/
theorem totalDegree_openLoopNextExpectation_le (μw : Measure (Fin w → ℝ))
    (p : MvPolynomial (Fin n) ℝ) {dF : ℕ} (hdF : ∀ j : Fin n, (F j).totalDegree ≤ dF) :
    (openLoopNextExpectation F μw p).totalDegree ≤ p.totalDegree * dF :=
  (totalDegree_marginalPolyExpectation_le μw _).trans
    (totalDegree_aeval_le _ p fun j ↦ (MvPolynomial.totalDegree_rename_le _ (F j)).trans (hdF j))
/-- Bivariate controller-synthesis polynomial `g(u, x) = E[R(f(x, u, w))] - R(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def synthesisStepPoly (μw : Measure (Fin w → ℝ))
    (R : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin m ⊕ Fin n) ℝ :=
  openLoopNextExpectation F μw R - rename Sum.inr R
theorem synthesisStepPoly_def (μw : Measure (Fin w → ℝ)) :
    synthesisStepPoly F μw = fun R ↦ openLoopNextExpectation F μw R - rename Sum.inr R := by rfl
theorem synthesisStepPoly_apply (μw : Measure (Fin w → ℝ)) (R : MvPolynomial (Fin n) ℝ) :
    synthesisStepPoly F μw R = openLoopNextExpectation F μw R - rename Sum.inr R := by rfl
/-- Pointwise evaluation of `synthesisStepPoly F μw R` at `(u, x)`. -/
theorem eval_synthesisStepPoly {μw : Measure (Fin w → ℝ)}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (R : MvPolynomial (Fin n) ℝ) (u : Fin m → ℝ) (x : Fin n → ℝ) :
    eval (Sum.elim u x) (synthesisStepPoly F μw R) =
      (∫ v, eval (evalPolyDynamics F x u v) R ∂μw) - eval x R := by
  rw [synthesisStepPoly_apply, map_sub, eval_openLoopNextExpectation F hmom R u x, eval_rename]
  rfl
/-- Substitution of a polynomial controller `P` into a bivariate polynomial `q`. -/
@[nolint defsWithUnderscore]
noncomputable def substControllerPoly (P : Fin m → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin m ⊕ Fin n) ℝ) : MvPolynomial (Fin n) ℝ := aeval (Sum.elim P X) q
theorem substControllerPoly_def (P : Fin m → MvPolynomial (Fin n) ℝ) :
    substControllerPoly P = fun q ↦ aeval (Sum.elim P X) q := by rfl
theorem substControllerPoly_apply (P : Fin m → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin m ⊕ Fin n) ℝ) : substControllerPoly P q = aeval (Sum.elim P X) q := by
  rfl
/-- Pointwise evaluation of `substControllerPoly P q` at `x`. -/
@[simp, grind =] theorem eval_substControllerPoly (P : Fin m → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin m ⊕ Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (substControllerPoly P q) = eval (Sum.elim (evalPolyController P x) x) q := by
  rw [substControllerPoly_apply]
  have hhom : (eval x).comp (aeval (Sum.elim P X)).toRingHom =
      eval (Sum.elim (evalPolyController P x) x) := by
    refine MvPolynomial.ringHom_ext' (by ext; simp) ?_; rintro (k | i) <;> simp
  exact DFunLike.congr_fun hhom q
/-- Substituting `P` into `openLoopNextExpectation` yields `polyNextExpectation`. -/
@[simp, grind =] theorem substControllerPoly_openLoopNextExpectation
    (P : Fin m → MvPolynomial (Fin n) ℝ) (μw : Measure (Fin w → ℝ)) (p : MvPolynomial (Fin n) ℝ) :
    substControllerPoly P (openLoopNextExpectation F μw p) = polyNextExpectation F P μw p := by
  rw [substControllerPoly_apply, openLoopNextExpectation_eq_marginal,
    map_marginalPolyExpectation (aeval (Sum.elim P X)), polyNextExpectation_eq_marginal]
  congr 1
  have hcomp : (liftAlgHomDisturbance (w := w) (aeval (Sum.elim P X))).comp
      (aeval (openLoopStepPoly F)) = aeval (closedLoopStepPoly F P) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    simp only [AlgHom.comp_apply, aeval_X, openLoopStepPoly_apply, closedLoopStepPoly_apply]
    have hhom : (liftAlgHomDisturbance (w := w) (aeval (Sum.elim P X))).comp
        (rename (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr))) =
        aeval (Sum.elim (fun i ↦ X (Sum.inl i))
          (Sum.elim (fun k ↦ rename Sum.inl (P k)) (fun r ↦ X (Sum.inr r)))) := by
      refine MvPolynomial.algHom_ext ?_; rintro (i | (k | r)) <;> simp [liftAlgHomDisturbance]
    exact DFunLike.congr_fun hhom (F j)
  exact DFunLike.congr_fun hcomp p
/-- Substituting `P` into `synthesisStepPoly F μw R` yields `polyNextExpectation F P μw R - R`. -/
@[simp, grind =] theorem substControllerPoly_synthesisStepPoly
    (P : Fin m → MvPolynomial (Fin n) ℝ) (μw : Measure (Fin w → ℝ)) (R : MvPolynomial (Fin n) ℝ) :
    substControllerPoly P (synthesisStepPoly F μw R) = polyNextExpectation F P μw R - R := by
  have hsub : substControllerPoly P (openLoopNextExpectation F μw R - rename Sum.inr R) =
      substControllerPoly P (openLoopNextExpectation F μw R) -
        substControllerPoly P (rename Sum.inr R) := map_sub (aeval (Sum.elim P X)) _ _
  have hren : substControllerPoly P (rename Sum.inr R) = R := by
    rw [substControllerPoly_apply]
    have hhom : (aeval (Sum.elim P X)).comp (rename Sum.inr) = AlgHom.id ℝ _ :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    exact DFunLike.congr_fun hhom R
  rw [synthesisStepPoly_apply, hsub, substControllerPoly_openLoopNextExpectation, hren]
end OpenLoopSynthesisExpectation

section DisturbanceMomentIntegrability
/-- Every disturbance monomial is integrable against a Dirac measure `Measure.dirac v₀`. -/
theorem integrable_eval_monomial_dirac {w : ℕ} (v₀ : Fin w → ℝ) (β : Fin w →₀ ℕ) :
    Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) (Measure.dirac v₀) :=
  integrable_dirac (by simp)
/-- Disturbance monomial integrability is preserved under finite-weight linear combinations
`c₁ • μ₁ + c₂ • μ₂` of measures. -/
theorem integrable_eval_monomial_add_smul {w : ℕ} {μ₁ μ₂ : Measure (Fin w → ℝ)}
    {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ ⊤) (hc₂ : c₂ ≠ ⊤) {β : Fin w →₀ ℕ}
    (hμ₁ : Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μ₁)
    (hμ₂ : Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μ₂) :
    Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) (c₁ • μ₁ + c₂ • μ₂) :=
  (hμ₁.smul_measure hc₁).add_measure (hμ₂.smul_measure hc₂)
/-- Every disturbance monomial is integrable against any finite measure `μw` concentrated on a
compact set `K` (`μw Kᶜ = 0`). -/
theorem integrable_eval_monomial_of_isCompact_compl_null {w : ℕ} {μw : Measure (Fin w → ℝ)}
    [IsFiniteMeasure μw] {K : Set (Fin w → ℝ)} (hK : IsCompact K) (hK_null : μw Kᶜ = 0)
    (β : Fin w →₀ ℕ) : Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw := by
  have hcont : Continuous (fun v : Fin w → ℝ ↦ eval v (monomial β (1 : ℝ))) :=
    MvPolynomial.continuous_eval (monomial β (1 : ℝ))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  have hae : ∀ᵐ v ∂μw, v ∈ K := mem_ae_iff.mpr hK_null
  exact Integrable.of_bound hcont.measurable.aestronglyMeasurable C (hae.mono fun v hv ↦ hC v hv)
/-- Every disturbance monomial is integrable against any finite measure `μw` with compact
topological support `μw.support`. -/
theorem integrable_eval_monomial_of_compact_tsupport {w : ℕ} {μw : Measure (Fin w → ℝ)}
    [IsFiniteMeasure μw] (hsupp : IsCompact μw.support) (β : Fin w →₀ ℕ) :
    Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw :=
  integrable_eval_monomial_of_isCompact_compl_null hsupp Measure.measure_compl_support β
end DisturbanceMomentIntegrability

end Papers.arxiv_2603_25816
end
