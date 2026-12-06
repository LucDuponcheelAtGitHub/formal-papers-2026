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
public import Papers.arxiv_2603_25816.ReachAvoidCertificates
public import Papers.arxiv_2603_25816.PolynomialDynamics
public import Papers.arxiv_2603_25816.MinMaxDuality

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Joint SOS Controller Synthesis and Literal Initial-Constraint Counterexample

Formalizes Theorem 10 and Remark 5 of Section 5.2 ("Joint synthesis of Controller and Certificate")
of Mazouz, Laurenti, and Lahijanian (`arXiv:2603.25816v1`), including joint synthesis for
time-varying polynomial feedback controllers (`TAC/sections/2_problem.tex:12`, Remark 5), together
with a unified genuine-carrier counterexample refuting the literal `+ L₀ᵀ h₀` initial-set
constraint sign across Theorem 6, Corollary 7, and Theorem 10 under standard Lean axioms.

## Main declarations

* Joint controller and certificate synthesis (Theorem 10 and Remark 5):
  `IsTimeInvariantSOSSynthesisCertOn`, `IsTimeInvariantSOSSynthesisCert`,
  `isTimeInvariantReachAvoidCertOn_of_isTimeInvariantSOSSynthesisCertOn`,
  `reachAvoidProb_top_ge_of_isTimeInvariantSOSSynthesisCertOn_of_isCompact`,
  `synthesizesReachAvoidController_top_of_isTimeInvariantSOSSynthesisCertOn_of_isCompact`,
  `isTimeInvariantSOSSynthesisCertOn_of_momentMinVal_nonneg_of_slater`,
  `isTimeInvariantReachAvoidCert_of_isTimeInvariantSOSSynthesisCert`,
  `reachAvoidProb_top_ge_of_isTimeInvariantSOSSynthesisCert_of_isCompact`,
  `synthesizesReachAvoidController_top_of_isTimeInvariantSOSSynthesisCert_of_isCompact`,
  `isTimeInvariantSOSSynthesisCert_of_momentMinVal_nonneg_of_slater`,
  `IsTimeVaryingSOSSynthesisCert`,
  `synthesizesReachAvoidController_of_isTimeVaryingSOSSynthesisCert`,
  `IsTimeVaryingUnboundedSOSSynthesisCert`,
  `synthesizesReachAvoidController_top_of_isTimeVaryingUnboundedSOSSynthesisCert_sdiff`,
  `synthesizesReachAvoidController_top_of_isTimeVaryingUnboundedSOSSynthesisCert_max`.
* Time-varying polynomial feedback controller joint SOS synthesis (Remark 5):
  `IsTimeVaryingPolicySOSSynthesisCertOn`, `IsTimeVaryingPolicySOSSynthesisCert`,
  `isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSSynthesisCertOn`,
  `synthesizesTimeVaryingReachAvoidController_of_isTimeVaryingPolicySOSSynthesisCertOn`,
  `isTimeVaryingPolicyReachAvoidCert_of_isTimeVaryingPolicySOSSynthesisCert`,
  `synthesizesTimeVaryingReachAvoidController_of_isTimeVaryingPolicySOSSynthesisCert`,
  `isTimeVaryingPolicySOSSynthesisCertOn_of_momentMinVal_ge_of_slater`.
* Literal `+ L₀ᵀ h₀` sign counterexample: `IsLiteralTimeVaryingSOSCert`,
  `IsLiteralTimeInvariantSOSCert`, `IsLiteralTimeInvariantSOSSynthesisCert`,
  `counterexample_literal_sos_initial_sign`.

## Source correspondence

* `arXiv:2603.25816v1`, `TAC/sections/5_sos.tex` (Theorem 10, Remark 5, lines 355–400) and
  `TAC/sections/2_problem.tex:12`: `IsTimeInvariantSOSSynthesisCertOn`,
  `IsTimeInvariantSOSSynthesisCert`, `IsTimeVaryingSOSSynthesisCert`,
  `IsTimeVaryingUnboundedSOSSynthesisCert`, `IsTimeVaryingPolicySOSSynthesisCertOn`,
  `IsTimeVaryingPolicySOSSynthesisCert`, and their synthesis and Slater duality theorems.
* `arXiv:2603.25816v1`, `TAC/sections/5_sos.tex` (Eq. (18f), Eq. (19e), Eq. (23d),
  lines 44, 89, 368): `IsLiteralTimeVaryingSOSCert`,
  `IsLiteralTimeInvariantSOSCert`, `IsLiteralTimeInvariantSOSSynthesisCert`,
  `counterexample_literal_sos_initial_sign`.

## Formalization notes

In `TAC/sections/5_sos.tex:44, 89, 368` (`arXiv:2603.25816v1`), the initial-set SOS constraint
is written as `R(x, H) - γ + L₀(x)ᵀ h₀(x) ∈ Λ` (resp. `R(x) - γ + L₀(x)ᵀ h₀(x) ∈ Λ`) with a
plus sign instead of `- L₀(x)ᵀ h₀(x)`. Theorem `counterexample_literal_sos_initial_sign` refutes
the literal formulations of Theorem 6, Corollary 7, and Theorem 10 simultaneously on the 1D
stochastic linear system `x_{k+1} = (1/2) x_k + w_k` with two-atom noise
`w_k ~ (1/2) δ_{1/4} + (1/2) δ_{1/2}` (`R = 0`, `α = β = 0`, `γ = 1`, `P_reach = 0`). Repairing
the sign to `- sosDot L₀ h₀`, replacing the inner dual SOS program by `IsPutinarSOSLowerBound`,
and adding compactness + almost-sure exit yields the sound synthesis guarantees below.
-/

public section
namespace Papers.arxiv_2603_25816

open MeasureTheory ProbabilityTheory MvPolynomial Filter Set Optimization.SumOfSquares
open scoped ENNReal Topology

private lemma sosDot_elim0_syn {n : ℕ} :
    sosDot (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ) Fin.elim0 = 0 := by
  rw [sosDot_def]; simp

/-! ### Section 5.2: Joint controller and certificate SOS synthesis (Theorem 10 & Remark 5) -/

section JointSOSSynthesis
variable {n m w lx lr lu ls l₀ : ℕ}
  (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
  (μw : Measure (Fin w → ℝ))

/-- Domain-restricted repaired joint time-invariant SOS controller and certificate synthesis
predicate at Putinar order `d` (repaired Theorem 10 on domain `basicClosedSet (Set.range hX)`). -/
@[nolint defsWithUnderscore]
def IsTimeInvariantSOSSynthesisCertOn (d : ℕ)
    (hX : Fin lx → MvPolynomial (Fin n) ℝ) (hr : Fin lr → MvPolynomial (Fin n) ℝ)
    (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ) (U : Set (Fin m → ℝ))
    (P : Fin m → MvPolynomial (Fin n) ℝ) (R : MvPolynomial (Fin n) ℝ)
    (α β γ σ : ℝ) : Prop :=
  (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ -β ≤ σ) ∧
  (∀ x, evalPolyController P x ∈ U) ∧
  (∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R - sosDot LX hX)) ∧
  (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
  (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) ∧
  IsPutinarSOSLowerBound d hsbar (substControllerPoly P (synthesisStepPoly F μw R)) σ

theorem isTimeInvariantSOSSynthesisCertOn_def : IsTimeInvariantSOSSynthesisCertOn F μw =
    fun d (hX : Fin lx → MvPolynomial (Fin n) ℝ) (hr : Fin lr → MvPolynomial (Fin n) ℝ)
      (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
      (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ) U P R α β γ σ ↦
    (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ -β ≤ σ) ∧
    (∀ x, evalPolyController P x ∈ U) ∧
    (∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R - sosDot LX hX)) ∧
    (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
    (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) ∧
    IsPutinarSOSLowerBound d hsbar (substControllerPoly P (synthesisStepPoly F μw R)) σ := by rfl

@[simp, grind =] theorem isTimeInvariantSOSSynthesisCertOn_iff {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {R : MvPolynomial (Fin n) ℝ}
    {α β γ σ : ℝ} :
    IsTimeInvariantSOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P R α β γ σ ↔
      (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ -β ≤ σ) ∧
      (∀ x, evalPolyController P x ∈ U) ∧
      (∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R - sosDot LX hX)) ∧
      (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
      (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) ∧
      IsPutinarSOSLowerBound d hsbar (substControllerPoly P (synthesisStepPoly F μw R)) σ := by rfl

/-- Global repaired joint time-invariant SOS controller and certificate synthesis predicate at
Putinar order `d` (repaired Theorem 10). -/
@[nolint defsWithUnderscore]
def IsTimeInvariantSOSSynthesisCert (d : ℕ)
    (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (U : Set (Fin m → ℝ)) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (R : MvPolynomial (Fin n) ℝ) (α β γ σ : ℝ) : Prop :=
  (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ -β ≤ σ) ∧
  (∀ x, evalPolyController P x ∈ U) ∧ IsSumSq R ∧
  (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
  (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) ∧
  IsPutinarSOSLowerBound d hsbar (substControllerPoly P (synthesisStepPoly F μw R)) σ

theorem isTimeInvariantSOSSynthesisCert_def : IsTimeInvariantSOSSynthesisCert F μw =
    fun d (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
      U P R α β γ σ ↦
    (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ -β ≤ σ) ∧
    (∀ x, evalPolyController P x ∈ U) ∧ IsSumSq R ∧
    (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
    (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) ∧
    IsPutinarSOSLowerBound d hsbar (substControllerPoly P (synthesisStepPoly F μw R)) σ := by rfl

@[simp, grind =] theorem isTimeInvariantSOSSynthesisCert_iff {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {R : MvPolynomial (Fin n) ℝ} {α β γ σ : ℝ} :
    IsTimeInvariantSOSSynthesisCert F μw d hr hu hsbar h₀ U P R α β γ σ ↔
      (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ -β ≤ σ) ∧
      (∀ x, evalPolyController P x ∈ U) ∧ IsSumSq R ∧
      (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
      (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀)) ∧
      IsPutinarSOSLowerBound d hsbar (substControllerPoly P (synthesisStepPoly F μw R)) σ := by rfl

/-- Domain-restricted joint synthesis certificate induces `IsTimeInvariantReachAvoidCertOn`. -/
theorem isTimeInvariantReachAvoidCertOn_of_isTimeInvariantSOSSynthesisCertOn {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {Xs X₀ Xr : Set (Fin n → ℝ)} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {R : MvPolynomial (Fin n) ℝ} {α β γ σ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P R α β γ σ) :
    IsTimeInvariantReachAvoidCertOn (evalPolyDynamics F) μw (evalPolyController P)
      (basicClosedSet (Set.range hX)) Xs X₀ Xr (fun x ↦ eval x R) α β γ := by
  rcases hcert with ⟨⟨hα, hβ, hγ, hσ⟩, _, ⟨LX, hLX, hsX⟩, ⟨Lr, hLr, hsr⟩, ⟨Lu, hLu, hsu⟩,
    ⟨L₀, hL₀, hs0⟩, hput⟩
  rw [isTimeInvariantReachAvoidCertOn_iff]
  refine ⟨MvPolynomial.continuous_eval R, ⟨hα, hβ, hγ⟩,
    fun x hx ↦ eval_nonneg_of_sub_sosDot_isSumSq hLX hsX x hx,
    fun x hx ↦ eval_le_of_neg_add_C_sub_sosDot_isSumSq hLr hsr x (hXr_sub hx),
    fun x hx ↦ eval_le_of_neg_add_C_sub_sosDot_isSumSq hLu hsu x (hXu_sub hx),
    fun x hx ↦ ?_,
    fun x hx ↦ le_eval_of_sub_C_sub_sosDot_isSumSq hL₀ hs0 x (hX₀_sub hx)⟩
  linarith [eval_add_le_nextStateExpectation_of_isPutinarSOSLowerBound hmom hput (hXsbar_sub hx)]

/-- **Repaired Theorem 10 (domain-restricted, infinite horizon)**: a feasible domain-restricted
joint SOS synthesis certificate with `β = 0` on compact `Xs` under almost-sure exit from
`Xs \ Xr` guarantees `γ - α ≤ P_reach(⊤)`. -/
theorem reachAvoidProb_top_ge_of_isTimeInvariantSOSSynthesisCertOn_of_isCompact
    [IsProbabilityMeasure μw] {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {Xs X₀ Xr : Set (Fin n → ℝ)} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {R : MvPolynomial (Fin n) ℝ} {α β γ σ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : IsCompact Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController P x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeInvariantSOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P R α β γ σ)
    (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0)) :
    γ - α ≤ reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ ⊤ :=
  reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCertOn_of_isCompact
    (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_X hX₀_ne hinv
    (isTimeInvariantReachAvoidCertOn_of_isTimeInvariantSOSSynthesisCertOn F μw hmom hXr_sub
      hXu_sub hXsbar_sub hX₀_sub hcert) hβ htend

/-- Controller-synthesis form of domain-restricted repaired Theorem 10 on compact `Xs`. -/
theorem synthesizesReachAvoidController_top_of_isTimeInvariantSOSSynthesisCertOn_of_isCompact
    [IsProbabilityMeasure μw] {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {Xs X₀ Xr : Set (Fin n → ℝ)} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {R : MvPolynomial (Fin n) ℝ} {α β γ σ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : IsCompact Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController P x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeInvariantSOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P R α β γ σ)
    (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0)) :
    SynthesizesReachAvoidController (evalPolyDynamics F) μw U Xs X₀ Xr ⊤ (γ - α)
      (evalPolyController P) := by
  rw [synthesizesReachAvoidController_def]
  exact ⟨measurable_evalPolyController P, hcert.2.1,
    reachAvoidProb_top_ge_of_isTimeInvariantSOSSynthesisCertOn_of_isCompact F μw hmom hXs hXr
      hXr_Xs hX₀_X hX₀_ne hXr_sub hXu_sub hXsbar_sub hX₀_sub hinv hcert hβ htend⟩

/-- Slater duality bridge for domain-restricted Theorem 10: under strict moment feasibility on
`hsbar`, a non-negative primal moment relaxation value yields an attained Putinar SOS lower-bound
synthesis certificate. -/
theorem isTimeInvariantSOSSynthesisCertOn_of_momentMinVal_nonneg_of_slater {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {R : MvPolynomial (Fin n) ℝ} {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hU : ∀ x, evalPolyController P x ∈ U)
    (hRX : ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R - sosDot LX hX))
    (hRr : ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr))
    (hRu : ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu))
    (hinit : ∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀))
    (hdeg : (substControllerPoly P (synthesisStepPoly F μw R)).totalDegree ≤ 2 * d)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d)
    {y₀ : BoundedDegreeIndex (Fin n) (2 * d) → ℝ}
    (hy₀ : IsStrictlyMomentRelaxFeasible d hsbar y₀)
    (hval : (0 : EReal) ≤ momentMinVal d hsbar (substControllerPoly P (synthesisStepPoly F μw R))) :
    ∃ σ : ℝ, 0 ≤ σ ∧ IsTimeInvariantSOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P R α 0 γ σ := by
  have hfin : ⊥ < momentMinVal d hsbar (substControllerPoly P (synthesisStepPoly F μw R)) :=
    lt_of_lt_of_le (EReal.bot_lt_coe 0) hval
  obtain ⟨σ, hput, hσeq, _⟩ :=
    exists_isPutinarSOSLowerBound_synthesis_of_slater hdeg hd hy₀ hfin
  have hσ0 : 0 ≤ σ := EReal.coe_le_coe_iff.mp (hσeq.symm ▸ hval)
  exact ⟨σ, hσ0, ⟨hα, le_rfl, hγ, by linarith⟩, hU, hRX, hRr, hRu, hinit, hput⟩

/-- Global joint synthesis certificate induces `IsTimeInvariantReachAvoidCert`. -/
theorem isTimeInvariantReachAvoidCert_of_isTimeInvariantSOSSynthesisCert {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {R : MvPolynomial (Fin n) ℝ} {α β γ σ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSSynthesisCert F μw d hr hu hsbar h₀ U P R α β γ σ) :
    IsTimeInvariantReachAvoidCert (evalPolyDynamics F) μw (evalPolyController P)
      Xs X₀ Xr (fun x ↦ eval x R) α β γ := by
  have huniv : basicClosedSet (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ)) =
      Set.univ := by ext x; simp
  rw [isTimeInvariantReachAvoidCert_iff_on_univ, ← huniv]
  refine isTimeInvariantReachAvoidCertOn_of_isTimeInvariantSOSSynthesisCertOn F μw (d := d)
    (U := U) (σ := σ) hmom hXr_sub
    (by simpa [huniv, ← Set.compl_eq_univ_sdiff] using hXu_sub) hXsbar_sub hX₀_sub ?_
  rcases hcert with ⟨hpar, hU, hRsos, hRr, hRu, hinit, hput⟩
  exact ⟨hpar, hU, ⟨Fin.elim0, fun j ↦ j.elim0, by simpa [sosDot_elim0_syn] using hRsos⟩,
    hRr, hRu, hinit, hput⟩

/-- **Repaired Theorem 10 (infinite horizon)**: a feasible
solution of the repaired joint SOS synthesis program with `β = 0` on compact `Xs` under
almost-sure exit from `Xs \ Xr` guarantees `γ - α ≤ P_reach(⊤)`. -/
theorem reachAvoidProb_top_ge_of_isTimeInvariantSOSSynthesisCert_of_isCompact
    [IsProbabilityMeasure μw] {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {R : MvPolynomial (Fin n) ℝ} {α β γ σ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : IsCompact Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSSynthesisCert F μw d hr hu hsbar h₀ U P R α β γ σ) (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0)) :
    γ - α ≤ reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ ⊤ :=
  reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCert_of_isCompact
    (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_ne
    (isTimeInvariantReachAvoidCert_of_isTimeInvariantSOSSynthesisCert F μw hmom hXr_sub hXu_sub
      hXsbar_sub hX₀_sub hcert) hβ htend

/-- Controller-synthesis form of repaired Theorem 10, solving
Problem 2 at threshold `γ - α`. -/
theorem synthesizesReachAvoidController_top_of_isTimeInvariantSOSSynthesisCert_of_isCompact
    [IsProbabilityMeasure μw] {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {R : MvPolynomial (Fin n) ℝ} {α β γ σ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : IsCompact Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeInvariantSOSSynthesisCert F μw d hr hu hsbar h₀ U P R α β γ σ) (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics F) μw (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0)) :
    SynthesizesReachAvoidController (evalPolyDynamics F) μw U Xs X₀ Xr ⊤ (γ - α)
      (evalPolyController P) := by
  rw [synthesizesReachAvoidController_def]
  exact ⟨measurable_evalPolyController P, hcert.2.1,
    reachAvoidProb_top_ge_of_isTimeInvariantSOSSynthesisCert_of_isCompact F μw hmom hXs hXr
      hXr_Xs hX₀_ne hXr_sub hXu_sub hXsbar_sub hX₀_sub hcert hβ htend⟩

/-- Slater duality bridge for Theorem 10: under strict moment feasibility on `hsbar`, a
non-negative primal moment relaxation value yields an attained Putinar SOS lower-bound synthesis
certificate. -/
theorem isTimeInvariantSOSSynthesisCert_of_momentMinVal_nonneg_of_slater {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {R : MvPolynomial (Fin n) ℝ} {α γ : ℝ}
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hU : ∀ x, evalPolyController P x ∈ U) (hRsos : IsSumSq R)
    (hRr : ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr))
    (hRu : ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu))
    (hinit : ∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ - sosDot L₀ h₀))
    (hdeg : (substControllerPoly P (synthesisStepPoly F μw R)).totalDegree ≤ 2 * d)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d)
    {y₀ : BoundedDegreeIndex (Fin n) (2 * d) → ℝ}
    (hy₀ : IsStrictlyMomentRelaxFeasible d hsbar y₀)
    (hval : (0 : EReal) ≤ momentMinVal d hsbar (substControllerPoly P (synthesisStepPoly F μw R))) :
    ∃ σ : ℝ, 0 ≤ σ ∧ IsTimeInvariantSOSSynthesisCert F μw d hr hu hsbar h₀ U P R α 0 γ σ := by
  have hfin : ⊥ < momentMinVal d hsbar (substControllerPoly P (synthesisStepPoly F μw R)) :=
    lt_of_lt_of_le (EReal.bot_lt_coe 0) hval
  obtain ⟨σ, hput, hσeq, _⟩ :=
    exists_isPutinarSOSLowerBound_synthesis_of_slater hdeg hd hy₀ hfin
  have hσ0 : 0 ≤ σ := EReal.coe_le_coe_iff.mp (hσeq.symm ▸ hval)
  exact ⟨σ, hσ0, ⟨hα, le_rfl, hγ, by linarith⟩, hU, hRsos, hRr, hRu, hinit, hput⟩

/-- **Remark 5 (`TAC/sections/5_sos.tex:395-400`)**: time-varying bounded-horizon joint SOS
controller and certificate synthesis predicate using Putinar SOS lower bounds on each step. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingSOSSynthesisCert (d : ℕ)
    (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (U : Set (Fin m → ℝ)) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (H : ℕ) (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ x, evalPolyController P x ∈ U) ∧
  (∀ i ≤ H, IsSumSq (R i)) ∧
  (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
    (substControllerPoly P (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
    (α (i - 1) - α i - β i)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀))

theorem isTimeVaryingSOSSynthesisCert_def : IsTimeVaryingSOSSynthesisCert F μw =
    fun d (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
      U P H R α β γ ↦
    (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
    (∀ x, evalPolyController P x ∈ U) ∧
    (∀ i ≤ H, IsSumSq (R i)) ∧
    (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
    (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
    (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
    (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
      (substControllerPoly P (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
      (α (i - 1) - α i - β i)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingSOSSynthesisCert_iff {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {P : Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingSOSSynthesisCert F μw d hr hu hsbar h₀ U P H R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ x, evalPolyController P x ∈ U) ∧
      (∀ i ≤ H, IsSumSq (R i)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
        (substControllerPoly P (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
        (α (i - 1) - α i - β i)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

/-- Finite-horizon time-varying joint SOS synthesis guarantees
`SynthesizesReachAvoidController` at threshold `γ - (α H + ∑_{i=1}^H β i)` (Remark 5). -/
theorem synthesizesReachAvoidController_of_isTimeVaryingSOSSynthesisCert
    [IsProbabilityMeasure μw] {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingSOSSynthesisCert F μw d hr hu hsbar h₀ U P H R α β γ) :
    SynthesizesReachAvoidController (evalPolyDynamics F) μw U Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) (evalPolyController P) := by
  rcases hcert with ⟨hpar, hU, hRsos, hRr, hRu, ⟨Ls0, hLs0, hs0⟩, hstep, ⟨L₀, hL₀, hinit⟩⟩
  rw [synthesizesReachAvoidController_def]
  refine ⟨measurable_evalPolyController P, hU, ?_⟩
  refine reachAvoidProb_ge_of_isTimeVaryingReachAvoidCert
    (R := fun x i ↦ eval x (R i)) (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_ne ?_
  rw [isTimeVaryingReachAvoidCert_iff]
  refine ⟨fun i _ ↦ MvPolynomial.continuous_eval (R i), hpar,
    fun i hi x ↦ sos_eval_nonneg (hRsos i hi) x, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx; obtain ⟨Lr, hLr, hs⟩ := hRr i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLr hs x (hXr_sub hx)
  · intro i hi x hx; obtain ⟨Lu, hLu, hs⟩ := hRu i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLu hs x (hXu_sub hx)
  · intro x hx; exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLs0 hs0 x (hXsbar_sub hx)
  · intro i hi x hx
    have hle := (hstep i hi).le_eval_of_mem (hXsbar_sub hx)
    rw [eval_substControllerPoly, map_sub, eval_openLoopNextExpectation F hmom (R (i - 1)),
      eval_rename] at hle
    have heq : (eval (Sum.elim (evalPolyController P x) x ∘ Sum.inr)) (R i) = eval x (R i) := by
      rfl
    rw [heq] at hle
    simp only [nextStateExpectation_apply]
    linarith
  · intro x hx; exact le_eval_of_sub_C_sub_sosDot_isSumSq hL₀ hinit x (hX₀_sub hx)

/-- **Remark 5 (`TAC/sections/5_sos.tex:395-400`, infinite-horizon time-varying case)**:
time-varying unbounded-horizon joint SOS synthesis predicate stabilizing at step `k + 1` with a
stationary polynomial controller `P`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingUnboundedSOSSynthesisCert (d : ℕ)
    (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (U : Set (Fin m → ℝ)) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (k : ℕ) (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ k + 1, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧
  (∀ x, evalPolyController P x ∈ U) ∧
  (∀ i ≤ k + 1, IsSumSq (R i)) ∧
  (∀ i ≤ k + 1, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ k + 1, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 k, IsPutinarSOSLowerBound d hsbar
    (substControllerPoly P (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
    (α (i - 1) - α i - β i)) ∧
  IsPutinarSOSLowerBound d hsbar
    (substControllerPoly P (openLoopNextExpectation F μw (R k) - rename Sum.inr (R (k + 1)))) 0 ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R (k + 1) - C γ - sosDot L₀ h₀))

theorem isTimeVaryingUnboundedSOSSynthesisCert_def :
    IsTimeVaryingUnboundedSOSSynthesisCert F μw =
      fun d (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
        (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
        U P k R α β γ ↦
      (0 ≤ γ ∧ (∀ i ≤ k + 1, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧
      (∀ x, evalPolyController P x ∈ U) ∧
      (∀ i ≤ k + 1, IsSumSq (R i)) ∧
      (∀ i ≤ k + 1, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ k + 1, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 k, IsPutinarSOSLowerBound d hsbar
        (substControllerPoly P (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
        (α (i - 1) - α i - β i)) ∧
      IsPutinarSOSLowerBound d hsbar
        (substControllerPoly P
          (openLoopNextExpectation F μw (R k) - rename Sum.inr (R (k + 1)))) 0 ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R (k + 1) - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingUnboundedSOSSynthesisCert_iff {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {P : Fin m → MvPolynomial (Fin n) ℝ} {k : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingUnboundedSOSSynthesisCert F μw d hr hu hsbar h₀ U P k R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ k + 1, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧
      (∀ x, evalPolyController P x ∈ U) ∧
      (∀ i ≤ k + 1, IsSumSq (R i)) ∧
      (∀ i ≤ k + 1, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ k + 1, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 k, IsPutinarSOSLowerBound d hsbar
        (substControllerPoly P (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
        (α (i - 1) - α i - β i)) ∧
      IsPutinarSOSLowerBound d hsbar
        (substControllerPoly P
          (openLoopNextExpectation F μw (R k) - rename Sum.inr (R (k + 1)))) 0 ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R (k + 1) - C γ - sosDot L₀ h₀)) := by rfl

private theorem isTimeVaryingUnboundedCert_of_isTimeVaryingUnboundedSOSSynthesisCert {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {k : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingUnboundedSOSSynthesisCert F μw d hr hu hsbar h₀ U P k R α β γ) :
    IsTimeVaryingUnboundedCert (evalPolyDynamics F) μw (evalPolyController P)
      Xs X₀ Xr k (fun x i ↦ eval x (R i)) α β γ := by
  rcases hcert with ⟨hpar, _, hRsos, hRr, hRu, ⟨Ls0, hLs0, hs0⟩, hstep, hlast,
    ⟨L₀, hL₀, hinit⟩⟩
  rw [isTimeVaryingUnboundedCert_iff]
  refine ⟨fun i _ ↦ MvPolynomial.continuous_eval (R i), hpar,
    fun i hi x ↦ sos_eval_nonneg (hRsos i hi) x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi x hx; obtain ⟨Lr, hLr, hs⟩ := hRr i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLr hs x (hXr_sub hx)
  · intro i hi x hx; obtain ⟨Lu, hLu, hs⟩ := hRu i hi
    exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLu hs x (hXu_sub hx)
  · intro x hx; exact eval_le_of_neg_add_C_sub_sosDot_isSumSq hLs0 hs0 x (hXsbar_sub hx)
  · intro i hi x hx
    have hle := (hstep i hi).le_eval_of_mem (hXsbar_sub hx)
    rw [eval_substControllerPoly, map_sub, eval_openLoopNextExpectation F hmom (R (i - 1)),
      eval_rename] at hle
    have heq : (eval (Sum.elim (evalPolyController P x) x ∘ Sum.inr)) (R i) = eval x (R i) := rfl
    rw [heq] at hle; simp only [nextStateExpectation_apply]; linarith
  · intro x hx
    have hle := hlast.le_eval_of_mem (hXsbar_sub hx)
    rw [eval_substControllerPoly, map_sub, eval_openLoopNextExpectation F hmom (R k),
      eval_rename] at hle
    have heq :
        (eval (Sum.elim (evalPolyController P x) x ∘ Sum.inr)) (R (k + 1)) =
          eval x (R (k + 1)) := rfl
    rw [heq] at hle; simp only [nextStateExpectation_apply]; linarith
  · intro x hx; exact le_eval_of_sub_C_sub_sosDot_isSumSq hL₀ hinit x (hX₀_sub hx)

/-- Infinite-horizon time-varying joint SOS synthesis guarantees `SynthesizesReachAvoidController`
at `γ - (α k + ∑_{i=1}^k β i)` when `X₀ ⊆ Xs \ Xr` (Remark 5). -/
theorem synthesizesReachAvoidController_top_of_isTimeVaryingUnboundedSOSSynthesisCert_sdiff
    [IsProbabilityMeasure μw] {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {k : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_sdiff : X₀ ⊆ Xs \ Xr) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingUnboundedSOSSynthesisCert F μw d hr hu hsbar h₀ U P k R α β γ) :
    SynthesizesReachAvoidController (evalPolyDynamics F) μw U Xs X₀ Xr ⊤
      (γ - (α k + ∑ i ∈ Finset.Icc 1 k, β i)) (evalPolyController P) := by
  rw [synthesizesReachAvoidController_def]
  exact ⟨measurable_evalPolyController P, hcert.2.1,
    reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_sdiff
      (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_sdiff hX₀_ne
      (isTimeVaryingUnboundedCert_of_isTimeVaryingUnboundedSOSSynthesisCert F μw hmom hXr_sub
        hXu_sub hXsbar_sub hX₀_sub hcert)⟩

/-- Infinite-horizon time-varying joint SOS synthesis guarantees `SynthesizesReachAvoidController`
at `γ - (max (α k) (α (k + 1)) + ∑_{i=1}^k β i)` for arbitrary nonempty `X₀` (Remark 5). -/
theorem synthesizesReachAvoidController_top_of_isTimeVaryingUnboundedSOSSynthesisCert_max
    [IsProbabilityMeasure μw] {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : Fin m → MvPolynomial (Fin n) ℝ} {k : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingUnboundedSOSSynthesisCert F μw d hr hu hsbar h₀ U P k R α β γ) :
    SynthesizesReachAvoidController (evalPolyDynamics F) μw U Xs X₀ Xr ⊤
      (γ - (max (α k) (α (k + 1)) + ∑ i ∈ Finset.Icc 1 k, β i)) (evalPolyController P) := by
  rw [synthesizesReachAvoidController_def]
  exact ⟨measurable_evalPolyController P, hcert.2.1,
    reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_max
      (measurable_closedLoopStep_evalPoly F P) hXs hXr hXr_Xs hX₀_ne
      (isTimeVaryingUnboundedCert_of_isTimeVaryingUnboundedSOSSynthesisCert F μw hmom hXr_sub
        hXu_sub hXsbar_sub hX₀_sub hcert)⟩
end JointSOSSynthesis

/-! ### Counterexample to the literal `+ L₀ᵀ h₀` sign in Theorem 6, Corollary 7, and Theorem 10 -/

section LiteralSignCounterexample
variable {n m w lr lu ls l₀ : ℕ}
  (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
  (μw : Measure (Fin w → ℝ)) (P : Fin m → MvPolynomial (Fin n) ℝ)

/-- Literal constraints `(18a)–(18f)` of Theorem 6 with verbatim
`+ sosDot L₀ h₀` in Eq. `(18f)`. -/
@[nolint defsWithUnderscore]
def IsLiteralTimeVaryingSOSCert (hr : Fin lr → MvPolynomial (Fin n) ℝ)
    (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (H : ℕ) (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ i ≤ H, IsSumSq (R i)) ∧
  (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
      C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ + sosDot L₀ h₀))

theorem isLiteralTimeVaryingSOSCert_def : IsLiteralTimeVaryingSOSCert F μw P =
    fun (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
      H R α β γ ↦
    (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
    (∀ i ≤ H, IsSumSq (R i)) ∧
    (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
    (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
    (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
    (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
        C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ + sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isLiteralTimeVaryingSOSCert_iff
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {H : ℕ} {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ} :
    IsLiteralTimeVaryingSOSCert F μw P hr hu hsbar h₀ H R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, IsSumSq (R i)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, ∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R i + polyNextExpectation F P μw (R (i - 1)) -
          C (α (i - 1)) + C (α i) + C (β i) - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ + sosDot L₀ h₀)) := by rfl

/-- Literal constraints `(19a)–(19e)` of Corollary 7 with verbatim
`+ sosDot L₀ h₀` in Eq. `(19e)`. -/
@[nolint defsWithUnderscore]
def IsLiteralTimeInvariantSOSCert (hr : Fin lr → MvPolynomial (Fin n) ℝ)
    (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (R : MvPolynomial (Fin n) ℝ) (α β γ : ℝ) : Prop :=
  (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ IsSumSq R ∧
  (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
  (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
  (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls j)) ∧ IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ + sosDot L₀ h₀))

theorem isLiteralTimeInvariantSOSCert_def : IsLiteralTimeInvariantSOSCert F μw P =
    fun (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
      R α β γ ↦
    (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ IsSumSq R ∧
    (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
    (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
    (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧
        IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ + sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isLiteralTimeInvariantSOSCert_iff
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {R : MvPolynomial (Fin n) ℝ} {α β γ : ℝ} :
    IsLiteralTimeInvariantSOSCert F μw P hr hu hsbar h₀ R α β γ ↔
      (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ IsSumSq R ∧
      (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
      (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
      (∃ Ls : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧
          IsSumSq (-R + polyNextExpectation F P μw R + C β - sosDot Ls hsbar)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ + sosDot L₀ h₀)) := by rfl

/-- Literal constraints `(23a)–(23e)` and `(24a)–(24b)` of Theorem 10
with verbatim `+ sosDot L₀ h₀` and literal inner dual SOS program `IsLiteralDualSOSFeasible`. -/
@[nolint defsWithUnderscore]
def IsLiteralTimeInvariantSOSSynthesisCert (d : ℕ)
    (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (R : MvPolynomial (Fin n) ℝ) (α γ : ℝ) : Prop :=
  (0 ≤ α ∧ 0 ≤ γ) ∧ IsSumSq R ∧
  (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
  (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ + sosDot L₀ h₀)) ∧
  (∃ lam : ℝ, 0 ≤ lam ∧ IsLiteralDualSOSFeasible d (synthesisStepPoly F μw R) P lam)

theorem isLiteralTimeInvariantSOSSynthesisCert_def : IsLiteralTimeInvariantSOSSynthesisCert F μw P =
    fun d (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
      (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ) R α γ ↦
    (0 ≤ α ∧ 0 ≤ γ) ∧ IsSumSq R ∧
    (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
    (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
    (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ + sosDot L₀ h₀)) ∧
    (∃ lam : ℝ, 0 ≤ lam ∧ IsLiteralDualSOSFeasible d (synthesisStepPoly F μw R) P lam) := by rfl

@[simp, grind =] theorem isLiteralTimeInvariantSOSSynthesisCert_iff {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {R : MvPolynomial (Fin n) ℝ} {α γ : ℝ} :
    IsLiteralTimeInvariantSOSSynthesisCert F μw P d hr hu h₀ R α γ ↔
      (0 ≤ α ∧ 0 ≤ γ) ∧ IsSumSq R ∧
      (∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R + C (1 + α) - sosDot Lr hr)) ∧
      (∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R + C α - sosDot Lu hu)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R - C γ + sosDot L₀ h₀)) ∧
      (∃ lam : ℝ, 0 ≤ lam ∧ IsLiteralDualSOSFeasible d (synthesisStepPoly F μw R) P lam) := by rfl

private lemma isSumSq_C_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (C c : MvPolynomial (Fin n) ℝ) :=
  (isBoundedDegreeSOS_C 0 hc).isSumSq

private noncomputable def cexNoisePos : Measure (Fin 1 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 4 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 2 : ℝ))

private lemma isProbabilityMeasure_cexNoisePos : IsProbabilityMeasure cexNoisePos := by
  refine ⟨?_⟩
  rw [cexNoisePos, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul,
    Pi.smul_apply, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integrable_eval_monomial_cexNoisePos :
    ∀ β : Fin 1 →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) cexNoisePos := fun β ↦
  integrable_eval_monomial_add_smul (c₁ := (1 / 2 : ℝ≥0∞)) (c₂ := (1 / 2 : ℝ≥0∞))
    (by simp) (by simp)
    (integrable_eval_monomial_dirac _ β) (integrable_eval_monomial_dirac _ β)

/-- **Counterexample to the literal `+ L₀ᵀ h₀` sign in Theorem 6, Corollary 7, and Theorem 10**:
on the 1D stochastic linear system `x_{k+1} = (1/2) x_k + w_k` with two-atom noise
`w_k ~ (1/2) δ_{1/4} + (1/2) δ_{1/2}`, `P = 0`, `Xs = (0, 3)`, `Xr = [2, 5/2]`,
`X₀ = [1/2, 1]`, and `Xsᶜ = {x | x₀ (x₀ - 3) ≥ 0}`, the zero polynomial `R = 0` with
`α = β = 0` and `γ = 1` satisfies all literal SOS constraints of Theorem 6 (`∀ H`), Corollary 7,
and Theorem 10, yet `reachAvoidProb = 0 < 1 = γ - α`. -/
theorem counterexample_literal_sos_initial_sign :
    ∃ (F : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℝ) (μw : Measure (Fin 1 → ℝ))
      (_ : IsProbabilityMeasure μw) (P : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (Xs X₀ Xr : Set (Fin 1 → ℝ)) (hr : Fin 2 → MvPolynomial (Fin 1) ℝ)
      (hu : Fin 1 → MvPolynomial (Fin 1) ℝ) (hsbar : Fin 2 → MvPolynomial (Fin 1) ℝ)
      (h₀ : Fin 2 → MvPolynomial (Fin 1) ℝ) (R : MvPolynomial (Fin 1) ℝ) (γ : ℝ),
      (∀ β : Fin 1 →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw) ∧
      MeasurableSet Xs ∧ MeasurableSet Xr ∧ Xr ⊆ Xs ∧ X₀ ⊆ Xs \ Xr ∧ X₀.Nonempty ∧
      Xr = basicClosedSet (Set.range hr) ∧ Xsᶜ = basicClosedSet (Set.range hu) ∧
      Xs \ Xr ⊆ basicClosedSet (Set.range hsbar) ∧ X₀ = basicClosedSet (Set.range h₀) ∧
      (∀ H : ℕ, IsLiteralTimeVaryingSOSCert F μw P hr hu hsbar h₀ H (fun _ ↦ R) 0 0 γ) ∧
      IsLiteralTimeInvariantSOSCert F μw P hr hu hsbar h₀ R 0 0 γ ∧
      IsLiteralTimeInvariantSOSSynthesisCert F μw P 1 hr hu h₀ R 0 γ ∧
      (∀ H : ℕ, reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ (H : ℕ∞) =
        0) ∧
      reachAvoidProb (evalPolyDynamics F) μw (evalPolyController P) Xr Xsᶜ X₀ ⊤ = 0 ∧
      0 < γ := by
  let F : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℝ :=
    fun _ ↦ C (1 / 2 : ℝ) * X (Sum.inl 0) + X (Sum.inr (Sum.inr 0))
  let P : Fin 1 → MvPolynomial (Fin 1) ℝ := 0
  let Xs : Set (Fin 1 → ℝ) := {x | 0 < x 0 ∧ x 0 < 3}
  let hr : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C 2, C (5 / 2) - X 0]
  let hu : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0 * (X 0 - C 3)]
  let hsbar : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0, C 3 - X 0]
  let h₀ : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C (1 / 2), C 1 - X 0]
  let Xr : Set (Fin 1 → ℝ) := basicClosedSet (Set.range hr)
  let X₀ : Set (Fin 1 → ℝ) := basicClosedSet (Set.range h₀)
  have : IsProbabilityMeasure cexNoisePos := isProbabilityMeasure_cexNoisePos
  have hXs_meas : MeasurableSet Xs :=
    (isOpen_lt continuous_const (continuous_apply 0)).measurableSet.inter
      (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
  have hXr_meas : MeasurableSet Xr := measurableSet_basicClosedSet_range hr
  have hXr_mem : ∀ x, x ∈ Xr ↔ 2 ≤ x 0 ∧ x 0 ≤ 5 / 2 := fun x ↦ by
    simp only [Xr, mem_basicClosedSet_range_iff, Fin.forall_fin_two, hr, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, eval_X, eval_C, sub_nonneg]
  have hX₀_mem : ∀ x, x ∈ X₀ ↔ 1 / 2 ≤ x 0 ∧ x 0 ≤ 1 := fun x ↦ by
    simp only [X₀, mem_basicClosedSet_range_iff, Fin.forall_fin_two, h₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, eval_X, eval_C, sub_nonneg]
  have hXr_sub_Xs : Xr ⊆ Xs := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := (hXr_mem x).mp hx; exact ⟨by linarith, by linarith⟩
  have hX₀_sdiff : X₀ ⊆ Xs \ Xr := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := (hX₀_mem x).mp hx
    exact ⟨⟨by linarith, by linarith⟩, fun hxr ↦ by linarith [((hXr_mem x).mp hxr).1]⟩
  have hX₀_ne : X₀.Nonempty := ⟨fun _ ↦ 1 / 2, (hX₀_mem _).mpr ⟨le_rfl, by norm_num⟩⟩
  have hXu_eq : Xsᶜ = basicClosedSet (Set.range hu) := by
    ext x
    simp only [Set.mem_compl_iff, Xs, Set.mem_ofPred_eq, mem_basicClosedSet_range_iff,
      Fin.forall_fin_one, hu, Matrix.cons_val_zero, map_mul, map_sub, eval_X, eval_C, not_and_or,
      not_lt]
    constructor
    · rintro (h | h) <;> nlinarith
    · intro h; by_contra hc; push Not at hc; nlinarith
  have hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar) := fun x hx ↦ by
    simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_two, hsbar, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, eval_X, eval_C, sub_nonneg]
    exact ⟨hx.1.1.le, hx.1.2.le⟩
  have hL₀_cert : ∃ L₀ : Fin 2 → MvPolynomial (Fin 1) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq ((0 : MvPolynomial (Fin 1) ℝ) - C 1 + sosDot L₀ h₀) := by
    refine ⟨![C 2, C 2], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> exact isSumSq_C_of_nonneg (by norm_num)
    · have heq : (0 : MvPolynomial (Fin 1) ℝ) - C 1 + sosDot ![C 2, C 2] h₀ = 0 := by
        apply MvPolynomial.funext; intro x
        simp only [eval_sosDot, Fin.sum_univ_two, h₀, map_add, map_sub, eval_C, eval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [heq]; exact IsSumSq.zero
  have hzero_exp : polyNextExpectation F P cexNoisePos 0 = 0 := by
    apply MvPolynomial.funext; intro x
    rw [eval_polyNextExpectation F P integrable_eval_monomial_cexNoisePos 0 x]
    simp
  have hzero_syn : synthesisStepPoly F cexNoisePos 0 = 0 := by
    apply MvPolynomial.funext; intro q
    have hq : q = Sum.elim (fun k ↦ q (Sum.inl k)) (fun i ↦ q (Sum.inr i)) := by
      ext (k | i) <;> rfl
    rw [hq, eval_synthesisStepPoly F integrable_eval_monomial_cexNoisePos 0]
    simp
  have hval_zero : ∀ k : ℕ, ∀ x ∈ X₀,
      reachAvoidValue (evalPolyDynamics F) cexNoisePos (evalPolyController P) Xs Xr k x = 0 := by
    intro k; induction k with
    | zero =>
      intro x hx
      exact reachAvoidValue_zero_of_mem_safe_diff (measurable_closedLoopStep_evalPoly F P)
        (hX₀_sdiff hx)
    | succ k ih =>
      intro x hx
      rw [reachAvoidValue_succ_of_mem_safe_diff (measurable_closedLoopStep_evalPoly F P)
        hXs_meas hXr_meas k (hX₀_sdiff hx), nextStateExpectation_apply]
      have hint1 : Integrable (fun v ↦ reachAvoidValue (evalPolyDynamics F) cexNoisePos
          (evalPolyController P) Xs Xr k (evalPolyDynamics F x (evalPolyController P x) v))
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 4 : ℝ))) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      have hint2 : Integrable (fun v ↦ reachAvoidValue (evalPolyDynamics F) cexNoisePos
          (evalPolyController P) Xs Xr k (evalPolyDynamics F x (evalPolyController P x) v))
          ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 2 : ℝ))) :=
        (integrable_dirac (by simp)).smul_measure (by simp)
      change ∫ v, _ ∂((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 4 : ℝ)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 2 : ℝ))) = 0
      rw [integral_add_measure hint1 hint2, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]
      obtain ⟨hx1, hx2⟩ := (hX₀_mem x).mp hx
      have hmem1 : evalPolyDynamics F x (evalPolyController P x) (fun _ ↦ (1 / 4 : ℝ)) ∈ X₀ := by
        rw [hX₀_mem]; simp only [evalPolyDynamics_apply, F, map_add, map_mul, eval_C, eval_X,
          Sum.elim_inl, Sum.elim_inr]
        constructor <;> linarith
      have hmem2 : evalPolyDynamics F x (evalPolyController P x) (fun _ ↦ (1 / 2 : ℝ)) ∈ X₀ := by
        rw [hX₀_mem]; simp only [evalPolyDynamics_apply, F, map_add, map_mul, eval_C, eval_X,
          Sum.elim_inl, Sum.elim_inr]
        constructor <;> linarith
      rw [ih _ hmem1, ih _ hmem2]; simp
  have hprob_fin : ∀ H : ℕ,
      reachAvoidProb (evalPolyDynamics F) cexNoisePos (evalPolyController P) Xr Xsᶜ X₀ (H : ℕ∞) =
        0 := fun H ↦ by
    refine le_antisymm ?_ (reachAvoidProb_nonneg _ _ _ _ _ _ _)
    obtain ⟨x₀, hx₀⟩ := hX₀_ne
    have hle := reachAvoidProb_le_of_mem (f := evalPolyDynamics F) (μw := cexNoisePos)
      (π := evalPolyController P) (Xr := Xr) (Xu := Xsᶜ) hx₀ (H : ℕ∞)
    have hval0 := hval_zero H x₀ hx₀
    rw [reachAvoidValue_apply] at hval0
    linarith
  have hprob_top :
      reachAvoidProb (evalPolyDynamics F) cexNoisePos (evalPolyController P) Xr Xsᶜ X₀ ⊤ = 0 := by
    refine le_antisymm ?_ (reachAvoidProb_nonneg _ _ _ _ _ _ _)
    obtain ⟨x₀, hx₀⟩ := hX₀_ne
    have hle := reachAvoidProb_le_of_mem (f := evalPolyDynamics F) (μw := cexNoisePos)
      (π := evalPolyController P) (Xr := Xr) (Xu := Xsᶜ) hx₀ ⊤
    have htend := tendsto_reachAvoidValue_atTop (evalPolyDynamics F) cexNoisePos
      (evalPolyController P) Xs Xr x₀
    have h0 : Tendsto (fun k ↦ reachAvoidValue (evalPolyDynamics F) cexNoisePos
        (evalPolyController P) Xs Xr k x₀) atTop (𝓝 0) := by
      simp_rw [hval_zero _ x₀ hx₀]; exact tendsto_const_nhds
    linarith [tendsto_nhds_unique htend h0]
  refine ⟨F, cexNoisePos, isProbabilityMeasure_cexNoisePos, P, Xs, X₀, Xr, hr, hu, hsbar, h₀,
    0, 1, integrable_eval_monomial_cexNoisePos, hXs_meas, hXr_meas, hXr_sub_Xs, hX₀_sdiff, hX₀_ne,
    rfl, hXu_eq, hXsbar_sub, rfl, ?_, ?_, ?_, hprob_fin, hprob_top, by norm_num⟩
  · intro H
    refine ⟨⟨by norm_num, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ IsSumSq.zero,
      fun _ _ ↦ ⟨0, fun _ ↦ IsSumSq.zero, by simp⟩,
      fun _ _ ↦ ⟨0, fun _ ↦ IsSumSq.zero, by simp⟩,
      ⟨0, fun _ ↦ IsSumSq.zero, by simp⟩,
      fun _ _ ↦ ⟨0, fun _ ↦ IsSumSq.zero, by simp [hzero_exp]⟩, hL₀_cert⟩
  · refine ⟨⟨le_rfl, le_rfl, by norm_num⟩, IsSumSq.zero,
      ⟨0, fun _ ↦ IsSumSq.zero, by simp⟩,
      ⟨0, fun _ ↦ IsSumSq.zero, by simp⟩,
      ⟨0, fun _ ↦ IsSumSq.zero, by simp [hzero_exp]⟩, hL₀_cert⟩
  · refine ⟨⟨le_rfl, by norm_num⟩, IsSumSq.zero,
      ⟨0, fun _ ↦ IsSumSq.zero, by simp⟩,
      ⟨0, fun _ ↦ IsSumSq.zero, by simp⟩, hL₀_cert,
      0, le_rfl, ?_⟩
    rw [isLiteralDualSOSFeasible_iff, hzero_syn, substControllerPoly_apply, map_zero]
    exact ⟨0, isBoundedDegreeSOS_zero 1, by simp⟩
end LiteralSignCounterexample

/-! ### Joint SOS synthesis for time-varying polynomial feedback controllers -/

section TimeVaryingPolicySOSSynthesis
variable {n m w lx lr lu ls l₀ : ℕ}
  (F : Fin n → MvPolynomial (Fin n ⊕ Fin m ⊕ Fin w) ℝ)
  (μw : Measure (Fin w → ℝ))

private lemma isPutinarSOSLowerBound_of_le {d : ℕ}
    {h : Fin ls → MvPolynomial (Fin n) ℝ} {q : MvPolynomial (Fin n) ℝ} {σ₁ σ₂ : ℝ}
    (hput : IsPutinarSOSLowerBound d h q σ₂) (hle : σ₁ ≤ σ₂) :
    IsPutinarSOSLowerBound d h q σ₁ := by
  obtain ⟨s₀, s, hs₀, hs, heq⟩ := isPutinarSOSLowerBound_iff.mp hput
  refine isPutinarSOSLowerBound_iff.mpr
    ⟨s₀ + C (σ₂ - σ₁), s, hs₀.add (isBoundedDegreeSOS_C d (sub_nonneg.mpr hle)), hs, ?_⟩
  have hsub : q - C σ₁ = (q - C σ₂) + C (σ₂ - σ₁) := by rw [map_sub]; ring
  rw [hsub, heq]; ring

/-- Domain-restricted finite-horizon joint SOS controller and certificate synthesis predicate at
Putinar order `d` for a time-varying polynomial feedback controller `P` on
`basicClosedSet (Set.range hX)`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingPolicySOSSynthesisCertOn (d : ℕ)
    (hX : Fin lx → MvPolynomial (Fin n) ℝ) (hr : Fin lr → MvPolynomial (Fin n) ℝ)
    (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
    (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ) (U : Set (Fin m → ℝ))
    (P : ℕ → Fin m → MvPolynomial (Fin n) ℝ) (H : ℕ)
    (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ t x, evalPolyController (P t) x ∈ U) ∧
  (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
  (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
    (substControllerPoly (P (H - i))
      (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
    (α (i - 1) - α i - β i)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀))

theorem isTimeVaryingPolicySOSSynthesisCertOn_def :
    IsTimeVaryingPolicySOSSynthesisCertOn F μw =
      fun d (hX : Fin lx → MvPolynomial (Fin n) ℝ) (hr : Fin lr → MvPolynomial (Fin n) ℝ)
        (hu : Fin lu → MvPolynomial (Fin n) ℝ) (hsbar : Fin ls → MvPolynomial (Fin n) ℝ)
        (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ) U P H R α β γ ↦
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ t x, evalPolyController (P t) x ∈ U) ∧
      (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
        (substControllerPoly (P (H - i))
          (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
        (α (i - 1) - α i - β i)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingPolicySOSSynthesisCertOn_iff {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {P : ℕ → Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingPolicySOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P H R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ t x, evalPolyController (P t) x ∈ U) ∧
      (∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
        (substControllerPoly (P (H - i))
          (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
        (α (i - 1) - α i - β i)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

/-- Global finite-horizon joint SOS controller and certificate synthesis predicate at Putinar
order `d` for a time-varying polynomial feedback controller `P`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingPolicySOSSynthesisCert (d : ℕ)
    (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
    (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
    (U : Set (Fin m → ℝ)) (P : ℕ → Fin m → MvPolynomial (Fin n) ℝ) (H : ℕ)
    (R : ℕ → MvPolynomial (Fin n) ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ t x, evalPolyController (P t) x ∈ U) ∧
  (∀ i ≤ H, IsSumSq (R i)) ∧
  (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
  (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
  (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
  (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
    (substControllerPoly (P (H - i))
      (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
    (α (i - 1) - α i - β i)) ∧
  (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
    (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀))

theorem isTimeVaryingPolicySOSSynthesisCert_def :
    IsTimeVaryingPolicySOSSynthesisCert F μw =
      fun d (hr : Fin lr → MvPolynomial (Fin n) ℝ) (hu : Fin lu → MvPolynomial (Fin n) ℝ)
        (hsbar : Fin ls → MvPolynomial (Fin n) ℝ) (h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ)
        U P H R α β γ ↦
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ t x, evalPolyController (P t) x ∈ U) ∧
      (∀ i ≤ H, IsSumSq (R i)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
        (substControllerPoly (P (H - i))
          (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
        (α (i - 1) - α i - β i)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

@[simp, grind =] theorem isTimeVaryingPolicySOSSynthesisCert_iff {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {P : ℕ → Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ} :
    IsTimeVaryingPolicySOSSynthesisCert F μw d hr hu hsbar h₀ U P H R α β γ ↔
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ t x, evalPolyController (P t) x ∈ U) ∧
      (∀ i ≤ H, IsSumSq (R i)) ∧
      (∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr)) ∧
      (∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu)) ∧
      (∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar)) ∧
      (∀ i ∈ Finset.Icc 1 H, IsPutinarSOSLowerBound d hsbar
        (substControllerPoly (P (H - i))
          (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))
        (α (i - 1) - α i - β i)) ∧
      (∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
        (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀)) := by rfl

private lemma eval_step_le_of_isPutinarSOSLowerBound {d : ℕ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {P : Fin m → MvPolynomial (Fin n) ℝ}
    {Rprev Rcur : MvPolynomial (Fin n) ℝ} {c : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hstep : IsPutinarSOSLowerBound d hsbar
      (substControllerPoly P (openLoopNextExpectation F μw Rprev - rename Sum.inr Rcur)) c)
    {x : Fin n → ℝ} (hx : x ∈ basicClosedSet (Set.range hsbar)) :
    eval x Rcur + c ≤
      nextStateExpectation (evalPolyDynamics F) μw (evalPolyController P)
        (fun x' ↦ eval x' Rprev) x := by
  have hle := hstep.le_eval_of_mem hx
  rw [eval_substControllerPoly, map_sub, eval_openLoopNextExpectation F hmom Rprev,
    eval_rename] at hle
  have heq : (eval (Sum.elim (evalPolyController P x) x ∘ Sum.inr)) Rcur = eval x Rcur := rfl
  rw [heq] at hle; simp only [nextStateExpectation_apply]; linarith

/-- Domain-restricted time-varying policy joint SOS synthesis certificate induces
`IsTimeVaryingPolicyReachAvoidCertOn`. -/
theorem isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSSynthesisCertOn {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {Xs X₀ Xr : Set (Fin n → ℝ)} {P : ℕ → Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingPolicySOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P H R α β γ) :
    IsTimeVaryingPolicyReachAvoidCertOn (evalPolyDynamics F) μw
      (fun t ↦ evalPolyController (P t)) (basicClosedSet (Set.range hX)) Xs X₀ Xr H
      (fun x i ↦ eval x (R i)) α β γ := by
  rcases hcert with ⟨hpar, _, hRX, hRr, hRu, ⟨Ls0, hLs0, hs0⟩, hstep, ⟨L₀, hL₀, hinit⟩⟩
  refine isTimeVaryingPolicyReachAvoidCertOn_iff.mpr
    ⟨fun i _ ↦ MvPolynomial.continuous_eval (R i), hpar,
      fun i hi x hx ↦ Exists.elim (hRX i hi) fun _ h ↦
        eval_nonneg_of_sub_sosDot_isSumSq h.1 h.2 x hx,
      fun i hi x hx ↦ Exists.elim (hRr i hi) fun _ h ↦
        eval_le_of_neg_add_C_sub_sosDot_isSumSq h.1 h.2 x (hXr_sub hx),
      fun i hi x hx ↦ Exists.elim (hRu i hi) fun _ h ↦
        eval_le_of_neg_add_C_sub_sosDot_isSumSq h.1 h.2 x (hXu_sub hx),
      fun x hx ↦ eval_le_of_neg_add_C_sub_sosDot_isSumSq hLs0 hs0 x (hXsbar_sub hx),
      fun i hi x hx ↦ by
        linarith [eval_step_le_of_isPutinarSOSLowerBound F μw hmom (hstep i hi) (hXsbar_sub hx)],
      fun x hx ↦ le_eval_of_sub_C_sub_sosDot_isSumSq hL₀ hinit x (hX₀_sub hx)⟩

/-- Domain-restricted finite-horizon time-varying policy joint SOS synthesis guarantees
`SynthesizesTimeVaryingReachAvoidController` at threshold `γ - (α H + ∑_{i=1}^H β i)`. -/
theorem synthesizesTimeVaryingReachAvoidController_of_isTimeVaryingPolicySOSSynthesisCertOn
    [IsProbabilityMeasure μw] {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {Xs X₀ Xr : Set (Fin n → ℝ)} {P : ℕ → Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs)
    (hX₀_X : X₀ ⊆ basicClosedSet (Set.range hX)) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : basicClosedSet (Set.range hX) \ Xs ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hinv : ∀ t, ∀ x ∈ Xs \ Xr, ∀ᵐ v ∂μw,
      evalPolyDynamics F x (evalPolyController (P t) x) v ∈ basicClosedSet (Set.range hX))
    (hcert : IsTimeVaryingPolicySOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P H R α β γ) :
    SynthesizesTimeVaryingReachAvoidController (evalPolyDynamics F) μw U Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) (fun t ↦ evalPolyController (P t)) := by
  rw [synthesizesTimeVaryingReachAvoidController_def]
  exact ⟨fun t ↦ measurable_evalPolyController (P t), hcert.2.1,
    reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCertOn
      (fun t ↦ measurable_closedLoopStep_evalPoly F (P t)) hXs hXr hXr_Xs hX₀_X hX₀_ne hinv
      (isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSSynthesisCertOn F μw hmom
        hXr_sub hXu_sub hXsbar_sub hX₀_sub hcert)⟩

/-- Global time-varying policy joint SOS synthesis certificate induces
`IsTimeVaryingPolicyReachAvoidCert`. -/
theorem isTimeVaryingPolicyReachAvoidCert_of_isTimeVaryingPolicySOSSynthesisCert {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : ℕ → Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingPolicySOSSynthesisCert F μw d hr hu hsbar h₀ U P H R α β γ) :
    IsTimeVaryingPolicyReachAvoidCert (evalPolyDynamics F) μw
      (fun t ↦ evalPolyController (P t)) Xs X₀ Xr H (fun x i ↦ eval x (R i)) α β γ := by
  have huniv : basicClosedSet (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) ℝ)) =
      Set.univ := by ext x; simp
  rw [isTimeVaryingPolicyReachAvoidCert_iff_on_univ, ← huniv]
  refine isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSSynthesisCertOn F μw
    (d := d) (U := U) hmom hXr_sub
    (by simpa [huniv, ← Set.compl_eq_univ_sdiff] using hXu_sub) hXsbar_sub hX₀_sub ?_
  rcases hcert with ⟨hpar, hU, hRsos, hRr, hRu, hLs0, hstep, hinit⟩
  exact ⟨hpar, hU, fun i hi ↦ ⟨Fin.elim0, fun j ↦ j.elim0,
    by simpa [sosDot_elim0_syn] using hRsos i hi⟩, hRr, hRu, hLs0, hstep, hinit⟩

/-- Global finite-horizon time-varying policy joint SOS synthesis guarantees
`SynthesizesTimeVaryingReachAvoidController` at threshold `γ - (α H + ∑_{i=1}^H β i)`. -/
theorem synthesizesTimeVaryingReachAvoidController_of_isTimeVaryingPolicySOSSynthesisCert
    [IsProbabilityMeasure μw] {d : ℕ}
    {hr : Fin lr → MvPolynomial (Fin n) ℝ} {hu : Fin lu → MvPolynomial (Fin n) ℝ}
    {hsbar : Fin ls → MvPolynomial (Fin n) ℝ} {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ}
    {U : Set (Fin m → ℝ)} {Xs X₀ Xr : Set (Fin n → ℝ)}
    {P : ℕ → Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hmom : ∀ β : Fin w →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) μw)
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_Xs : Xr ⊆ Xs) (hX₀_ne : X₀.Nonempty)
    (hXr_sub : Xr ⊆ basicClosedSet (Set.range hr))
    (hXu_sub : Xsᶜ ⊆ basicClosedSet (Set.range hu))
    (hXsbar_sub : Xs \ Xr ⊆ basicClosedSet (Set.range hsbar))
    (hX₀_sub : X₀ ⊆ basicClosedSet (Set.range h₀))
    (hcert : IsTimeVaryingPolicySOSSynthesisCert F μw d hr hu hsbar h₀ U P H R α β γ) :
    SynthesizesTimeVaryingReachAvoidController (evalPolyDynamics F) μw U Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) (fun t ↦ evalPolyController (P t)) := by
  rw [synthesizesTimeVaryingReachAvoidController_def]
  exact ⟨fun t ↦ measurable_evalPolyController (P t), hcert.2.1,
    reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCert
      (fun t ↦ measurable_closedLoopStep_evalPoly F (P t)) hXs hXr hXr_Xs hX₀_ne
      (isTimeVaryingPolicyReachAvoidCert_of_isTimeVaryingPolicySOSSynthesisCert F μw hmom
        hXr_sub hXu_sub hXsbar_sub hX₀_sub hcert)⟩

/-- Slater duality bridge for domain-restricted time-varying policy joint SOS synthesis: under
strict moment feasibility on `hsbar`, primal moment relaxation lower bounds at every backward step
`i ∈ Finset.Icc 1 H` yield `IsTimeVaryingPolicySOSSynthesisCertOn`. -/
theorem isTimeVaryingPolicySOSSynthesisCertOn_of_momentMinVal_ge_of_slater {d : ℕ}
    {hX : Fin lx → MvPolynomial (Fin n) ℝ} {hr : Fin lr → MvPolynomial (Fin n) ℝ}
    {hu : Fin lu → MvPolynomial (Fin n) ℝ} {hsbar : Fin ls → MvPolynomial (Fin n) ℝ}
    {h₀ : Fin l₀ → MvPolynomial (Fin n) ℝ} {U : Set (Fin m → ℝ)}
    {P : ℕ → Fin m → MvPolynomial (Fin n) ℝ} {H : ℕ}
    {R : ℕ → MvPolynomial (Fin n) ℝ} {α β : ℕ → ℝ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hα : ∀ i ≤ H, 0 ≤ α i) (hβ : ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i)
    (hU : ∀ t x, evalPolyController (P t) x ∈ U)
    (hRX : ∀ i ≤ H, ∃ LX : Fin lx → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (LX j)) ∧ IsSumSq (R i - sosDot LX hX))
    (hRr : ∀ i ≤ H, ∃ Lr : Fin lr → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-R i + C (1 + α i) - sosDot Lr hr))
    (hRu : ∀ i ≤ H, ∃ Lu : Fin lu → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-R i + C (α i) - sosDot Lu hu))
    (hRs0 : ∃ Ls0 : Fin ls → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-R 0 + C (α 0) - sosDot Ls0 hsbar))
    (hinit : ∃ L₀ : Fin l₀ → MvPolynomial (Fin n) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (R H - C γ - sosDot L₀ h₀))
    (hdeg : ∀ i ∈ Finset.Icc 1 H, (substControllerPoly (P (H - i))
      (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i))).totalDegree ≤ 2 * d)
    (hd : ∀ j : Fin ls, polyHalfDegree (hsbar j) ≤ d)
    {y₀ : BoundedDegreeIndex (Fin n) (2 * d) → ℝ}
    (hy₀ : IsStrictlyMomentRelaxFeasible d hsbar y₀)
    (hval : ∀ i ∈ Finset.Icc 1 H, ((α (i - 1) - α i - β i : ℝ) : EReal) ≤
      momentMinVal d hsbar (substControllerPoly (P (H - i))
        (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i)))) :
    IsTimeVaryingPolicySOSSynthesisCertOn F μw d hX hr hu hsbar h₀ U P H R α β γ := by
  refine ⟨⟨hγ, hα, hβ⟩, hU, hRX, hRr, hRu, hRs0, fun i hi ↦ ?_, hinit⟩
  have hfin : ⊥ < momentMinVal d hsbar (substControllerPoly (P (H - i))
      (openLoopNextExpectation F μw (R (i - 1)) - rename Sum.inr (R i))) :=
    lt_of_lt_of_le (EReal.bot_lt_coe _) (hval i hi)
  obtain ⟨σ, hput, hσeq, _⟩ :=
    exists_isPutinarSOSLowerBound_synthesis_of_slater (hdeg i hi) hd hy₀ hfin
  exact isPutinarSOSLowerBound_of_le hput (EReal.coe_le_coe_iff.mp (hσeq.symm ▸ hval i hi))
end TimeVaryingPolicySOSSynthesis

end Papers.arxiv_2603_25816
end
