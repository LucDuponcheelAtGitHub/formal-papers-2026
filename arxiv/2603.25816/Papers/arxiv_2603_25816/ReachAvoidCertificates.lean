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
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Time-Varying and Time-Invariant Stochastic Reach-Avoid Certificates

Formalizes Section 4 ("Reach-Avoid Certificates") of Mazouz, Laurenti, and Lahijanian
(`arXiv:2603.25816v1`): bounded- and unbounded-horizon time-varying certificates, finite- and
infinite-horizon time-invariant certificates, supermartingale equivalence, and polynomial
vanishing on unsafe sets with nonempty interior under standard Lean axioms.

## Main declarations
* Time-varying (stationary & time-varying policies): `IsTimeVaryingReachAvoidCertOn`,
  `IsTimeVaryingReachAvoidCert`, `reachAvoidValue_ge_of_isTimeVaryingReachAvoidCertOn`,
  `IsTimeVaryingUnboundedCert`, `reachAvoidProb_ge_of_isTimeVaryingReachAvoidCert`,
  `counterexample_corollary_unbounded_tv`,
  `reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_max`,
  `IsTimeVaryingPolicyReachAvoidCertOn`, `IsTimeVaryingPolicyReachAvoidCert`,
  `reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCertOn`,
  `reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCert`.
* Time-invariant & remarks: `IsTimeInvariantReachAvoidCertOn`, `IsTimeInvariantReachAvoidCert`,
  `counterexample_corollary_time_invariant`, `tendsto_staySafeDiffProb_atTop_zero_iff`,
  `reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCert_of_tendsto`,
  `isTimeInvariantReachAvoidCert_of_supermartingale`, `verifiesReachAvoid_top_of_supermartingale`,
  `supermartingale_of_isTimeInvariantReachAvoidCert`,
  `mvPolynomial_eq_zero_of_nonneg_of_le_zero_of_interior_nonempty`.

## Source correspondence
* `arXiv:2603.25816v1`, Theorem 3 and Corollary 4 (`TAC/sections/4_reach.tex:20-134`,
  `TAC/sections/2_problem.tex:12`):
  `IsTimeVaryingReachAvoidCert`, `reachAvoidProb_ge_of_isTimeVaryingReachAvoidCert`,
  `IsTimeVaryingPolicyReachAvoidCert`, `reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCert`,
  `IsTimeVaryingUnboundedCert`, `counterexample_corollary_unbounded_tv`,
  `reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_sdiff`.
* `arXiv:2603.25816v1`, Corollary 5, Remark 2, and Remark 3 (`TAC/sections/4_reach.tex:162-296`):
  `IsTimeInvariantReachAvoidCert`, `counterexample_corollary_time_invariant`,
  `isTimeInvariantReachAvoidCert_of_supermartingale`,
  `mvPolynomial_eq_zero_of_nonneg_of_le_zero_of_interior_nonempty`.

## Formalization notes
1. `TAC/sections/4_reach.tex:112-134` (Corollary 4, `arXiv:2603.25816v1`): Eq. (11f) constrains
   `R(x, k + 1)` only on `Xs \ Xr`; when `X₀ ⊆ Xs` meets `Xr`, `γ - (α_k + ∑_{i=1}^k β_i)` can
   fail (`counterexample_corollary_unbounded_tv`); repaired on `Xs \ Xr` or via `max α_k α_{k+1}`.
2. `TAC/sections/4_reach.tex:162-255` (Corollary 5, `arXiv:2603.25816v1`): omitting `R ≤ α` on
   `Xs \ Xr` at step `0` allows `R = 1` on a safe trap in `Xs \ Xr`, refuting `γ - α - H β` and
   `γ - α` (`counterexample_corollary_time_invariant`).
-/
public section
namespace Papers.arxiv_2603_25816
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-! ### Certificate predicates and basic API -/
section CertDefs
variable {n m w : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ)) (π : (Fin n → ℝ) → (Fin m → ℝ))

/-- Domain-restricted time-varying bounded-horizon reach-avoid certificate on `X`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingReachAvoidCertOn (X Xs X₀ Xr : Set (Fin n → ℝ)) (H : ℕ)
    (R : (Fin n → ℝ) → ℕ → ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (∀ i ≤ H, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧
    ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧ (∀ i ≤ H, ∀ x ∈ X, 0 ≤ R x i) ∧
  (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ H, ∀ x ∈ X \ Xs, R x i ≤ α i) ∧
  (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr,
    R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
  ∀ x ∈ X₀, γ ≤ R x H
theorem isTimeVaryingReachAvoidCertOn_def : IsTimeVaryingReachAvoidCertOn f μw π =
    fun X Xs X₀ Xr H R α β γ ↦ (∀ i ≤ H, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧
      (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧ (∀ i ≤ H, ∀ x ∈ X, 0 ≤ R x i) ∧
      (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ H, ∀ x ∈ X \ Xs, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr,
        R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      ∀ x ∈ X₀, γ ≤ R x H := by rfl
/-- Global time-varying bounded-horizon reach-avoid certificate on `Fin n → ℝ`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingReachAvoidCert (Xs X₀ Xr : Set (Fin n → ℝ)) (H : ℕ)
    (R : (Fin n → ℝ) → ℕ → ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (∀ i ≤ H, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧
    ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧ (∀ i ≤ H, ∀ x, 0 ≤ R x i) ∧
  (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ H, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
  (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr,
    R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
  ∀ x ∈ X₀, γ ≤ R x H
theorem isTimeVaryingReachAvoidCert_def : IsTimeVaryingReachAvoidCert f μw π =
    fun Xs X₀ Xr H R α β γ ↦ (∀ i ≤ H, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧
      (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧ (∀ i ≤ H, ∀ x, 0 ≤ R x i) ∧
      (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ H, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr,
        R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      ∀ x ∈ X₀, γ ≤ R x H := by rfl
/-- Global time-varying unbounded-horizon reach-avoid certificate stabilizing at step `k + 1`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingUnboundedCert (Xs X₀ Xr : Set (Fin n → ℝ)) (k : ℕ)
    (R : (Fin n → ℝ) → ℕ → ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (∀ i ≤ k + 1, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧ (∀ i ≤ k + 1, 0 ≤ α i) ∧
    ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧ (∀ i ≤ k + 1, ∀ x, 0 ≤ R x i) ∧
  (∀ i ≤ k + 1, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ k + 1, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
  (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 k, ∀ x ∈ Xs \ Xr,
    R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
  (∀ x ∈ Xs \ Xr, R x (k + 1) ≤ nextStateExpectation f μw π (fun x' ↦ R x' k) x) ∧
  ∀ x ∈ X₀, γ ≤ R x (k + 1)
theorem isTimeVaryingUnboundedCert_def : IsTimeVaryingUnboundedCert f μw π =
    fun Xs X₀ Xr k R α β γ ↦ (∀ i ≤ k + 1, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧
      (∀ i ≤ k + 1, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧ (∀ i ≤ k + 1, ∀ x, 0 ≤ R x i) ∧
      (∀ i ≤ k + 1, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ k + 1, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 k, ∀ x ∈ Xs \ Xr,
        R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      (∀ x ∈ Xs \ Xr, R x (k + 1) ≤ nextStateExpectation f μw π (fun x' ↦ R x' k) x) ∧
      ∀ x ∈ X₀, γ ≤ R x (k + 1) := by rfl
/-- Domain-restricted time-invariant reach-avoid certificate on `X`, with unsafe set `X \ Xs`. -/
@[nolint defsWithUnderscore]
def IsTimeInvariantReachAvoidCertOn (X Xs X₀ Xr : Set (Fin n → ℝ))
    (R : (Fin n → ℝ) → ℝ) (α β γ : ℝ) : Prop :=
  Continuous R ∧ (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ (∀ x ∈ X, 0 ≤ R x) ∧ (∀ x ∈ Xr, R x ≤ 1 + α) ∧
  (∀ x ∈ X \ Xs, R x ≤ α) ∧ (∀ x ∈ Xs \ Xr, R x ≤ nextStateExpectation f μw π R x + β) ∧
  ∀ x ∈ X₀, γ ≤ R x
theorem isTimeInvariantReachAvoidCertOn_def : IsTimeInvariantReachAvoidCertOn f μw π =
    fun X Xs X₀ Xr R α β γ ↦ Continuous R ∧ (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ (∀ x ∈ X, 0 ≤ R x) ∧
      (∀ x ∈ Xr, R x ≤ 1 + α) ∧ (∀ x ∈ X \ Xs, R x ≤ α) ∧
      (∀ x ∈ Xs \ Xr, R x ≤ nextStateExpectation f μw π R x + β) ∧ ∀ x ∈ X₀, γ ≤ R x := by rfl
/-- Global time-invariant reach-avoid certificate on `Fin n → ℝ`, with unsafe set `Xsᶜ`. -/
@[nolint defsWithUnderscore]
def IsTimeInvariantReachAvoidCert (Xs X₀ Xr : Set (Fin n → ℝ))
    (R : (Fin n → ℝ) → ℝ) (α β γ : ℝ) : Prop :=
  Continuous R ∧ (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ (∀ x, 0 ≤ R x) ∧ (∀ x ∈ Xr, R x ≤ 1 + α) ∧
  (∀ x ∈ Xsᶜ, R x ≤ α) ∧ (∀ x ∈ Xs \ Xr, R x ≤ nextStateExpectation f μw π R x + β) ∧
  ∀ x ∈ X₀, γ ≤ R x
theorem isTimeInvariantReachAvoidCert_def : IsTimeInvariantReachAvoidCert f μw π =
    fun Xs X₀ Xr R α β γ ↦ Continuous R ∧ (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ (∀ x, 0 ≤ R x) ∧
      (∀ x ∈ Xr, R x ≤ 1 + α) ∧ (∀ x ∈ Xsᶜ, R x ≤ α) ∧
      (∀ x ∈ Xs \ Xr, R x ≤ nextStateExpectation f μw π R x + β) ∧ ∀ x ∈ X₀, γ ≤ R x := by rfl
end CertDefs

/-! ### Bounded- and unbounded-horizon time-varying certificate theorems -/

section TimeVaryingAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} {π : (Fin n → ℝ) → (Fin m → ℝ)}
  {X Xs X₀ Xr : Set (Fin n → ℝ)} {H k : ℕ} {R : (Fin n → ℝ) → ℕ → ℝ} {α β : ℕ → ℝ} {γ : ℝ}

@[simp, grind =] theorem isTimeVaryingReachAvoidCertOn_iff :
    IsTimeVaryingReachAvoidCertOn f μw π X Xs X₀ Xr H R α β γ ↔
      (∀ i ≤ H, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧
        ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧ (∀ i ≤ H, ∀ x ∈ X, 0 ≤ R x i) ∧
      (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ H, ∀ x ∈ X \ Xs, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr,
        R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      ∀ x ∈ X₀, γ ≤ R x H := by rfl
@[simp, grind =] theorem isTimeVaryingReachAvoidCert_iff :
    IsTimeVaryingReachAvoidCert f μw π Xs X₀ Xr H R α β γ ↔
      (∀ i ≤ H, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧
        ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧ (∀ i ≤ H, ∀ x, 0 ≤ R x i) ∧
      (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ H, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr,
        R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      ∀ x ∈ X₀, γ ≤ R x H := by rfl
/-- Equivalence between `IsTimeVaryingReachAvoidCert` and `IsTimeVaryingReachAvoidCertOn` on
`Set.univ`. -/
theorem isTimeVaryingReachAvoidCert_iff_on_univ :
    IsTimeVaryingReachAvoidCert f μw π Xs X₀ Xr H R α β γ ↔
      IsTimeVaryingReachAvoidCertOn f μw π Set.univ Xs X₀ Xr H R α β γ := by
  simp [IsTimeVaryingReachAvoidCert, IsTimeVaryingReachAvoidCertOn, ← Set.compl_eq_univ_sdiff]
@[simp, grind =] theorem isTimeVaryingUnboundedCert_iff :
    IsTimeVaryingUnboundedCert f μw π Xs X₀ Xr k R α β γ ↔
      (∀ i ≤ k + 1, Continuous fun x ↦ R x i) ∧ (0 ≤ γ ∧ (∀ i ≤ k + 1, 0 ≤ α i) ∧
        ∀ i ∈ Finset.Icc 1 k, 0 ≤ β i) ∧ (∀ i ≤ k + 1, ∀ x, 0 ≤ R x i) ∧
      (∀ i ≤ k + 1, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧ (∀ i ≤ k + 1, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧ (∀ i ∈ Finset.Icc 1 k, ∀ x ∈ Xs \ Xr,
        R x i ≤ nextStateExpectation f μw π (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      (∀ x ∈ Xs \ Xr, R x (k + 1) ≤ nextStateExpectation f μw π (fun x' ↦ R x' k) x) ∧
      ∀ x ∈ X₀, γ ≤ R x (k + 1) := by rfl

private theorem integrable_of_continuous_ae_mem [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {C : ℝ}
    (h0 : ∀ y ∈ X, 0 ≤ g y) (hC : ∀ y ∈ X, g y ≤ C) (x : Fin n → ℝ)
    (hinv : ∀ᵐ w ∂μw, f x (π x) w ∈ X) : Integrable (fun w ↦ g (f x (π x) w)) μw := by
  have hs : (fun w ↦ g (f x (π x) w)) = fun w ↦ g (closedLoopStep f π (x, w)) := by funext; simp
  refine Integrable.of_bound (by
    rw [hs]; exact (hg.measurable.comp (hfπ.comp measurable_prodMk_left)).aestronglyMeasurable)
    C ?_
  filter_upwards [hinv] with w hw; rw [Real.norm_of_nonneg (h0 _ hw)]; exact hC _ hw
private theorem nextStateExpectation_mono_ae {g₁ g₂ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg₁ : Integrable (fun w ↦ g₁ (f x (π x) w)) μw)
    (hg₂ : Integrable (fun w ↦ g₂ (f x (π x) w)) μw)
    (hinv : ∀ᵐ w ∂μw, f x (π x) w ∈ X) (hle : ∀ y ∈ X, g₁ y ≤ g₂ y) :
    nextStateExpectation f μw π g₁ x ≤ nextStateExpectation f μw π g₂ x := by
  rw [nextStateExpectation_apply, nextStateExpectation_apply]
  refine integral_mono_ae hg₁ hg₂ ?_; filter_upwards [hinv] with w hw using hle _ hw

/-- Simultaneous upper-bound and dynamic programming lower-bound induction on `X` for
`IsTimeVaryingReachAvoidCertOn`, with automatic step integrability. -/
theorem reachAvoidValue_ge_of_isTimeVaryingReachAvoidCertOn [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π x) w ∈ X)
    (hcert : IsTimeVaryingReachAvoidCertOn f μw π X Xs X₀ Xr H R α β γ) :
    ∀ k ≤ H, ∀ x ∈ X, (0 ≤ R x k ∧ R x k ≤ 1 + α k + ∑ i ∈ Finset.Icc 1 k, β i) ∧
      R x k - α k - ∑ i ∈ Finset.Icc 1 k, β i ≤ reachAvoidValue f μw π Xs Xr k x := by
  rcases hcert with ⟨hcont, ⟨_, _, hβ⟩, hR0, hRr, hRu, hRinit, hRstep, _⟩
  have hsum0 : ∀ m ≤ H, 0 ≤ ∑ i ∈ Finset.Icc 1 m, β i := fun m hm ↦ Finset.sum_nonneg fun i hi ↦
    hβ i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hm⟩)
  have hbdry : ∀ m ≤ H, ∀ x ∈ X, x ∈ Xr ∨ x ∈ Xsᶜ →
      (0 ≤ R x m ∧ R x m ≤ 1 + α m + ∑ i ∈ Finset.Icc 1 m, β i) ∧
      R x m - α m - ∑ i ∈ Finset.Icc 1 m, β i ≤ reachAvoidValue f μw π Xs Xr m x := by
    intro m hm x hxX hcases; have hBm := hsum0 m hm; rcases hcases with hxr | hxu
    · rw [reachAvoidValue_of_mem_reach hfπ m hxr]
      exact ⟨⟨hR0 m hm x hxX, by linarith [hRr m hm x hxr]⟩, by linarith [hRr m hm x hxr]⟩
    · rw [reachAvoidValue_of_mem_unsafe hfπ hXr_sub m hxu]
      exact ⟨⟨hR0 m hm x hxX, by linarith [hRu m hm x ⟨hxX, hxu⟩]⟩,
        by linarith [hRu m hm x ⟨hxX, hxu⟩]⟩
  intro m hm; induction m with
  | zero =>
    intro x hxX; rcases mem_reach_or_mem_compl_or_mem_sdiff Xs Xr x with hxr | hxu | hxsdiff
    · exact hbdry 0 hm x hxX (Or.inl hxr)
    · exact hbdry 0 hm x hxX (Or.inr hxu)
    · have hIcc0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
      rw [hIcc0, Finset.sum_empty, reachAvoidValue_zero_of_mem_safe_diff hfπ hxsdiff]
      exact ⟨⟨hR0 0 hm x hxX, by linarith [hRinit x hxsdiff]⟩, by linarith [hRinit x hxsdiff]⟩
  | succ m ih =>
    have hm_le : m ≤ H := Nat.le_of_succ_le hm; specialize ih hm_le
    intro x hxX; rcases mem_reach_or_mem_compl_or_mem_sdiff Xs Xr x with hxr | hxu | hxsdiff
    · exact hbdry (m + 1) hm x hxX (Or.inl hxr)
    · exact hbdry (m + 1) hm x hxX (Or.inr hxu)
    · set Bm : ℝ := ∑ i ∈ Finset.Icc 1 m, β i
      have hIntR := integrable_of_continuous_ae_mem (μw := μw) hfπ (hcont m hm_le)
        (fun y hy ↦ (ih y hy).1.1) (fun y hy ↦ (ih y hy).1.2) x (hinv x hxsdiff)
      have hIntV := integrable_reachAvoidValue_step (μw := μw) hfπ hXs hXr m x
      have hexp_le := (nextStateExpectation_mono_ae hIntR (integrable_const _) (hinv x hxsdiff)
        fun y hy ↦ (ih y hy).1.2).trans_eq (nextStateExpectation_const f μw π (1 + α m + Bm) x)
      have hexp_ge := nextStateExpectation_mono_ae (g₁ := fun y ↦ R y m - (α m + Bm))
        (hIntR.sub (integrable_const _)) hIntV (hinv x hxsdiff)
        fun y hy ↦ by linarith [(ih y hy).2]
      rw [nextStateExpectation_sub_const hIntR,
        ← reachAvoidValue_succ_of_mem_safe_diff hfπ hXs hXr m hxsdiff] at hexp_ge
      have hstep := hRstep (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, hm⟩) x hxsdiff
      simp only [Nat.add_sub_cancel] at hstep
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) β]
      exact ⟨⟨hR0 (m + 1) hm x hxX, by linarith⟩, by linarith⟩

/-- Dynamic programming value lower bound `V_k(x) ≥ R(x, k) - α_k - ∑_{i=1}^k β_i` on `ℝⁿ`. -/
theorem reachAvoidValue_ge_of_isTimeVaryingReachAvoidCert [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hcert : IsTimeVaryingReachAvoidCert f μw π Xs X₀ Xr H R α β γ) :
    ∀ m ≤ H, ∀ x, R x m - α m - ∑ i ∈ Finset.Icc 1 m, β i ≤ reachAvoidValue f μw π Xs Xr m x :=
  fun m hm x ↦ (reachAvoidValue_ge_of_isTimeVaryingReachAvoidCertOn (X := Set.univ) hfπ hXs hXr
    hXr_sub (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
    (isTimeVaryingReachAvoidCert_iff_on_univ.mp hcert) m hm x trivial).2
/-- Finite-horizon reach-avoid probability lower bound from `IsTimeVaryingReachAvoidCertOn`. -/
theorem reachAvoidProb_ge_of_isTimeVaryingReachAvoidCertOn [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀_sub : X₀ ⊆ X) (hX₀ : X₀.Nonempty)
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π x) w ∈ X)
    (hcert : IsTimeVaryingReachAvoidCertOn f μw π X Xs X₀ Xr H R α β γ) :
    γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i) ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) := by
  rw [le_reachAvoidProb_natCast_iff hX₀]; intro x hx₀
  linarith [(reachAvoidValue_ge_of_isTimeVaryingReachAvoidCertOn hfπ hXs hXr hXr_sub hinv hcert
    H le_rfl x (hX₀_sub hx₀)).2, hcert.2.2.2.2.2.2.2 x hx₀]
/-- Reach-avoid verification guarantee from `IsTimeVaryingReachAvoidCertOn`. -/
theorem verifiesReachAvoid_of_isTimeVaryingReachAvoidCertOn [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀_sub : X₀ ⊆ X) (hX₀ : X₀.Nonempty)
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π x) w ∈ X)
    (hcert : IsTimeVaryingReachAvoidCertOn f μw π X Xs X₀ Xr H R α β γ) :
    VerifiesReachAvoid f μw π Xs X₀ Xr (H : ℕ∞) (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) :=
  verifiesReachAvoid_iff.mpr (reachAvoidProb_ge_of_isTimeVaryingReachAvoidCertOn
    hfπ hXs hXr hXr_sub hX₀_sub hX₀ hinv hcert)
/-- Bounded-horizon reach-avoid probability lower bound from `IsTimeVaryingReachAvoidCert`. -/
theorem reachAvoidProb_ge_of_isTimeVaryingReachAvoidCert [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeVaryingReachAvoidCert f μw π Xs X₀ Xr H R α β γ) :
    γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i) ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_ge_of_isTimeVaryingReachAvoidCertOn hfπ hXs hXr hXr_sub (Set.subset_univ _) hX₀
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
    (isTimeVaryingReachAvoidCert_iff_on_univ.mp hcert)
/-- Bounded-horizon reach-avoid verification guarantee from `IsTimeVaryingReachAvoidCert`. -/
theorem verifiesReachAvoid_of_isTimeVaryingReachAvoidCert [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeVaryingReachAvoidCert f μw π Xs X₀ Xr H R α β γ) :
    VerifiesReachAvoid f μw π Xs X₀ Xr (H : ℕ∞) (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) :=
  verifiesReachAvoid_iff.mpr
    (reachAvoidProb_ge_of_isTimeVaryingReachAvoidCert hfπ hXs hXr hXr_sub hX₀ hcert)

private theorem reachAvoidValue_succ_ge_on_sdiff_of_unbounded [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hcert : IsTimeVaryingUnboundedCert f μw π Xs X₀ Xr k R α β γ) :
    ∀ x ∈ Xs \ Xr, R x (k + 1) - (α k + ∑ i ∈ Finset.Icc 1 k, β i) ≤
      reachAvoidValue f μw π Xs Xr (k + 1) x := by
  have hpref : IsTimeVaryingReachAvoidCert f μw π Xs ∅ Xr k R α β 0 :=
    ⟨fun i hi ↦ hcert.1 i (Nat.le_succ_of_le hi), ⟨le_rfl, fun i hi ↦
        hcert.2.1.2.1 i (Nat.le_succ_of_le hi), hcert.2.1.2.2⟩,
      fun i hi ↦ hcert.2.2.1 i (Nat.le_succ_of_le hi),
      fun i hi ↦ hcert.2.2.2.1 i (Nat.le_succ_of_le hi),
      fun i hi ↦ hcert.2.2.2.2.1 i (Nat.le_succ_of_le hi),
      hcert.2.2.2.2.2.1, hcert.2.2.2.2.2.2.1, fun _ hx ↦ False.elim hx⟩
  have hpre := reachAvoidValue_ge_of_isTimeVaryingReachAvoidCertOn (X := Set.univ) hfπ hXs hXr
    hXr_sub (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
    (isTimeVaryingReachAvoidCert_iff_on_univ.mp hpref) k le_rfl
  intro x hxsdiff; set Bk : ℝ := ∑ i ∈ Finset.Icc 1 k, β i
  have hIntR := integrable_of_continuous_ae_mem (μw := μw) (X := Set.univ) hfπ
    (hcert.1 k (Nat.le_succ k)) (fun y _ ↦ (hpre y trivial).1.1)
    (fun y _ ↦ (hpre y trivial).1.2) x (Filter.Eventually.of_forall fun _ ↦ trivial)
  have hle := nextStateExpectation_mono (g₁ := fun y ↦ R y k - (α k + Bk))
    (hIntR.sub (integrable_const _)) (integrable_reachAvoidValue_step (μw := μw) hfπ hXs hXr k x)
    fun y ↦ by linarith [(hpre y trivial).2]
  rw [nextStateExpectation_sub_const hIntR,
    ← reachAvoidValue_succ_of_mem_safe_diff hfπ hXs hXr k hxsdiff] at hle
  linarith [hcert.2.2.2.2.2.2.2.1 x hxsdiff]
/-- Sharp infinite-horizon lower bound for `IsTimeVaryingUnboundedCert` when `X₀ ⊆ Xs \ Xr`. -/
theorem reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_sdiff [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀_sdiff : X₀ ⊆ Xs \ Xr) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeVaryingUnboundedCert f μw π Xs X₀ Xr k R α β γ) :
    γ - (α k + ∑ i ∈ Finset.Icc 1 k, β i) ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ := by
  refine (le_reachAvoidProb_natCast_iff hX₀ (H := k + 1)).mpr (fun x hx₀ ↦ ?_) |>.trans
    (reachAvoidProb_mono (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))
  linarith [reachAvoidValue_succ_ge_on_sdiff_of_unbounded hfπ hXs hXr hXr_sub hcert x
    (hX₀_sdiff hx₀), hcert.2.2.2.2.2.2.2.2 x hx₀]
private theorem reachAvoidProb_top_ge_of_unbounded_max_aux [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeVaryingUnboundedCert f μw π Xs X₀ Xr k R α β γ) :
    γ - max (α (k + 1)) (α k + ∑ i ∈ Finset.Icc 1 k, β i) ≤
      reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ := by
  refine (le_reachAvoidProb_natCast_iff hX₀ (H := k + 1)).mpr (fun x hx₀ ↦ ?_) |>.trans
    (reachAvoidProb_mono (le_top : ((k + 1 : ℕ) : ℕ∞) ≤ ⊤))
  have hγ := hcert.2.2.2.2.2.2.2.2 x hx₀
  have hm1 := le_max_left (α (k + 1)) (α k + ∑ i ∈ Finset.Icc 1 k, β i)
  have hm2 := le_max_right (α (k + 1)) (α k + ∑ i ∈ Finset.Icc 1 k, β i)
  rcases mem_reach_or_mem_compl_or_mem_sdiff Xs Xr x with hxr | hxu | hxsdiff
  · rw [reachAvoidValue_of_mem_reach hfπ (k + 1) hxr]
    linarith [hcert.2.2.2.1 (k + 1) le_rfl x hxr]
  · rw [reachAvoidValue_of_mem_unsafe hfπ hXr_sub (k + 1) hxu]
    linarith [hcert.2.2.2.2.1 (k + 1) le_rfl x hxu]
  · linarith [reachAvoidValue_succ_ge_on_sdiff_of_unbounded hfπ hXs hXr hXr_sub hcert x hxsdiff]
/-- Sharp infinite-horizon lower bound replacing `α k` by `max (α k) (α (k + 1))`. -/
theorem reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_max [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeVaryingUnboundedCert f μw π Xs X₀ Xr k R α β γ) :
    γ - (max (α k) (α (k + 1)) + ∑ i ∈ Finset.Icc 1 k, β i) ≤
      reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ := by
  have hBk : 0 ≤ ∑ i ∈ Finset.Icc 1 k, β i := Finset.sum_nonneg fun i hi ↦ hcert.2.1.2.2 i hi
  have hm : max (α (k + 1)) (α k + ∑ i ∈ Finset.Icc 1 k, β i) ≤
      max (α k) (α (k + 1)) + ∑ i ∈ Finset.Icc 1 k, β i :=
    max_le (by linarith [le_max_right (α k) (α (k + 1))])
      (by linarith [le_max_left (α k) (α (k + 1))])
  linarith [reachAvoidProb_top_ge_of_unbounded_max_aux hfπ hXs hXr hXr_sub hX₀ hcert]
/-- Sharp infinite-horizon lower bound when `α (k + 1) ≤ α k + ∑_{i=1}^k β_i`. -/
theorem reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_of_alpha_le [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeVaryingUnboundedCert f μw π Xs X₀ Xr k R α β γ)
    (hα : α (k + 1) ≤ α k + ∑ i ∈ Finset.Icc 1 k, β i) :
    γ - (α k + ∑ i ∈ Finset.Icc 1 k, β i) ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ := by
  have h := reachAvoidProb_top_ge_of_unbounded_max_aux hfπ hXs hXr hXr_sub hX₀ hcert
  rwa [max_eq_right hα] at h
end TimeVaryingAPI

/-! ### One-dimensional stochastic system counterexamples -/

section Counterexamples
private noncomputable def twoAtomNoise : Measure (Fin 1 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (-1 / 4 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 4 : ℝ))
private instance instIsProbabilityMeasureTwoAtomNoise : IsProbabilityMeasure twoAtomNoise := by
  refine ⟨?_⟩; rw [twoAtomNoise, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
private noncomputable def contractiveDynamics (x _ v : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (1 / 2 : ℝ) * x 0 + v 0
private theorem measurable_closedLoopStep_contractive :
    Measurable (closedLoopStep contractiveDynamics (0 : (Fin 1 → ℝ) → (Fin 1 → ℝ))) :=
  measurable_closedLoopStep_of_continuous (continuous_pi fun _ ↦
    (continuous_const.mul ((continuous_apply 0).comp continuous_fst)).add
      ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))) measurable_const
private theorem nextStateExpectation_twoAtomNoise (g : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
    nextStateExpectation contractiveDynamics twoAtomNoise 0 g x =
      (1 / 2 : ℝ) * g (fun _ ↦ (1 / 2 : ℝ) * x 0 - 1 / 4) +
        (1 / 2 : ℝ) * g (fun _ ↦ (1 / 2 : ℝ) * x 0 + 1 / 4) := by
  let v₁ : Fin 1 → ℝ := fun _ ↦ (-1 / 4 : ℝ); let v₂ : Fin 1 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let h : (Fin 1 → ℝ) → ℝ := fun w ↦ g (contractiveDynamics x 0 w)
  have hi1 := (integrable_dirac (a := v₁) (f := h) (by simp)).smul_measure
    (c := (1 / 2 : ℝ≥0∞)) (by norm_num)
  have hi2 := (integrable_dirac (a := v₂) (f := h) (by simp)).smul_measure
    (c := (1 / 2 : ℝ≥0∞)) (by norm_num)
  rw [nextStateExpectation_apply]; change ∫ w, h w ∂twoAtomNoise = _
  rw [twoAtomNoise, integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
  have heq1 : contractiveDynamics x 0 v₁ = fun _ ↦ (1 / 2 : ℝ) * x 0 - 1 / 4 := by
    funext _; simp [contractiveDynamics, v₁]; ring
  have heq2 : contractiveDynamics x 0 v₂ = fun _ ↦ (1 / 2 : ℝ) * x 0 + 1 / 4 := by
    funext _; simp [contractiveDynamics, v₂]
  simp only [hhalf, smul_eq_mul, h, heq1, heq2]
/-- Counterexample showing that when `X₀ ⊆ Xs` meets `Xr`, `IsTimeVaryingUnboundedCert` does not
imply `γ - (α k + ∑_{i=1}^k β_i) ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤`. -/
theorem counterexample_corollary_unbounded_tv :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (μw : Measure (Fin 1 → ℝ)) (_ : IsProbabilityMeasure μw) (π : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (Xs X₀ Xr : Set (Fin 1 → ℝ)) (R : (Fin 1 → ℝ) → ℕ → ℝ) (α β : ℕ → ℝ) (γ : ℝ),
      Measurable (closedLoopStep f π) ∧ MeasurableSet Xs ∧ MeasurableSet X₀ ∧ MeasurableSet Xr ∧
      Xr ⊆ Xs ∧ X₀ ⊆ Xs ∧ X₀.Nonempty ∧ IsTimeVaryingUnboundedCert f μw π Xs X₀ Xr 0 R α β γ ∧
      ¬ (γ - (α 0 + ∑ i ∈ Finset.Icc 1 0, β i) ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤) := by
  let Xs : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (0 : ℝ) 3}
  let Xr : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (2 : ℝ) 3}
  let X₀ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (12 / 5 : ℝ) (13 / 5)}
  let R : (Fin 1 → ℝ) → ℕ → ℝ := fun x i ↦ if i = 1 then max 0 (10 - 50 * |x 0 - 5 / 2|) else 0
  let α : ℕ → ℝ := fun i ↦ if i = 1 then 9 else 0
  have hX₀_ne : X₀.Nonempty := ⟨fun _ ↦ (5 / 2 : ℝ), by norm_num [X₀]⟩
  have hmIcc : ∀ {a b : ℝ}, MeasurableSet {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} :=
    fun {_ _} ↦ measurableSet_Icc.preimage (measurable_pi_apply 0)
  refine ⟨contractiveDynamics, twoAtomNoise, inferInstance, 0, Xs, X₀, Xr, R, α, 0, 5,
    measurable_closedLoopStep_contractive, hmIcc, hmIcc, hmIcc,
    fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩,
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, hX₀_ne, ?_, ?_⟩
  · refine ⟨?_, ⟨by norm_num, fun i _ ↦ by by_cases hi : i = 1 <;> simp [α, hi],
        fun i hi ↦ by simp at hi⟩, fun i _ x ↦ by by_cases hi : i = 1 <;> simp [R, hi],
      ?_, ?_, fun _ _ ↦ by simp [R, α], fun i hi ↦ by simp at hi, ?_, ?_⟩
    · intro i _; by_cases hi : i = 1
      · simp only [R, hi, ↓reduceIte]; exact continuous_const.max (continuous_const.sub
          (continuous_const.mul ((continuous_apply 0).sub continuous_const).abs))
      · simp only [R, hi, ↓reduceIte]; exact continuous_const
    · intro i hi x _; interval_cases i
      · norm_num [R, α]
      · simp only [R, α, ↓reduceIte]
        exact max_le (by norm_num) (by linarith [abs_nonneg (x 0 - 5 / 2)])
    · intro i hi x hxu; interval_cases i
      · simp [R, α]
      · simp only [R, α, ↓reduceIte]; have habs : (1 / 2 : ℝ) ≤ |x 0 - 5 / 2| := by
          by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; exact hxu ⟨by linarith, by linarith⟩
        exact max_le (by norm_num) (by linarith)
    · intro x ⟨hxs, hxr⟩; have hR0 : (fun x' ↦ R x' 0) = fun _ ↦ (0 : ℝ) := rfl
      rw [hR0, nextStateExpectation_zero]; simp only [R, ↓reduceIte]
      have hxlt : x 0 < 2 := by by_contra hge; push Not at hge; exact hxr ⟨hge, hxs.2⟩
      rw [abs_of_neg (by linarith)]; exact max_le le_rfl (by linarith)
    · intro x hx; simp only [R, ↓reduceIte]
      have habs : |x 0 - 5 / 2| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact le_trans (by linarith) (le_max_right _ _)
  · have hprob := reachAvoidProb_le_one (f := contractiveDynamics) (μw := twoAtomNoise)
      (π := 0) (Xr := Xr) (Xu := Xsᶜ) hX₀_ne ⊤
    have hIcc0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
    rw [hIcc0, Finset.sum_empty]; simp only [α, Nat.zero_ne_one, ↓reduceIte]; linarith
private noncomputable def trapProfile (t : ℝ) : ℝ := min 1 (max 0 (2 - 2 * |t|))
private theorem trapProfile_eq_one {s : ℝ} (hs : |s| ≤ 1 / 2) : trapProfile s = 1 :=
  min_eq_left (le_trans (by linarith) (le_max_right 0 _))
private theorem trapProfile_step_nonneg {t : ℝ} (ht : 0 ≤ t) :
    trapProfile t ≤ (1 / 2 : ℝ) * trapProfile ((1 / 2) * t - 1 / 4) +
      (1 / 2 : ℝ) * trapProfile ((1 / 2) * t + 1 / 4) := by
  have hnonneg : ∀ s, 0 ≤ trapProfile s := fun _ ↦ le_min (by norm_num) (le_max_left _ _)
  by_cases hone : 1 ≤ t
  · have h0 : trapProfile t = 0 := by
      simp only [trapProfile, abs_of_nonneg ht]
      rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    rw [h0]; linarith [hnonneg ((1 / 2) * t - 1 / 4), hnonneg ((1 / 2) * t + 1 / 4)]
  · have hm1 := trapProfile_eq_one (s := (1 / 2) * t - 1 / 4)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    by_cases hhalf : t ≤ 1 / 2
    · rw [hm1, trapProfile_eq_one (s := (1 / 2) * t + 1 / 4)
        (abs_le.mpr ⟨by linarith, by linarith⟩)]
      exact (min_le_left _ _).trans (by norm_num)
    · have h1 : trapProfile t = 2 - 2 * t := by
        simp only [trapProfile, abs_of_nonneg ht]
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      have hm2 : trapProfile ((1 / 2) * t + 1 / 4) = 3 / 2 - t := by
        simp only [trapProfile, abs_of_pos (by linarith : 0 < (1 / 2) * t + 1 / 4)]
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring
      rw [h1, hm1, hm2]; linarith
/-- Counterexample showing that a valid `IsTimeInvariantReachAvoidCert` with `α = 0`, `β = 0`,
`γ = 1` on a safe trap inside `Xs \ Xr` can have zero reach-avoid probability at `H` and `⊤`. -/
theorem counterexample_corollary_time_invariant :
    ∃ (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (μw : Measure (Fin 1 → ℝ)) (_ : IsProbabilityMeasure μw) (π : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (Xs X₀ Xr : Set (Fin 1 → ℝ)) (R : (Fin 1 → ℝ) → ℝ) (α β γ : ℝ),
      Measurable (closedLoopStep f π) ∧ MeasurableSet Xs ∧ MeasurableSet X₀ ∧ MeasurableSet Xr ∧
      Xr ⊆ Xs ∧ X₀ ⊆ Xs \ Xr ∧ X₀.Nonempty ∧
      IsTimeInvariantReachAvoidCert f μw π Xs X₀ Xr R α β γ ∧ α = 0 ∧ β = 0 ∧ γ = 1 ∧
      (∀ H : ℕ, reachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) = 0 ∧
        ¬ (γ - α - (H : ℝ) * β ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞))) ∧
      reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ = 0 ∧ ¬ (γ - α ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤) := by
  let Xs : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-2 : ℝ) 2}
  let Xr : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (3 / 2 : ℝ) 2}
  let X₀ : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)}
  let R : (Fin 1 → ℝ) → ℝ := fun x ↦ trapProfile (x 0)
  have hmIcc : ∀ {a b : ℝ}, MeasurableSet {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} :=
    fun {_ _} ↦ measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hX₀_sdiff : X₀ ⊆ Xs \ Xr := fun x hx ↦
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, fun hxr ↦ by linarith [hx.2, hxr.1]⟩
  have hsymm : ∀ s, trapProfile (-s) = trapProfile s := fun s ↦ by simp [trapProfile, abs_neg]
  refine ⟨contractiveDynamics, twoAtomNoise, inferInstance, 0, Xs, X₀, Xr, R, 0, 0, 1,
    measurable_closedLoopStep_contractive, hmIcc, hmIcc, hmIcc,
    fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩, hX₀_sdiff, ⟨0, by norm_num [X₀]⟩,
    ?_, rfl, rfl, rfl, ?_⟩
  · refine ⟨continuous_const.min (continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_apply 0).abs))),
      ⟨le_rfl, le_rfl, by norm_num⟩, fun _ ↦ le_min (by norm_num) (le_max_left _ _),
      fun _ _ ↦ (min_le_left _ _).trans (by norm_num), ?_, ?_, fun x hx ↦
        (trapProfile_eq_one (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)).symm.le⟩
    · intro x hxu; have habs : 1 ≤ |x 0| := by
        by_contra hlt; push Not at hlt; rw [abs_lt] at hlt; exact hxu ⟨by linarith, by linarith⟩
      simp only [R, trapProfile]; rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
    · intro x _; rw [nextStateExpectation_twoAtomNoise, add_zero]; dsimp only [R]
      rcases le_total 0 (x 0) with ht | ht
      · exact trapProfile_step_nonneg ht
      · have hneg := trapProfile_step_nonneg (neg_nonneg.mpr ht)
        have he1 : (1 / 2 : ℝ) * (-x 0) - 1 / 4 = -((1 / 2) * x 0 + 1 / 4) := by ring
        have he2 : (1 / 2 : ℝ) * (-x 0) + 1 / 4 = -((1 / 2) * x 0 - 1 / 4) := by ring
        rw [hsymm (x 0), he1, he2, hsymm, hsymm] at hneg; linarith
  · have hV0 : ∀ (k : ℕ) (x : Fin 1 → ℝ), x ∈ X₀ →
        reachAvoidValue contractiveDynamics twoAtomNoise 0 Xs Xr k x = 0 := by
      intro k; induction k with
      | zero =>
        exact fun _ hx ↦ reachAvoidValue_zero_of_mem_safe_diff
          measurable_closedLoopStep_contractive (hX₀_sdiff hx)
      | succ k ih =>
        intro x hx; rw [reachAvoidValue_succ_of_mem_safe_diff
          measurable_closedLoopStep_contractive hmIcc hmIcc k (hX₀_sdiff hx),
          nextStateExpectation_twoAtomNoise, ih _ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
          ih _ ⟨by linarith [hx.1], by linarith [hx.2]⟩]; ring
    have h0 : (0 : Fin 1 → ℝ) ∈ X₀ := by norm_num [X₀]
    have hfin (H : ℕ) :
        reachAvoidProb contractiveDynamics twoAtomNoise 0 Xr Xsᶜ X₀ (H : ℕ∞) = 0 :=
      le_antisymm ((reachAvoidProb_le_of_mem h0 (H : ℕ∞)).trans_eq
        (by rw [← reachAvoidValue_apply, hV0 H 0 h0])) (reachAvoidProb_nonneg _ _ _ _ _ _ _)
    have htop0 : (trajMeasure contractiveDynamics twoAtomNoise 0 0).real
        (reachAvoidEvent Xr Xsᶜ ⊤) = 0 := tendsto_nhds_unique
      (tendsto_reachAvoidValue_atTop contractiveDynamics twoAtomNoise 0 Xs Xr 0)
      (by simp_rw [hV0 _ 0 h0]; exact tendsto_const_nhds)
    have htop : reachAvoidProb contractiveDynamics twoAtomNoise 0 Xr Xsᶜ X₀ ⊤ = 0 :=
      le_antisymm ((reachAvoidProb_le_of_mem h0 ⊤).trans_eq htop0)
        (reachAvoidProb_nonneg _ _ _ _ _ _ _)
    exact ⟨fun H ↦ ⟨hfin H, by rw [hfin H]; norm_num⟩, htop, by rw [htop]; norm_num⟩
end Counterexamples

/-! ### Time-invariant certificates, survival remainder, supermartingales, and polynomials -/
section TimeInvariantAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} {π : (Fin n → ℝ) → (Fin m → ℝ)}
  {X Xs X₀ Xr : Set (Fin n → ℝ)} {R : (Fin n → ℝ) → ℝ} {α β γ M : ℝ}

@[simp, grind =] theorem isTimeInvariantReachAvoidCertOn_iff :
    IsTimeInvariantReachAvoidCertOn f μw π X Xs X₀ Xr R α β γ ↔
      Continuous R ∧ (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ (∀ x ∈ X, 0 ≤ R x) ∧ (∀ x ∈ Xr, R x ≤ 1 + α) ∧
      (∀ x ∈ X \ Xs, R x ≤ α) ∧ (∀ x ∈ Xs \ Xr, R x ≤ nextStateExpectation f μw π R x + β) ∧
      ∀ x ∈ X₀, γ ≤ R x := by rfl
@[simp, grind =] theorem isTimeInvariantReachAvoidCert_iff :
    IsTimeInvariantReachAvoidCert f μw π Xs X₀ Xr R α β γ ↔
      Continuous R ∧ (0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ) ∧ (∀ x, 0 ≤ R x) ∧ (∀ x ∈ Xr, R x ≤ 1 + α) ∧
      (∀ x ∈ Xsᶜ, R x ≤ α) ∧ (∀ x ∈ Xs \ Xr, R x ≤ nextStateExpectation f μw π R x + β) ∧
      ∀ x ∈ X₀, γ ≤ R x := by rfl
/-- Equivalence between `IsTimeInvariantReachAvoidCert` and `IsTimeInvariantReachAvoidCertOn`. -/
theorem isTimeInvariantReachAvoidCert_iff_on_univ :
    IsTimeInvariantReachAvoidCert f μw π Xs X₀ Xr R α β γ ↔
      IsTimeInvariantReachAvoidCertOn f μw π Set.univ Xs X₀ Xr R α β γ := by
  simp [IsTimeInvariantReachAvoidCert, IsTimeInvariantReachAvoidCertOn, ← Set.compl_eq_univ_sdiff]
/-- Inductive value plus survival-remainder bound on `X` for `IsTimeInvariantReachAvoidCertOn`. -/
theorem reachAvoidValue_add_staySafeDiffProb_ge_of_isTimeInvariantReachAvoidCertOn
    [IsProbabilityMeasure μw] (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs)
    (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs)
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π x) w ∈ X)
    (hcert : IsTimeInvariantReachAvoidCertOn f μw π X Xs X₀ Xr R α β γ)
    (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Xs \ Xr, R x ≤ M + α) :
    ∀ (k : ℕ), ∀ x ∈ X, R x - α - (k : ℝ) * β ≤
      reachAvoidValue f μw π Xs Xr k x + M * staySafeDiffProb f μw π Xs Xr k x := by
  rcases hcert with ⟨hcont, ⟨_, hβ, _⟩, hR0, hRr, hRu, hRstep, _⟩
  have hRub : ∀ x ∈ X, R x ≤ max (1 + α) (M + α) := fun x hxX ↦ by
    rcases mem_reach_or_mem_compl_or_mem_sdiff Xs Xr x with hxr | hxu | hxsdiff
    · exact (hRr x hxr).trans (le_max_left _ _)
    · exact (hRu x ⟨hxX, hxu⟩).trans (by linarith [le_max_left (1 + α) (M + α)])
    · exact (hM x hxsdiff).trans (le_max_right _ _)
  have hbdry : ∀ (m : ℕ), ∀ x ∈ X, x ∈ Xr ∨ x ∈ Xsᶜ → R x - α - (m : ℝ) * β ≤
      reachAvoidValue f μw π Xs Xr m x + M * staySafeDiffProb f μw π Xs Xr m x := by
    intro m x hxX hcases; have hmβ : 0 ≤ (m : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) hβ
    have hSm := mul_nonneg hM_nonneg (staySafeDiffProb_nonneg f μw π Xs Xr m x)
    rcases hcases with hxr | hxu
    · rw [reachAvoidValue_of_mem_reach hfπ m hxr]; linarith [hRr x hxr]
    · rw [reachAvoidValue_of_mem_unsafe hfπ hXr_sub m hxu]; linarith [hRu x ⟨hxX, hxu⟩]
  intro k; induction k with
  | zero =>
    intro x hxX; rcases mem_reach_or_mem_compl_or_mem_sdiff Xs Xr x with hxr | hxu | hxsdiff
    · exact hbdry 0 x hxX (Or.inl hxr)
    · exact hbdry 0 x hxX (Or.inr hxu)
    · simp only [Nat.cast_zero, zero_mul, sub_zero,
        reachAvoidValue_zero_of_mem_safe_diff hfπ hxsdiff,
        staySafeDiffProb_zero_of_mem_safe_diff hfπ hxsdiff]; linarith [hM x hxsdiff]
  | succ k ih =>
    intro x hxX; rcases mem_reach_or_mem_compl_or_mem_sdiff Xs Xr x with hxr | hxu | hxsdiff
    · exact hbdry (k + 1) x hxX (Or.inl hxr)
    · exact hbdry (k + 1) x hxX (Or.inr hxu)
    · have hIntR := integrable_of_continuous_ae_mem (μw := μw) hfπ hcont hR0 hRub
        x (hinv x hxsdiff)
      have hIntV := integrable_reachAvoidValue_step (μw := μw) hfπ hXs hXr k x
      have hIntS := integrable_staySafeDiffProb_step (μw := μw) hfπ hXs hXr k x
      have hle := nextStateExpectation_mono_ae (g₁ := fun y ↦ R y - (α + (k : ℝ) * β))
        (g₂ := fun y ↦ reachAvoidValue f μw π Xs Xr k y + M * staySafeDiffProb f μw π Xs Xr k y)
        (hIntR.sub (integrable_const _)) (hIntV.add (hIntS.const_mul M)) (hinv x hxsdiff)
        fun y hy ↦ by linarith [ih y hy]
      rw [nextStateExpectation_sub_const hIntR,
        nextStateExpectation_add hIntV (hIntS.const_mul M), nextStateExpectation_const_mul,
        ← reachAvoidValue_succ_of_mem_safe_diff hfπ hXs hXr k hxsdiff,
        ← staySafeDiffProb_succ_of_mem_safe_diff hfπ hXs hXr k hxsdiff] at hle
      push_cast; linarith [hRstep x hxsdiff]
/-- Finite-horizon reach-avoid lower bound on `X` from `IsTimeInvariantReachAvoidCertOn`. -/
theorem reachAvoidProb_natCast_ge_of_isTimeInvariantReachAvoidCertOn [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀_sub : X₀ ⊆ X) (hX₀ : X₀.Nonempty)
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π x) w ∈ X)
    (hcert : IsTimeInvariantReachAvoidCertOn f μw π X Xs X₀ Xr R α β γ)
    (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Xs \ Xr, R x ≤ M + α) (H : ℕ) :
    γ - α - (H : ℝ) * β - M * sSup (staySafeDiffProb f μw π Xs Xr H '' X₀) ≤
      reachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) := by
  have hbdd : BddAbove (staySafeDiffProb f μw π Xs Xr H '' X₀) :=
    ⟨1, by rintro _ ⟨x, -, rfl⟩; exact staySafeDiffProb_le_one f μw π Xs Xr H x⟩
  rw [le_reachAvoidProb_natCast_iff hX₀]; intro x₀ hx₀
  linarith [reachAvoidValue_add_staySafeDiffProb_ge_of_isTimeInvariantReachAvoidCertOn
    hfπ hXs hXr hXr_sub hinv hcert hM_nonneg hM H x₀ (hX₀_sub hx₀),
    mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨x₀, hx₀, rfl⟩) hM_nonneg, hcert.2.2.2.2.2.2 x₀ hx₀]
/-- Finite-horizon reach-avoid lower bound on `ℝⁿ` from `IsTimeInvariantReachAvoidCert`. -/
theorem reachAvoidProb_natCast_ge_of_isTimeInvariantReachAvoidCert [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr)
    (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeInvariantReachAvoidCert f μw π Xs X₀ Xr R α β γ)
    (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Xs \ Xr, R x ≤ M + α) (H : ℕ) :
    γ - α - (H : ℝ) * β - M * sSup (staySafeDiffProb f μw π Xs Xr H '' X₀) ≤
      reachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_natCast_ge_of_isTimeInvariantReachAvoidCertOn hfπ hXs hXr hXr_sub
    (Set.subset_univ _) hX₀ (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
    (isTimeInvariantReachAvoidCert_iff_on_univ.mp hcert) hM_nonneg hM H
/-- Monotone-from-above convergence of `staySafeDiffProb` as `k → ∞`. -/
theorem tendsto_staySafeDiffProb_atTop [IsProbabilityMeasure μw]
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (x₀ : Fin n → ℝ) :
    Tendsto (fun k ↦ staySafeDiffProb f μw π Xs Xr k x₀) atTop
      (𝓝 ((trajMeasure f μw π x₀).real {ω | ∀ j, ω j ∈ Xs \ Xr})) := by
  let s : ℕ → Set (ℕ → (Fin n → ℝ)) := fun j ↦ {ω | ω j ∈ Xs \ Xr}
  have hs : ∀ j, NullMeasurableSet (s j) (trajMeasure f μw π x₀) := fun j ↦
    ((hXs.diff hXr).preimage (measurable_pi_apply j)).nullMeasurableSet
  have htend := tendsto_measure_iInter_le (μ := trajMeasure f μw π x₀) hs ⟨0, measure_ne_top _ _⟩
  have hle : ∀ k, (⋂ j ≤ k, s j) = {ω | ∀ j ≤ k, ω j ∈ Xs \ Xr} := fun k ↦ by ext ω; simp [s]
  have hall : (⋂ j, s j) = {ω | ∀ j, ω j ∈ Xs \ Xr} := by ext ω; simp [s]
  simp_rw [hle, hall] at htend
  simpa only [Function.comp_def, staySafeDiffProb_apply, measureReal_def] using
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
/-- Equivalence between `staySafeDiffProb → 0` and zero measure of perpetual `Xs \ Xr` stay. -/
theorem tendsto_staySafeDiffProb_atTop_zero_iff [IsProbabilityMeasure μw]
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (x₀ : Fin n → ℝ) :
    Tendsto (fun k ↦ staySafeDiffProb f μw π Xs Xr k x₀) atTop (𝓝 0) ↔
      trajMeasure f μw π x₀ {ω | ∀ j, ω j ∈ Xs \ Xr} = 0 := by
  have htend := tendsto_staySafeDiffProb_atTop (f := f) (μw := μw) (π := π) hXs hXr x₀
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hreal := tendsto_nhds_unique htend h0
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top _ _)
  · have hreal : (trajMeasure f μw π x₀).real {ω | ∀ j, ω j ∈ Xs \ Xr} = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    rwa [hreal] at htend
/-- Exact infinite-horizon lower bound `γ - α` on `X` when `β = 0` and `staySafeDiffProb → 0`. -/
theorem reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCertOn_of_tendsto
    [IsProbabilityMeasure μw] (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs)
    (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs) (hX₀_sub : X₀ ⊆ X) (hX₀ : X₀.Nonempty)
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π x) w ∈ X)
    (hcert : IsTimeInvariantReachAvoidCertOn f μw π X Xs X₀ Xr R α β γ) (hβ : β = 0)
    (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Xs \ Xr, R x ≤ M + α)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦ staySafeDiffProb f μw π Xs Xr k x₀) atTop (𝓝 0)) :
    γ - α ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ := by
  rw [le_reachAvoidProb_iff hX₀]; intro x₀ hx₀
  have hlim := (tendsto_reachAvoidValue_atTop f μw π Xs Xr x₀).add ((htend x₀ hx₀).const_mul M)
  rw [mul_zero, add_zero] at hlim; refine ge_of_tendsto' hlim fun k ↦ ?_
  have hV := reachAvoidValue_add_staySafeDiffProb_ge_of_isTimeInvariantReachAvoidCertOn
    hfπ hXs hXr hXr_sub hinv hcert hM_nonneg hM k x₀ (hX₀_sub hx₀)
  rw [hβ, mul_zero, sub_zero] at hV; linarith [hcert.2.2.2.2.2.2 x₀ hx₀]
/-- Exact infinite-horizon lower bound `γ - α` on `ℝⁿ` when `β = 0` and `staySafeDiffProb → 0`. -/
theorem reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCert_of_tendsto
    [IsProbabilityMeasure μw] (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs)
    (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeInvariantReachAvoidCert f μw π Xs X₀ Xr R α β γ) (hβ : β = 0)
    (hM_nonneg : 0 ≤ M) (hM : ∀ x ∈ Xs \ Xr, R x ≤ M + α)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦ staySafeDiffProb f μw π Xs Xr k x₀) atTop (𝓝 0)) :
    γ - α ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ :=
  reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCertOn_of_tendsto hfπ hXs hXr hXr_sub
    (Set.subset_univ _) hX₀ (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
    (isTimeInvariantReachAvoidCert_iff_on_univ.mp hcert) hβ hM_nonneg hM htend
/-- Exact infinite-horizon lower bound `γ - α` on `X` when `Xs` is compact and `β = 0`. -/
theorem reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCertOn_of_isCompact
    [IsProbabilityMeasure μw] (hfπ : Measurable (closedLoopStep f π)) (hXs : IsCompact Xs)
    (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs) (hX₀_sub : X₀ ⊆ X) (hX₀ : X₀.Nonempty)
    (hinv : ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π x) w ∈ X)
    (hcert : IsTimeInvariantReachAvoidCertOn f μw π X Xs X₀ Xr R α β γ) (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦ staySafeDiffProb f μw π Xs Xr k x₀) atTop (𝓝 0)) :
    γ - α ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ := by
  obtain ⟨B, hB⟩ := (hXs.image hcert.1).bddAbove
  refine reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCertOn_of_tendsto
    hfπ hXs.isClosed.measurableSet hXr hXr_sub hX₀_sub hX₀ hinv hcert hβ (le_max_left 0 B)
    (fun x hx ↦ ?_) htend
  linarith [show R x ≤ B from hB ⟨x, hx.1, rfl⟩, le_max_right 0 B, hcert.2.1.1]
/-- Exact infinite-horizon lower bound `γ - α` on `ℝⁿ` when `Xs` is compact and `β = 0`. -/
theorem reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCert_of_isCompact
    [IsProbabilityMeasure μw] (hfπ : Measurable (closedLoopStep f π)) (hXs : IsCompact Xs)
    (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeInvariantReachAvoidCert f μw π Xs X₀ Xr R α β γ) (hβ : β = 0)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦ staySafeDiffProb f μw π Xs Xr k x₀) atTop (𝓝 0)) :
    γ - α ≤ reachAvoidProb f μw π Xr Xsᶜ X₀ ⊤ :=
  reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCertOn_of_isCompact hfπ hXs hXr hXr_sub
    (Set.subset_univ _) hX₀ (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
    (isTimeInvariantReachAvoidCert_iff_on_univ.mp hcert) hβ htend
/-- Supermartingale reach-avoid certificate `V` induces `IsTimeInvariantReachAvoidCert`. -/
theorem isTimeInvariantReachAvoidCert_of_supermartingale [IsProbabilityMeasure μw]
    {V : (Fin n → ℝ) → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hV_cont : Continuous V)
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV_ub : ∀ x, V x ≤ 1 / (1 - γ)) (hV_init : ∀ x ∈ X₀, V x ≤ 1)
    (hV_unsafe : ∀ x ∈ Xsᶜ, 1 / (1 - γ) ≤ V x) (hV_super : ∀ x ∈ Xs \ Xr,
      Integrable (fun w ↦ V (f x (π x) w)) μw ∧ nextStateExpectation f μw π V x ≤ V x) :
    IsTimeInvariantReachAvoidCert f μw π Xs X₀ Xr (fun x ↦ 1 - (1 - γ) * V x) 0 0 γ := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ1
  refine ⟨continuous_const.sub (continuous_const.mul hV_cont), ⟨le_rfl, le_rfl, hγ0⟩,
    fun x ↦ sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_left (hV_ub x) hpos.le).trans_eq (mul_one_div_cancel hpos.ne')),
    fun x _ ↦ by linarith [mul_nonneg hpos.le (hV_nonneg x)],
    fun x hxu ↦ sub_nonpos.mpr ((mul_one_div_cancel hpos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hV_unsafe x hxu) hpos.le)),
    fun x hx ↦ ?_, fun x hx₀ ↦ by
      have hm := mul_le_mul_of_nonneg_left (hV_init x hx₀) hpos.le; linarith⟩
  obtain ⟨hInt, hle⟩ := hV_super x hx
  rw [nextStateExpectation_sub (integrable_const 1) (hInt.const_mul (1 - γ)),
    nextStateExpectation_const, nextStateExpectation_const_mul, add_zero]
  linarith [mul_le_mul_of_nonneg_left hle hpos.le]
/-- Infinite-horizon verification guarantee `VerifiesReachAvoid f μw π Xs X₀ Xr ⊤ γ` induced by a
supermartingale certificate `V` when `staySafeDiffProb → 0` on `X₀`. -/
theorem verifiesReachAvoid_top_of_supermartingale [IsProbabilityMeasure μw]
    {V : (Fin n → ℝ) → ℝ} (hfπ : Measurable (closedLoopStep f π)) (hXs : MeasurableSet Xs)
    (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_ub : ∀ x, V x ≤ 1 / (1 - γ)) (hV_init : ∀ x ∈ X₀, V x ≤ 1)
    (hV_unsafe : ∀ x ∈ Xsᶜ, 1 / (1 - γ) ≤ V x) (hV_super : ∀ x ∈ Xs \ Xr,
      Integrable (fun w ↦ V (f x (π x) w)) μw ∧ nextStateExpectation f μw π V x ≤ V x)
    (htend : ∀ x₀ ∈ X₀, Tendsto (fun k ↦ staySafeDiffProb f μw π Xs Xr k x₀) atTop (𝓝 0)) :
    VerifiesReachAvoid f μw π Xs X₀ Xr ⊤ γ := by
  have hcert := isTimeInvariantReachAvoidCert_of_supermartingale
    hγ0 hγ1 hV_cont hV_nonneg hV_ub hV_init hV_unsafe hV_super
  have hpos : 0 ≤ 1 - γ := (sub_pos.mpr hγ1).le
  have hbound := reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCert_of_tendsto
    hfπ hXs hXr hXr_sub hX₀ hcert rfl zero_le_one
    (fun x _ ↦ by linarith [mul_nonneg hpos (hV_nonneg x)]) htend
  rw [sub_zero] at hbound; exact verifiesReachAvoid_iff.mpr hbound
/-- Converse supermartingale recovery from an unrelaxed (`α = 0`, `β = 0`) certificate `R ≤ 1`. -/
theorem supermartingale_of_isTimeInvariantReachAvoidCert [IsProbabilityMeasure μw]
    (hfπ : Measurable (closedLoopStep f π)) (hγ1 : γ < 1) (hR_le_one : ∀ x, R x ≤ 1)
    (hcert : IsTimeInvariantReachAvoidCert f μw π Xs X₀ Xr R 0 0 γ) :
    let V : (Fin n → ℝ) → ℝ := fun x ↦ (1 - R x) / (1 - γ)
    Continuous V ∧ (∀ x, 1 - (1 - γ) * V x = R x) ∧ (∀ x, 0 ≤ V x) ∧
      (∀ x, V x ≤ 1 / (1 - γ)) ∧ (∀ x ∈ X₀, V x ≤ 1) ∧ (∀ x ∈ Xsᶜ, 1 / (1 - γ) ≤ V x) ∧
      (∀ x ∈ Xs \ Xr,
        Integrable (fun w ↦ V (f x (π x) w)) μw ∧ nextStateExpectation f μw π V x ≤ V x) := by
  rcases hcert with ⟨hcont, _, hR0, _, hRu, hRstep, hRinit⟩
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ1; dsimp only
  refine ⟨(continuous_const.sub hcont).div_const _,
    fun x ↦ by rw [mul_div_cancel₀ _ hpos.ne']; ring,
    fun x ↦ div_nonneg (sub_nonneg.mpr (hR_le_one x)) hpos.le,
    fun x ↦ div_le_div_of_nonneg_right (by linarith [hR0 x]) hpos.le,
    fun x hx₀ ↦ (div_le_one hpos).mpr (by linarith [hRinit x hx₀]),
    fun x hxu ↦ div_le_div_of_nonneg_right (by linarith [hRu x hxu]) hpos.le, fun x hx ↦ ?_⟩
  have hIntR := integrable_of_continuous_ae_mem (μw := μw) (X := Set.univ) hfπ hcont
    (fun y _ ↦ hR0 y) (fun y _ ↦ hR_le_one y) x (Filter.Eventually.of_forall fun _ ↦ trivial)
  refine ⟨((integrable_const 1).sub hIntR).div_const (1 - γ), ?_⟩
  have heq : (fun x' ↦ (1 - R x') / (1 - γ)) = fun x' ↦ (1 / (1 - γ)) * (1 - R x') := by
    funext x'; ring
  rw [heq, nextStateExpectation_const_mul, nextStateExpectation_sub (integrable_const 1) hIntR,
    nextStateExpectation_const]
  have h1 : 1 - nextStateExpectation f μw π R x ≤ 1 - R x := by linarith [hRstep x hx]
  exact (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hpos.le)).trans_eq (by ring)
/-- Global non-negativity `0 ≤ R x` combined with `R x ≤ 0` on `Xu` forces `R x = 0` on `Xu`. -/
theorem eq_zero_on_unsafe_of_nonneg_of_le_zero {Xu : Set (Fin n → ℝ)}
    (h_nonneg : ∀ x, 0 ≤ R x) (h_le : ∀ x ∈ Xu, R x ≤ 0) : ∀ x ∈ Xu, R x = 0 :=
  fun x hx ↦ le_antisymm (h_le x hx) (h_nonneg x)
/-- Any globally non-negative `p : MvPolynomial (Fin n) ℝ` that is non-positive on an unsafe set
`Xu` with nonempty interior is identically zero. -/
theorem mvPolynomial_eq_zero_of_nonneg_of_le_zero_of_interior_nonempty
    {p : MvPolynomial (Fin n) ℝ} {Xu : Set (Fin n → ℝ)} (hXu : (interior Xu).Nonempty)
    (h_nonneg : ∀ x, 0 ≤ MvPolynomial.eval x p)
    (h_le : ∀ x ∈ Xu, MvPolynomial.eval x p ≤ 0) : p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hXu
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let s : Fin n → Set ℝ := fun i ↦ Set.Ioo (x₀ i - r) (x₀ i + r)
  refine MvPolynomial.funext_set s (fun _ ↦ Set.Ioo_infinite (by linarith)) fun x hx ↦ ?_
  have hx_ball : x ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i
    have hxi : x i ∈ Set.Ioo (x₀ i - r) (x₀ i + r) := hx i trivial
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  rw [map_zero]; exact eq_zero_on_unsafe_of_nonneg_of_le_zero h_nonneg h_le x (hball hx_ball)
end TimeInvariantAPI

/-! ### Time-varying feedback policy certificates (`TAC/sections/2_problem.tex:12`, Theorem 3) -/

section TimeVaryingPolicyCertificates

section TimeVaryingPolicyCertDefs
variable {n m w : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ))
  (μw : Measure (Fin w → ℝ)) (π : ℕ → (Fin n → ℝ) → (Fin m → ℝ))

/-- Domain-restricted time-varying bounded-horizon reach-avoid certificate on `X` for a
time-varying feedback policy `π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)`. At backward DP step
`i ∈ [1, H]`, the one-step expectation uses the forward-time controller `π (H - i)`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingPolicyReachAvoidCertOn (X Xs X₀ Xr : Set (Fin n → ℝ)) (H : ℕ)
    (R : (Fin n → ℝ) → ℕ → ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (∀ i ≤ H, Continuous fun x ↦ R x i) ∧
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ i ≤ H, ∀ x ∈ X, 0 ≤ R x i) ∧
  (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧
  (∀ i ≤ H, ∀ x ∈ X \ Xs, R x i ≤ α i) ∧
  (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧
  (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr, R x i ≤
    nextStateExpectation f μw (π (H - i)) (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
  ∀ x ∈ X₀, γ ≤ R x H

theorem isTimeVaryingPolicyReachAvoidCertOn_def :
    IsTimeVaryingPolicyReachAvoidCertOn f μw π = fun X Xs X₀ Xr H R α β γ ↦
      (∀ i ≤ H, Continuous fun x ↦ R x i) ∧
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, ∀ x ∈ X, 0 ≤ R x i) ∧
      (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧
      (∀ i ≤ H, ∀ x ∈ X \ Xs, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr, R x i ≤ nextStateExpectation f μw (π (H - i))
        (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      ∀ x ∈ X₀, γ ≤ R x H := by rfl

/-- Global time-varying bounded-horizon reach-avoid certificate on `Fin n → ℝ` for a
time-varying feedback policy `π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)`. -/
@[nolint defsWithUnderscore]
def IsTimeVaryingPolicyReachAvoidCert (Xs X₀ Xr : Set (Fin n → ℝ)) (H : ℕ)
    (R : (Fin n → ℝ) → ℕ → ℝ) (α β : ℕ → ℝ) (γ : ℝ) : Prop :=
  (∀ i ≤ H, Continuous fun x ↦ R x i) ∧
  (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
  (∀ i ≤ H, ∀ x, 0 ≤ R x i) ∧
  (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧
  (∀ i ≤ H, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
  (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧
  (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr, R x i ≤
    nextStateExpectation f μw (π (H - i)) (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
  ∀ x ∈ X₀, γ ≤ R x H

theorem isTimeVaryingPolicyReachAvoidCert_def :
    IsTimeVaryingPolicyReachAvoidCert f μw π = fun Xs X₀ Xr H R α β γ ↦
      (∀ i ≤ H, Continuous fun x ↦ R x i) ∧
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, ∀ x, 0 ≤ R x i) ∧
      (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧
      (∀ i ≤ H, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr, R x i ≤ nextStateExpectation f μw (π (H - i))
        (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      ∀ x ∈ X₀, γ ≤ R x H := by rfl

end TimeVaryingPolicyCertDefs

section TimeVaryingPolicyCertAPI
variable {n m w : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin w → ℝ) → (Fin n → ℝ)}
  {μw : Measure (Fin w → ℝ)} {π : ℕ → (Fin n → ℝ) → (Fin m → ℝ)}
  {X Xs X₀ Xr : Set (Fin n → ℝ)} {H : ℕ} {R : (Fin n → ℝ) → ℕ → ℝ} {α β : ℕ → ℝ} {γ : ℝ}

@[simp, grind =] theorem isTimeVaryingPolicyReachAvoidCertOn_iff :
    IsTimeVaryingPolicyReachAvoidCertOn f μw π X Xs X₀ Xr H R α β γ ↔
      (∀ i ≤ H, Continuous fun x ↦ R x i) ∧
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, ∀ x ∈ X, 0 ≤ R x i) ∧
      (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧
      (∀ i ≤ H, ∀ x ∈ X \ Xs, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr, R x i ≤ nextStateExpectation f μw (π (H - i))
        (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      ∀ x ∈ X₀, γ ≤ R x H := by rfl

@[simp, grind =] theorem isTimeVaryingPolicyReachAvoidCert_iff :
    IsTimeVaryingPolicyReachAvoidCert f μw π Xs X₀ Xr H R α β γ ↔
      (∀ i ≤ H, Continuous fun x ↦ R x i) ∧
      (0 ≤ γ ∧ (∀ i ≤ H, 0 ≤ α i) ∧ ∀ i ∈ Finset.Icc 1 H, 0 ≤ β i) ∧
      (∀ i ≤ H, ∀ x, 0 ≤ R x i) ∧
      (∀ i ≤ H, ∀ x ∈ Xr, R x i ≤ 1 + α i) ∧
      (∀ i ≤ H, ∀ x ∈ Xsᶜ, R x i ≤ α i) ∧
      (∀ x ∈ Xs \ Xr, R x 0 ≤ α 0) ∧
      (∀ i ∈ Finset.Icc 1 H, ∀ x ∈ Xs \ Xr, R x i ≤ nextStateExpectation f μw (π (H - i))
        (fun x' ↦ R x' (i - 1)) x - α (i - 1) + α i + β i) ∧
      ∀ x ∈ X₀, γ ≤ R x H := by rfl

/-- Equivalence between `IsTimeVaryingPolicyReachAvoidCert` and
`IsTimeVaryingPolicyReachAvoidCertOn` on `Set.univ`. -/
theorem isTimeVaryingPolicyReachAvoidCert_iff_on_univ :
    IsTimeVaryingPolicyReachAvoidCert f μw π Xs X₀ Xr H R α β γ ↔
      IsTimeVaryingPolicyReachAvoidCertOn f μw π Set.univ Xs X₀ Xr H R α β γ := by
  simp [IsTimeVaryingPolicyReachAvoidCert, IsTimeVaryingPolicyReachAvoidCertOn,
    ← Set.compl_eq_univ_sdiff]

private theorem integrable_timeVaryingReachAvoidValue_comp [IsProbabilityMeasure μw]
    {π₀ : (Fin n → ℝ) → (Fin m → ℝ)} (hπ₀ : Measurable (closedLoopStep f π₀))
    {π' : ℕ → (Fin n → ℝ) → (Fin m → ℝ)} (hπ' : ∀ t, Measurable (closedLoopStep f (π' t)))
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (k : ℕ) (x : Fin n → ℝ) :
    Integrable (fun w ↦ timeVaryingReachAvoidValue f μw π' Xs Xr k (f x (π₀ x) w)) μw := by
  have hmeas : Measurable (timeVaryingReachAvoidValue f μw π' Xs Xr k) := by
    rw [timeVaryingReachAvoidValue_def]
    exact ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe (measurableSet_reachAvoidEvent hXr hXs.compl (k : ℕ∞))).comp
        (measurable_timeVaryingTrajMeasure hπ'))
  have hs : (fun w ↦ timeVaryingReachAvoidValue f μw π' Xs Xr k (f x (π₀ x) w)) =
      fun w ↦ timeVaryingReachAvoidValue f μw π' Xs Xr k (closedLoopStep f π₀ (x, w)) := by
    funext; simp
  refine Integrable.of_bound
    (by rw [hs]; exact (hmeas.comp (hπ₀.comp measurable_prodMk_left)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_of_nonneg (timeVaryingReachAvoidValue_nonneg f μw π' Xs Xr k _)]
  exact timeVaryingReachAvoidValue_le_one f μw π' Xs Xr k _

/-- Simultaneous upper-bound and backward dynamic programming lower-bound induction on `X` for
`IsTimeVaryingPolicyReachAvoidCertOn` (`TAC/sections/2_problem.tex:12`). -/
theorem timeVaryingReachAvoidValue_ge_of_isTimeVaryingPolicyReachAvoidCertOn
    [IsProbabilityMeasure μw] (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs)
    (hinv : ∀ t, ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π t x) w ∈ X)
    (hcert : IsTimeVaryingPolicyReachAvoidCertOn f μw π X Xs X₀ Xr H R α β γ) :
    ∀ m ≤ H, ∀ x ∈ X, (0 ≤ R x m ∧ R x m ≤ 1 + α m + ∑ i ∈ Finset.Icc 1 m, β i) ∧
      R x m - α m - ∑ i ∈ Finset.Icc 1 m, β i ≤
        timeVaryingReachAvoidValue f μw (fun t ↦ π (H - m + t)) Xs Xr m x := by
  rcases hcert with ⟨hcont, ⟨_, _, hβ⟩, hR0, hRr, hRu, hRinit, hRstep, _⟩
  have hsum0 : ∀ k ≤ H, 0 ≤ ∑ i ∈ Finset.Icc 1 k, β i := fun k hk ↦ Finset.sum_nonneg fun i hi ↦
    hβ i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hk⟩)
  have hbdry : ∀ k ≤ H, ∀ x ∈ X, x ∈ Xr ∨ x ∈ Xsᶜ →
      (0 ≤ R x k ∧ R x k ≤ 1 + α k + ∑ i ∈ Finset.Icc 1 k, β i) ∧
      R x k - α k - ∑ i ∈ Finset.Icc 1 k, β i ≤
        timeVaryingReachAvoidValue f μw (fun t ↦ π (H - k + t)) Xs Xr k x := by
    intro k hk x hxX hcases; have hBk := hsum0 k hk; rcases hcases with hxr | hxu
    · rw [timeVaryingReachAvoidValue_of_mem_reach (fun t ↦ hπ (H - k + t)) k hxr]
      exact ⟨⟨hR0 k hk x hxX, by linarith [hRr k hk x hxr]⟩, by linarith [hRr k hk x hxr]⟩
    · rw [timeVaryingReachAvoidValue_of_mem_unsafe (fun t ↦ hπ (H - k + t)) hXr_sub k hxu]
      exact ⟨⟨hR0 k hk x hxX, by linarith [hRu k hk x ⟨hxX, hxu⟩]⟩,
        by linarith [hRu k hk x ⟨hxX, hxu⟩]⟩
  intro m hm; induction m with
  | zero =>
    intro x hxX; rcases mem_reach_or_mem_compl_or_mem_sdiff Xs Xr x with hxr | hxu | hxsdiff
    · exact hbdry 0 hm x hxX (Or.inl hxr)
    · exact hbdry 0 hm x hxX (Or.inr hxu)
    · have hIcc0 : (Finset.Icc 1 0 : Finset ℕ) = ∅ := by decide
      rw [hIcc0, Finset.sum_empty,
        timeVaryingReachAvoidValue_zero_of_mem_safe_diff (fun t ↦ hπ (H - 0 + t)) hxsdiff]
      exact ⟨⟨hR0 0 hm x hxX, by linarith [hRinit x hxsdiff]⟩, by linarith [hRinit x hxsdiff]⟩
  | succ m ih =>
    have hm_le : m ≤ H := Nat.le_of_succ_le hm; specialize ih hm_le
    intro x hxX; rcases mem_reach_or_mem_compl_or_mem_sdiff Xs Xr x with hxr | hxu | hxsdiff
    · exact hbdry (m + 1) hm x hxX (Or.inl hxr)
    · exact hbdry (m + 1) hm x hxX (Or.inr hxu)
    · set Bm : ℝ := ∑ i ∈ Finset.Icc 1 m, β i
      have hIntR := integrable_of_continuous_ae_mem (μw := μw) (hπ (H - (m + 1))) (hcont m hm_le)
        (fun y hy ↦ (ih y hy).1.1) (fun y hy ↦ (ih y hy).1.2) x (hinv (H - (m + 1)) x hxsdiff)
      have hIntV := integrable_timeVaryingReachAvoidValue_comp (μw := μw) (hπ (H - (m + 1)))
        (fun t ↦ hπ (H - m + t)) hXs hXr m x
      have hexp_le := (nextStateExpectation_mono_ae hIntR (integrable_const _)
        (hinv (H - (m + 1)) x hxsdiff) fun y hy ↦ (ih y hy).1.2).trans_eq
        (nextStateExpectation_const f μw (π (H - (m + 1))) (1 + α m + Bm) x)
      have hexp_ge := nextStateExpectation_mono_ae (g₁ := fun y ↦ R y m - (α m + Bm))
        (hIntR.sub (integrable_const _)) hIntV (hinv (H - (m + 1)) x hxsdiff)
        fun y hy ↦ by linarith [(ih y hy).2]
      have hshift : (fun t ↦ π (H - (m + 1) + (t + 1))) = fun t ↦ π (H - m + t) := by
        funext t; congr 1; omega
      have hrec := timeVaryingReachAvoidValue_succ_of_mem_safe_diff (μw := μw)
        (fun t ↦ hπ (H - (m + 1) + t)) hXs hXr m hxsdiff
      rw [show H - (m + 1) + 0 = H - (m + 1) from add_zero _, hshift] at hrec
      rw [nextStateExpectation_sub_const hIntR, ← hrec] at hexp_ge
      have hstep := hRstep (m + 1) (Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 m, hm⟩) x hxsdiff
      simp only [Nat.add_sub_cancel] at hstep
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) β]
      exact ⟨⟨hR0 (m + 1) hm x hxX, by linarith⟩, by linarith⟩

/-- Dynamic programming value lower bound on `ℝⁿ` for `IsTimeVaryingPolicyReachAvoidCert`. -/
theorem timeVaryingReachAvoidValue_ge_of_isTimeVaryingPolicyReachAvoidCert
    [IsProbabilityMeasure μw] (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs)
    (hcert : IsTimeVaryingPolicyReachAvoidCert f μw π Xs X₀ Xr H R α β γ) :
    ∀ m ≤ H, ∀ x, R x m - α m - ∑ i ∈ Finset.Icc 1 m, β i ≤
      timeVaryingReachAvoidValue f μw (fun t ↦ π (H - m + t)) Xs Xr m x :=
  fun m hm x ↦ (timeVaryingReachAvoidValue_ge_of_isTimeVaryingPolicyReachAvoidCertOn
    (X := Set.univ) hπ hXs hXr hXr_sub (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
    (isTimeVaryingPolicyReachAvoidCert_iff_on_univ.mp hcert) m hm x trivial).2

/-- Finite-horizon reach-avoid probability lower bound on `X` for a time-varying policy from
`IsTimeVaryingPolicyReachAvoidCertOn`. -/
theorem reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCertOn [IsProbabilityMeasure μw]
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) (hXs : MeasurableSet Xs)
    (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs) (hX₀_sub : X₀ ⊆ X) (hX₀ : X₀.Nonempty)
    (hinv : ∀ t, ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π t x) w ∈ X)
    (hcert : IsTimeVaryingPolicyReachAvoidCertOn f μw π X Xs X₀ Xr H R α β γ) :
    γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i) ≤
      timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) := by
  rw [le_timeVaryingReachAvoidProb_natCast_iff hX₀]; intro x hx₀
  have hval := (timeVaryingReachAvoidValue_ge_of_isTimeVaryingPolicyReachAvoidCertOn
    hπ hXs hXr hXr_sub hinv hcert H le_rfl x (hX₀_sub hx₀)).2
  have hpi : (fun t ↦ π (H - H + t)) = π := by funext t; simp
  rw [hpi] at hval
  linarith [hval, hcert.2.2.2.2.2.2.2 x hx₀]

/-- Time-varying policy reach-avoid verification guarantee from
`IsTimeVaryingPolicyReachAvoidCertOn`. -/
theorem verifiesTimeVaryingReachAvoid_of_isTimeVaryingPolicyReachAvoidCertOn
    [IsProbabilityMeasure μw] (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs)
    (hX₀_sub : X₀ ⊆ X) (hX₀ : X₀.Nonempty)
    (hinv : ∀ t, ∀ x ∈ Xs \ Xr, ∀ᵐ w ∂μw, f x (π t x) w ∈ X)
    (hcert : IsTimeVaryingPolicyReachAvoidCertOn f μw π X Xs X₀ Xr H R α β γ) :
    VerifiesTimeVaryingReachAvoid f μw π Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) :=
  verifiesTimeVaryingReachAvoid_iff.mpr
    (reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCertOn
      hπ hXs hXr hXr_sub hX₀_sub hX₀ hinv hcert)

/-- Bounded-horizon reach-avoid probability lower bound on `ℝⁿ` for a time-varying policy from
`IsTimeVaryingPolicyReachAvoidCert`. -/
theorem reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCert [IsProbabilityMeasure μw]
    (hπ : ∀ t, Measurable (closedLoopStep f (π t))) (hXs : MeasurableSet Xs)
    (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs) (hX₀ : X₀.Nonempty)
    (hcert : IsTimeVaryingPolicyReachAvoidCert f μw π Xs X₀ Xr H R α β γ) :
    γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i) ≤
      timeVaryingReachAvoidProb f μw π Xr Xsᶜ X₀ (H : ℕ∞) :=
  reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCertOn hπ hXs hXr hXr_sub
    (Set.subset_univ _) hX₀ (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ trivial)
    (isTimeVaryingPolicyReachAvoidCert_iff_on_univ.mp hcert)

/-- Bounded-horizon time-varying policy reach-avoid verification guarantee from
`IsTimeVaryingPolicyReachAvoidCert`. -/
theorem verifiesTimeVaryingReachAvoid_of_isTimeVaryingPolicyReachAvoidCert
    [IsProbabilityMeasure μw] (hπ : ∀ t, Measurable (closedLoopStep f (π t)))
    (hXs : MeasurableSet Xs) (hXr : MeasurableSet Xr) (hXr_sub : Xr ⊆ Xs)
    (hX₀ : X₀.Nonempty)
    (hcert : IsTimeVaryingPolicyReachAvoidCert f μw π Xs X₀ Xr H R α β γ) :
    VerifiesTimeVaryingReachAvoid f μw π Xs X₀ Xr (H : ℕ∞)
      (γ - (α H + ∑ i ∈ Finset.Icc 1 H, β i)) :=
  verifiesTimeVaryingReachAvoid_iff.mpr
    (reachAvoidProb_ge_of_isTimeVaryingPolicyReachAvoidCert hπ hXs hXr hXr_sub hX₀ hcert)

end TimeVaryingPolicyCertAPI

end TimeVaryingPolicyCertificates
end Papers.arxiv_2603_25816
end
