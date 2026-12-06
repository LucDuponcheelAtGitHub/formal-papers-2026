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
public import Papers.arxiv_2603_25816.ReachAvoidCertificates
public import Papers.arxiv_2603_25816.PolynomialDynamics
public import Papers.arxiv_2603_25816.MinMaxDuality
public import Papers.arxiv_2603_25816.SosCertificates
public import Papers.arxiv_2603_25816.SosSynthesis

import Papers.arxiv_2603_25816.NonnegPolynomials
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Stochastic Linear System Non-Vacuity Witnesses

Constructs concrete, non-degenerate intended-domain witnesses on a 1D discrete-time stochastic
linear system `x_{k+1} = (1 / 2) x_k + u_k + w_k` with symmetric two-atom disturbance
`w_k ~ (1 / 2) δ_{-1/4} + (1 / 2) δ_{1/4}`, compact safe set `Xs = [0, 3]`, target set
`Xr = [0, 1]`, initial interval `X₀ ⊆ Xs \ Xr`, and admissible control set `U = [-1/4, 1/4]`,
certifying strictly positive reach-avoid probability lower bounds across all main theorems of
Sections 4 and 5 of Mazouz, Laurenti, and Lahijanian (`arXiv:2603.25816v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2603_25816.benchDynamics`, `Papers.arxiv_2603_25816.benchNoise`,
  `Papers.arxiv_2603_25816.instIsProbabilityMeasureBenchNoise`,
  `Papers.arxiv_2603_25816.benchController`, `Papers.arxiv_2603_25816.benchSafeSet`,
  `Papers.arxiv_2603_25816.benchReachSet`, `Papers.arxiv_2603_25816.benchInitSet`,
  `Papers.arxiv_2603_25816.benchControlSet`, `Papers.arxiv_2603_25816.benchQuadCert`.
* `Papers.arxiv_2603_25816.witness_timeVarying_continuous_certificates`: joint non-vacuity
  witness for Theorem 3 (`H = 1`) and repaired Corollary 4 (`H = ⊤`) certifying `3 / 8 ≤ P_reach`.
* `Papers.arxiv_2603_25816.witness_timeInvariant_continuous_certificate`: joint non-vacuity
  witness for repaired Corollary 5 (`H = ⊤`) on compact `Xs = [0, 3]` certifying `1 / 24 ≤ P_reach`.
* `Papers.arxiv_2603_25816.witness_sos_verification_and_synthesis`: joint non-vacuity witness
  for repaired Theorem 6 / Remark 4 (`H ≥ 1`), repaired Corollary 7 (`H = ⊤`), repaired Lemmas 8–9
  (Slater strong duality on `[1, 3]` at order `d = 1`), and repaired Theorem 10 (`H = ⊤`) with
  non-constant quadratic SOS polynomial `R(x) = (1 / 9) (3 - x)^2` certifying `1 / 16 ≤ P_reach`.
* `Papers.arxiv_2603_25816.witness_timeVarying_policy_certificates_and_synthesis`: joint
  non-vacuity and non-degeneracy witness for time-varying polynomial feedback controller
  certificates (`IsTimeVaryingPolicyReachAvoidCertOn`, `IsTimeVaryingPolicySOSCertOn`,
  `VerifiesTimeVaryingReachAvoid`) and finite-horizon time-varying joint SOS synthesis
  (`IsTimeVaryingPolicySOSSynthesisCertOn`, `SynthesizesTimeVaryingReachAvoidController`) at `H = 2`
  with a genuinely time-varying controller `P 0 ≠ P 1` certifying `1 / 16 ≤ P_reach`.

## Source correspondence

* `arXiv:2603.25816v1`, `TAC/sections/4_reach.tex`, `TAC/sections/5_sos.tex`, and
  `TAC/sections/6_results.tex` (Section 6.1.1, 1D linear systems with bounded control
  `U = [-0.25, 0.25]`).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2603_25816

open MeasureTheory ProbabilityTheory MvPolynomial Filter Set Optimization.SumOfSquares
open scoped ENNReal Topology

/-! ### Shared 1D stochastic linear benchmark system -/

/-- 1D polynomial stochastic linear dynamics `f(x, u, w) = (1 / 2) x + u + w`. -/
@[nolint defsWithUnderscore]
noncomputable def benchDynamics : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℝ :=
  fun _ ↦ C (1 / 2 : ℝ) * X (Sum.inl 0) + X (Sum.inr (Sum.inl 0)) + X (Sum.inr (Sum.inr 0))

theorem benchDynamics_def : benchDynamics =
    fun _ ↦ C (1 / 2 : ℝ) * X (Sum.inl 0) + X (Sum.inr (Sum.inl 0)) + X (Sum.inr (Sum.inr 0)) := by
  rfl

/-- Symmetric two-atom disturbance measure `μw = (1 / 2) δ_{-1/4} + (1 / 2) δ_{1/4}`. -/
@[nolint defsWithUnderscore]
noncomputable def benchNoise : Measure (Fin 1 → ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (-1 / 4 : ℝ)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 4 : ℝ))

theorem benchNoise_def : benchNoise =
    (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (-1 / 4 : ℝ)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 4 : ℝ)) := by rfl

/-- The symmetric two-atom benchmark disturbance measure `benchNoise` is a probability measure. -/
instance instIsProbabilityMeasureBenchNoise : IsProbabilityMeasure benchNoise := ⟨by
  simp only [benchNoise_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1⟩

/-- Admissible polynomial state-feedback controller `P(x) = -1 / 4`. -/
@[nolint defsWithUnderscore]
noncomputable def benchController : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  fun _ ↦ C (-1 / 4 : ℝ)

theorem benchController_def : benchController = fun _ ↦ C (-1 / 4 : ℝ) := by rfl

/-- Compact safe set `Xs = [0, 3]` in `Fin 1 → ℝ`. -/
@[nolint defsWithUnderscore]
def benchSafeSet : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 3

theorem benchSafeSet_def :
    benchSafeSet = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 3 := by rfl

/-- Target reach set `Xr = [0, 1]` in `Fin 1 → ℝ`. -/
@[nolint defsWithUnderscore]
def benchReachSet : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1

theorem benchReachSet_def :
    benchReachSet = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by rfl

/-- Initial state set `X₀ = [5 / 4, 11 / 8] ⊆ Xs \ Xr`. -/
@[nolint defsWithUnderscore]
noncomputable def benchInitSet : Set (Fin 1 → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (5 / 4 : ℝ) (11 / 8)

theorem benchInitSet_def :
    benchInitSet = Set.pi Set.univ fun _ ↦ Set.Icc (5 / 4 : ℝ) (11 / 8) := by rfl

/-- Bounded control input set `U = [-1 / 4, 1 / 4]`. -/
@[nolint defsWithUnderscore]
noncomputable def benchControlSet : Set (Fin 1 → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Icc (-1 / 4 : ℝ) (1 / 4)

theorem benchControlSet_def :
    benchControlSet = Set.pi Set.univ fun _ ↦ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by rfl

/-- Non-constant quadratic SOS polynomial certificate `R(x) = (1 / 9) (3 - x₀)^2`. -/
@[nolint defsWithUnderscore]
noncomputable def benchQuadCert : MvPolynomial (Fin 1) ℝ :=
  C (1 / 9 : ℝ) * (C (3 : ℝ) - X 0) ^ 2

theorem benchQuadCert_def :
    benchQuadCert = C (1 / 9 : ℝ) * (C (3 : ℝ) - X 0) ^ 2 := by rfl

private lemma isSumSq_C_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsSumSq (C c : MvPolynomial (Fin n) ℝ) :=
  IsSquare.isSumSq ⟨C (Real.sqrt c), by rw [← map_mul, Real.mul_self_sqrt hc]⟩

private lemma integrable_eval_monomial_benchNoise :
    ∀ β : Fin 1 →₀ ℕ, Integrable (fun v ↦ eval v (monomial β (1 : ℝ))) benchNoise := fun β ↦
  integrable_eval_monomial_add_smul (c₁ := (1 / 2 : ℝ≥0∞)) (c₂ := (1 / 2 : ℝ≥0∞))
    (by simp) (by simp)
    (integrable_eval_monomial_dirac _ β) (integrable_eval_monomial_dirac _ β)

private lemma mem_benchSafeSet_iff {x : Fin 1 → ℝ} :
    x ∈ benchSafeSet ↔ 0 ≤ x 0 ∧ x 0 ≤ 3 := by
  simp [benchSafeSet_def, Pi.le_def]

private lemma mem_benchReachSet_iff {x : Fin 1 → ℝ} :
    x ∈ benchReachSet ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp [benchReachSet_def, Pi.le_def]

private lemma mem_benchInitSet_iff {x : Fin 1 → ℝ} :
    x ∈ benchInitSet ↔ 5 / 4 ≤ x 0 ∧ x 0 ≤ 11 / 8 := by
  simp [benchInitSet_def, Pi.le_def]

private lemma isCompact_benchSafeSet : IsCompact benchSafeSet :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurableSet_benchSafeSet : MeasurableSet benchSafeSet :=
  isCompact_benchSafeSet.measurableSet

private lemma measurableSet_benchReachSet : MeasurableSet benchReachSet :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).measurableSet

private lemma benchReachSet_subset_safe : benchReachSet ⊆ benchSafeSet := fun _ hx ↦
  mem_benchSafeSet_iff.mpr ⟨(mem_benchReachSet_iff.mp hx).1, by
    linarith [(mem_benchReachSet_iff.mp hx).2]⟩

private lemma benchInitSet_subset_sdiff : benchInitSet ⊆ benchSafeSet \ benchReachSet :=
  fun x hx ↦ by
    obtain ⟨h1, h2⟩ := mem_benchInitSet_iff.mp hx
    exact ⟨mem_benchSafeSet_iff.mpr ⟨by linarith, by linarith⟩,
      fun hxr ↦ by linarith [(mem_benchReachSet_iff.mp hxr).2]⟩

private lemma benchInitSet_nonempty : benchInitSet.Nonempty :=
  ⟨fun _ ↦ 5 / 4, mem_benchInitSet_iff.mpr ⟨le_rfl, by norm_num⟩⟩

private lemma integral_benchNoise (g : (Fin 1 → ℝ) → ℝ) :
    ∫ v, g v ∂benchNoise =
      (1 / 2 : ℝ) * g (fun _ ↦ (-1 / 4 : ℝ)) + (1 / 2 : ℝ) * g (fun _ ↦ (1 / 4 : ℝ)) := by
  have h1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (-1 / 4 : ℝ))) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ (1 / 4 : ℝ))) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [benchNoise_def, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private lemma benchClosedLoop_apply (x v : Fin 1 → ℝ) :
    evalPolyDynamics benchDynamics x (evalPolyController benchController x) v 0 =
      (1 / 2 : ℝ) * x 0 - 1 / 4 + v 0 := by
  simp only [evalPolyDynamics_apply, benchDynamics_def, evalPolyController_apply,
    benchController_def, map_add, map_mul, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
  ring

private lemma nextStateExpectation_bench (g : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) :
    nextStateExpectation (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) g x =
      (1 / 2 : ℝ) * g (fun _ ↦ (x 0 - 1) / 2) + (1 / 2 : ℝ) * g (fun _ ↦ x 0 / 2) := by
  rw [nextStateExpectation_apply, integral_benchNoise]
  have hneg : evalPolyDynamics benchDynamics x (evalPolyController benchController x)
      (fun _ ↦ (-1 / 4 : ℝ)) = fun _ ↦ (x 0 - 1) / 2 := by
    ext i; rw [Fin.eq_zero i, benchClosedLoop_apply]; ring
  have hpos : evalPolyDynamics benchDynamics x (evalPolyController benchController x)
      (fun _ ↦ (1 / 4 : ℝ)) = fun _ ↦ x 0 / 2 := by
    ext i; rw [Fin.eq_zero i, benchClosedLoop_apply]; ring
  rw [hneg, hpos]

private lemma staySafeDiffProb_bench_succ_zero {k : ℕ} {x : Fin 1 → ℝ} (hx : x ∈ benchInitSet) :
    staySafeDiffProb (evalPolyDynamics benchDynamics) benchNoise
      (evalPolyController benchController) benchSafeSet benchReachSet (k + 1) x = 0 := by
  have hmeas := measurable_closedLoopStep_evalPoly benchDynamics benchController
  rw [staySafeDiffProb_succ_of_mem_safe_diff hmeas measurableSet_benchSafeSet
    measurableSet_benchReachSet k (benchInitSet_subset_sdiff hx), nextStateExpectation_bench]
  obtain ⟨h1, h2⟩ := mem_benchInitSet_iff.mp hx
  have hmem1 : (fun _ : Fin 1 ↦ (x 0 - 1) / 2) ∈ benchReachSet :=
    mem_benchReachSet_iff.mpr ⟨by linarith, by linarith⟩
  have hmem2 : (fun _ : Fin 1 ↦ x 0 / 2) ∈ benchReachSet :=
    mem_benchReachSet_iff.mpr ⟨by linarith, by linarith⟩
  rw [staySafeDiffProb_of_notMem_safe_diff hmeas k (fun h ↦ h.2 hmem1),
    staySafeDiffProb_of_notMem_safe_diff hmeas k (fun h ↦ h.2 hmem2)]
  ring

private lemma tendsto_staySafeDiffProb_bench :
    ∀ x₀ ∈ benchInitSet, Tendsto (fun k ↦
      staySafeDiffProb (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchSafeSet benchReachSet k x₀) atTop (𝓝 0) := by
  intro x₀ hx₀
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact staySafeDiffProb_bench_succ_zero hx₀

/-! ### Section 4 non-vacuity witnesses: continuous certificates -/

/-- **Non-vacuity witness for Theorem 3 (`H = 1`) and repaired Corollary 4 (`H = ⊤`)**: on the
1D stochastic linear system `x_{k+1} = (1 / 2) x_k - 1 / 4 + w_k` with symmetric two-atom noise,
continuous time-varying certificates certify `3 / 8 ≤ reachAvoidProb` for both `H = 1` and
`H = ⊤`. -/
theorem witness_timeVarying_continuous_certificates :
    ∃ (R : (Fin 1 → ℝ) → ℕ → ℝ) (α β : ℕ → ℝ) (γ : ℝ),
      IsTimeVaryingReachAvoidCert (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet 1 R α β γ ∧
      IsTimeVaryingUnboundedCert (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet 0 R α β γ ∧
      γ - (α 1 + ∑ i ∈ Finset.Icc 1 1, β i) = 3 / 8 ∧
      VerifiesReachAvoid (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet (1 : ℕ∞)
        (3 / 8) ∧
      (3 / 8 : ℝ) ≤ reachAvoidProb (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchReachSet benchSafeSetᶜ benchInitSet ⊤ := by
  let r0 : ℝ → ℝ := fun t ↦ max 0 (min (1 / 2 + 2 * t) (1 / 2 + 2 * (1 - t)))
  let r1 : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * r0 ((t - 1) / 2) + (1 / 2 : ℝ) * r0 (t / 2)
  let R : (Fin 1 → ℝ) → ℕ → ℝ := fun x i ↦ if i = 0 then r0 (x 0) else r1 (x 0)
  let α : ℕ → ℝ := fun _ ↦ 1 / 2
  let β : ℕ → ℝ := fun _ ↦ 0
  let γ : ℝ := 7 / 8
  have hr0_cont : Continuous r0 := continuous_const.max <|
    (continuous_const.add (continuous_const.mul continuous_id)).min
      (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))
  have hr1_cont : Continuous r1 :=
    (continuous_const.mul (hr0_cont.comp ((continuous_id.sub continuous_const).div_const 2))).add
      (continuous_const.mul (hr0_cont.comp (continuous_id.div_const 2)))
  have hr0_nonneg : ∀ t, 0 ≤ r0 t := fun _ ↦ le_max_left _ _
  have hr0_le_three_halves : ∀ t, r0 t ≤ 3 / 2 := fun t ↦ max_le (by norm_num) <| by
    rcases le_total t (1 / 2) with ht | ht
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hr0_le_half_of_le_zero : ∀ t, t ≤ 0 → r0 t ≤ 1 / 2 := fun t ht ↦
    max_le (by norm_num) ((min_le_left _ _).trans (by linarith))
  have hr0_le_half_of_ge_one : ∀ t, 1 ≤ t → r0 t ≤ 1 / 2 := fun t ht ↦
    max_le (by norm_num) ((min_le_right _ _).trans (by linarith))
  have hR_cont : ∀ i, Continuous fun x : Fin 1 → ℝ ↦ R x i := fun i ↦ by
    by_cases hi : i = 0
    · rw [show (fun x : Fin 1 → ℝ ↦ R x i) = fun x ↦ r0 (x 0) from funext fun x ↦ by simp [R, hi]]
      exact hr0_cont.comp (continuous_apply 0)
    · rw [show (fun x : Fin 1 → ℝ ↦ R x i) = fun x ↦ r1 (x 0) from funext fun x ↦ by simp [R, hi]]
      exact hr1_cont.comp (continuous_apply 0)
  have hR_nonneg : ∀ i x, 0 ≤ R x i := fun i x ↦ by
    by_cases hi : i = 0
    · simpa [R, hi] using hr0_nonneg (x 0)
    · simp only [R, hi, ↓reduceIte, r1]; linarith [hr0_nonneg ((x 0 - 1) / 2), hr0_nonneg (x 0 / 2)]
  have hR_reach : ∀ i x, R x i ≤ 1 + α i := fun i x ↦ by
    by_cases hi : i = 0
    · simp only [R, hi, ↓reduceIte, α]; linarith [hr0_le_three_halves (x 0)]
    · simp only [R, hi, ↓reduceIte, r1, α]
      linarith [hr0_le_three_halves ((x 0 - 1) / 2), hr0_le_three_halves (x 0 / 2)]
  have hR_unsafe : ∀ i, ∀ x ∈ benchSafeSetᶜ, R x i ≤ α i := fun i x hx ↦ by
    have hnot : x 0 < 0 ∨ 3 < x 0 := by
      rw [Set.mem_compl_iff, mem_benchSafeSet_iff, not_and_or, not_le, not_le] at hx; exact hx
    by_cases hi : i = 0
    · simp only [R, hi, ↓reduceIte, α]
      rcases hnot with hlt | hgt
      · exact hr0_le_half_of_le_zero _ hlt.le
      · exact hr0_le_half_of_ge_one _ (by linarith)
    · simp only [R, hi, ↓reduceIte, r1, α]
      rcases hnot with hlt | hgt
      · linarith [hr0_le_half_of_le_zero _ (by linarith : (x 0 - 1) / 2 ≤ 0),
          hr0_le_half_of_le_zero _ (by linarith : x 0 / 2 ≤ 0)]
      · linarith [hr0_le_half_of_ge_one _ (by linarith : 1 ≤ (x 0 - 1) / 2),
          hr0_le_half_of_ge_one _ (by linarith : 1 ≤ x 0 / 2)]
  have hR0_sdiff : ∀ x ∈ benchSafeSet \ benchReachSet, R x 0 ≤ α 0 := fun x hx ↦ by
    have hgt : 1 < x 0 := by
      have h1 := (mem_benchSafeSet_iff.mp hx.1).1
      by_contra hle; exact hx.2 (mem_benchReachSet_iff.mpr ⟨h1, not_lt.mp hle⟩)
    simpa [R, α] using hr0_le_half_of_ge_one _ hgt.le
  have hstep1 : ∀ x ∈ benchSafeSet \ benchReachSet,
      R x 1 ≤ nextStateExpectation (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) (fun x' ↦ R x' 0) x := fun x _ ↦ by
    rw [nextStateExpectation_bench]; simp [R, r1]
  have hinit : ∀ x ∈ benchInitSet, γ ≤ R x 1 := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := mem_benchInitSet_iff.mp hx
    have hneg : 3 / 4 ≤ r0 ((x 0 - 1) / 2) :=
      le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)
    have hpos : 1 ≤ r0 (x 0 / 2) :=
      le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)
    simp only [R, one_ne_zero, ↓reduceIte, r1, γ]; linarith
  have hcert1 : IsTimeVaryingReachAvoidCert (evalPolyDynamics benchDynamics) benchNoise
      (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet 1 R α β γ := by
    rw [isTimeVaryingReachAvoidCert_iff]
    refine ⟨fun i _ ↦ hR_cont i, ⟨by norm_num, fun _ _ ↦ by norm_num, fun _ _ ↦ le_rfl⟩,
      fun i _ x ↦ hR_nonneg i x, fun i _ x _ ↦ hR_reach i x, fun i _ ↦ hR_unsafe i, hR0_sdiff,
      fun i hi x hx ↦ ?_, hinit⟩
    have hi1 : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
    subst hi1; simp only [Nat.sub_self, α, β]; linarith [hstep1 x hx]
  have hcertInf : IsTimeVaryingUnboundedCert (evalPolyDynamics benchDynamics) benchNoise
      (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet 0 R α β γ := by
    rw [isTimeVaryingUnboundedCert_iff]
    refine ⟨fun i _ ↦ hR_cont i,
      ⟨by norm_num, fun _ _ ↦ by norm_num, fun i hi ↦ by simp at hi⟩,
      fun i _ x ↦ hR_nonneg i x, fun i _ x _ ↦ hR_reach i x, fun i _ ↦ hR_unsafe i, hR0_sdiff,
      fun i hi ↦ by simp at hi, hstep1, hinit⟩
  have hbound : γ - (α 1 + ∑ i ∈ Finset.Icc 1 1, β i) = 3 / 8 := by simp [α, β, γ]; norm_num
  have hver := verifiesReachAvoid_of_isTimeVaryingReachAvoidCert
    (measurable_closedLoopStep_evalPoly benchDynamics benchController)
    measurableSet_benchSafeSet measurableSet_benchReachSet benchReachSet_subset_safe
    benchInitSet_nonempty hcert1
  rw [hbound] at hver
  have htop := reachAvoidProb_top_ge_of_isTimeVaryingUnboundedCert_sdiff
    (measurable_closedLoopStep_evalPoly benchDynamics benchController)
    measurableSet_benchSafeSet measurableSet_benchReachSet benchReachSet_subset_safe
    benchInitSet_subset_sdiff benchInitSet_nonempty hcertInf
  have htop' : (3 / 8 : ℝ) ≤ reachAvoidProb (evalPolyDynamics benchDynamics) benchNoise
      (evalPolyController benchController) benchReachSet benchSafeSetᶜ benchInitSet ⊤ := by
    have heq : γ - (α 0 + ∑ i ∈ Finset.Icc 1 0, β i) = 3 / 8 := by simp [α, γ]; norm_num
    rwa [heq] at htop
  exact ⟨R, α, β, γ, hcert1, hcertInf, hbound, hver, htop'⟩

/-- **Non-vacuity witness for repaired Corollary 5 (`H = ⊤` on compact `Xs`)**: a continuous
time-invariant certificate `R(x) = max 0 (min (1/2 + 2 x₀) (min (3/2) ((3 - x₀)/3)))` with
`α = 1 / 2`, `β = 0`, `γ = 13 / 24` certifies `1 / 24 ≤ reachAvoidProb` on `Xs = [0, 3]`. -/
theorem witness_timeInvariant_continuous_certificate :
    ∃ (R : (Fin 1 → ℝ) → ℝ) (α γ : ℝ),
      IsTimeInvariantReachAvoidCert (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet R α 0 γ ∧
      γ - α = 1 / 24 ∧
      (1 / 24 : ℝ) ≤ reachAvoidProb (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchReachSet benchSafeSetᶜ benchInitSet ⊤ := by
  let r : ℝ → ℝ := fun t ↦ max 0 (min (1 / 2 + 2 * t) (min (3 / 2) ((3 - t) / 3)))
  let R : (Fin 1 → ℝ) → ℝ := fun x ↦ r (x 0)
  have hr_cont : Continuous r := continuous_const.max <|
    (continuous_const.add (continuous_const.mul continuous_id)).min
      (continuous_const.min ((continuous_const.sub continuous_id).div_const 3))
  have hcert : IsTimeInvariantReachAvoidCert (evalPolyDynamics benchDynamics) benchNoise
      (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet R
      (1 / 2) 0 (13 / 24) := by
    rw [isTimeInvariantReachAvoidCert_iff]
    refine ⟨hr_cont.comp (continuous_apply 0), ⟨by norm_num, le_rfl, by norm_num⟩,
      fun _ ↦ le_max_left _ _,
      fun x _ ↦ max_le (by norm_num)
        (by linarith [min_le_right (1 / 2 + 2 * x 0) (min (3 / 2 : ℝ) ((3 - x 0) / 3)),
          min_le_left (3 / 2 : ℝ) ((3 - x 0) / 3)]),
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [Set.mem_compl_iff, mem_benchSafeSet_iff, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · exact max_le (by norm_num) ((min_le_left _ _).trans (by linarith))
      · exact max_le (by norm_num)
          ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
    · obtain ⟨hs, hnr⟩ := hx
      obtain ⟨_, hx3⟩ := mem_benchSafeSet_iff.mp hs
      have hx1 : 1 < x 0 := by
        by_contra hle; exact hnr (mem_benchReachSet_iff.mpr
          ⟨(mem_benchSafeSet_iff.mp hs).1, not_lt.mp hle⟩)
      rw [nextStateExpectation_bench]
      have hRx : R x ≤ (3 - x 0) / 3 :=
        max_le (by linarith) ((min_le_right _ _).trans (min_le_right _ _))
      have h1 : 1 / 2 ≤ R (fun _ ↦ (x 0 - 1) / 2) :=
        le_trans (le_min (by linarith) (le_min (by norm_num) (by linarith))) (le_max_right _ _)
      have h2 : (6 - x 0) / 6 ≤ R (fun _ ↦ x 0 / 2) :=
        le_trans (le_min (by linarith) (le_min (by linarith) (by linarith))) (le_max_right _ _)
      linarith
    · obtain ⟨h1, h2⟩ := mem_benchInitSet_iff.mp hx
      exact le_trans (le_min (by linarith) (le_min (by norm_num) (by linarith))) (le_max_right _ _)
  have htop := reachAvoidProb_top_ge_of_isTimeInvariantReachAvoidCert_of_isCompact
    (measurable_closedLoopStep_evalPoly benchDynamics benchController)
    isCompact_benchSafeSet measurableSet_benchReachSet benchReachSet_subset_safe
    benchInitSet_nonempty hcert rfl tendsto_staySafeDiffProb_bench
  have heq : (13 / 24 : ℝ) - 1 / 2 = 1 / 24 := by norm_num
  rw [heq] at htop
  exact ⟨R, 1 / 2, 13 / 24, hcert, heq, htop⟩

/-! ### Section 5 non-vacuity witnesses: SOS verification, Slater duality, and joint synthesis -/

private lemma polyHalfDegree_benchSbar :
    polyHalfDegree ((X (0 : Fin 1) - 1) * (C 3 - X 0) : MvPolynomial (Fin 1) ℝ) = 1 := by
  let p : MvPolynomial (Fin 1) ℝ := (X 0 - 1) * (C 3 - X 0)
  have hle : p.totalDegree ≤ 2 := by
    have hd1 : (X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [MvPolynomial.totalDegree_neg, totalDegree_one]; omega
    have hd2 : (C (3 : ℝ) - X (0 : Fin 1)).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]; refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [MvPolynomial.totalDegree_neg, totalDegree_X]
    exact (totalDegree_mul _ _).trans (by omega)
  have hge : 2 ≤ p.totalDegree := by
    have hcoeff : p.coeff (Finsupp.single 0 2) = -1 := by
      have hp : p = -(X (0 : Fin 1) ^ 2) + C 4 * X 0 - C 3 :=
        MvPolynomial.funext fun x ↦ by simp [p]; ring
      have hadd : ((-(X (0 : Fin 1) ^ 2) + C 4 * X 0 : MvPolynomial (Fin 1) ℝ)).coeff
          (Finsupp.single (0 : Fin 1) 2) =
          (-(X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ)).coeff (Finsupp.single (0 : Fin 1) 2) +
            (C (4 : ℝ) * X (0 : Fin 1)).coeff (Finsupp.single (0 : Fin 1) 2) := by simp
      rw [hp, MvPolynomial.coeff_sub, hadd, MvPolynomial.coeff_neg]
      have h2 : (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).coeff
          (Finsupp.single (0 : Fin 1) 2) = 1 := by
        rw [X_pow_eq_monomial, coeff_monomial]; simp
      have h1 : (C (4 : ℝ) * X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).coeff
          (Finsupp.single (0 : Fin 1) 2) = 0 := by
        rw [coeff_C_mul, coeff_X]; simp
      have h0 : (C (3 : ℝ) : MvPolynomial (Fin 1) ℝ).coeff
          (Finsupp.single (0 : Fin 1) 2) = 0 :=
        coeff_C_of_ne_zero (by simp) 3
      rw [h2, h1, h0]; norm_num
    have hmem : Finsupp.single (0 : Fin 1) 2 ∈ p.support :=
      mem_support_iff.mpr (by rw [hcoeff]; norm_num)
    simpa [Finsupp.degree_eq_sum] using le_totalDegree hmem
  have hdeg : p.totalDegree = 2 := le_antisymm hle hge
  rw [polyHalfDegree_def, hdeg]

private lemma isStrictlyMomentRelaxFeasible_benchSbar :
    ∃ y₀ : BoundedDegreeIndex (Fin 1) 2 → ℝ,
      IsStrictlyMomentRelaxFeasible 1
        (![(X (0 : Fin 1) - C 1) * (C 3 - X 0)] : Fin 1 → MvPolynomial (Fin 1) ℝ) y₀ := by
  let hsbar : Fin 1 → MvPolynomial (Fin 1) ℝ := ![(X 0 - C 1) * (C 3 - X 0)]
  let x₁ : Fin 1 → ℝ := fun _ ↦ 3 / 2; let x₂ : Fin 1 → ℝ := fun _ ↦ 5 / 2
  let y₀ : BoundedDegreeIndex (Fin 1) 2 → ℝ := fun α ↦
    (1 / 2 : ℝ) * eval x₁ (monomial α.1 1) + (1 / 2 : ℝ) * eval x₂ (monomial α.1 1)
  have hlin : ∀ {p : MvPolynomial (Fin 1) ℝ}, p.totalDegree ≤ 2 →
      truncatedRieszMap 1 y₀ p = (1 / 2 : ℝ) * eval x₁ p + (1 / 2 : ℝ) * eval x₂ p := by
    intro p hp
    have hsplit : truncatedRieszMap 1 y₀ p =
        (1 / 2 : ℝ) * truncatedRieszMap 1 (fun α ↦ eval x₁ (monomial α.1 1)) p +
          (1 / 2 : ℝ) * truncatedRieszMap 1 (fun α ↦ eval x₂ (monomial α.1 1)) p := by
      simp only [truncatedRieszMap_def, y₀, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, truncatedRieszMap_eval_of_totalDegree_le (d := 1) hp,
      truncatedRieszMap_eval_of_totalDegree_le (d := 1) hp]
  refine ⟨y₀, isStrictlyMomentRelaxFeasible_iff.mpr ⟨by simp [y₀]; norm_num, ?_, fun j ↦ ?_⟩⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (momentMatrix_isHermitian 1 _) fun c hc ↦ ?_
    rw [star_trivial, dotProduct_momentMatrix_mulVec]
    let q : MvPolynomial (Fin 1) ℝ := ∑ α : BoundedDegreeIndex (Fin 1) 1, C (c α) * monomial α.1 1
    have hq_deg : (q ^ 2).totalDegree ≤ 2 := (totalDegree_pow _ _).trans (by
      have hq1 : q.totalDegree ≤ 1 := (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ ↦
        (totalDegree_mul _ _).trans
          (by rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le _ _).trans α.2))
      omega)
    rw [show (∑ α : BoundedDegreeIndex (Fin 1) 1, C (c α) * monomial α.1 1) ^ 2 = q ^ 2 from rfl,
      hlin hq_deg, map_pow, map_pow]
    by_contra hnp
    have hsq1 : eval x₁ q = 0 := by nlinarith [sq_nonneg (eval x₁ q), sq_nonneg (eval x₂ q)]
    have hsq2 : eval x₂ q = 0 := by nlinarith [sq_nonneg (eval x₁ q), sq_nonneg (eval x₂ q)]
    let α₀ : BoundedDegreeIndex (Fin 1) 1 := ⟨0, by simp⟩
    let α₁ : BoundedDegreeIndex (Fin 1) 1 := ⟨Finsupp.single 0 1, by simp⟩
    have huniv : (Finset.univ : Finset (BoundedDegreeIndex (Fin 1) 1)) = {α₀, α₁} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hdeg : α.1 0 ≤ 1 := by
        have := α.2; rwa [Finsupp.degree_eq_sum, Fin.sum_univ_one] at this
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
      · left; exact Subtype.ext (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simpa [α₀] using h0)
      · right; exact Subtype.ext (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simpa [α₁] using h1)
    have hne : α₀ ≠ α₁ := fun h ↦ by
      have := congrArg (fun β : BoundedDegreeIndex (Fin 1) 1 ↦ β.1 0) h; simp [α₀, α₁] at this
    have hev : ∀ x : Fin 1 → ℝ, eval x q = c α₀ + c α₁ * x 0 := fun x ↦ by
      change eval x (∑ α ∈ Finset.univ, C (c α) * monomial α.1 1) = _
      rw [huniv, Finset.sum_pair hne]; simp [α₀, α₁, eval_monomial]
    rw [hev x₁] at hsq1; rw [hev x₂] at hsq2; apply hc; ext α; simp only [Pi.zero_apply]
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ α) with rfl | hmem'
    · dsimp [x₁, x₂] at hsq1 hsq2; linarith
    · rw [Finset.mem_singleton.mp hmem']; dsimp [x₁, x₂] at hsq1 hsq2; linarith
  · fin_cases j
    dsimp [hsbar]
    rw [polyHalfDegree_benchSbar]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (localizingMatrix_isHermitian 0 _ _) fun c hc ↦ ?_
    rw [star_trivial, dotProduct_localizingMatrix_mulVec]
    let α₀ : BoundedDegreeIndex (Fin 1) 0 := ⟨0, by simp⟩
    have huniv : (Finset.univ : Finset (BoundedDegreeIndex (Fin 1) 0)) = {α₀} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext ((Finsupp.degree_eq_zero_iff α.1).mp (by have := α.2; omega))
    rw [show (∑ α : BoundedDegreeIndex (Fin 1) 0, C (c α) * monomial α.1 (1 : ℝ)) = C (c α₀) by
      rw [huniv, Finset.sum_singleton]; simp [α₀]]
    have hc0 : c α₀ ≠ 0 := fun h0 ↦ hc <| funext fun α ↦ by
      have hα : α ∈ ({α₀} : Finset (BoundedDegreeIndex (Fin 1) 0)) := huniv ▸ Finset.mem_univ α
      rw [Finset.mem_singleton.mp hα, h0]; rfl
    have hg_deg : ((X (0 : Fin 1) - 1) * (C 3 - X 0) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 2 :=
      (totalDegree_le_two_mul_polyHalfDegree _).trans (by rw [polyHalfDegree_benchSbar])
    rw [show ((X (0 : Fin 1) - 1) * (C 3 - X 0)) * C (c α₀) ^ 2 =
        (c α₀ ^ 2) • ((X (0 : Fin 1) - 1) * (C 3 - X 0)) by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]; ring,
      map_smul, smul_eq_mul, hlin hg_deg]
    have hpos : 0 < c α₀ ^ 2 := sq_pos_of_ne_zero hc0
    have hval : (1 / 2 : ℝ) * eval x₁ ((X (0 : Fin 1) - 1) * (C 3 - X 0)) +
        (1 / 2 : ℝ) * eval x₂ ((X (0 : Fin 1) - 1) * (C 3 - X 0)) = 3 / 4 := by
      simp [x₁, x₂]; norm_num
    nlinarith

/-- **Unified non-vacuity witness for Section 5 (Theorem 6 / Remark 4, Corollary 7, Lemmas 8–9,
and Theorem 10)**: on the compact invariant domain `X = [0, 4]` with compact `Xs = [0, 3]`,
`Xr = [0, 1]`, `X₀ = [5 / 4, 11 / 8]`, `U = [-1 / 4, 1 / 4]`, non-constant quadratic SOS
certificate `R(x) = (1 / 9) (3 - x₀)^2`, and admissible controller `P(x) = -1 / 4`:
1. `R` satisfies `IsTimeVaryingSOSCertOn` for every `H ≥ 1` and certifies `1 / 16 ≤ P_reach(H)`.
2. `R` satisfies `IsTimeInvariantSOSCertOn` with `β = 0` and certifies `1 / 16 ≤ P_reach(⊤)`.
3. Slater strict feasibility holds on `hsbar = ![(x₀ - 1)(3 - x₀)]` at order `d = 1`, yielding
   zero moment–SOS duality gap (`sosMaxLowerBound = momentMinVal ≥ 0`).
4. `(P, R)` satisfies `IsTimeInvariantSOSSynthesisCertOn` at order `d = 1` and solves Problem 2
   (`SynthesizesReachAvoidController` at `H = ⊤` with threshold `1 / 16 > 0`). -/
theorem witness_sos_verification_and_synthesis :
    let hX : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0 * (C 4 - X 0)]
    let hr : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0 * (C 1 - X 0)]
    let hu : Fin 1 → MvPolynomial (Fin 1) ℝ := ![(X 0 - C 3) * (C 4 - X 0)]
    let hsbar : Fin 1 → MvPolynomial (Fin 1) ℝ := ![(X 0 - C 1) * (C 3 - X 0)]
    let h₀ : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C (5 / 4), C (11 / 8) - X 0]
    let αtv : ℕ → ℝ := fun i ↦ if i = 0 then 4 / 9 else 1 / 9
    (∀ H ≥ 1, IsTimeVaryingSOSCertOn benchDynamics benchNoise benchController
        hX hr hu hsbar h₀ H (fun _ ↦ benchQuadCert) αtv 0 (25 / 144) ∧
      VerifiesReachAvoid (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet (H : ℕ∞)
        (1 / 16)) ∧
    (IsTimeInvariantSOSCertOn benchDynamics benchNoise benchController
        hX hr hu hsbar h₀ benchQuadCert (1 / 9) 0 (25 / 144) ∧
      VerifiesReachAvoid (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet ⊤ (1 / 16)) ∧
    (sosMaxLowerBound 1 hsbar
        (substControllerPoly benchController (synthesisStepPoly benchDynamics benchNoise
          benchQuadCert)) =
      momentMinVal 1 hsbar
        (substControllerPoly benchController (synthesisStepPoly benchDynamics benchNoise
          benchQuadCert))) ∧
    (IsTimeInvariantSOSSynthesisCertOn benchDynamics benchNoise 1
        hX hr hu hsbar h₀ benchControlSet benchController benchQuadCert (1 / 9) 0 (25 / 144) 0 ∧
      SynthesizesReachAvoidController (evalPolyDynamics benchDynamics) benchNoise benchControlSet
        benchSafeSet benchInitSet benchReachSet ⊤ (1 / 16)
        (evalPolyController benchController)) := by
  intro hX hr hu hsbar h₀ αtv
  have hmom := integrable_eval_monomial_benchNoise
  have hR_sos : IsSumSq benchQuadCert := by
    rw [benchQuadCert_def]
    exact (isSumSq_C_of_nonneg (by norm_num)).mul (IsSquare.sq _).isSumSq
  have hRX : ∃ LX : Fin 1 → MvPolynomial (Fin 1) ℝ,
      (∀ j, IsSumSq (LX j)) ∧ IsSumSq (benchQuadCert - sosDot LX hX) :=
    ⟨0, fun _ ↦ IsSumSq.zero, by simp [sosDot_def, hR_sos]⟩
  have hRr_at : ∀ a : ℝ, 1 / 9 ≤ a →
      ∃ Lr : Fin 1 → MvPolynomial (Fin 1) ℝ,
        (∀ j, IsSumSq (Lr j)) ∧ IsSumSq (-benchQuadCert + C (1 + a) - sosDot Lr hr) := fun a ha ↦ by
    refine ⟨![C (2 / 3)], fun j ↦ by fin_cases j; exact isSumSq_C_of_nonneg (by norm_num), ?_⟩
    have heq : -benchQuadCert + C (1 + a) - sosDot ![C (2 / 3)] hr =
        C (5 / 9) * X 0 ^ 2 + C (a) := MvPolynomial.funext fun x ↦ by
      simp [benchQuadCert_def, eval_sosDot, hr]; ring
    rw [heq]
    exact ((isSumSq_C_of_nonneg (by norm_num)).mul (IsSquare.sq _).isSumSq).add
      (isSumSq_C_of_nonneg (by linarith))
  have hRu_at : ∀ a : ℝ, 1 / 9 ≤ a →
      ∃ Lu : Fin 1 → MvPolynomial (Fin 1) ℝ,
        (∀ j, IsSumSq (Lu j)) ∧ IsSumSq (-benchQuadCert + C a - sosDot Lu hu) := fun a ha ↦ by
    refine ⟨![C (2 / 9)], fun j ↦ by fin_cases j; exact isSumSq_C_of_nonneg (by norm_num), ?_⟩
    have heq : -benchQuadCert + C a - sosDot ![C (2 / 9)] hu =
        C (1 / 9) * (X 0 - C 4) ^ 2 + C (a - 1 / 9) := MvPolynomial.funext fun x ↦ by
      simp [benchQuadCert_def, eval_sosDot, hu]; ring
    rw [heq]
    exact ((isSumSq_C_of_nonneg (by norm_num)).mul (IsSquare.sq _).isSumSq).add
      (isSumSq_C_of_nonneg (by linarith))
  have hstep0 : ∃ Ls0 : Fin 1 → MvPolynomial (Fin 1) ℝ,
      (∀ j, IsSumSq (Ls0 j)) ∧ IsSumSq (-benchQuadCert + C (4 / 9) - sosDot Ls0 hsbar) := by
    refine ⟨![C (2 / 9)], fun j ↦ by fin_cases j; exact isSumSq_C_of_nonneg (by norm_num), ?_⟩
    have heq : -benchQuadCert + C (4 / 9) - sosDot ![C (2 / 9)] hsbar =
        C (1 / 9) * (X 0 - C 1) ^ 2 := MvPolynomial.funext fun x ↦ by
      simp [benchQuadCert_def, eval_sosDot, hsbar]; ring
    rw [heq]; exact (isSumSq_C_of_nonneg (by norm_num)).mul (IsSquare.sq _).isSumSq
  have hinit : ∃ L₀ : Fin 2 → MvPolynomial (Fin 1) ℝ,
      (∀ j, IsSumSq (L₀ j)) ∧ IsSumSq (benchQuadCert - C (25 / 144) - sosDot L₀ h₀) := by
    refine ⟨![0, C (5 / 18)], fun j ↦ by
      fin_cases j
      · exact IsSumSq.zero
      · exact isSumSq_C_of_nonneg (by norm_num), ?_⟩
    have heq : benchQuadCert - C (25 / 144) - sosDot ![0, C (5 / 18)] h₀ =
        C (1 / 9) * (X 0 - C (7 / 4)) ^ 2 + C (5 / 48) := MvPolynomial.funext fun x ↦ by
      simp [benchQuadCert_def, eval_sosDot, Fin.sum_univ_two, h₀]; ring
    rw [heq]
    exact ((isSumSq_C_of_nonneg (by norm_num)).mul (IsSquare.sq _).isSumSq).add
      (isSumSq_C_of_nonneg (by norm_num))
  have hexp_eq : polyNextExpectation benchDynamics benchController benchNoise benchQuadCert -
      benchQuadCert = C (-3 / 36) * X 0 ^ 2 + C (11 / 36) * X 0 + C (13 / 72) := by
    apply MvPolynomial.funext; intro x
    rw [map_sub, eval_polyNextExpectation benchDynamics benchController hmom benchQuadCert x,
      nextStateExpectation_bench]
    simp [benchQuadCert_def]; ring
  have hstep_gap : ∀ c : ℝ, c ≤ 49 / 144 →
      ∃ Ls : Fin 1 → MvPolynomial (Fin 1) ℝ,
        (∀ j, IsSumSq (Ls j)) ∧
        IsSumSq (-benchQuadCert +
          polyNextExpectation benchDynamics benchController benchNoise benchQuadCert -
          C c - sosDot Ls hsbar) := fun c hc ↦ by
    refine ⟨![C (1 / 9)], fun j ↦ by fin_cases j; exact isSumSq_C_of_nonneg (by norm_num), ?_⟩
    have heq : -benchQuadCert +
        polyNextExpectation benchDynamics benchController benchNoise benchQuadCert -
        C c - sosDot ![C (1 / 9)] hsbar =
        C (1 / 36) * (X 0 - C (5 / 2)) ^ 2 + C (49 / 144 - c) := by
      have hcomm : -benchQuadCert +
          polyNextExpectation benchDynamics benchController benchNoise benchQuadCert =
          polyNextExpectation benchDynamics benchController benchNoise benchQuadCert -
          benchQuadCert := by ring
      rw [hcomm, hexp_eq]
      exact MvPolynomial.funext fun x ↦ by simp [eval_sosDot, hsbar]; ring
    rw [heq]
    exact ((isSumSq_C_of_nonneg (by norm_num)).mul (IsSquare.sq _).isSumSq).add
      (isSumSq_C_of_nonneg (by linarith))
  have hX_mem : ∀ x : Fin 1 → ℝ, x ∈ basicClosedSet (Set.range hX) ↔ 0 ≤ x 0 ∧ x 0 ≤ 4 :=
    fun x ↦ by
      simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_one, hX, Matrix.cons_val_zero,
        map_mul, map_sub, eval_X, eval_C]
      constructor
      · intro h; by_contra hc; push Not at hc
        rcases lt_or_ge (x 0) 0 with hlt | hge
        · nlinarith
        · have := hc hge; nlinarith
      · rintro ⟨h1, h2⟩; nlinarith
  have hX₀_X : benchInitSet ⊆ basicClosedSet (Set.range hX) := fun x hx ↦
    (hX_mem x).mpr ⟨by linarith [(mem_benchInitSet_iff.mp hx).1],
      by linarith [(mem_benchInitSet_iff.mp hx).2]⟩
  have hXr_sub : benchReachSet ⊆ basicClosedSet (Set.range hr) := fun x hx ↦ by
    simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_one, hr, Matrix.cons_val_zero,
      map_mul, map_sub, eval_X, eval_C]
    obtain ⟨h1, h2⟩ := mem_benchReachSet_iff.mp hx; nlinarith
  have hXu_sub : basicClosedSet (Set.range hX) \ benchSafeSet ⊆ basicClosedSet (Set.range hu) :=
    fun x hx ↦ by
      obtain ⟨h0, h4⟩ := (hX_mem x).mp hx.1
      have hgt : 3 < x 0 := by
        by_contra hle; exact hx.2 (mem_benchSafeSet_iff.mpr ⟨h0, not_lt.mp hle⟩)
      simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_one, hu, Matrix.cons_val_zero,
        map_mul, map_sub, eval_X, eval_C]
      nlinarith
  have hXsbar_sub : benchSafeSet \ benchReachSet ⊆ basicClosedSet (Set.range hsbar) :=
    fun x hx ↦ by
      obtain ⟨h0, h3⟩ := mem_benchSafeSet_iff.mp hx.1
      have hgt : 1 < x 0 := by
        by_contra hle; exact hx.2 (mem_benchReachSet_iff.mpr ⟨h0, not_lt.mp hle⟩)
      simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_one, hsbar, Matrix.cons_val_zero,
        map_mul, map_sub, eval_X, eval_C]
      nlinarith
  have hX₀_sub : benchInitSet ⊆ basicClosedSet (Set.range h₀) := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := mem_benchInitSet_iff.mp hx
    simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_two, h₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, eval_X, eval_C, sub_nonneg]
    exact ⟨h1, h2⟩
  have hinv : ∀ x ∈ benchSafeSet \ benchReachSet, ∀ᵐ v ∂benchNoise,
      evalPolyDynamics benchDynamics x (evalPolyController benchController x) v ∈
        basicClosedSet (Set.range hX) := fun x hx ↦ by
    obtain ⟨h0, h3⟩ := mem_benchSafeSet_iff.mp hx.1
    have hgt : 1 < x 0 := by
      by_contra hle; exact hx.2 (mem_benchReachSet_iff.mpr ⟨h0, not_lt.mp hle⟩)
    have hm_pre : MeasurableSet {v | evalPolyDynamics benchDynamics x
        (evalPolyController benchController x) v ∉ basicClosedSet (Set.range hX)} :=
      (measurableSet_basicClosedSet_range hX).compl.preimage
        ((continuous_evalPolyDynamics benchDynamics).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
    rw [ae_iff, benchNoise_def, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Measure.dirac_apply' _ hm_pre, Measure.dirac_apply' _ hm_pre]
    have hmem1 : evalPolyDynamics benchDynamics x (evalPolyController benchController x)
        (fun _ ↦ (-1 / 4 : ℝ)) ∈ basicClosedSet (Set.range hX) :=
      (hX_mem _).mpr (by rw [benchClosedLoop_apply]; constructor <;> linarith)
    have hmem2 : evalPolyDynamics benchDynamics x (evalPolyController benchController x)
        (fun _ ↦ (1 / 4 : ℝ)) ∈ basicClosedSet (Set.range hX) :=
      (hX_mem _).mpr (by rw [benchClosedLoop_apply]; constructor <;> linarith)
    have hnot1 : (fun _ : Fin 1 ↦ (-1 / 4 : ℝ)) ∉ {v | evalPolyDynamics benchDynamics x
        (evalPolyController benchController x) v ∉ basicClosedSet (Set.range hX)} :=
      not_not.mpr hmem1
    have hnot2 : (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) ∉ {v | evalPolyDynamics benchDynamics x
        (evalPolyController benchController x) v ∉ basicClosedSet (Set.range hX)} :=
      not_not.mpr hmem2
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    simp
  have htv : ∀ H ≥ 1, IsTimeVaryingSOSCertOn benchDynamics benchNoise benchController
      hX hr hu hsbar h₀ H (fun _ ↦ benchQuadCert) αtv 0 (25 / 144) ∧
      VerifiesReachAvoid (evalPolyDynamics benchDynamics) benchNoise
        (evalPolyController benchController) benchSafeSet benchInitSet benchReachSet (H : ℕ∞)
        (1 / 16) := fun H hH ↦ by
    have hcert : IsTimeVaryingSOSCertOn benchDynamics benchNoise benchController
        hX hr hu hsbar h₀ H (fun _ ↦ benchQuadCert) αtv 0 (25 / 144) := by
      rw [isTimeVaryingSOSCertOn_iff]
      refine ⟨⟨by norm_num, fun i _ ↦ by dsimp [αtv]; split_ifs <;> norm_num, fun _ _ ↦ le_rfl⟩,
        fun _ _ ↦ hRX, fun i _ ↦ hRr_at _ (by dsimp [αtv]; split_ifs <;> norm_num),
        fun i _ ↦ hRu_at _ (by dsimp [αtv]; split_ifs <;> norm_num), hstep0, fun i hi ↦ ?_, hinit⟩
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hαi : αtv i = 1 / 9 := by simp [αtv, show i ≠ 0 by omega]
      have hdiff : αtv (i - 1) - αtv i ≤ 49 / 144 := by
        rw [hαi]; dsimp [αtv]; split_ifs <;> norm_num
      obtain ⟨Ls, hLs, hss⟩ := hstep_gap (αtv (i - 1) - αtv i) hdiff
      refine ⟨Ls, hLs, ?_⟩
      have heq : -benchQuadCert +
          polyNextExpectation benchDynamics benchController benchNoise benchQuadCert -
          C (αtv (i - 1)) + C (αtv i) + C ((0 : ℕ → ℝ) i) - sosDot Ls hsbar =
          -benchQuadCert +
          polyNextExpectation benchDynamics benchController benchNoise benchQuadCert -
          C (αtv (i - 1) - αtv i) - sosDot Ls hsbar :=
        MvPolynomial.funext fun x ↦ by simp; ring
      rwa [heq]
    have hver := verifiesReachAvoid_of_isTimeVaryingSOSCertOn benchDynamics benchNoise
      benchController hmom measurableSet_benchSafeSet measurableSet_benchReachSet
      benchReachSet_subset_safe hX₀_X benchInitSet_nonempty hXr_sub hXu_sub hXsbar_sub hX₀_sub
      hinv hcert
    have hval : (25 / 144 : ℝ) - (αtv H + ∑ i ∈ Finset.Icc 1 H, (0 : ℕ → ℝ) i) = 1 / 16 := by
      have hne : H ≠ 0 := by omega
      simp [αtv, hne]; norm_num
    rw [hval] at hver
    exact ⟨hcert, hver⟩
  have hti_cert : IsTimeInvariantSOSCertOn benchDynamics benchNoise benchController
      hX hr hu hsbar h₀ benchQuadCert (1 / 9) 0 (25 / 144) := by
    rw [isTimeInvariantSOSCertOn_iff]
    refine ⟨⟨by norm_num, le_rfl, by norm_num⟩, hRX, hRr_at _ le_rfl, hRu_at _ le_rfl, ?_, hinit⟩
    obtain ⟨Ls, hLs, hss⟩ := hstep_gap 0 (by norm_num)
    exact ⟨Ls, hLs, by simpa using hss⟩
  have hti_ver := verifiesReachAvoid_top_of_isTimeInvariantSOSCertOn_of_isCompact benchDynamics
    benchNoise benchController hmom isCompact_benchSafeSet measurableSet_benchReachSet
    benchReachSet_subset_safe hX₀_X benchInitSet_nonempty hXr_sub hXu_sub hXsbar_sub hX₀_sub
    hinv hti_cert rfl tendsto_staySafeDiffProb_bench
  have hti_eq : (25 / 144 : ℝ) - 1 / 9 = 1 / 16 := by norm_num
  rw [hti_eq] at hti_ver
  have hdeg_syn : (substControllerPoly benchController
      (synthesisStepPoly benchDynamics benchNoise benchQuadCert)).totalDegree ≤ 2 * 1 := by
    rw [substControllerPoly_synthesisStepPoly, hexp_eq]
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_C, zero_add]; exact (totalDegree_pow _ _).trans (by rw [totalDegree_X]))
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X]; omega)
    · rw [totalDegree_C]; omega
  obtain ⟨y₀, hy₀⟩ := isStrictlyMomentRelaxFeasible_benchSbar
  have hduality := sosMaxLowerBound_eq_momentMinVal_synthesis_of_slater (d := 1) hdeg_syn
    (fun j ↦ by fin_cases j; dsimp [hsbar]; rw [polyHalfDegree_benchSbar]) hy₀
  have hput : IsPutinarSOSLowerBound 1 hsbar
      (substControllerPoly benchController
        (synthesisStepPoly benchDynamics benchNoise benchQuadCert)) 0 := by
    rw [isPutinarSOSLowerBound_iff, substControllerPoly_synthesisStepPoly, hexp_eq]
    refine ⟨C (1 / 36) * (X 0 - C (5 / 2)) ^ 2 + C (49 / 144), ![C (1 / 9)], ?_, fun j ↦ ?_, ?_⟩
    · refine IsBoundedDegreeSOS.add ?_ (isBoundedDegreeSOS_C 1 (by norm_num))
      have hsq : IsBoundedDegreeSOS 1 ((C (1 / 6) * (X (0 : Fin 1) - C (5 / 2))) ^ 2) :=
        isBoundedDegreeSOS_sq <| (totalDegree_mul _ _).trans (by
          rw [totalDegree_C, zero_add, sub_eq_add_neg]
          refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
          rw [MvPolynomial.totalDegree_neg, totalDegree_C]; omega)
      have heq : C (1 / 36 : ℝ) * (X (0 : Fin 1) - C (5 / 2)) ^ 2 =
          (C (1 / 6) * (X (0 : Fin 1) - C (5 / 2))) ^ 2 :=
        MvPolynomial.funext fun x ↦ by simp; ring
      rwa [heq]
    · fin_cases j; dsimp [hsbar]; rw [polyHalfDegree_benchSbar]
      exact isBoundedDegreeSOS_C 0 (by norm_num)
    · exact MvPolynomial.funext fun x ↦ by simp [hsbar]; ring
  have hsyn_cert : IsTimeInvariantSOSSynthesisCertOn benchDynamics benchNoise 1
      hX hr hu hsbar h₀ benchControlSet benchController benchQuadCert (1 / 9) 0 (25 / 144) 0 := by
    rw [isTimeInvariantSOSSynthesisCertOn_iff]
    exact ⟨⟨by norm_num, le_rfl, by norm_num, by norm_num⟩,
      fun x i _ ↦ by
        rw [evalPolyController_apply, benchController_def, eval_C]
        exact ⟨le_rfl, by norm_num⟩,
      hRX, hRr_at _ le_rfl, hRu_at _ le_rfl, hinit, hput⟩
  have hsyn_sol :=
    synthesizesReachAvoidController_top_of_isTimeInvariantSOSSynthesisCertOn_of_isCompact
      benchDynamics benchNoise hmom isCompact_benchSafeSet measurableSet_benchReachSet
      benchReachSet_subset_safe hX₀_X benchInitSet_nonempty hXr_sub hXu_sub hXsbar_sub hX₀_sub
      hinv hsyn_cert rfl tendsto_staySafeDiffProb_bench
  rw [hti_eq] at hsyn_sol
  exact ⟨htv, ⟨hti_cert, hti_ver⟩, hduality, ⟨hsyn_cert, hsyn_sol⟩⟩

/-- **Non-vacuity and non-degeneracy witness for time-varying feedback policies (`H = 2`)**: on the
1D stochastic linear system `x_{k+1} = (1 / 2) x_k + u_k + w_k` with symmetric two-atom noise and
admissible control set `U = [-1 / 4, 1 / 4]`, the genuinely time-varying polynomial policy
`P 0 = 0`, `P t = -1 / 4` (`t ≥ 1`) satisfies `P 0 ≠ P 1` and simultaneously witnesses:
1. `IsTimeVaryingPolicySOSCertOn` and `IsTimeVaryingPolicyReachAvoidCertOn` on `[0, 4]` at `H = 2`,
   certifying `VerifiesTimeVaryingReachAvoid` at threshold `1 / 16 > 0`.
2. `IsTimeVaryingPolicySOSSynthesisCertOn` at Putinar order `d = 1` and `H = 2`, certifying
   `SynthesizesTimeVaryingReachAvoidController` at threshold `1 / 16 > 0`. -/
theorem witness_timeVarying_policy_certificates_and_synthesis :
    let hX : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0 * (C 4 - X 0)]
    let hr : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0 * (C 1 - X 0)]
    let hu : Fin 1 → MvPolynomial (Fin 1) ℝ := ![(X 0 - C 3) * (C 4 - X 0)]
    let hsbar : Fin 1 → MvPolynomial (Fin 1) ℝ := ![(X 0 - C 1) * (C 3 - X 0)]
    let h₀ : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0 - C (5 / 4), C (11 / 8) - X 0]
    let αtv : ℕ → ℝ := fun i ↦ if i = 0 then 4 / 9 else 1 / 9
    let P : ℕ → Fin 1 → MvPolynomial (Fin 1) ℝ :=
      fun t ↦ if t = 0 then (fun _ ↦ 0) else benchController
    P 0 ≠ P 1 ∧
    IsTimeVaryingPolicySOSCertOn benchDynamics benchNoise P
      hX hr hu hsbar h₀ 2 (fun _ ↦ benchQuadCert) αtv 0 (25 / 144) ∧
    IsTimeVaryingPolicyReachAvoidCertOn (evalPolyDynamics benchDynamics) benchNoise
      (fun t ↦ evalPolyController (P t)) (basicClosedSet (Set.range hX))
      benchSafeSet benchInitSet benchReachSet 2 (fun x _ ↦ eval x benchQuadCert) αtv 0 (25 / 144) ∧
    VerifiesTimeVaryingReachAvoid (evalPolyDynamics benchDynamics) benchNoise
      (fun t ↦ evalPolyController (P t)) benchSafeSet benchInitSet benchReachSet (2 : ℕ∞)
      (1 / 16) ∧
    IsTimeVaryingPolicySOSSynthesisCertOn benchDynamics benchNoise 1
      hX hr hu hsbar h₀ benchControlSet P 2 (fun _ ↦ benchQuadCert) αtv 0 (25 / 144) ∧
    SynthesizesTimeVaryingReachAvoidController (evalPolyDynamics benchDynamics) benchNoise
      benchControlSet benchSafeSet benchInitSet benchReachSet (2 : ℕ∞) (1 / 16)
      (fun t ↦ evalPolyController (P t)) := by
  intro hX hr hu hsbar h₀ αtv P
  have hmom := integrable_eval_monomial_benchNoise
  have hne : P 0 ≠ P 1 := by
    intro h
    have h0 := congrArg (fun q : Fin 1 → MvPolynomial (Fin 1) ℝ ↦ eval (0 : Fin 1 → ℝ) (q 0)) h
    simp [P, benchController_def] at h0
    norm_num at h0
  have hbc_cert := (witness_sos_verification_and_synthesis.1 2 (by omega)).1
  rw [isTimeVaryingSOSCertOn_iff] at hbc_cert
  rcases hbc_cert with ⟨hpar, hRX, hRr, hRu, hLs0, hstep_bc, hinit⟩
  have hU : ∀ t x, evalPolyController (P t) x ∈ benchControlSet := fun t x i _ ↦ by
    dsimp [P]
    split_ifs
    · simp [evalPolyController_apply]; norm_num
    · rw [evalPolyController_apply, benchController_def, eval_C]; exact ⟨le_rfl, by norm_num⟩
  have hexp0 : polyNextExpectation benchDynamics (fun _ ↦ (0 : MvPolynomial (Fin 1) ℝ)) benchNoise
      benchQuadCert - benchQuadCert =
      C (-1 / 12) * X 0 ^ 2 + C (1 / 3) * X 0 + C (1 / 144) := by
    apply MvPolynomial.funext; intro x
    rw [map_sub, eval_polyNextExpectation benchDynamics (fun _ ↦ 0) hmom benchQuadCert x,
      nextStateExpectation_apply, integral_benchNoise]
    have hneg : evalPolyDynamics benchDynamics x (evalPolyController (fun _ ↦ 0) x)
        (fun _ ↦ (-1 / 4 : ℝ)) 0 = (1 / 2 : ℝ) * x 0 - 1 / 4 := by
      simp [evalPolyDynamics_apply, benchDynamics_def, evalPolyController_apply]; ring
    have hpos : evalPolyDynamics benchDynamics x (evalPolyController (fun _ ↦ 0) x)
        (fun _ ↦ (1 / 4 : ℝ)) 0 = (1 / 2 : ℝ) * x 0 + 1 / 4 := by
      simp [evalPolyDynamics_apply, benchDynamics_def, evalPolyController_apply]
    simp only [benchQuadCert_def, map_add, map_mul, map_pow, map_sub, eval_C, eval_X, hneg, hpos]
    ring
  have hexp1 : polyNextExpectation benchDynamics benchController benchNoise benchQuadCert -
      benchQuadCert = C (-3 / 36) * X 0 ^ 2 + C (11 / 36) * X 0 + C (13 / 72) := by
    apply MvPolynomial.funext; intro x
    rw [map_sub, eval_polyNextExpectation benchDynamics benchController hmom benchQuadCert x,
      nextStateExpectation_bench]
    simp [benchQuadCert_def]; ring
  have hstep2_sos : ∃ Ls : Fin 1 → MvPolynomial (Fin 1) ℝ,
      (∀ j, IsSumSq (Ls j)) ∧
      IsSumSq (-benchQuadCert +
        polyNextExpectation benchDynamics (P 0) benchNoise benchQuadCert -
        C (αtv 1) + C (αtv 2) + C ((0 : ℕ → ℝ) 2) - sosDot Ls hsbar) := by
    refine ⟨![C (1 / 12)], fun j ↦ by fin_cases j; exact isSumSq_C_of_nonneg (by norm_num), ?_⟩
    have heq : -benchQuadCert +
        polyNextExpectation benchDynamics (P 0) benchNoise benchQuadCert -
        C (αtv 1) + C (αtv 2) + C ((0 : ℕ → ℝ) 2) - sosDot ![C (1 / 12)] hsbar =
        C (37 / 144) := by
      have hcomm : -benchQuadCert +
          polyNextExpectation benchDynamics (P 0) benchNoise benchQuadCert =
          polyNextExpectation benchDynamics (fun _ ↦ 0) benchNoise benchQuadCert -
          benchQuadCert := by simp [P]; ring
      rw [hcomm, hexp0]
      exact MvPolynomial.funext fun x ↦ by simp [αtv, eval_sosDot, hsbar]; ring
    rw [heq]; exact isSumSq_C_of_nonneg (by norm_num)
  have hsos_cert : IsTimeVaryingPolicySOSCertOn benchDynamics benchNoise P
      hX hr hu hsbar h₀ 2 (fun _ ↦ benchQuadCert) αtv 0 (25 / 144) := by
    rw [isTimeVaryingPolicySOSCertOn_iff]
    refine ⟨hpar, hRX, hRr, hRu, hLs0, fun i hi ↦ ?_, hinit⟩
    have hi_cases : i = 1 ∨ i = 2 := by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; omega
    rcases hi_cases with rfl | rfl
    · simpa [P, αtv, hsbar] using hstep_bc 1 (by decide)
    · simpa using hstep2_sos
  have hX_mem : ∀ x : Fin 1 → ℝ, x ∈ basicClosedSet (Set.range hX) ↔ 0 ≤ x 0 ∧ x 0 ≤ 4 :=
    fun x ↦ by
      simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_one, hX, Matrix.cons_val_zero,
        map_mul, map_sub, eval_X, eval_C]
      constructor
      · intro h; by_contra hc; push Not at hc
        rcases lt_or_ge (x 0) 0 with hlt | hge
        · nlinarith
        · have := hc hge; nlinarith
      · rintro ⟨h1, h2⟩; nlinarith
  have hX₀_X : benchInitSet ⊆ basicClosedSet (Set.range hX) := fun x hx ↦
    (hX_mem x).mpr ⟨by linarith [(mem_benchInitSet_iff.mp hx).1],
      by linarith [(mem_benchInitSet_iff.mp hx).2]⟩
  have hXr_sub : benchReachSet ⊆ basicClosedSet (Set.range hr) := fun x hx ↦ by
    simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_one, hr, Matrix.cons_val_zero,
      map_mul, map_sub, eval_X, eval_C]
    obtain ⟨h1, h2⟩ := mem_benchReachSet_iff.mp hx; nlinarith
  have hXu_sub : basicClosedSet (Set.range hX) \ benchSafeSet ⊆ basicClosedSet (Set.range hu) :=
    fun x hx ↦ by
      obtain ⟨h0, h4⟩ := (hX_mem x).mp hx.1
      have hgt : 3 < x 0 := by
        by_contra hle; exact hx.2 (mem_benchSafeSet_iff.mpr ⟨h0, not_lt.mp hle⟩)
      simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_one, hu, Matrix.cons_val_zero,
        map_mul, map_sub, eval_X, eval_C]
      nlinarith
  have hXsbar_sub : benchSafeSet \ benchReachSet ⊆ basicClosedSet (Set.range hsbar) :=
    fun x hx ↦ by
      obtain ⟨h0, h3⟩ := mem_benchSafeSet_iff.mp hx.1
      have hgt : 1 < x 0 := by
        by_contra hle; exact hx.2 (mem_benchReachSet_iff.mpr ⟨h0, not_lt.mp hle⟩)
      simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_one, hsbar, Matrix.cons_val_zero,
        map_mul, map_sub, eval_X, eval_C]
      nlinarith
  have hX₀_sub : benchInitSet ⊆ basicClosedSet (Set.range h₀) := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := mem_benchInitSet_iff.mp hx
    simp only [mem_basicClosedSet_range_iff, Fin.forall_fin_two, h₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_sub, eval_X, eval_C, sub_nonneg]
    exact ⟨h1, h2⟩
  have hinv : ∀ t, ∀ x ∈ benchSafeSet \ benchReachSet, ∀ᵐ v ∂benchNoise,
      evalPolyDynamics benchDynamics x (evalPolyController (P t) x) v ∈
        basicClosedSet (Set.range hX) := fun t x hx ↦ by
    obtain ⟨h0, h3⟩ := mem_benchSafeSet_iff.mp hx.1
    have hgt : 1 < x 0 := by
      by_contra hle; exact hx.2 (mem_benchReachSet_iff.mpr ⟨h0, not_lt.mp hle⟩)
    have hm_pre : MeasurableSet {v | evalPolyDynamics benchDynamics x
        (evalPolyController (P t) x) v ∉ basicClosedSet (Set.range hX)} :=
      (measurableSet_basicClosedSet_range hX).compl.preimage
        ((continuous_evalPolyDynamics benchDynamics).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
    rw [ae_iff, benchNoise_def, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Measure.dirac_apply' _ hm_pre, Measure.dirac_apply' _ hm_pre]
    have hbound : ∀ v : Fin 1 → ℝ, (-1 / 4 : ℝ) ≤ v 0 → v 0 ≤ 1 / 4 →
        evalPolyDynamics benchDynamics x (evalPolyController (P t) x) v ∈
          basicClosedSet (Set.range hX) := fun v hv1 hv2 ↦ by
      rw [hX_mem]
      have hu_mem := hU t x 0 (Set.mem_univ _)
      simp only [evalPolyDynamics_apply, benchDynamics_def, map_add, map_mul, eval_C, eval_X,
        Sum.elim_inl, Sum.elim_inr]
      constructor <;> linarith [hu_mem.1, hu_mem.2]
    have hnot1 : (fun _ : Fin 1 ↦ (-1 / 4 : ℝ)) ∉ {v | evalPolyDynamics benchDynamics x
        (evalPolyController (P t) x) v ∉ basicClosedSet (Set.range hX)} :=
      not_not.mpr (hbound _ le_rfl (by norm_num))
    have hnot2 : (fun _ : Fin 1 ↦ (1 / 4 : ℝ)) ∉ {v | evalPolyDynamics benchDynamics x
        (evalPolyController (P t) x) v ∉ basicClosedSet (Set.range hX)} :=
      not_not.mpr (hbound _ (by norm_num) le_rfl)
    rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2]
    simp
  have hcont_cert := isTimeVaryingPolicyReachAvoidCertOn_of_isTimeVaryingPolicySOSCertOn
    benchDynamics benchNoise P hmom hXr_sub hXu_sub hXsbar_sub hX₀_sub hsos_cert
  have hval_eq : (25 / 144 : ℝ) - (αtv 2 + ∑ i ∈ Finset.Icc 1 2, (0 : ℕ → ℝ) i) = 1 / 16 := by
    simp [αtv]; norm_num
  have hver := verifiesTimeVaryingReachAvoid_of_isTimeVaryingPolicySOSCertOn
    benchDynamics benchNoise P hmom measurableSet_benchSafeSet measurableSet_benchReachSet
    benchReachSet_subset_safe hX₀_X benchInitSet_nonempty hXr_sub hXu_sub hXsbar_sub hX₀_sub
    hinv hsos_cert
  rw [hval_eq] at hver
  have hput1 : IsPutinarSOSLowerBound 1 hsbar
      (substControllerPoly (P 1)
        (openLoopNextExpectation benchDynamics benchNoise benchQuadCert -
          rename Sum.inr benchQuadCert))
      (αtv 0 - αtv 1 - (0 : ℕ → ℝ) 1) := by
    rw [isPutinarSOSLowerBound_iff]
    have hsub : substControllerPoly (P 1)
        (openLoopNextExpectation benchDynamics benchNoise benchQuadCert -
          rename Sum.inr benchQuadCert) =
        polyNextExpectation benchDynamics benchController benchNoise benchQuadCert -
          benchQuadCert := by
      have hP1 : P 1 = benchController := by simp [P]
      have hdef : openLoopNextExpectation benchDynamics benchNoise benchQuadCert -
          rename Sum.inr benchQuadCert =
          synthesisStepPoly benchDynamics benchNoise benchQuadCert :=
        (congrFun (synthesisStepPoly_def benchDynamics benchNoise) benchQuadCert).symm
      rw [hP1, hdef, substControllerPoly_synthesisStepPoly]
    rw [hsub, hexp1]
    refine ⟨C (1 / 36) * (X 0 - C (5 / 2)) ^ 2 + C (1 / 144), ![C (1 / 9)], ?_, fun j ↦ ?_, ?_⟩
    · refine IsBoundedDegreeSOS.add ?_ (isBoundedDegreeSOS_C 1 (by norm_num))
      have hsq : IsBoundedDegreeSOS 1 ((C (1 / 6) * (X (0 : Fin 1) - C (5 / 2))) ^ 2) :=
        isBoundedDegreeSOS_sq <| (totalDegree_mul _ _).trans (by
          rw [totalDegree_C, zero_add, sub_eq_add_neg]
          refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
          rw [MvPolynomial.totalDegree_neg, totalDegree_C]; omega)
      have heq : C (1 / 36 : ℝ) * (X (0 : Fin 1) - C (5 / 2)) ^ 2 =
          (C (1 / 6) * (X (0 : Fin 1) - C (5 / 2))) ^ 2 :=
        MvPolynomial.funext fun x ↦ by simp; ring
      rwa [heq]
    · fin_cases j; dsimp [hsbar]; rw [polyHalfDegree_benchSbar]
      exact isBoundedDegreeSOS_C 0 (by norm_num)
    · exact MvPolynomial.funext fun x ↦ by simp [αtv, hsbar]; ring
  have hput2 : IsPutinarSOSLowerBound 1 hsbar
      (substControllerPoly (P 0)
        (openLoopNextExpectation benchDynamics benchNoise benchQuadCert -
          rename Sum.inr benchQuadCert))
      (αtv 1 - αtv 2 - (0 : ℕ → ℝ) 2) := by
    rw [isPutinarSOSLowerBound_iff]
    have hsub : substControllerPoly (P 0)
        (openLoopNextExpectation benchDynamics benchNoise benchQuadCert -
          rename Sum.inr benchQuadCert) =
        polyNextExpectation benchDynamics (fun _ ↦ 0) benchNoise benchQuadCert -
          benchQuadCert := by
      have hP0 : P 0 = fun _ ↦ 0 := by simp [P]
      have hdef : openLoopNextExpectation benchDynamics benchNoise benchQuadCert -
          rename Sum.inr benchQuadCert =
          synthesisStepPoly benchDynamics benchNoise benchQuadCert :=
        (congrFun (synthesisStepPoly_def benchDynamics benchNoise) benchQuadCert).symm
      rw [hP0, hdef, substControllerPoly_synthesisStepPoly]
    rw [hsub, hexp0]
    refine ⟨C (37 / 144), ![C (1 / 12)], isBoundedDegreeSOS_C 1 (by norm_num), fun j ↦ ?_, ?_⟩
    · fin_cases j; dsimp [hsbar]; rw [polyHalfDegree_benchSbar]
      exact isBoundedDegreeSOS_C 0 (by norm_num)
    · exact MvPolynomial.funext fun x ↦ by simp [αtv, hsbar]; ring
  have hsyn_cert : IsTimeVaryingPolicySOSSynthesisCertOn benchDynamics benchNoise 1
      hX hr hu hsbar h₀ benchControlSet P 2 (fun _ ↦ benchQuadCert) αtv 0 (25 / 144) := by
    rw [isTimeVaryingPolicySOSSynthesisCertOn_iff]
    refine ⟨hpar, hU, hRX, hRr, hRu, hLs0, fun i hi ↦ ?_, hinit⟩
    have hi_cases : i = 1 ∨ i = 2 := by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hi; omega
    rcases hi_cases with rfl | rfl
    · exact hput1
    · exact hput2
  have hsyn_sol :=
    synthesizesTimeVaryingReachAvoidController_of_isTimeVaryingPolicySOSSynthesisCertOn
    benchDynamics benchNoise hmom measurableSet_benchSafeSet measurableSet_benchReachSet
    benchReachSet_subset_safe hX₀_X benchInitSet_nonempty hXr_sub hXu_sub hXsbar_sub hX₀_sub
    hinv hsyn_cert
  rw [hval_eq] at hsyn_sol
  exact ⟨hne, hsos_cert, hcont_cert, hver, hsyn_cert, hsyn_sol⟩

end Papers.arxiv_2603_25816
end
