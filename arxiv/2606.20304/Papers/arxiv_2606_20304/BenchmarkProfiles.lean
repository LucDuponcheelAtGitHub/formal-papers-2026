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

public import PaperLib.Optimization.FirstOrder.LogProfile
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Benchmarking, Stopping Criteria, Initial-Point Shift, and Profiles

Formalization of the numerical benchmarking protocol from Morteza Kimiaei and Saman
Babaie-Kafaki, *Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy
Derivative-Free Optimization Problems in High Dimensions*
(`DMADFO.tex`, Section 4): stopping criteria (`qualityRatio`,
`IsSolved`), canonical solver limits and noise levels, experimental instance counts, the shifted
initial point `initialShiftVec`, and the Moré–Wild data profile and Dolan–Moré performance profile
built on `Optimization.dataProfile` and `MonotoneEquation.perfProfile`.

## Main declarations

- **Stopping criteria & benchmark configuration**: `qualityRatio`, `qualityRatio_def`,
  `qualityRatio_self_fOpt`, `qualityRatio_self_f0`, `qualityRatio_nonneg`, `qualityRatio_le_one`,
  `qualityRatio_mono_left`, `IsSolved`, `isSolved_iff`, `isSolved_mono_eps`,
  `isSolved_mono_evals`, `not_isSolved_of_nfmax_le`, `not_isSolved_of_secmax_le`,
  `benchSecMax`, `benchNfMax`, `benchTol`, `benchNoiseLevels`, `dmadfo_paper_instance_counts`.
- **Initial points & shift discrepancy**: `initialShiftVec`, `initialShiftVec_def`,
  `initialShiftVec_apply`, `initialShiftVec_two_zero`, `initialShiftVec_two_one`,
  `initialShiftVec_ne_zero`, `norm_sq_initialShiftVec_two`, `shiftedEvalInit`,
  `shiftedEvalIter`, `shiftedEvalIter_zero_eq`, `shiftedFromZeroEvalIter`,
  `initialPoint_shift_discrepancy_fin2`, `initialPoint_shift_discrepancy_fin2_witness`.
- **Data & performance profiles**: `dmadfoCostRatio`, `dmadfoCostRatio_def`,
  `dmadfoDataProfile`, `dmadfoDataProfile_def`, `dmadfoDataProfile_nonneg`,
  `dmadfoDataProfile_le_one`, `dmadfoDataProfile_mono`, `dmadfoDataProfile_le_solvedFraction`,
  `dmadfoDataProfile_eq_solvedFraction_of_forall_le`,
  `dmadfoDataProfile_eq_solvedFraction_of_isSolved`, `dmadfoPerfRatio`, `dmadfoPerfRatio_def`,
  `dmadfoPerfProfile`, `dmadfoPerfProfile_def`, `dmadfoPerfProfile_nonneg`,
  `dmadfoPerfProfile_le_one`, `dmadfoPerfProfile_mono`, `dmadfoPerfProfile_one_eq`,
  `dmadfoPerfProfile_le_solvedFraction`, `dmadfoPerfProfile_eq_solvedFraction_of_forall_le`,
  `dmadfoPerfProfile_at_maxSolvedPerfRatio_eq`.
- **Concrete benchmark witness**: `dmadfoWitnessDim`, `dmadfoWitnessFOpt`, `dmadfoWitnessF0`,
  `dmadfoWitnessFs`, `dmadfoWitnessEvals`, `dmadfoWitnessTime`, `dmadfoWitnessSolves`,
  `dmadfo_profiles_fin2_witness`.

## Source correspondence

Anchored to `DMADFO.tex`, Section 4 (lines 1070–1337):
- Stopping criteria (Eq. (4.1), lines 1103–1123): `qualityRatio`, `IsSolved`, `benchSecMax`,
  `benchNfMax`, `benchTol`.
- Noisy test functions & experimental counts (lines 1125–1155, 1205–1225, 1273–1312):
  `benchNoiseLevels`, `dmadfo_paper_instance_counts`.
- Initial points (lines 1157–1180): `initialShiftVec`, `shiftedEvalInit`, `shiftedEvalIter`,
  `shiftedFromZeroEvalIter`, `initialPoint_shift_discrepancy_fin2`,
  `initialPoint_shift_discrepancy_fin2_witness`.
- Data and performance profiles (Eq. (4.2), Eq. (4.3), lines 1182–1193):
  `dmadfoCostRatio`, `dmadfoDataProfile`, `dmadfoPerfRatio`, `dmadfoPerfProfile`,
  `dmadfoPerfProfile_one_eq`, `dmadfoPerfProfile_at_maxSolvedPerfRatio_eq`.
-/

public section

namespace Papers.arxiv_2606_20304

open Optimization

/-! ### Section 1: Stopping Criteria and Benchmark Configuration -/

section StoppingCriteria

/-- Benchmarking quality ratio `q_s := (f_s - f_opt) / (f_0 - f_opt)`. -/
@[expose] noncomputable def qualityRatio (fOpt f0 fs : ℝ) : ℝ := (fs - fOpt) / (f0 - fOpt)

/-- Definitional equation for `qualityRatio`. -/
theorem qualityRatio_def (fOpt f0 fs : ℝ) :
    qualityRatio fOpt f0 fs = (fs - fOpt) / (f0 - fOpt) := rfl

/-- At the best known value `fs = fOpt`, the quality ratio vanishes. -/
@[simp]
theorem qualityRatio_self_fOpt (fOpt f0 : ℝ) : qualityRatio fOpt f0 fOpt = 0 := by
  rw [qualityRatio_def, sub_self, zero_div]

/-- At the common initial value `fs = f0`, the quality ratio equals `1` whenever `fOpt < f0`. -/
theorem qualityRatio_self_f0 {fOpt f0 : ℝ} (hgap : fOpt < f0) :
    qualityRatio fOpt f0 f0 = 1 := by
  rw [qualityRatio_def, div_self (sub_pos.2 hgap).ne']

/-- Nonnegativity of `qualityRatio` when `fOpt < f0` and `fOpt ≤ fs`. -/
theorem qualityRatio_nonneg {fOpt f0 fs : ℝ} (hgap : fOpt < f0) (hopt : fOpt ≤ fs) :
    0 ≤ qualityRatio fOpt f0 fs := by
  rw [qualityRatio_def]
  exact div_nonneg (sub_nonneg.2 hopt) (sub_pos.2 hgap).le

/-- Monotonicity of `qualityRatio` in the obtained objective value `fs` when `fOpt < f0`. -/
theorem qualityRatio_mono_left {fOpt f0 fs₁ fs₂ : ℝ} (hgap : fOpt < f0) (hle : fs₁ ≤ fs₂) :
    qualityRatio fOpt f0 fs₁ ≤ qualityRatio fOpt f0 fs₂ := by
  rw [qualityRatio_def, qualityRatio_def]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hle fOpt) (sub_pos.2 hgap).le

/-- Upper bound `qualityRatio ≤ 1` when `fOpt < f0` and `fs ≤ f0`. -/
theorem qualityRatio_le_one {fOpt f0 fs : ℝ} (hgap : fOpt < f0) (hle : fs ≤ f0) :
    qualityRatio fOpt f0 fs ≤ 1 := by
  calc
    qualityRatio fOpt f0 fs ≤ qualityRatio fOpt f0 f0 := qualityRatio_mono_left hgap hle
    _ = 1 := qualityRatio_self_f0 hgap

/-- Stopping criterion declaring a problem solved when `q_s ≤ eps` and neither the evaluation
budget `nfmax` nor the CPU time budget `secmax` is reached (`evals < nfmax` and `time < secmax`). -/
@[expose] def IsSolved (eps nfmax secmax fOpt f0 fs evals time : ℝ) : Prop :=
  qualityRatio fOpt f0 fs ≤ eps ∧ evals < nfmax ∧ time < secmax

/-- Characterization of `IsSolved`. -/
@[simp, grind =]
theorem isSolved_iff (eps nfmax secmax fOpt f0 fs evals time : ℝ) :
    IsSolved eps nfmax secmax fOpt f0 fs evals time ↔
      qualityRatio fOpt f0 fs ≤ eps ∧ evals < nfmax ∧ time < secmax := Iff.rfl

/-- Decidability of `IsSolved` over real parameters. -/
noncomputable instance (eps nfmax secmax fOpt f0 fs evals time : ℝ) :
    Decidable (IsSolved eps nfmax secmax fOpt f0 fs evals time) :=
  inferInstanceAs (Decidable (qualityRatio fOpt f0 fs ≤ eps ∧ evals < nfmax ∧ time < secmax))

/-- Monotonicity of `IsSolved` with respect to relaxing the quality tolerance `eps`. -/
theorem isSolved_mono_eps {eps₁ eps₂ nfmax secmax fOpt f0 fs evals time : ℝ}
    (heps : eps₁ ≤ eps₂) (hsol : IsSolved eps₁ nfmax secmax fOpt f0 fs evals time) :
    IsSolved eps₂ nfmax secmax fOpt f0 fs evals time := by
  rcases (isSolved_iff _ _ _ _ _ _ _ _).1 hsol with ⟨hq, hev, htm⟩
  exact (isSolved_iff _ _ _ _ _ _ _ _).2 ⟨le_trans hq heps, hev, htm⟩

/-- Monotonicity of `IsSolved` under fewer function evaluations and larger evaluation/time
budgets. -/
theorem isSolved_mono_evals
    {eps nfmax₁ nfmax₂ secmax₁ secmax₂ fOpt f0 fs evals₁ evals₂ time : ℝ}
    (hevals : evals₂ ≤ evals₁) (hnfmax : nfmax₁ ≤ nfmax₂) (hsecmax : secmax₁ ≤ secmax₂)
    (hsol : IsSolved eps nfmax₁ secmax₁ fOpt f0 fs evals₁ time) :
    IsSolved eps nfmax₂ secmax₂ fOpt f0 fs evals₂ time := by
  rcases (isSolved_iff _ _ _ _ _ _ _ _).1 hsol with ⟨hq, hev, htm⟩
  exact (isSolved_iff _ _ _ _ _ _ _ _).2
    ⟨hq, lt_of_le_of_lt hevals (lt_of_lt_of_le hev hnfmax), lt_of_lt_of_le htm hsecmax⟩

/-- Reaching or exceeding the evaluation limit `nfmax` prevents `IsSolved`. -/
theorem not_isSolved_of_nfmax_le {eps nfmax secmax fOpt f0 fs evals time : ℝ}
    (hlim : nfmax ≤ evals) : ¬ IsSolved eps nfmax secmax fOpt f0 fs evals time := by
  rw [isSolved_iff]
  intro ⟨_, hev, _⟩
  exact not_le_of_gt hev hlim

/-- Reaching or exceeding the CPU time limit `secmax` prevents `IsSolved`. -/
theorem not_isSolved_of_secmax_le {eps nfmax secmax fOpt f0 fs evals time : ℝ}
    (hlim : secmax ≤ time) : ¬ IsSolved eps nfmax secmax fOpt f0 fs evals time := by
  rw [isSolved_iff]
  intro ⟨_, _, htm⟩
  exact not_le_of_gt htm hlim

/-- Exceeding the quality tolerance `eps` prevents `IsSolved`. -/
theorem not_isSolved_of_eps_lt {eps nfmax secmax fOpt f0 fs evals time : ℝ}
    (hq : eps < qualityRatio fOpt f0 fs) :
    ¬ IsSolved eps nfmax secmax fOpt f0 fs evals time := by
  rw [isSolved_iff]
  intro ⟨hle, _, _⟩
  exact not_le_of_gt hq hle

/-- Maximum allowed CPU time (`secmax = 600`) in the numerical experiments. -/
@[expose] def benchSecMax : ℝ := 600

/-- Definitional equation for `benchSecMax`. -/
theorem benchSecMax_def : benchSecMax = 600 := rfl

/-- Positivity of `benchSecMax`. -/
theorem benchSecMax_pos : 0 < benchSecMax := by rw [benchSecMax_def]; norm_num

/-- Maximum allowed number of function evaluations (`nfmax = 10000`). -/
@[expose] def benchNfMax : ℝ := 10000

/-- Definitional equation for `benchNfMax`. -/
theorem benchNfMax_def : benchNfMax = 10000 := rfl

/-- Positivity of `benchNfMax`. -/
theorem benchNfMax_pos : 0 < benchNfMax := by rw [benchNfMax_def]; norm_num

/-- Stopping quality tolerance `ε = 10⁻⁴` in the numerical experiments. -/
@[expose] noncomputable def benchTol : ℝ := (10 : ℝ) ^ (-4 : ℤ)

/-- Definitional equation for `benchTol`. -/
theorem benchTol_def : benchTol = (10 : ℝ) ^ (-4 : ℤ) := rfl

/-- Positivity of `benchTol`. -/
theorem benchTol_pos : 0 < benchTol := by rw [benchTol_def]; positivity

/-- Six tested noise levels `ω ∈ {10⁻³, 10⁻², 10⁻¹, 1, 10, 100}`. -/
@[expose] noncomputable def benchNoiseLevels : Fin 6 → ℝ :=
  ![(10 : ℝ) ^ (-3 : ℤ), (10 : ℝ) ^ (-2 : ℤ), (10 : ℝ) ^ (-1 : ℤ), 1, 10, 100]

/-- Definitional equation for `benchNoiseLevels`. -/
theorem benchNoiseLevels_def :
    benchNoiseLevels =
      ![(10 : ℝ) ^ (-3 : ℤ), (10 : ℝ) ^ (-2 : ℤ), (10 : ℝ) ^ (-1 : ℤ), 1, 10, 100] := rfl

/-- Positivity of every benchmark noise level. -/
theorem benchNoiseLevels_pos (i : Fin 6) : 0 < benchNoiseLevels i := by
  rw [benchNoiseLevels_def]
  fin_cases i <;> norm_num

/-- Strict monotonicity of the six benchmark noise levels. -/
theorem benchNoiseLevels_strictMono : StrictMono benchNoiseLevels := by
  rw [benchNoiseLevels_def]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- Arithmetic identities for the noisy benchmark instance counts and solved/unsolved partitions
(`4 × 6 × 655 = 15720`, `4 × 6 × 926 = 22224`, and solver totals). -/
theorem dmadfo_paper_instance_counts :
    4 * 6 * 655 = 15720 ∧
    4 * 6 * 926 = 22224 ∧
    10835 + (15720 - 10835) = 15720 ∧
    11112 - 10835 = 277 ∧
    14760 + 7464 = 22224 ∧
    7184 + 15040 = 22224 ∧
    14760 - 7184 = 7576 := by
  norm_num

end StoppingCriteria

/-! ### Section 2: Initial Points and Shift Discrepancy -/

section InitialPoints

/-- Initial-point shift vector `ξ ∈ ℝⁿ` with 0-indexed coordinates
`ξ_i = (-1)^i * 2 / (2 + (i + 1))` (matching 1-indexed `(-1)^(j-1) * 2 / (2 + j)`). -/
@[expose] noncomputable def initialShiftVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ (-1 : ℝ) ^ (i : ℕ) * (2 : ℝ) / (2 + ((i : ℝ) + 1))

/-- Definitional equation for `initialShiftVec`. -/
theorem initialShiftVec_def (n : ℕ) :
    initialShiftVec n =
      WithLp.toLp 2 fun i : Fin n ↦ (-1 : ℝ) ^ (i : ℕ) * (2 : ℝ) / (2 + ((i : ℝ) + 1)) := rfl

/-- Coordinate evaluation of `initialShiftVec`. -/
@[simp, grind =]
theorem initialShiftVec_apply (n : ℕ) (i : Fin n) :
    initialShiftVec n i = (-1 : ℝ) ^ (i : ℕ) * (2 : ℝ) / (2 + ((i : ℝ) + 1)) := rfl

/-- First coordinate `ξ_0 = 2 / 3` of `initialShiftVec 2`. -/
theorem initialShiftVec_two_zero : initialShiftVec 2 0 = 2 / 3 := by
  rw [initialShiftVec_apply]; norm_num

/-- Second coordinate `ξ_1 = -1 / 2` of `initialShiftVec 2`. -/
theorem initialShiftVec_two_one : initialShiftVec 2 1 = -1 / 2 := by
  rw [initialShiftVec_apply]; norm_num

/-- In every positive dimension `n > 0`, `initialShiftVec n` is nonzero. -/
theorem initialShiftVec_ne_zero {n : ℕ} (hn : 0 < n) : initialShiftVec n ≠ 0 := by
  intro hzero
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) hzero
  rw [initialShiftVec_apply] at h0
  simp at h0
  norm_num at h0

/-- Exact squared Euclidean norm `‖initialShiftVec 2‖ ^ 2 = 25 / 36`. -/
theorem norm_sq_initialShiftVec_two : ‖initialShiftVec 2‖ ^ 2 = 25 / 36 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, initialShiftVec_two_zero, initialShiftVec_two_one]
  norm_num

/-- Initial function value `f(y^0)` with `y^0 := ξ`. -/
@[expose] noncomputable def shiftedEvalInit {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  f (initialShiftVec n)

/-- Definitional equation for `shiftedEvalInit`. -/
theorem shiftedEvalInit_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    shiftedEvalInit f = f (initialShiftVec n) := rfl

/-- Iteration function value `f(y^ℓ + ξ)`. -/
@[expose] noncomputable def shiftedEvalIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) : ℝ :=
  f (y ℓ + initialShiftVec n)

/-- Definitional equation for `shiftedEvalIter`. -/
theorem shiftedEvalIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) :
    shiftedEvalIter f y ℓ = f (y ℓ + initialShiftVec n) := rfl

/-- When `y^0 = ξ`, evaluating `shiftedEvalIter` at `ℓ = 0` yields `f(2 • ξ)`. -/
theorem shiftedEvalIter_zero_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} (hy : y 0 = initialShiftVec n) :
    shiftedEvalIter f y 0 = f ((2 : ℝ) • initialShiftVec n) := by
  rw [shiftedEvalIter_def, hy, ← two_smul ℝ (initialShiftVec n)]

/-- When `y^0 = 0`, evaluating `shiftedEvalIter` at `ℓ = 0` matches `shiftedEvalInit f`. -/
theorem shiftedEvalIter_zero_of_eq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} (hy : y 0 = 0) :
    shiftedEvalIter f y 0 = shiftedEvalInit f := by
  rw [shiftedEvalIter_def, hy, zero_add, shiftedEvalInit_def]

/-- Offset-invariant shifted evaluation `f((y^ℓ - y^0) + ξ)`, aligning with `shiftedEvalInit`
at `ℓ = 0` regardless of whether `y^0 = 0` or `y^0 = ξ`. -/
@[expose] noncomputable def shiftedFromZeroEvalIter {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) : ℝ :=
  f (y ℓ - y 0 + initialShiftVec n)

/-- Definitional equation for `shiftedFromZeroEvalIter`. -/
theorem shiftedFromZeroEvalIter_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) (ℓ : ℕ) :
    shiftedFromZeroEvalIter f y ℓ = f (y ℓ - y 0 + initialShiftVec n) := rfl

/-- At `ℓ = 0`, `shiftedFromZeroEvalIter` unconditionally agrees with `shiftedEvalInit`. -/
@[simp, grind =]
theorem shiftedFromZeroEvalIter_zero_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin n)) :
    shiftedFromZeroEvalIter f y 0 = shiftedEvalInit f := by
  rw [shiftedFromZeroEvalIter_def, sub_self, zero_add, shiftedEvalInit_def]

/-- When `y^0 = 0`, `shiftedFromZeroEvalIter` coincides with `shiftedEvalIter` at every `ℓ`. -/
theorem shiftedFromZeroEvalIter_eq_shiftedEvalIter_of_zero {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {y : ℕ → EuclideanSpace ℝ (Fin n)} (hy : y 0 = 0)
    (ℓ : ℕ) :
    shiftedFromZeroEvalIter f y ℓ = shiftedEvalIter f y ℓ := by
  rw [shiftedFromZeroEvalIter_def, hy, sub_zero, shiftedEvalIter_def]

/-- When `y^0 = ξ`, `shiftedFromZeroEvalIter` evaluates `f(y^ℓ)` without double-shifting. -/
theorem shiftedFromZeroEvalIter_eq_of_eq_init {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {y : ℕ → EuclideanSpace ℝ (Fin n)} (hy : y 0 = initialShiftVec n) (ℓ : ℕ) :
    shiftedFromZeroEvalIter f y ℓ = f (y ℓ) := by
  rw [shiftedFromZeroEvalIter_def, hy, sub_add_cancel]

/-- Concrete 2D quadratic sphere witness demonstrating the initial-point shift discrepancy:
for `f x = ‖x‖ ^ 2` and `y 0 = initialShiftVec 2`, `shiftedEvalInit f = 25 / 36` whereas
`shiftedEvalIter f y 0 = 25 / 9`. -/
theorem initialPoint_shift_discrepancy_fin2
    (y : ℕ → EuclideanSpace ℝ (Fin 2)) (hy : y 0 = initialShiftVec 2) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    shiftedEvalInit f = 25 / 36 ∧
    shiftedEvalIter f y 0 = 25 / 9 ∧
    shiftedEvalInit f ≠ shiftedEvalIter f y 0 := by
  intro f
  have hinit : shiftedEvalInit f = 25 / 36 := by
    rw [shiftedEvalInit_def]
    exact norm_sq_initialShiftVec_two
  have hiter : shiftedEvalIter f y 0 = 25 / 9 := by
    rw [shiftedEvalIter_zero_eq f hy]
    change ‖(2 : ℝ) • initialShiftVec 2‖ ^ 2 = 25 / 9
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow,
      norm_sq_initialShiftVec_two]
    norm_num
  refine ⟨hinit, hiter, ?_⟩
  rw [hinit, hiter]
  norm_num

/-- Unconditional concrete `Fin 2` witness instantiating both the literal double-shift
discrepancy (`25 / 36 ≠ 25 / 9`) and the offset-invariant repair `shiftedFromZeroEvalIter` on a
nontrivial two-step sequence starting at `y 0 = initialShiftVec 2`. -/
theorem initialPoint_shift_discrepancy_fin2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun ℓ ↦
      if ℓ = 0 then initialShiftVec 2 else WithLp.toLp 2 ![1 / 3, -1 / 4]
    shiftedEvalInit f = 25 / 36 ∧
    shiftedEvalIter f y 0 = 25 / 9 ∧
    shiftedEvalInit f ≠ shiftedEvalIter f y 0 ∧
    shiftedFromZeroEvalIter f y 0 = shiftedEvalInit f ∧
    shiftedFromZeroEvalIter f y 1 = 25 / 144 := by
  intro f y
  have hy0 : y 0 = initialShiftVec 2 := rfl
  obtain ⟨h1, h2, h3⟩ := initialPoint_shift_discrepancy_fin2 y hy0
  have h4 : shiftedFromZeroEvalIter f y 0 = shiftedEvalInit f :=
    shiftedFromZeroEvalIter_zero_eq f y
  have h5 : shiftedFromZeroEvalIter f y 1 = 25 / 144 := by
    rw [shiftedFromZeroEvalIter_eq_of_eq_init f hy0 1]
    have hy1 : y 1 = WithLp.toLp 2 ![1 / 3, -1 / 4] := rfl
    rw [hy1]
    change ‖WithLp.toLp 2 (![1 / 3, -1 / 4] : Fin 2 → ℝ)‖ ^ 2 = 25 / 144
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

end InitialPoints

/-! ### Section 3: Moré–Wild Data Profile and Dolan–Moré Performance Profile -/

section Profiles

section DataProfileAPI
variable {σ ι : Type*}

/-- Cost ratio `cr_{p,s} = c_{p,s} / (n_p + 1)` in `WithTop ℝ` (`⊤` when unsolved), delegating
to `Optimization.dataRatio`. -/
@[expose] noncomputable def dmadfoCostRatio (solves : σ → ι → Prop) (evals : σ → ι → ℝ)
    (dim : ι → ℕ) (s : σ) (p : ι) : WithTop ℝ :=
  dataRatio solves evals dim s p

/-- Definitional equation for `dmadfoCostRatio`. -/
theorem dmadfoCostRatio_def (solves : σ → ι → Prop) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    (s : σ) (p : ι) :
    dmadfoCostRatio solves evals dim s p = dataRatio solves evals dim s p := rfl

/-- Evaluation of `dmadfoCostRatio` on a solved problem. -/
@[simp]
theorem dmadfoCostRatio_of_solves (solves : σ → ι → Prop) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    {s : σ} {p : ι} (hsol : solves s p) :
    dmadfoCostRatio solves evals dim s p =
      ((evals s p / ((dim p : ℝ) + 1) : ℝ) : WithTop ℝ) := by
  rw [dmadfoCostRatio_def, dataRatio_of_solves solves evals dim hsol]

/-- Evaluation of `dmadfoCostRatio` on an unsolved problem. -/
@[simp]
theorem dmadfoCostRatio_eq_top_of_not_solves (solves : σ → ι → Prop) (evals : σ → ι → ℝ)
    (dim : ι → ℕ) {s : σ} {p : ι} (hnot : ¬ solves s p) :
    dmadfoCostRatio solves evals dim s p = ⊤ := by
  rw [dmadfoCostRatio_def, dataRatio_eq_top_of_not_solves solves evals dim hnot]

/-- Nonnegativity of `dmadfoCostRatio` when successful evaluations are nonnegative. -/
theorem dmadfoCostRatio_nonneg (solves : σ → ι → Prop) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    {s : σ} {p : ι} (heval : solves s p → 0 ≤ evals s p) :
    (0 : WithTop ℝ) ≤ dmadfoCostRatio solves evals dim s p := by
  rw [dmadfoCostRatio_def]
  exact dataRatio_nonneg solves evals dim heval

/-- Characterization of `dmadfoCostRatio ≤ (κ : WithTop ℝ)`. -/
@[simp, grind =]
theorem dmadfoCostRatio_le_coe_iff (solves : σ → ι → Prop) (evals : σ → ι → ℝ) (dim : ι → ℕ)
    (s : σ) (p : ι) (κ : ℝ) :
    dmadfoCostRatio solves evals dim s p ≤ (κ : WithTop ℝ) ↔
      solves s p ∧ evals s p / ((dim p : ℝ) + 1) ≤ κ := by
  rw [dmadfoCostRatio_def]
  exact dataRatio_le_coe_iff solves evals dim s p κ

/-- Moré–Wild data profile `δ_s(κ)` over problem set `P`, delegating to
`Optimization.dataProfile`. -/
@[expose] noncomputable def dmadfoDataProfile (P : Finset ι) (solves : σ → ι → Prop)
    (evals : σ → ι → ℝ) (dim : ι → ℕ) (s : σ) (κ : ℝ) : ℝ :=
  dataProfile P solves evals dim s κ

/-- Definitional equation for `dmadfoDataProfile`. -/
theorem dmadfoDataProfile_def (P : Finset ι) (solves : σ → ι → Prop) (evals : σ → ι → ℝ)
    (dim : ι → ℕ) (s : σ) (κ : ℝ) :
    dmadfoDataProfile P solves evals dim s κ = dataProfile P solves evals dim s κ := rfl

/-- Explicit cardinality-ratio formula for `dmadfoDataProfile` in terms of `dmadfoCostRatio`. -/
theorem dmadfoDataProfile_eq_card_filter (P : Finset ι) (solves : σ → ι → Prop)
    (evals : σ → ι → ℝ) (dim : ι → ℕ) (s : σ) (κ : ℝ)
    [DecidablePred (fun p ↦ dmadfoCostRatio solves evals dim s p ≤ (κ : WithTop ℝ))] :
    dmadfoDataProfile P solves evals dim s κ =
      ((P.filter (fun p ↦ dmadfoCostRatio solves evals dim s p ≤ (κ : WithTop ℝ))).card : ℝ) /
        (P.card : ℝ) := by
  classical
  rw [dmadfoDataProfile_def, dataProfile_def]
  have hfilt : P.filter (fun p ↦ dataRatio solves evals dim s p ≤ (κ : WithTop ℝ)) =
      P.filter (fun p ↦ dmadfoCostRatio solves evals dim s p ≤ (κ : WithTop ℝ)) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, dmadfoCostRatio_def]
  rw [hfilt]

/-- Data profile on an empty problem set vanishes. -/
@[simp]
theorem dmadfoDataProfile_empty (solves : σ → ι → Prop) (evals : σ → ι → ℝ)
    (dim : ι → ℕ) (s : σ) (κ : ℝ) :
    dmadfoDataProfile (∅ : Finset ι) solves evals dim s κ = 0 := by
  rw [dmadfoDataProfile_def, dataProfile_empty]

/-- Nonnegativity of `dmadfoDataProfile`. -/
theorem dmadfoDataProfile_nonneg (P : Finset ι) (solves : σ → ι → Prop)
    (evals : σ → ι → ℝ) (dim : ι → ℕ) (s : σ) (κ : ℝ) :
    0 ≤ dmadfoDataProfile P solves evals dim s κ :=
  dataProfile_nonneg P solves evals dim s κ

/-- Upper bound `dmadfoDataProfile ≤ 1`. -/
theorem dmadfoDataProfile_le_one (P : Finset ι) (solves : σ → ι → Prop)
    (evals : σ → ι → ℝ) (dim : ι → ℕ) (s : σ) (κ : ℝ) :
    dmadfoDataProfile P solves evals dim s κ ≤ 1 :=
  dataProfile_le_one P solves evals dim s κ

/-- Monotonicity of `dmadfoDataProfile` in the budget `κ`. -/
theorem dmadfoDataProfile_mono (P : Finset ι) (solves : σ → ι → Prop)
    (evals : σ → ι → ℝ) (dim : ι → ℕ) (s : σ) :
    Monotone (dmadfoDataProfile P solves evals dim s) :=
  dataProfile_mono P solves evals dim s

/-- The data profile at any budget `κ` is bounded above by the fraction of solved problems. -/
theorem dmadfoDataProfile_le_solvedFraction (P : Finset ι) (solves : σ → ι → Prop)
    (evals : σ → ι → ℝ) (dim : ι → ℕ) (s : σ) (κ : ℝ) [DecidablePred (solves s)] :
    dmadfoDataProfile P solves evals dim s κ ≤
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) :=
  dataProfile_le_successRate P solves evals dim s κ

/-- Once `κ` dominates every solved normalized evaluation count, `dmadfoDataProfile` equals the
exact solved fraction. -/
theorem dmadfoDataProfile_eq_solvedFraction_of_forall_le (P : Finset ι)
    (solves : σ → ι → Prop) (evals : σ → ι → ℝ) (dim : ι → ℕ) {s : σ} {κ : ℝ}
    [DecidablePred (solves s)]
    (hκ : ∀ p ∈ P, solves s p → evals s p / ((dim p : ℝ) + 1) ≤ κ) :
    dmadfoDataProfile P solves evals dim s κ =
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) :=
  dataProfile_eq_successRate_of_forall_le P solves evals dim hκ

/-- When `solves` enforces `evals < nfmax` (as in `IsSolved`), `dmadfoDataProfile` at any
budget `κ ≥ nfmax ≥ 0` equals the solved fraction. -/
theorem dmadfoDataProfile_eq_solvedFraction_of_isSolved (P : Finset ι)
    (eps nfmax secmax : ℝ) (fOpt f0 : ι → ℝ) (fs evals time : σ → ι → ℝ)
    (dim : ι → ℕ) {s : σ} {κ : ℝ} (hnfmax : 0 ≤ nfmax) (hκ : nfmax ≤ κ)
    [DecidablePred (fun p ↦
      IsSolved eps nfmax secmax (fOpt p) (f0 p) (fs s p) (evals s p) (time s p))] :
    dmadfoDataProfile P
        (fun s' p ↦ IsSolved eps nfmax secmax (fOpt p) (f0 p) (fs s' p) (evals s' p) (time s' p))
        evals dim s κ =
      ((P.filter (fun p ↦
        IsSolved eps nfmax secmax (fOpt p) (f0 p) (fs s p) (evals s p) (time s p))).card : ℝ) /
        (P.card : ℝ) := by
  refine dmadfoDataProfile_eq_solvedFraction_of_forall_le P _ evals dim fun p _ hsol ↦ ?_
  have hev : evals s p < nfmax := ((isSolved_iff _ _ _ _ _ _ _ _).1 hsol).2.1
  have hden : (1 : ℝ) ≤ (dim p : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ (dim p : ℝ) from Nat.cast_nonneg _]
  by_cases hnonneg : 0 ≤ evals s p
  · exact le_trans (div_le_self hnonneg hden) (le_trans hev.le hκ)
  · have hneg : evals s p / ((dim p : ℝ) + 1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_le.1 hnonneg).le (by positivity)
    exact le_trans hneg (le_trans hnfmax hκ)

end DataProfileAPI

section PerfProfileAPI
variable {σ ι : Type*}

/-- Dolan–Moré performance ratio `pr_{p,s} = c_{p,s} / min { c_{p,s'} | s' ∈ S }` in
`WithTop ℝ`, delegating to `MonotoneEquation.perfRatio`. -/
@[expose] noncomputable def dmadfoPerfRatio (S : Finset σ) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) (s : σ) (p : ι) : WithTop ℝ :=
  MonotoneEquation.perfRatio S solves cost s p

/-- Definitional equation for `dmadfoPerfRatio`. -/
theorem dmadfoPerfRatio_def (S : Finset σ) (solves : σ → ι → Prop) (cost : σ → ι → ℝ)
    (s : σ) (p : ι) :
    dmadfoPerfRatio S solves cost s p = MonotoneEquation.perfRatio S solves cost s p := rfl

/-- Evaluation of `dmadfoPerfRatio` on a solved problem. -/
@[simp]
theorem dmadfoPerfRatio_of_solves (S : Finset σ) (solves : σ → ι → Prop) (cost : σ → ι → ℝ)
    {s : σ} {p : ι} (hsol : solves s p) :
    dmadfoPerfRatio S solves cost s p =
      ((cost s p / MonotoneEquation.minSolverCost S solves cost p : ℝ) : WithTop ℝ) := by
  rw [dmadfoPerfRatio_def, MonotoneEquation.perfRatio_of_solves S solves cost hsol]

/-- Evaluation of `dmadfoPerfRatio` on an unsolved problem. -/
@[simp]
theorem dmadfoPerfRatio_eq_top_of_not_solves (S : Finset σ) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) {s : σ} {p : ι} (hnot : ¬ solves s p) :
    dmadfoPerfRatio S solves cost s p = ⊤ := by
  rw [dmadfoPerfRatio_def, MonotoneEquation.perfRatio_eq_top_of_not_solves S solves cost hnot]

/-- Lower bound `1 ≤ dmadfoPerfRatio` for every solver `s ∈ S` under positive successful
costs. -/
theorem one_le_dmadfoPerfRatio (S : Finset σ) (solves : σ → ι → Prop) (cost : σ → ι → ℝ)
    {s : σ} {p : ι} (hs : s ∈ S) (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) :
    (1 : WithTop ℝ) ≤ dmadfoPerfRatio S solves cost s p :=
  MonotoneEquation.one_le_perfRatio S solves cost hs hpos

/-- Characterization of attaining the minimum solver cost via `dmadfoPerfRatio = 1`. -/
theorem dmadfoPerfRatio_eq_one_iff (S : Finset σ) (solves : σ → ι → Prop) (cost : σ → ι → ℝ)
    {s : σ} {p : ι} (hs : s ∈ S) (hpos : ∀ s' ∈ S, solves s' p → 0 < cost s' p) :
    dmadfoPerfRatio S solves cost s p = (1 : WithTop ℝ) ↔
      solves s p ∧ cost s p = MonotoneEquation.minSolverCost S solves cost p :=
  MonotoneEquation.perfRatio_eq_one_iff S solves cost hs hpos

/-- Dolan–Moré performance profile `ρ_s(τ)` over problem set `P`, delegating to
`MonotoneEquation.perfProfile`. -/
@[expose] noncomputable def dmadfoPerfProfile (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) (s : σ) (τ : ℝ) : ℝ :=
  MonotoneEquation.perfProfile S P solves cost s τ

/-- Definitional equation for `dmadfoPerfProfile`. -/
theorem dmadfoPerfProfile_def (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) (s : σ) (τ : ℝ) :
    dmadfoPerfProfile S P solves cost s τ =
      MonotoneEquation.perfProfile S P solves cost s τ := rfl

/-- Explicit cardinality-ratio formula for `dmadfoPerfProfile` in terms of `dmadfoPerfRatio`. -/
theorem dmadfoPerfProfile_eq_card_filter (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) (s : σ) (τ : ℝ)
    [DecidablePred (fun p ↦ dmadfoPerfRatio S solves cost s p ≤ (τ : WithTop ℝ))] :
    dmadfoPerfProfile S P solves cost s τ =
      ((P.filter (fun p ↦ dmadfoPerfRatio S solves cost s p ≤ (τ : WithTop ℝ))).card : ℝ) /
        (P.card : ℝ) := by
  classical
  rw [dmadfoPerfProfile_def, MonotoneEquation.perfProfile_def]
  have hfilt : P.filter (fun p ↦ MonotoneEquation.perfRatio S solves cost s p ≤ (τ : WithTop ℝ)) =
      P.filter (fun p ↦ dmadfoPerfRatio S solves cost s p ≤ (τ : WithTop ℝ)) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter, dmadfoPerfRatio_def]
  rw [hfilt]

/-- Performance profile on an empty problem set vanishes. -/
@[simp]
theorem dmadfoPerfProfile_empty (S : Finset σ) (solves : σ → ι → Prop) (cost : σ → ι → ℝ)
    (s : σ) (τ : ℝ) :
    dmadfoPerfProfile S (∅ : Finset ι) solves cost s τ = 0 := by
  classical
  rw [dmadfoPerfProfile_def, MonotoneEquation.perfProfile_def]
  simp

/-- Nonnegativity of `dmadfoPerfProfile`. -/
theorem dmadfoPerfProfile_nonneg (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) (s : σ) (τ : ℝ) :
    0 ≤ dmadfoPerfProfile S P solves cost s τ :=
  MonotoneEquation.perfProfile_nonneg S P solves cost s τ

/-- Upper bound `dmadfoPerfProfile ≤ 1`. -/
theorem dmadfoPerfProfile_le_one (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) (s : σ) (τ : ℝ) :
    dmadfoPerfProfile S P solves cost s τ ≤ 1 :=
  MonotoneEquation.perfProfile_le_one S P solves cost s τ

/-- Monotonicity of `dmadfoPerfProfile` in the performance factor `τ`. -/
theorem dmadfoPerfProfile_mono (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) (s : σ) :
    Monotone (dmadfoPerfProfile S P solves cost s) :=
  MonotoneEquation.perfProfile_mono S P solves cost s

/-- At `τ = 1`, `dmadfoPerfProfile` equals the fraction of problems on which solver `s` attains
the best cost among all solvers in `S`. -/
theorem dmadfoPerfProfile_one_eq (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop)
    (cost : σ → ι → ℝ) {s : σ} (hs : s ∈ S)
    (hpos : ∀ s' ∈ S, ∀ p ∈ P, solves s' p → 0 < cost s' p)
    [DecidablePred (fun p ↦ solves s p ∧
      cost s p = MonotoneEquation.minSolverCost S solves cost p)] :
    dmadfoPerfProfile S P solves cost s 1 =
      ((P.filter (fun p ↦
        solves s p ∧ cost s p = MonotoneEquation.minSolverCost S solves cost p)).card : ℝ) /
        (P.card : ℝ) :=
  MonotoneEquation.perfProfile_one_eq S P solves cost hs hpos

/-- The performance profile at any `τ` is bounded above by the fraction of solved problems. -/
theorem dmadfoPerfProfile_le_solvedFraction (S : Finset σ) (P : Finset ι)
    (solves : σ → ι → Prop) (cost : σ → ι → ℝ) (s : σ) (τ : ℝ) [DecidablePred (solves s)] :
    dmadfoPerfProfile S P solves cost s τ ≤
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical
  rw [dmadfoPerfProfile_def, MonotoneEquation.perfProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    rcases Finset.mem_filter.1 hp with ⟨hpP, hle⟩
    refine Finset.mem_filter.2 ⟨hpP, ?_⟩
    by_contra hnot
    rw [MonotoneEquation.perfRatio_eq_top_of_not_solves S solves cost hnot] at hle
    exact not_le_of_gt (WithTop.coe_lt_top τ) hle

/-- Whenever `τ` dominates every finite performance ratio of solver `s` on `P`,
`dmadfoPerfProfile` equals the exact fraction of problems in `P` solved by `s`. -/
theorem dmadfoPerfProfile_eq_solvedFraction_of_forall_le (S : Finset σ) (P : Finset ι)
    (solves : σ → ι → Prop) (cost : σ → ι → ℝ) {s : σ} {τ : ℝ} [DecidablePred (solves s)]
    (hτ : ∀ p ∈ P, solves s p → cost s p / MonotoneEquation.minSolverCost S solves cost p ≤ τ) :
    dmadfoPerfProfile S P solves cost s τ =
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical
  rw [dmadfoPerfProfile_def, MonotoneEquation.perfProfile_def]
  congr 3
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hpP
  constructor
  · intro hle
    by_contra hnot
    rw [MonotoneEquation.perfRatio_eq_top_of_not_solves S solves cost hnot] at hle
    exact not_le_of_gt (WithTop.coe_lt_top τ) hle
  · intro hsol
    rw [MonotoneEquation.perfRatio_of_solves S solves cost hsol, WithTop.coe_le_coe]
    exact hτ p hpP hsol

/-- For every `s ∈ S`, evaluating `dmadfoPerfProfile` at `τ = maxSolvedPerfRatio S P solves cost`
recovers the exact fraction of problems in `P` solved by `s`. -/
theorem dmadfoPerfProfile_at_maxSolvedPerfRatio_eq (S : Finset σ) (P : Finset ι)
    (solves : σ → ι → Prop) (cost : σ → ι → ℝ) {s : σ} (hs : s ∈ S)
    [DecidablePred (solves s)] :
    dmadfoPerfProfile S P solves cost s (maxSolvedPerfRatio S P solves cost) =
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) :=
  dmadfoPerfProfile_eq_solvedFraction_of_forall_le S P solves cost fun _ hp hsol ↦
    div_minSolverCost_le_maxSolvedPerfRatio S P solves cost hs hp hsol

end PerfProfileAPI

end Profiles

/-! ### Section 4: Concrete `Fin 2 × Fin 2` Benchmark Witness -/

section ConcreteBenchmark

/-- Problem dimensions on a two-problem benchmark: `n₀ = 3` and `n₁ = 9`. -/
@[expose] def dmadfoWitnessDim (p : Fin 2) : ℕ := if p = 0 then 3 else 9

/-- Best known objective values `f_opt` on the two test problems. -/
@[expose] def dmadfoWitnessFOpt (p : Fin 2) : ℝ := if p = 0 then 1 else 2

/-- Initial objective values `f_0` on the two test problems (`f_0 - f_opt = 10000`). -/
@[expose] def dmadfoWitnessF0 (p : Fin 2) : ℝ := if p = 0 then 10001 else 10002

/-- Best objective values `f_s` obtained by solvers `0, 1` on problems `0, 1`. -/
@[expose] noncomputable def dmadfoWitnessFs (s p : Fin 2) : ℝ :=
  if p = 0 then (if s = 0 then 2 else 3 / 2) else (if s = 0 then 5 / 2 else 2)

/-- Function evaluation counts `c_{p,s}`: solver `1` reaches `benchNfMax` on problem `1`. -/
@[expose] def dmadfoWitnessEvals (s p : Fin 2) : ℝ :=
  if p = 0 then (if s = 0 then 8 else 4) else (if s = 0 then 10 else benchNfMax)

/-- CPU time (seconds) on each solver-problem pair, strictly below `benchSecMax = 600`. -/
@[expose] noncomputable def dmadfoWitnessTime (s p : Fin 2) : ℝ :=
  if p = 0 then (if s = 0 then 1 else 1 / 2) else (if s = 0 then 2 else 3)

/-- Exact `IsSolved` predicate instantiated with `benchTol`, `benchNfMax`, and `benchSecMax`. -/
@[expose] def dmadfoWitnessSolves (s p : Fin 2) : Prop :=
  IsSolved benchTol benchNfMax benchSecMax
    (dmadfoWitnessFOpt p) (dmadfoWitnessF0 p) (dmadfoWitnessFs s p)
    (dmadfoWitnessEvals s p) (dmadfoWitnessTime s p)

/-- Decidability of `dmadfoWitnessSolves`. -/
noncomputable instance : DecidableRel dmadfoWitnessSolves := fun s p ↦
  inferInstanceAs (Decidable (IsSolved benchTol benchNfMax benchSecMax
    (dmadfoWitnessFOpt p) (dmadfoWitnessF0 p) (dmadfoWitnessFs s p)
    (dmadfoWitnessEvals s p) (dmadfoWitnessTime s p)))

private lemma dmadfoWitness_solves_iff (s p : Fin 2) :
    dmadfoWitnessSolves s p ↔ s = 0 ∨ p = 0 := by
  fin_cases s <;> fin_cases p
  · simp [dmadfoWitnessSolves, isSolved_iff, qualityRatio_def, benchTol_def,
      benchNfMax_def, benchSecMax_def, dmadfoWitnessFOpt, dmadfoWitnessF0, dmadfoWitnessFs,
      dmadfoWitnessEvals, dmadfoWitnessTime]
    norm_num
  · simp [dmadfoWitnessSolves, isSolved_iff, qualityRatio_def, benchTol_def,
      benchNfMax_def, benchSecMax_def, dmadfoWitnessFOpt, dmadfoWitnessF0, dmadfoWitnessFs,
      dmadfoWitnessEvals, dmadfoWitnessTime]
    norm_num
  · simp [dmadfoWitnessSolves, isSolved_iff, qualityRatio_def, benchTol_def,
      benchNfMax_def, benchSecMax_def, dmadfoWitnessFOpt, dmadfoWitnessF0, dmadfoWitnessFs,
      dmadfoWitnessEvals, dmadfoWitnessTime]
    norm_num
  · exact ⟨fun h ↦ absurd h (not_isSolved_of_nfmax_le (by simp [dmadfoWitnessEvals])),
      fun h ↦ by simp at h⟩

private lemma minSolverCost_dmadfoWitness_zero :
    MonotoneEquation.minSolverCost (Finset.univ : Finset (Fin 2))
      dmadfoWitnessSolves dmadfoWitnessEvals 0 = 4 := by
  refine le_antisymm ?_ (MonotoneEquation.le_minSolverCost _ _ _
    ⟨1, Finset.mem_univ _, (dmadfoWitness_solves_iff 1 0).2 (Or.inr rfl)⟩
    fun s _ _ ↦ by fin_cases s <;> norm_num [dmadfoWitnessEvals])
  simpa [dmadfoWitnessEvals] using MonotoneEquation.minSolverCost_le Finset.univ
    dmadfoWitnessSolves dmadfoWitnessEvals (Finset.mem_univ (1 : Fin 2))
    ((dmadfoWitness_solves_iff 1 0).2 (Or.inr rfl))

private lemma minSolverCost_dmadfoWitness_one :
    MonotoneEquation.minSolverCost (Finset.univ : Finset (Fin 2))
      dmadfoWitnessSolves dmadfoWitnessEvals 1 = 10 := by
  refine le_antisymm ?_ (MonotoneEquation.le_minSolverCost _ _ _
    ⟨0, Finset.mem_univ _, (dmadfoWitness_solves_iff 0 1).2 (Or.inl rfl)⟩
    fun s _ hsol ↦ by
      rw [dmadfoWitness_solves_iff] at hsol
      fin_cases s
      · norm_num [dmadfoWitnessEvals]
      · simp at hsol)
  simpa [dmadfoWitnessEvals] using MonotoneEquation.minSolverCost_le Finset.univ
    dmadfoWitnessSolves dmadfoWitnessEvals (Finset.mem_univ (0 : Fin 2))
    ((dmadfoWitness_solves_iff 0 1).2 (Or.inl rfl))

/-- Concrete `Fin 2 × Fin 2` benchmark witness combining the actual `IsSolved` stopping criterion
with exact evaluation of `dmadfoDataProfile`, `dmadfoPerfProfile`, and
`maxSolvedPerfRatio`. -/
theorem dmadfo_profiles_fin2_witness :
    let S : Finset (Fin 2) := Finset.univ
    let P : Finset (Fin 2) := Finset.univ
    maxSolvedPerfRatio S P dmadfoWitnessSolves dmadfoWitnessEvals = 2 ∧
    dmadfoDataProfile P dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 0 1 = 1 / 2 ∧
    dmadfoDataProfile P dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 0 2 = 1 ∧
    dmadfoDataProfile P dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 1 1 = 1 / 2 ∧
    dmadfoDataProfile P dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 1 benchNfMax =
      1 / 2 ∧
    dmadfoPerfProfile S P dmadfoWitnessSolves dmadfoWitnessEvals 0 1 = 1 / 2 ∧
    dmadfoPerfProfile S P dmadfoWitnessSolves dmadfoWitnessEvals 0 2 = 1 ∧
    dmadfoPerfProfile S P dmadfoWitnessSolves dmadfoWitnessEvals 1 1 = 1 / 2 ∧
    dmadfoPerfProfile S P dmadfoWitnessSolves dmadfoWitnessEvals 1 2 = 1 / 2 := by
  classical
  set S : Finset (Fin 2) := Finset.univ
  set P : Finset (Fin 2) := Finset.univ
  have hpos : ∀ s ∈ S, ∀ p ∈ P, dmadfoWitnessSolves s p → 0 < dmadfoWitnessEvals s p := by
    intro s _ p _ hsol
    rw [dmadfoWitness_solves_iff] at hsol
    fin_cases s <;> fin_cases p <;> simp_all [dmadfoWitnessEvals]
  have hfilt0 : P.filter (dmadfoWitnessSolves 0) = P := by
    ext p; simp [P, dmadfoWitness_solves_iff]
  have hfilt1 : P.filter (dmadfoWitnessSolves 1) = {0} := by
    ext p; fin_cases p <;> simp [P, dmadfoWitness_solves_iff]
  have hrMax : maxSolvedPerfRatio S P dmadfoWitnessSolves dmadfoWitnessEvals = 2 := by
    refine le_antisymm (maxSolvedPerfRatio_le _ _ _ _
      ⟨0, Finset.mem_univ _, 0, Finset.mem_univ _, (dmadfoWitness_solves_iff 0 0).2 (Or.inl rfl)⟩
      fun s _ p _ hsol ↦ ?_)
      (le_maxSolvedPerfRatio_of_exists _ _ _ _ ⟨0, Finset.mem_univ _, 0, Finset.mem_univ _,
        (dmadfoWitness_solves_iff 0 0).2 (Or.inl rfl),
        by simp [S, minSolverCost_dmadfoWitness_zero]; norm_num [dmadfoWitnessEvals]⟩)
    rw [dmadfoWitness_solves_iff] at hsol
    fin_cases s <;> fin_cases p <;> simp_all [S, dmadfoWitnessEvals,
      minSolverCost_dmadfoWitness_zero, minSolverCost_dmadfoWitness_one]; norm_num
  have hd01 : dmadfoDataProfile P dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 0 1 =
      1 / 2 := by
    rw [dmadfoDataProfile_eq_card_filter, show P.filter (fun p ↦
        dmadfoCostRatio dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 0 p ≤
          ((1 : ℝ) : WithTop ℝ)) = {1} by
        ext p; fin_cases p <;> simp [P, dmadfoWitness_solves_iff, dmadfoWitnessEvals,
          dmadfoWitnessDim] <;> norm_num]
    norm_num [P]
  have hd02 : dmadfoDataProfile P dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 0 2 =
      1 := by
    rw [dmadfoDataProfile_eq_solvedFraction_of_forall_le P _ _ _ fun p _ _ ↦ by
      fin_cases p <;> norm_num [dmadfoWitnessEvals, dmadfoWitnessDim], hfilt0]
    norm_num [P]
  have hd11 : dmadfoDataProfile P dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 1 1 =
      1 / 2 := by
    rw [dmadfoDataProfile_eq_card_filter, show P.filter (fun p ↦
        dmadfoCostRatio dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim 1 p ≤
          ((1 : ℝ) : WithTop ℝ)) = {0} by
        ext p; fin_cases p <;> simp [P, dmadfoWitness_solves_iff, dmadfoWitnessEvals,
          dmadfoWitnessDim]; norm_num]
    norm_num [P]
  have hd1max : dmadfoDataProfile P dmadfoWitnessSolves dmadfoWitnessEvals dmadfoWitnessDim
      1 benchNfMax = 1 / 2 := by
    rw [dmadfoDataProfile_eq_solvedFraction_of_forall_le P _ _ _ fun p _ hsol ↦ by
      rw [dmadfoWitness_solves_iff] at hsol
      fin_cases p
      · norm_num [dmadfoWitnessEvals, dmadfoWitnessDim, benchNfMax_def]
      · simp at hsol, hfilt1]
    norm_num [P]
  have hp01 : dmadfoPerfProfile S P dmadfoWitnessSolves dmadfoWitnessEvals 0 1 = 1 / 2 := by
    rw [dmadfoPerfProfile_one_eq S P _ _ (Finset.mem_univ _) hpos, show P.filter (fun p ↦
        dmadfoWitnessSolves 0 p ∧ dmadfoWitnessEvals 0 p =
          MonotoneEquation.minSolverCost S dmadfoWitnessSolves dmadfoWitnessEvals p) = {1} by
        ext p; fin_cases p <;> simp [S, P, dmadfoWitness_solves_iff, dmadfoWitnessEvals,
          minSolverCost_dmadfoWitness_zero, minSolverCost_dmadfoWitness_one]]
    norm_num [P]
  have hp02 : dmadfoPerfProfile S P dmadfoWitnessSolves dmadfoWitnessEvals 0 2 = 1 := by
    have h := dmadfoPerfProfile_at_maxSolvedPerfRatio_eq S P dmadfoWitnessSolves
      dmadfoWitnessEvals (Finset.mem_univ 0)
    rw [hrMax, hfilt0] at h
    norm_num [P] at h
    exact h
  have hp11 : dmadfoPerfProfile S P dmadfoWitnessSolves dmadfoWitnessEvals 1 1 = 1 / 2 := by
    rw [dmadfoPerfProfile_one_eq S P _ _ (Finset.mem_univ _) hpos, show P.filter (fun p ↦
        dmadfoWitnessSolves 1 p ∧ dmadfoWitnessEvals 1 p =
          MonotoneEquation.minSolverCost S dmadfoWitnessSolves dmadfoWitnessEvals p) = {0} by
        ext p; fin_cases p <;> simp [S, P, dmadfoWitness_solves_iff, dmadfoWitnessEvals,
          minSolverCost_dmadfoWitness_zero]]
    norm_num [P]
  have hp12 : dmadfoPerfProfile S P dmadfoWitnessSolves dmadfoWitnessEvals 1 2 = 1 / 2 := by
    have h := dmadfoPerfProfile_at_maxSolvedPerfRatio_eq S P dmadfoWitnessSolves
      dmadfoWitnessEvals (Finset.mem_univ 1)
    rw [hrMax, hfilt1] at h
    norm_num [P] at h
    exact h
  exact ⟨hrMax, hd01, hd02, hd11, hd1max, hp01, hp02, hp11, hp12⟩

end ConcreteBenchmark

end Papers.arxiv_2606_20304
