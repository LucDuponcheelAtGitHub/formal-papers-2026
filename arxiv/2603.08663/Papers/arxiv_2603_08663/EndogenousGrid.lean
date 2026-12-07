module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyin Ma, Xinxin Zhang, "Optimal Savings
   under Transition Uncertainty and Learning Dynamics", arXiv:2603.08663 (v1),
   https://arxiv.org/abs/2603.08663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_08663.Model
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Barycentric Belief Grid, Endogenous Grid Algorithm, and Calibrated Bayesian Economy

Formalizes the quantitative solution method and calibrated two-regime macroeconomic application in
Section 4 of `arXiv:2603.08663v1`:

1. **Barycentric coordinate grid on the belief simplex** (`barycentricGridTuples`,
   `barycentricPoint`, `barycentricBeliefGrid`): discretizes `StdSimplex ℝ (Fin N)` at integer
   resolution `H > 0` with exact stars-and-bars cardinality `Nat.choose (H + N - 1) (N - 1)`,
   factorial identity, and benchmark count `231` at `(N, H) = (3, 20)`.
2. **Endogenous grid method (Algorithm 1)** (`SavingsGrid`, `projectBeliefToGrid`,
   `egmUpdatedConsumption`, `egmEndogWealth`, `piecewiseLinearPolicy`, `egmStep`, `egmIter`,
   `EgmConverged`): extends Carroll's endogenous grid method to transition uncertainty and
   Bayesian posterior projection, proving strict monotonicity of the endogenous wealth grid,
   automatic slope bounds in `[0, 1)`, borrowing-constraint preservation `0 ≤ c(w) ≤ w`,
   continuity, and wealth monotonicity of the piecewise-linear policy update without artificial
   clamping.
3. **Calibrated two-regime Bayesian economy** (`MacroRegime`, `calibratedP1`, `calibratedP2`,
   `calibratedPStar`, `calibratedPortfolioReturn`, `calibratedBayesianModel`,
   `calibratedContinuousBayesianModel`): formalizes the two-state expansion/recession calibration,
   proving stochasticity, irreducibility, monotonicity, first-order stochastic dominance,
   `calibratedPStar ∉ range calibratedP`, the large-shock volatility crossing
   `calibratedPortfolioReturn .expansion 1 < calibratedPortfolioReturn .recession 1`, a two-point
   shock CRRA (`γ = 2`) model `calibratedBayesianModel : SavingsModel MacroRegime 2 Bool`
   satisfying both `FiniteExpectationAssump` and `UniformSpectralAssump`, and the exact
   continuous-shock calibration `calibratedContinuousBayesianModel : SavingsModel MacroRegime 2
   (ℝ × ℝ)` (`ε^R ~ N(0, 1)`, `ε^Y ~ LN(0, 0.5395)`) satisfying `ExpectedMonotoneAssump`,
   `UniformSpectralAssump`, and `¬ FiniteExpectationAssump`.

## Main declarations

* Barycentric simplex grid: `barycentricGridTuples`, `barycentricPoint`,
  `barycentricPoint_injective`, `barycentricBeliefGrid`, `card_barycentricBeliefGrid`,
  `card_barycentricBeliefGrid_mul_factorial`, `card_barycentricBeliefGrid_three_twenty`.
* Endogenous grid method: `SavingsGrid`, `simplexSqDist`, `projectBeliefToGrid`,
  `egmUpdatedConsumption`, `egmEndogWealth`, `piecewiseLinearOnGrid`, `piecewiseLinearPolicy`,
  `egmStep`, `egmIter`, `EgmConverged`.
* Calibrated two-regime economy: `MacroRegime`, `calibratedP1`, `calibratedP2`, `calibratedP`,
  `calibratedPStar`, `calibratedPortfolioReturn`,
  `calibratedPortfolioReturn_recession_gt_expansion_at_one`, `calibratedBayesianModel`,
  `calibratedBayesianModel_P`, `calibratedBayesianModel_u`,
  `calibratedBayesianModel_finiteExpectationAssump`,
  `calibratedBayesianModel_uniformSpectralAssump`, `calibratedContinuousBayesianModel`,
  `calibratedContinuousBayesianModel_P`, `calibratedContinuousBayesianModel_u`,
  `calibratedContinuousBayesianModel_expectedMonotoneAssump`,
  `calibratedContinuousBayesianModel_diagEntry_mono`,
  `calibratedContinuousBayesianModel_uniformSpectralAssump`,
  `calibratedContinuousBayesianModel_not_finiteExpectationAssump`.

## Source correspondence

* `arXiv:2603.08663v1` (`ifp_bayes.tex`):
  * Section 4, Section 4.1.1 (lines 670–700): `barycentricGridTuples`, `barycentricPoint`,
    `barycentricBeliefGrid`, `card_barycentricBeliefGrid`,
    `card_barycentricBeliefGrid_mul_factorial`, `card_barycentricBeliefGrid_three_twenty`.
  * Section 4.1.2, Algorithm 1 (lines 702–753): `SavingsGrid`, `projectBeliefToGrid`,
    `egmUpdatedConsumption`, `egmEndogWealth`, `piecewiseLinearOnGrid`, `piecewiseLinearPolicy`,
    `egmStep`, `egmIter`, `EgmConverged`.
  * Section 4.2 (lines 755–804): `MacroRegime`, `calibratedP1`, `calibratedP2`, `calibratedPStar`,
    `isStochasticMatrix_calibratedP1`, `isStochasticMatrix_calibratedP2`,
    `isStochasticMatrix_calibratedPStar`, `isIrreducible_calibratedPStar`,
    `isMonotoneMatrix_calibratedPStar`, `fosd_calibratedP1_calibratedPStar`,
    `fosd_calibratedP2_calibratedPStar`, `calibratedPStar_not_mem_candidates`,
    `calibratedPortfolioReturn`, `calibratedBayesianModel`,
    `calibratedBayesianModel_finiteExpectationAssump`,
    `calibratedBayesianModel_uniformSpectralAssump`, `calibratedContinuousBayesianModel`,
    `calibratedContinuousBayesianModel_expectedMonotoneAssump`,
    `calibratedContinuousBayesianModel_uniformSpectralAssump`.

## Formalization Notes

* In Section 4.2 (`arXiv:2603.08663v1`, lines 767, 788, 792–803), `σ(expansion) = 0.0391 < 0.0577 =
  σ(recession)` while `μ(expansion) = 0.007139` and `μ(recession) = -0.001735`, so realized gross
  portfolio return in recession strictly exceeds that in expansion for large shocks `ε^R > 0.4771`
  (`calibratedPortfolioReturn_recession_gt_expansion_at_one`), making pointwise `mono_R` false for
  continuous `ε^R ~ N(0, 1)` (`calibratedContinuousBayesianModel_not_finiteExpectationAssump`),
  whereas expected discounted returns `D_α(z)` remain monotone
  (`calibratedContinuousBayesianModel_diagEntry_mono`,
  `calibratedContinuousBayesianModel_expectedMonotoneAssump`). The discrete two-point model
  `calibratedBayesianModel` (`ε^R ∈ {-1/3, +1/3}`) satisfies literal `FiniteExpectationAssump`.
  In addition, `P*` in lines 795–801 satisfies `P* ∉ {P_1, P_2}`
  (`calibratedPStar_not_mem_candidates`).
-/

public section

open Convexity Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2603_08663

/-! ## Section 4.1.1: Barycentric Coordinate Grid on the Belief Simplex -/

/-- Nonnegative integer `N`-tuples summing to resolution `H`, indexing the barycentric grid on the
`(N - 1)`-dimensional belief simplex. -/
def barycentricGridTuples (N H : ℕ) : Finset (Fin N → ℕ) :=
  Finset.Nat.antidiagonalTuple N H

lemma barycentricGridTuples_def (N H : ℕ) :
    barycentricGridTuples N H = Finset.Nat.antidiagonalTuple N H := by
  rfl

@[simp]
lemma mem_barycentricGridTuples {N H : ℕ} {h : Fin N → ℕ} :
    h ∈ barycentricGridTuples N H ↔ ∑ i, h i = H :=
  Finset.Nat.mem_antidiagonalTuple

private lemma length_antidiagonalTuple_eq_choose :
    ∀ (N H : ℕ), [NeZero N] →
      (List.Nat.antidiagonalTuple N H).length = (H + N - 1).choose (N - 1)
  | 0, _, h0 => absurd rfl h0.out
  | 1, H, _ => by simp
  | k + 2, H, _ => by
    have ih : ∀ m : ℕ, (List.Nat.antidiagonalTuple (k + 1) m).length = (m + k).choose k :=
      fun m ↦ length_antidiagonalTuple_eq_choose (k + 1) m
    rw [List.Nat.antidiagonalTuple, List.length_flatMap]
    simp only [List.length_map, ih]
    have hsum : ((List.Nat.antidiagonal H).map fun ni : ℕ × ℕ ↦ (ni.2 + k).choose k).sum =
        ∑ ij ∈ Finset.antidiagonal H, (k + ij.2).choose k := by
      simp_rw [Nat.add_comm _ k]; rfl
    rw [hsum, Finset.sum_antidiagonal_choose_add k H]
    congr 1; omega

private lemma card_antidiagonalTuple_eq_choose (N H : ℕ) [NeZero N] :
    (Finset.Nat.antidiagonalTuple N H).card = (H + N - 1).choose (N - 1) :=
  length_antidiagonalTuple_eq_choose N H

/-- Maps an integer composition `h : Fin N → ℕ` with `∑ i, h i = H` (`H > 0`) to the simplex point
`(h_1 / H, …, h_N / H) ∈ StdSimplex ℝ (Fin N)`. -/
noncomputable def barycentricPoint {N H : ℕ} (hH : 0 < H) (h : Fin N → ℕ)
    (hsum : ∑ i, h i = H) : StdSimplex ℝ (Fin N) :=
  mkSimplex (fun i ↦ (h i : ℝ) / (H : ℝ))
    (fun i ↦ div_nonneg (Nat.cast_nonneg (h i)) (Nat.cast_nonneg H)) (by
      have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [(by exact_mod_cast hsum : (∑ i, (h i : ℝ)) = (H : ℝ)), mul_inv_cancel₀ hH_ne])

@[simp]
lemma barycentricPoint_weights {N H : ℕ} (hH : 0 < H) (h : Fin N → ℕ)
    (hsum : ∑ i, h i = H) (i : Fin N) :
    (barycentricPoint hH h hsum).weights i = (h i : ℝ) / (H : ℝ) :=
  mkSimplex_weights _ _ _ i

/-- Injectivity of `barycentricPoint` on integer tuples summing to `H > 0`. -/
theorem barycentricPoint_injective {N H : ℕ} (hH : 0 < H) :
    Function.Injective (fun x : { h : Fin N → ℕ // ∑ i, h i = H } ↦
      barycentricPoint hH x.1 x.2) := by
  intro x y hxy; ext i
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hw := congrArg (fun p : StdSimplex ℝ (Fin N) ↦ p.weights i) hxy
  rw [barycentricPoint_weights, barycentricPoint_weights, div_eq_div_iff hH_ne hH_ne] at hw
  exact_mod_cast mul_right_cancel₀ hH_ne hw

/-- Finite barycentric coordinate grid on `StdSimplex ℝ (Fin N)` with resolution `H > 0`. -/
noncomputable def barycentricBeliefGrid {N H : ℕ} (hH : 0 < H) :
    Finset (StdSimplex ℝ (Fin N)) := by
  classical
  exact (barycentricGridTuples N H).attach.image fun x ↦
    barycentricPoint hH x.1 (mem_barycentricGridTuples.mp x.2)

lemma mem_barycentricBeliefGrid_iff {N H : ℕ} (hH : 0 < H) {θ : StdSimplex ℝ (Fin N)} :
    θ ∈ barycentricBeliefGrid hH ↔
      ∃ (h : Fin N → ℕ) (hsum : ∑ i, h i = H), barycentricPoint hH h hsum = θ := by
  classical
  simp only [barycentricBeliefGrid, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    mem_barycentricGridTuples]

/-- Exact stars-and-bars cardinality `(H + N - 1).choose (N - 1)` of the barycentric belief grid. -/
theorem card_barycentricBeliefGrid (N H : ℕ) [NeZero N] (hH : 0 < H) :
    (barycentricBeliefGrid (N := N) hH).card = (H + N - 1).choose (N - 1) := by
  classical
  rw [barycentricBeliefGrid, Finset.card_image_of_injOn]
  · rw [Finset.card_attach, barycentricGridTuples_def, card_antidiagonalTuple_eq_choose N H]
  · intro x _ y _ hxy
    exact Subtype.ext (congrArg (Subtype.val : { h : Fin N → ℕ // ∑ i, h i = H } → _)
      (@barycentricPoint_injective N H hH ⟨x.1, mem_barycentricGridTuples.mp x.2⟩
        ⟨y.1, mem_barycentricGridTuples.mp y.2⟩ hxy))

/-- Factorial form `L * ((N - 1)! * H!) = (H + N - 1)!` of the barycentric belief grid
cardinality. -/
theorem card_barycentricBeliefGrid_mul_factorial (N H : ℕ) [NeZero N] (hH : 0 < H) :
    (barycentricBeliefGrid (N := N) hH).card * ((N - 1).factorial * H.factorial) =
      (H + N - 1).factorial := by
  rw [card_barycentricBeliefGrid N H hH]
  have hN : 1 ≤ N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hle : N - 1 ≤ H + N - 1 := by omega
  calc (H + N - 1).choose (N - 1) * ((N - 1).factorial * H.factorial)
      = (H + N - 1).choose (N - 1) * (N - 1).factorial * (H + N - 1 - (N - 1)).factorial := by
        rw [(by omega : H + N - 1 - (N - 1) = H), mul_assoc]
    _ = (H + N - 1).factorial := Nat.choose_mul_factorial_mul_factorial hle

/-- Benchmark grid count (Section 4.1.1): when `N = 3` and `H = 20`, the barycentric
belief grid contains exactly `L = 231` points. -/
theorem card_barycentricBeliefGrid_three_twenty :
    (barycentricBeliefGrid (N := 3) (H := 20) (by decide)).card = 231 := by
  rw [card_barycentricBeliefGrid 3 20 (by decide)]
  decide

/-! ## Section 4.1.2: The Endogenous Grid Algorithm -/

/-- Finite savings grid `0 = s_0 < s_1 < ⋯ < s_{G-1}` with at least two grid points (`2 ≤ G`). -/
@[ext]
structure SavingsGrid where
  /-- Number of grid points `G`. -/
  G : ℕ
  /-- At least two grid points so that at least one interior interval `[w_0, w_1]` exists. -/
  two_le_G : 2 ≤ G
  /-- Savings grid coordinates `s_g`. -/
  pts : Fin G → ℝ
  /-- Zero lower endpoint `s_0 = 0`. -/
  pts_zero : pts ⟨0, by omega⟩ = 0
  /-- Strict monotonicity `s_0 < s_1 < ⋯ < s_{G-1}`. -/
  strictMono_pts : StrictMono pts

namespace SavingsGrid

/-- Positivity `0 < G` of the savings grid size. -/
lemma G_pos (sg : SavingsGrid) : 0 < sg.G :=
  lt_of_lt_of_le (by decide : 0 < 2) sg.two_le_G

/-- Nonnegativity `0 ≤ s_g` of every savings grid point. -/
lemma pts_nonneg (sg : SavingsGrid) (g : Fin sg.G) : 0 ≤ sg.pts g := by
  have hle : (⟨0, sg.G_pos⟩ : Fin sg.G) ≤ g := Fin.mk_le_mk.mpr (Nat.zero_le g.1)
  simpa [sg.pts_zero] using sg.strictMono_pts.monotone hle

end SavingsGrid

/-- Squared Euclidean distance `∑ i, (θ₁.weights i - θ₂.weights i)^2` between two beliefs on
`StdSimplex ℝ (Fin N)`. -/
def simplexSqDist {N : ℕ} (θ₁ θ₂ : StdSimplex ℝ (Fin N)) : ℝ :=
  ∑ i, (θ₁.weights i - θ₂.weights i) ^ 2

lemma simplexSqDist_def {N : ℕ} (θ₁ θ₂ : StdSimplex ℝ (Fin N)) :
    simplexSqDist θ₁ θ₂ = ∑ i, (θ₁.weights i - θ₂.weights i) ^ 2 := by
  rfl

lemma simplexSqDist_nonneg {N : ℕ} (θ₁ θ₂ : StdSimplex ℝ (Fin N)) :
    0 ≤ simplexSqDist θ₁ θ₂ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
lemma simplexSqDist_self {N : ℕ} (θ : StdSimplex ℝ (Fin N)) :
    simplexSqDist θ θ = 0 := by
  simp [simplexSqDist_def]

lemma simplexSqDist_eq_zero_iff {N : ℕ} {θ₁ θ₂ : StdSimplex ℝ (Fin N)} :
    simplexSqDist θ₁ θ₂ = 0 ↔ θ₁ = θ₂ := by
  constructor
  · intro h
    ext i
    have h0 : (θ₁.weights i - θ₂.weights i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro rfl
    exact simplexSqDist_self θ₁

/-- Nearest-grid-point index in `Fin L` (`[NeZero L]`) minimizing `simplexSqDist θ (θGrid ℓ)`. -/
noncomputable def projectBeliefIdx {N L : ℕ} [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N)) (θ : StdSimplex ℝ (Fin N)) : Fin L :=
  Classical.choose
    (Finset.univ.exists_min_image (fun ℓ : Fin L ↦ simplexSqDist θ (θGrid ℓ))
      ⟨0, Finset.mem_univ 0⟩)

/-- Nearest-grid-point optimality of `projectBeliefIdx`. -/
theorem projectBeliefIdx_le {N L : ℕ} [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N)) (θ : StdSimplex ℝ (Fin N)) (ℓ : Fin L) :
    simplexSqDist θ (θGrid (projectBeliefIdx θGrid θ)) ≤ simplexSqDist θ (θGrid ℓ) :=
  (Classical.choose_spec
    (Finset.univ.exists_min_image (fun j : Fin L ↦ simplexSqDist θ (θGrid j))
      ⟨0, Finset.mem_univ 0⟩)).2 ℓ (Finset.mem_univ ℓ)

/-- Nearest-point projection of a belief `θ ∈ StdSimplex ℝ (Fin N)` onto the finite belief grid
`{θGrid ℓ}_{ℓ=1}^L` (Algorithm 1, Step 2(a)(ii)). -/
noncomputable def projectBeliefToGrid {N L : ℕ} [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N)) (θ : StdSimplex ℝ (Fin N)) :
    StdSimplex ℝ (Fin N) :=
  θGrid (projectBeliefIdx θGrid θ)

lemma projectBeliefToGrid_def {N L : ℕ} [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N)) (θ : StdSimplex ℝ (Fin N)) :
    projectBeliefToGrid θGrid θ = θGrid (projectBeliefIdx θGrid θ) := by
  rfl

/-- `projectBeliefToGrid θGrid θ` belongs to `Set.range θGrid`. -/
theorem projectBeliefToGrid_mem_range {N L : ℕ} [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N)) (θ : StdSimplex ℝ (Fin N)) :
    projectBeliefToGrid θGrid θ ∈ Set.range θGrid :=
  ⟨projectBeliefIdx θGrid θ, rfl⟩

/-- `projectBeliefToGrid θGrid θ` minimizes squared Euclidean distance over the belief grid. -/
theorem simplexSqDist_projectBeliefToGrid_le {N L : ℕ} [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N)) (θ : StdSimplex ℝ (Fin N)) (ℓ : Fin L) :
    simplexSqDist θ (projectBeliefToGrid θGrid θ) ≤ simplexSqDist θ (θGrid ℓ) :=
  projectBeliefIdx_le θGrid θ ℓ

/-- Every belief grid point is a fixed point of `projectBeliefToGrid`. -/
@[simp]
theorem projectBeliefToGrid_grid {N L : ℕ} [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N)) (ℓ : Fin L) :
    projectBeliefToGrid θGrid (θGrid ℓ) = θGrid ℓ := by
  have hle := simplexSqDist_projectBeliefToGrid_le θGrid (θGrid ℓ) ℓ
  rw [simplexSqDist_self] at hle
  have heq : simplexSqDist (θGrid ℓ) (projectBeliefToGrid θGrid (θGrid ℓ)) = 0 :=
    le_antisymm hle (simplexSqDist_nonneg _ _)
  exact (simplexSqDist_eq_zero_iff.mp heq).symm

/-- When `θGrid` is injective, `projectBeliefIdx θGrid (θGrid ℓ) = ℓ`. -/
theorem projectBeliefIdx_grid_of_injective {N L : ℕ} [NeZero L]
    {θGrid : Fin L → StdSimplex ℝ (Fin N)} (hinj : Function.Injective θGrid) (ℓ : Fin L) :
    projectBeliefIdx θGrid (θGrid ℓ) = ℓ :=
  hinj (projectBeliefToGrid_grid θGrid ℓ)

section EGM

variable {Z : Type*} {N : ℕ} {E : Type*}
  [Fintype Z] [Nonempty Z] [PartialOrder Z] [TopologicalSpace Z] [DiscreteTopology Z]
  [MeasurableSpace Z] [MeasurableSingletonClass Z] [NeZero N] [MeasurableSpace E]

/-- Expected discounted return-weighted marginal utility on the savings and projected-belief grids
in Step 2(a) of Algorithm 1. -/
noncomputable def egmExpectedMarginal (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (g : Fin sg.G) (z : Z) (ℓ : Fin L) : ℝ≥0∞ :=
  ∑ z', ENNReal.ofReal (subjectiveTransition M.P (θGrid ℓ) z z') *
    ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
      M.evalMarginalPolicy cPrev (M.R z' ε' * sg.pts g + M.Y z' ε') z'
        (projectBeliefToGrid θGrid
          (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) (θGrid ℓ) z z')) ∂M.π

lemma egmExpectedMarginal_def (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (g : Fin sg.G) (z : Z) (ℓ : Fin L) :
    egmExpectedMarginal M sg θGrid cPrev g z ℓ =
      ∑ z', ENNReal.ofReal (subjectiveTransition M.P (θGrid ℓ) z z') *
        ∫⁻ ε', ENNReal.ofReal (M.β z' ε' * M.R z' ε') *
          M.evalMarginalPolicy cPrev (M.R z' ε' * sg.pts g + M.Y z' ε') z'
            (projectBeliefToGrid θGrid
              (bayesUpdate M.P (fun i a b ↦ (M.stochastic_P i).1 a b) (θGrid ℓ) z z'))
        ∂M.π := by rfl

/-- Updated consumption `c̃_t(s_g, z, θ_ℓ) = (u'_+)⁻¹(min(𝔼_{z, θ_ℓ}[…], u'_+(0)))` in
Step 2(a)(iii) of Algorithm 1. -/
noncomputable def egmUpdatedConsumption (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (g : Fin sg.G) (z : Z) (ℓ : Fin L) : ℝ :=
  M.u.invMarginal (min (egmExpectedMarginal M sg θGrid cPrev g z ℓ) M.u.marginalAtZero)

lemma egmUpdatedConsumption_def (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (g : Fin sg.G) (z : Z) (ℓ : Fin L) :
    egmUpdatedConsumption M sg θGrid cPrev g z ℓ =
      M.u.invMarginal (min (egmExpectedMarginal M sg θGrid cPrev g z ℓ)
        M.u.marginalAtZero) := by rfl

/-- Endogenous wealth grid point `w^t_{g, ℓ}(z) = s_g + c̃_t(s_g, z, θ_ℓ)` in Step 2(b) of
Algorithm 1. -/
noncomputable def egmEndogWealth (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (g : Fin sg.G) (z : Z) (ℓ : Fin L) : ℝ :=
  sg.pts g + egmUpdatedConsumption M sg θGrid cPrev g z ℓ

lemma egmEndogWealth_def (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (g : Fin sg.G) (z : Z) (ℓ : Fin L) :
    egmEndogWealth M sg θGrid cPrev g z ℓ =
      sg.pts g + egmUpdatedConsumption M sg θGrid cPrev g z ℓ := by rfl

/-- Nonnegativity of `egmUpdatedConsumption`. -/
theorem egmUpdatedConsumption_nonneg (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (g : Fin sg.G) (z : Z) (ℓ : Fin L) :
    0 ≤ egmUpdatedConsumption M sg θGrid cPrev g z ℓ := by
  rw [egmUpdatedConsumption_def M sg]
  exact M.u.invMarginal_nonneg _

/-- Borrowing-constraint bound `egmUpdatedConsumption ≤ egmEndogWealth` at every grid index. -/
theorem egmUpdatedConsumption_le_egmEndogWealth (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (g : Fin sg.G) (z : Z) (ℓ : Fin L) :
    egmUpdatedConsumption M sg θGrid cPrev g z ℓ ≤ egmEndogWealth M sg θGrid cPrev g z ℓ := by
  rw [egmEndogWealth_def M sg]
  linarith [sg.pts_nonneg g]

/-- At the zero-savings grid point `s_0 = 0`, endogenous wealth coincides with updated consumption:
`w^t_{0, ℓ}(z) = c̃_t(s_0, z, θ_ℓ)`. -/
@[simp]
theorem egmEndogWealth_zero (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) (z : Z) (ℓ : Fin L) :
    egmEndogWealth M sg θGrid cPrev ⟨0, sg.G_pos⟩ z ℓ =
      egmUpdatedConsumption M sg θGrid cPrev ⟨0, sg.G_pos⟩ z ℓ := by
  rw [egmEndogWealth_def M sg, sg.pts_zero, zero_add]

private lemma evalMarginalPolicy_antitone_wealth (M : SavingsModel Z N E)
    {cPrev : M.StateSpace → ℝ}
    (hmono : ∀ z' θ' ⦃w₁ w₂ : M.wealthDomain⦄, w₁ ≤ w₂ → cPrev (w₁, z', θ') ≤ cPrev (w₂, z', θ'))
    (hnonneg : ∀ s : M.StateSpace, 0 ≤ cPrev s)
    (z' : Z) (θ' : StdSimplex ℝ (Fin N)) ⦃y₁ y₂ : ℝ⦄ (hy : y₁ ≤ y₂) :
    M.evalMarginalPolicy cPrev y₂ z' θ' ≤ M.evalMarginalPolicy cPrev y₁ z' θ' := by
  by_cases h1 : y₁ ∈ M.wealthDomain
  · have h2 : y₂ ∈ M.wealthDomain := by
      rw [SavingsModel.wealthDomain_def] at h1 ⊢
      split_ifs at h1 ⊢
      · exact lt_of_lt_of_le h1 hy
      · exact le_trans h1 hy
    rw [M.evalMarginalPolicy_of_mem cPrev h2, M.evalMarginalPolicy_of_mem cPrev h1]
    exact M.u.marginal_antitone (hmono z' θ' (Subtype.mk_le_mk.mpr hy))
  · rw [M.evalMarginalPolicy_of_notMem cPrev h1]
    by_cases h2 : y₂ ∈ M.wealthDomain
    · rw [M.evalMarginalPolicy_of_mem cPrev h2]
      exact (M.u.marginal_antitone (hnonneg (⟨y₂, h2⟩, z', θ'))).trans_eq M.u.marginal_zero
    · rw [M.evalMarginalPolicy_of_notMem cPrev h2]

private lemma invMarginal_antitone_of_gt_marginalInf (u : UtilityFn)
    {a b : ℝ≥0∞} (ha : u.marginalInf < a) (hab : a ≤ b) :
    u.invMarginal b ≤ u.invMarginal a :=
  u.invMarginal_antitone_on_Ioi ha (lt_of_lt_of_le ha hab) hab

/-- When `cPrev` is nonnegative and nondecreasing in wealth, `egmExpectedMarginal` is antitone in
the savings grid index `g`. -/
theorem egmExpectedMarginal_antitone (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    {cPrev : M.StateSpace → ℝ}
    (hmono : ∀ z' θ' ⦃w₁ w₂ : M.wealthDomain⦄, w₁ ≤ w₂ → cPrev (w₁, z', θ') ≤ cPrev (w₂, z', θ'))
    (hnonneg : ∀ s : M.StateSpace, 0 ≤ cPrev s) (z : Z) (ℓ : Fin L) :
    Antitone (fun g : Fin sg.G ↦ egmExpectedMarginal M sg θGrid cPrev g z ℓ) := by
  intro g₁ g₂ hg
  dsimp only
  rw [egmExpectedMarginal_def, egmExpectedMarginal_def]
  refine Finset.sum_le_sum fun z' _ ↦ ?_
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun ε' ↦ ?_) zero_le
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  refine evalMarginalPolicy_antitone_wealth M hmono hnonneg z' _ ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sg.strictMono_pts.monotone hg)
    (M.nonneg_R z' ε')) (M.Y z' ε')

/-- When `cPrev` is nonnegative and nondecreasing in wealth and `egmExpectedMarginal` stays above
`M.u.marginalInf` (in particular whenever `M.u.marginalInf = 0`, as for CRRA utility), updated
consumption `g ↦ egmUpdatedConsumption M sg θGrid cPrev g z ℓ` is monotone in `g`. -/
theorem egmUpdatedConsumption_monotone (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    {cPrev : M.StateSpace → ℝ}
    (hmono : ∀ z' θ' ⦃w₁ w₂ : M.wealthDomain⦄, w₁ ≤ w₂ → cPrev (w₁, z', θ') ≤ cPrev (w₂, z', θ'))
    (hnonneg : ∀ s : M.StateSpace, 0 ≤ cPrev s) (z : Z) (ℓ : Fin L)
    (hgt : ∀ g : Fin sg.G, M.u.marginalInf < egmExpectedMarginal M sg θGrid cPrev g z ℓ) :
    Monotone (fun g : Fin sg.G ↦ egmUpdatedConsumption M sg θGrid cPrev g z ℓ) := by
  intro g₁ g₂ hg
  dsimp only
  rw [egmUpdatedConsumption_def, egmUpdatedConsumption_def]
  have hanti := egmExpectedMarginal_antitone M sg θGrid hmono hnonneg z ℓ hg
  have hmin_le : min (egmExpectedMarginal M sg θGrid cPrev g₂ z ℓ) M.u.marginalAtZero ≤
      min (egmExpectedMarginal M sg θGrid cPrev g₁ z ℓ) M.u.marginalAtZero :=
    min_le_min_right M.u.marginalAtZero hanti
  have hinf_lt : M.u.marginalInf <
      min (egmExpectedMarginal M sg θGrid cPrev g₂ z ℓ) M.u.marginalAtZero :=
    lt_min (hgt g₂) (lt_of_lt_of_le (M.u.marginalInf_lt_marginal zero_lt_one)
      ((M.u.marginal_antitone zero_lt_one.le).trans_eq M.u.marginal_zero))
  exact invMarginal_antitone_of_gt_marginalInf M.u hinf_lt hmin_le

/-- Strict monotonicity of the endogenous wealth grid `g ↦ egmEndogWealth M sg θGrid cPrev g z ℓ`
whenever updated consumption is monotone in `g`. -/
theorem egmEndogWealth_strictMono_of_monotone (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) {z : Z} {ℓ : Fin L}
    (hmono : Monotone (fun g : Fin sg.G ↦ egmUpdatedConsumption M sg θGrid cPrev g z ℓ)) :
    StrictMono (fun g : Fin sg.G ↦ egmEndogWealth M sg θGrid cPrev g z ℓ) := by
  intro g₁ g₂ hg
  dsimp only
  rw [egmEndogWealth_def M sg, egmEndogWealth_def M sg]
  exact add_lt_add_of_lt_of_le (sg.strictMono_pts hg) (hmono hg.le)

/-- Every endogenous grid increment satisfies
`0 ≤ c̃_{g+1} - c̃_g < w_{g+1} - w_g`, so every segment slope lies strictly inside `[0, 1)`. -/
theorem egmEndogWealth_slope_bounds (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) {z : Z} {ℓ : Fin L}
    (hmono : Monotone (fun g : Fin sg.G ↦ egmUpdatedConsumption M sg θGrid cPrev g z ℓ))
    {g₁ g₂ : Fin sg.G} (hg : g₁ < g₂) :
    let c₁ := egmUpdatedConsumption M sg θGrid cPrev g₁ z ℓ
    let c₂ := egmUpdatedConsumption M sg θGrid cPrev g₂ z ℓ
    let w₁ := egmEndogWealth M sg θGrid cPrev g₁ z ℓ
    let w₂ := egmEndogWealth M sg θGrid cPrev g₂ z ℓ
    0 ≤ (c₂ - c₁) / (w₂ - w₁) ∧ (c₂ - c₁) / (w₂ - w₁) < 1 := by
  dsimp only
  have hs : sg.pts g₁ < sg.pts g₂ := sg.strictMono_pts hg
  have hc : egmUpdatedConsumption M sg θGrid cPrev g₁ z ℓ ≤
      egmUpdatedConsumption M sg θGrid cPrev g₂ z ℓ := hmono hg.le
  have hw_pos : 0 < egmEndogWealth M sg θGrid cPrev g₂ z ℓ -
      egmEndogWealth M sg θGrid cPrev g₁ z ℓ := by
    rw [egmEndogWealth_def, egmEndogWealth_def]
    linarith
  refine ⟨div_nonneg (sub_nonneg.mpr hc) hw_pos.le, (div_lt_one hw_pos).mpr ?_⟩
  rw [egmEndogWealth_def, egmEndogWealth_def]
  linarith

/-! ### Piecewise-Linear Policy Class `𝒞(𝒮_w^t)` -/

/-- Auxiliary recursion evaluating the piecewise-linear interpolant and top-segment extrapolant on
`wGrid : Fin (m + 2) → ℝ` and `cGrid : Fin (m + 2) → ℝ` for `w > wGrid 0`: checks segments from
top down, linearly extrapolating above `wGrid (m + 1)`. -/
noncomputable def interpSegmentsAux :
    ∀ (m : ℕ), (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ) → ℝ → ℝ
  | 0, wG, cG, w =>
      cG 0 + (cG 1 - cG 0) / (wG 1 - wG 0) * (w - wG 0)
  | m + 1, wG, cG, w =>
      let iLast : Fin (m + 3) := ⟨m + 2, by omega⟩
      let iPrev : Fin (m + 3) := ⟨m + 1, by omega⟩
      if wG iPrev ≤ w then
        cG iPrev + (cG iLast - cG iPrev) / (wG iLast - wG iPrev) * (w - wG iPrev)
      else
        interpSegmentsAux m (fun j ↦ wG j.castSucc) (fun j ↦ cG j.castSucc) w

/-- Piecewise-linear consumption rule on `ℝ` induced by a 1D wealth grid `wGrid : Fin G → ℝ` and
consumption grid `cGrid : Fin G → ℝ` (`hG : 2 ≤ G`), imposing `c(w) = w` for `w ≤ wGrid 0`, affine
interpolation on `[wGrid g, wGrid (g + 1)]`, and linear extrapolation above `wGrid (G - 1)`. -/
noncomputable def piecewiseLinearOnGrid {G : ℕ} (hG : 2 ≤ G)
    (wGrid cGrid : Fin G → ℝ) (w : ℝ) : ℝ :=
  if w ≤ wGrid ⟨0, by omega⟩ then w
  else
    interpSegmentsAux (G - 2)
      (fun j ↦ wGrid ⟨j.1, by omega⟩)
      (fun j ↦ cGrid ⟨j.1, by omega⟩) w

lemma piecewiseLinearOnGrid_def {G : ℕ} (hG : 2 ≤ G)
    (wGrid cGrid : Fin G → ℝ) (w : ℝ) :
    piecewiseLinearOnGrid hG wGrid cGrid w =
      if w ≤ wGrid ⟨0, by omega⟩ then w
      else
        interpSegmentsAux (G - 2)
          (fun j ↦ wGrid ⟨j.1, by omega⟩)
          (fun j ↦ cGrid ⟨j.1, by omega⟩) w := by
  rfl

/-- Property (2) of `𝒞(𝒮_w^t)`: `piecewiseLinearOnGrid` equals `w` for all `w ≤ wGrid 0`. -/
theorem piecewiseLinearOnGrid_of_le_first {G : ℕ} (hG : 2 ≤ G)
    (wGrid cGrid : Fin G → ℝ) {w : ℝ} (hw : w ≤ wGrid ⟨0, by omega⟩) :
    piecewiseLinearOnGrid hG wGrid cGrid w = w := by
  rw [piecewiseLinearOnGrid_def, ite_eq_left_iff]
  exact fun hnot ↦ absurd hw hnot

private lemma strictMono_castSucc {m : ℕ} {wG : Fin (m + 3) → ℝ} (hstrict : StrictMono wG) :
    StrictMono (fun j : Fin (m + 2) ↦ wG j.castSucc) :=
  fun _ _ h ↦ hstrict (Fin.castSucc_lt_castSucc_iff.mpr h)

private lemma monotone_castSucc {m : ℕ} {cG : Fin (m + 3) → ℝ} (hmono : Monotone cG) :
    Monotone (fun j : Fin (m + 2) ↦ cG j.castSucc) :=
  fun _ _ h ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr h)

private lemma interpSegmentsAux_node :
    ∀ (m : ℕ) (wG cG : Fin (m + 2) → ℝ), StrictMono wG →
      ∀ (j : Fin (m + 2)), interpSegmentsAux m wG cG (wG j) = cG j
  | 0, wG, cG, hstrict, j => by
      fin_cases j
      · simp [interpSegmentsAux]
      · simp only [interpSegmentsAux, Fin.mk_one, Fin.isValue]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hstrict Fin.zero_lt_one).ne'), add_sub_cancel]
  | m + 1, wG, cG, hstrict, j => by
      simp only [interpSegmentsAux]
      let iLast : Fin (m + 3) := ⟨m + 2, by omega⟩
      let iPrev : Fin (m + 3) := ⟨m + 1, by omega⟩
      rcases lt_or_ge j.1 (m + 1) with hj_lt | hj_ge
      · have hw_lt : wG j < wG iPrev := hstrict (by simp [Fin.lt_def, iPrev, hj_lt])
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hw_lt)]
        rw [(by ext; simp : j = (⟨j.1, by omega⟩ : Fin (m + 2)).castSucc)]
        exact interpSegmentsAux_node m (fun r ↦ wG r.castSucc) (fun r ↦ cG r.castSucc)
          (strictMono_castSucc hstrict) ⟨j.1, by omega⟩
      · rcases eq_or_lt_of_le hj_ge with heq | hgt
        · have : j = iPrev := by ext; exact heq.symm
          subst this
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot, sub_self, mul_zero, add_zero]
        · have : j = iLast := by ext; simp [iLast]; omega
          subst this
          have hlt : iPrev < iLast := by simp [Fin.lt_def, iPrev, iLast]
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hstrict hlt).le hnot,
            div_mul_cancel₀ _ (sub_ne_zero.mpr (hstrict hlt).ne'), add_sub_cancel]

private lemma interpSegmentsAux_on_segment :
    ∀ (m : ℕ) (wG cG : Fin (m + 2) → ℝ), StrictMono wG →
      ∀ (k : Fin (m + 1)) {w : ℝ}, wG k.castSucc ≤ w → w ≤ wG k.succ →
        interpSegmentsAux m wG cG w =
          cG k.castSucc + (cG k.succ - cG k.castSucc) /
            (wG k.succ - wG k.castSucc) * (w - wG k.castSucc)
  | 0, _, _, _, k, _, _, _ => by fin_cases k; rfl
  | m + 1, wG, cG, hstrict, k, w, hlo, hhi => by
      let iLast : Fin (m + 3) := ⟨m + 2, by omega⟩
      let iPrev : Fin (m + 3) := ⟨m + 1, by omega⟩
      rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
      · simp only [interpSegmentsAux]
        have hprev : (Fin.last (m + 1)).castSucc = iPrev := by ext; simp [iPrev]
        have hlast : (Fin.last (m + 1)).succ = iLast := by ext; simp [iLast]
        rw [hprev] at hlo
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hlo hnot), hprev, hlast]
      · have hk_val : k.1 < m + 1 := by simpa [Fin.lt_def] using hk_lt
        have hk_succ_le : k.succ ≤ iPrev := by change k.1 + 1 ≤ m + 1; omega
        rcases lt_or_eq_of_le (hhi.trans (hstrict.monotone hk_succ_le)) with hw_lt | hw_eq
        · simp only [interpSegmentsAux]
          rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr hw_lt))]
          let k' : Fin (m + 1) := ⟨k.1, hk_val⟩
          have hk_cs : k.castSucc = k'.castSucc.castSucc := by ext; simp [k']
          have hk_su : k.succ = k'.succ.castSucc := by ext; simp [k']
          simpa [hk_cs, hk_su] using interpSegmentsAux_on_segment m
            (fun j ↦ wG j.castSucc) (fun j ↦ cG j.castSucc)
            (strictMono_castSucc hstrict) k' (hk_cs ▸ hlo) (hk_su ▸ hhi)
        · have hk_succ_eq : k.succ = iPrev :=
            hstrict.injective (le_antisymm (hstrict.monotone hk_succ_le) (hw_eq ▸ hhi))
          rw [show w = wG k.succ from hw_eq.trans (congrArg wG hk_succ_eq.symm),
            interpSegmentsAux_node (m + 1) wG cG hstrict k.succ,
            div_mul_cancel₀ _ (sub_ne_zero.mpr (hstrict Fin.castSucc_lt_succ).ne'), add_sub_cancel]

private lemma interpSegmentsAux_above_last :
    ∀ (m : ℕ) (wG cG : Fin (m + 2) → ℝ), StrictMono wG →
      ∀ {w : ℝ}, wG ⟨m + 1, by omega⟩ ≤ w →
        interpSegmentsAux m wG cG w =
          cG ⟨m, by omega⟩ + (cG ⟨m + 1, by omega⟩ - cG ⟨m, by omega⟩) /
            (wG ⟨m + 1, by omega⟩ - wG ⟨m, by omega⟩) * (w - wG ⟨m, by omega⟩)
  | 0, _, _, _, _, _ => rfl
  | m + 1, wG, cG, hstrict, w, hge => by
      simp only [interpSegmentsAux]
      have hlt : wG ⟨m + 1, by omega⟩ < wG ⟨m + 2, by omega⟩ := hstrict (by simp [Fin.lt_def])
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (hlt.le.trans hge) hnot]

private lemma interpSegmentsAux_continuous :
    ∀ (m : ℕ) (wG cG : Fin (m + 2) → ℝ),
      StrictMono wG → Continuous (interpSegmentsAux m wG cG)
  | 0, _, _, _ => by simp only [interpSegmentsAux]; fun_prop
  | m + 1, wG, cG, hstrict => by
      simp only [interpSegmentsAux]
      refine Continuous.if_le (by fun_prop)
        (interpSegmentsAux_continuous m (fun j ↦ wG j.castSucc) (fun j ↦ cG j.castSucc)
          (strictMono_castSucc hstrict))
        continuous_const continuous_id fun x hx ↦ ?_
      rw [← hx, sub_self, mul_zero, add_zero, (by ext; simp :
        (⟨m + 1, by omega⟩ : Fin (m + 3)) = (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc)]
      exact (interpSegmentsAux_node m (fun j ↦ wG j.castSucc) (fun j ↦ cG j.castSucc)
        (strictMono_castSucc hstrict) ⟨m + 1, by omega⟩).symm

private lemma interpSegmentsAux_monotone :
    ∀ (m : ℕ) (wG cG : Fin (m + 2) → ℝ),
      StrictMono wG → Monotone cG → Monotone (interpSegmentsAux m wG cG)
  | 0, wG, cG, hstrict, hmono => fun x y hxy ↦
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _)
        (div_nonneg (sub_nonneg.mpr (hmono Fin.zero_lt_one.le))
          (sub_pos.mpr (hstrict Fin.zero_lt_one)).le)) _
  | m + 1, wG, cG, hstrict, hmono => fun x y hxy ↦ by
      simp only [interpSegmentsAux]
      let iLast : Fin (m + 3) := ⟨m + 2, by omega⟩
      let iPrev : Fin (m + 3) := ⟨m + 1, by omega⟩
      have hih := interpSegmentsAux_monotone m (fun j ↦ wG j.castSucc) (fun j ↦ cG j.castSucc)
        (strictMono_castSucc hstrict) (monotone_castSucc hmono)
      have hslope : 0 ≤ (cG iLast - cG iPrev) / (wG iLast - wG iPrev) := div_nonneg
        (sub_nonneg.mpr (hmono (by simp [Fin.le_def, iLast, iPrev])))
        (sub_pos.mpr (hstrict (by simp [Fin.lt_def, iLast, iPrev]))).le
      have hip_node : interpSegmentsAux m (fun j ↦ wG j.castSucc) (fun j ↦ cG j.castSucc)
          (wG iPrev) = cG iPrev := by
        rw [(by ext; simp [iPrev] : iPrev = (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc)]
        exact interpSegmentsAux_node m _ _ (strictMono_castSucc hstrict) ⟨m + 1, by omega⟩
      split_ifs with hx hy hy
      · exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) hslope) _
      · exact absurd (hx.trans hxy) hy
      · exact ((hih (le_of_not_ge hx)).trans_eq hip_node).trans
          (le_add_of_nonneg_right (mul_nonneg hslope (sub_nonneg.mpr hy)))
      · exact hih hxy

private lemma interpSegmentsAux_bounds :
    ∀ (m : ℕ) (wG cG : Fin (m + 2) → ℝ),
      StrictMono wG → Monotone cG → 0 ≤ cG 0 → cG 0 ≤ wG 0 →
      (∀ k : Fin (m + 1), cG k.succ - cG k.castSucc ≤ wG k.succ - wG k.castSucc) →
      ∀ {w : ℝ}, wG 0 ≤ w →
        0 ≤ interpSegmentsAux m wG cG w ∧ interpSegmentsAux m wG cG w ≤ w
  | 0, wG, cG, hstrict, hmono, hc0_nn, hc0_le, hstep, w, hw0 => by
      simp only [interpSegmentsAux]
      have hw : 0 < wG 1 - wG 0 := sub_pos.mpr (hstrict Fin.zero_lt_one)
      have hslope_nn : 0 ≤ (cG 1 - cG 0) / (wG 1 - wG 0) :=
        div_nonneg (sub_nonneg.mpr (hmono Fin.zero_lt_one.le)) hw.le
      have hslope_le : (cG 1 - cG 0) / (wG 1 - wG 0) ≤ 1 :=
        (div_le_one hw).mpr (by simpa using hstep 0)
      have hmul := mul_le_mul_of_nonneg_right hslope_le (sub_nonneg.mpr hw0)
      exact ⟨add_nonneg hc0_nn (mul_nonneg hslope_nn (sub_nonneg.mpr hw0)), by linarith⟩
  | m + 1, wG, cG, hstrict, hmono, hc0_nn, hc0_le, hstep, w, hw0 => by
      have hih := fun {u : ℝ} (hu : wG 0 ≤ u) ↦ interpSegmentsAux_bounds m
        (fun j ↦ wG j.castSucc) (fun j ↦ cG j.castSucc) (strictMono_castSucc hstrict)
        (monotone_castSucc hmono) hc0_nn hc0_le (fun k ↦ by
          let k' : Fin (m + 2) := ⟨k.1, by omega⟩
          simpa [show k.succ.castSucc = k'.succ by ext; simp [k'],
            show k.castSucc.castSucc = k'.castSucc by ext; simp [k']] using hstep k') hu
      simp only [interpSegmentsAux]
      let iLast : Fin (m + 3) := ⟨m + 2, by omega⟩
      let iPrev : Fin (m + 3) := ⟨m + 1, by omega⟩
      split_ifs with hge
      · have hnode_eq : interpSegmentsAux m (fun j ↦ wG j.castSucc) (fun j ↦ cG j.castSucc)
            (wG iPrev) = cG iPrev := by
          rw [(by ext; simp [iPrev] : iPrev = (⟨m + 1, by omega⟩ : Fin (m + 2)).castSucc)]
          exact interpSegmentsAux_node m _ _ (strictMono_castSucc hstrict) ⟨m + 1, by omega⟩
        have hcPrev := hih (hstrict.monotone (show (0 : Fin (m + 3)) ≤ iPrev from
          Fin.mk_le_mk.mpr (Nat.zero_le _)))
        rw [hnode_eq] at hcPrev
        have hw_pos : 0 < wG iLast - wG iPrev :=
          sub_pos.mpr (hstrict (by simp [Fin.lt_def, iLast, iPrev]))
        have hslope_nn : 0 ≤ (cG iLast - cG iPrev) / (wG iLast - wG iPrev) :=
          div_nonneg (sub_nonneg.mpr (hmono (by simp [Fin.le_def, iLast, iPrev]))) hw_pos.le
        have hslope_le : (cG iLast - cG iPrev) / (wG iLast - wG iPrev) ≤ 1 := by
          refine (div_le_one hw_pos).mpr ?_
          simpa [show (Fin.last (m + 1)).succ = iLast by ext; simp [iLast],
            show (Fin.last (m + 1)).castSucc = iPrev by ext; simp [iPrev]]
            using hstep (Fin.last (m + 1))
        have hmul := mul_le_mul_of_nonneg_right hslope_le (sub_nonneg.mpr hge)
        exact ⟨add_nonneg hcPrev.1 (mul_nonneg hslope_nn (sub_nonneg.mpr hge)),
          by linarith [hcPrev.2]⟩
      · exact hih hw0

/-- Node interpolation identity: when `cGrid 0 = wGrid 0` and `wGrid` is strictly increasing,
`piecewiseLinearOnGrid` reproduces `cGrid g` at every wealth grid point `wGrid g`. -/
theorem piecewiseLinearOnGrid_node {G : ℕ} (hG : 2 ≤ G)
    {wGrid cGrid : Fin G → ℝ} (hstrict : StrictMono wGrid)
    (h0 : cGrid ⟨0, by omega⟩ = wGrid ⟨0, by omega⟩) (g : Fin G) :
    piecewiseLinearOnGrid hG wGrid cGrid (wGrid g) = cGrid g := by
  rw [piecewiseLinearOnGrid_def]
  rcases eq_or_lt_of_le (Fin.mk_le_mk.mpr (Nat.zero_le g.1) : (⟨0, by omega⟩ : Fin G) ≤ g) with
    hg0 | hg_pos
  · have hg_eq : g = ⟨0, by omega⟩ := hg0.symm
    rw [hg_eq, ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), h0]
  · rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle (not_le.mpr (hstrict hg_pos)))]
    have hstrict' : StrictMono (fun j : Fin (G - 2 + 2) ↦ wGrid ⟨j.1, by omega⟩) :=
      fun _ _ hab ↦ hstrict (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
    let j : Fin (G - 2 + 2) := ⟨g.1, by omega⟩
    simpa [show (⟨j.1, by omega⟩ : Fin G) = g from rfl] using
      interpSegmentsAux_node (G - 2) _ (fun r ↦ cGrid ⟨r.1, by omega⟩) hstrict' j

/-- Property (3) of `𝒞(𝒮_w^t)`: on every interior grid interval `[wGrid g, wGrid (g + 1)]`,
`piecewiseLinearOnGrid` coincides with the affine interpolant between `cGrid g` and `cGrid (g + 1)`.
-/
theorem piecewiseLinearOnGrid_on_segment {G : ℕ} (hG : 2 ≤ G)
    {wGrid cGrid : Fin G → ℝ} (hstrict : StrictMono wGrid)
    (h0 : cGrid ⟨0, by omega⟩ = wGrid ⟨0, by omega⟩)
    {g : ℕ} (hg : g + 1 < G) {w : ℝ}
    (hlo : wGrid ⟨g, by omega⟩ ≤ w) (hhi : w ≤ wGrid ⟨g + 1, by omega⟩) :
    piecewiseLinearOnGrid hG wGrid cGrid w =
      cGrid ⟨g, by omega⟩ +
        (cGrid ⟨g + 1, by omega⟩ - cGrid ⟨g, by omega⟩) /
          (wGrid ⟨g + 1, by omega⟩ - wGrid ⟨g, by omega⟩) *
            (w - wGrid ⟨g, by omega⟩) := by
  rw [piecewiseLinearOnGrid_def]
  split_ifs with hw0
  · obtain rfl : g = 0 := by
      by_contra hg_ne
      have hpos : (⟨0, by omega⟩ : Fin G) < ⟨g, by omega⟩ :=
        Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hg_ne)
      linarith [hstrict hpos]
    rw [le_antisymm hw0 hlo, sub_self, mul_zero, add_zero, h0]
  · have hstrict' : StrictMono (fun j : Fin (G - 2 + 2) ↦ wGrid ⟨j.1, by omega⟩) :=
      fun _ _ hab ↦ hstrict (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
    exact interpSegmentsAux_on_segment (G - 2) _ (fun j ↦ cGrid ⟨j.1, by omega⟩)
      hstrict' ⟨g, by omega⟩ hlo hhi

/-- Property (4) of `𝒞(𝒮_w^t)`: above the top grid point `wGrid (G - 1)`, `piecewiseLinearOnGrid`
is linearly extrapolated using the top segment slope. -/
theorem piecewiseLinearOnGrid_above_last {G : ℕ} (hG : 2 ≤ G)
    {wGrid cGrid : Fin G → ℝ} (hstrict : StrictMono wGrid)
    {w : ℝ} (hge : wGrid ⟨G - 1, by omega⟩ ≤ w) :
    piecewiseLinearOnGrid hG wGrid cGrid w =
      cGrid ⟨G - 2, by omega⟩ +
        (cGrid ⟨G - 1, by omega⟩ - cGrid ⟨G - 2, by omega⟩) /
          (wGrid ⟨G - 1, by omega⟩ - wGrid ⟨G - 2, by omega⟩) *
            (w - wGrid ⟨G - 2, by omega⟩) := by
  rw [piecewiseLinearOnGrid_def, ite_eq_right_iff.mpr fun hle ↦
    absurd hle (not_le.mpr ((hstrict (Fin.mk_lt_mk.mpr (by omega))).trans_le hge))]
  have hstrict' : StrictMono (fun j : Fin (G - 2 + 2) ↦ wGrid ⟨j.1, by omega⟩) :=
    fun _ _ hab ↦ hstrict (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
  have idx_eq : (⟨G - 2 + 1, by omega⟩ : Fin G) = ⟨G - 1, by omega⟩ := by ext; simp; omega
  have hres := interpSegmentsAux_above_last (G - 2) _ (fun j ↦ cGrid ⟨j.1, by omega⟩)
    hstrict' (idx_eq ▸ hge)
  simpa [idx_eq] using hres

/-- Continuity of `w ↦ piecewiseLinearOnGrid hG wGrid cGrid w` on `ℝ` when `wGrid` is strictly
increasing and `cGrid 0 = wGrid 0`. -/
theorem continuous_piecewiseLinearOnGrid {G : ℕ} (hG : 2 ≤ G)
    {wGrid cGrid : Fin G → ℝ} (hstrict : StrictMono wGrid)
    (h0 : cGrid ⟨0, by omega⟩ = wGrid ⟨0, by omega⟩) :
    Continuous (piecewiseLinearOnGrid hG wGrid cGrid) := by
  unfold piecewiseLinearOnGrid
  have hstrict' : StrictMono (fun j : Fin (G - 2 + 2) ↦ wGrid ⟨j.1, by omega⟩) :=
    fun _ _ hab ↦ hstrict (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
  refine Continuous.if_le continuous_id (interpSegmentsAux_continuous (G - 2) _ _ hstrict')
    continuous_id continuous_const fun x hx ↦ ?_
  have hnode := interpSegmentsAux_node (G - 2) _ (fun j ↦ cGrid ⟨j.1, by omega⟩) hstrict' 0
  dsimp only [Fin.val_zero] at hnode
  rw [hx, hnode, h0]

/-- Wealth monotonicity of `w ↦ piecewiseLinearOnGrid hG wGrid cGrid w` when `wGrid` is strictly
increasing, `cGrid` is monotone, and `cGrid 0 = wGrid 0`. -/
theorem monotone_piecewiseLinearOnGrid {G : ℕ} (hG : 2 ≤ G)
    {wGrid cGrid : Fin G → ℝ} (hstrict : StrictMono wGrid) (hmono : Monotone cGrid)
    (h0 : cGrid ⟨0, by omega⟩ = wGrid ⟨0, by omega⟩) :
    Monotone (piecewiseLinearOnGrid hG wGrid cGrid) := by
  intro x y hxy
  rw [piecewiseLinearOnGrid_def, piecewiseLinearOnGrid_def]
  have hstrict' : StrictMono (fun j : Fin (G - 2 + 2) ↦ wGrid ⟨j.1, by omega⟩) :=
    fun _ _ hab ↦ hstrict (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
  have hmono' : Monotone (fun j : Fin (G - 2 + 2) ↦ cGrid ⟨j.1, by omega⟩) :=
    fun _ _ hab ↦ hmono (Fin.mk_le_mk.mpr (Fin.le_def.mp hab))
  have haux := interpSegmentsAux_monotone (G - 2) _ _ hstrict' hmono'
  have hnode0 : interpSegmentsAux (G - 2) (fun j ↦ wGrid ⟨j.1, by omega⟩)
      (fun j ↦ cGrid ⟨j.1, by omega⟩) (wGrid ⟨0, by omega⟩) = wGrid ⟨0, by omega⟩ := by
    have hn := interpSegmentsAux_node (G - 2) _ (fun j ↦ cGrid ⟨j.1, by omega⟩) hstrict' 0
    dsimp only [Fin.val_zero] at hn; rw [hn, h0]
  split_ifs with hx hy hy
  · exact hxy
  · exact (hx.trans_eq hnode0.symm).trans (haux (le_of_not_ge hy))
  · exact absurd (hxy.trans hy) hx
  · exact haux hxy

/-- Property (1) of `𝒞(𝒮_w^t)`: `0 ≤ c(w) ≤ w` for all `w ≥ 0` whenever `wGrid` is strictly
increasing, `cGrid` is monotone with `0 ≤ cGrid 0 = wGrid 0`, and every grid increment satisfies
`cGrid (g + 1) - cGrid g ≤ wGrid (g + 1) - wGrid g` (which holds automatically for EGM updates). -/
theorem piecewiseLinearOnGrid_bounds {G : ℕ} (hG : 2 ≤ G)
    {wGrid cGrid : Fin G → ℝ} (hstrict : StrictMono wGrid) (hmono : Monotone cGrid)
    (hc0_nn : 0 ≤ cGrid ⟨0, by omega⟩)
    (h0 : cGrid ⟨0, by omega⟩ = wGrid ⟨0, by omega⟩)
    (hstep : ∀ (g : ℕ) (hg : g + 1 < G),
      cGrid ⟨g + 1, hg⟩ - cGrid ⟨g, by omega⟩ ≤ wGrid ⟨g + 1, hg⟩ - wGrid ⟨g, by omega⟩)
    {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ piecewiseLinearOnGrid hG wGrid cGrid w ∧
      piecewiseLinearOnGrid hG wGrid cGrid w ≤ w := by
  rw [piecewiseLinearOnGrid_def]
  split_ifs with hw0
  · exact ⟨hw, le_rfl⟩
  · have hstrict' : StrictMono (fun j : Fin (G - 2 + 2) ↦ wGrid ⟨j.1, by omega⟩) :=
      fun _ _ hab ↦ hstrict (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hab))
    have hmono' : Monotone (fun j : Fin (G - 2 + 2) ↦ cGrid ⟨j.1, by omega⟩) :=
      fun _ _ hab ↦ hmono (Fin.mk_le_mk.mpr (Fin.le_def.mp hab))
    exact interpSegmentsAux_bounds (G - 2) _ (fun j ↦ cGrid ⟨j.1, by omega⟩)
      hstrict' hmono' hc0_nn (by simpa using h0.le) (fun k ↦ by
        have := hstep k.1 (by omega); exact this) (le_of_not_ge hw0)

/-- State-space consumption policy `c(w, z, θ)` in `𝒞(𝒮_w^t)` obtained by projecting `θ` to the
nearest belief grid point `θ_ℓ` and evaluating `piecewiseLinearOnGrid` on
`(wGrid · z ℓ, cGrid · z ℓ)` (Section 4.1.2, Step 2(c) of Algorithm 1). -/
noncomputable def piecewiseLinearPolicy (M : SavingsModel Z N E)
    {G L : ℕ} (hG : 2 ≤ G) [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (wGrid cGrid : Fin G → Z → Fin L → ℝ) (s : M.StateSpace) : ℝ :=
  let ℓ := projectBeliefIdx θGrid s.2.2
  piecewiseLinearOnGrid hG (fun g ↦ wGrid g s.2.1 ℓ) (fun g ↦ cGrid g s.2.1 ℓ) s.1.1

lemma piecewiseLinearPolicy_def (M : SavingsModel Z N E)
    {G L : ℕ} (hG : 2 ≤ G) [NeZero L]
    (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (wGrid cGrid : Fin G → Z → Fin L → ℝ) (s : M.StateSpace) :
    piecewiseLinearPolicy M hG θGrid wGrid cGrid s =
      piecewiseLinearOnGrid hG
        (fun g ↦ wGrid g s.2.1 (projectBeliefIdx θGrid s.2.2))
        (fun g ↦ cGrid g s.2.1 (projectBeliefIdx θGrid s.2.2)) s.1.1 := by rfl

/-- At any belief grid point `θGrid ℓ` (for injective `θGrid`), `piecewiseLinearPolicy` evaluates
directly on the `ℓ`-th wealth and consumption grids. -/
theorem piecewiseLinearPolicy_at_grid (M : SavingsModel Z N E)
    {G L : ℕ} (hG : 2 ≤ G) [NeZero L]
    {θGrid : Fin L → StdSimplex ℝ (Fin N)} (hinj : Function.Injective θGrid)
    (wGrid cGrid : Fin G → Z → Fin L → ℝ)
    (w : M.wealthDomain) (z : Z) (ℓ : Fin L) :
    piecewiseLinearPolicy M hG θGrid wGrid cGrid (w, z, θGrid ℓ) =
      piecewiseLinearOnGrid hG (fun g ↦ wGrid g z ℓ) (fun g ↦ cGrid g z ℓ) w.1 := by
  rw [piecewiseLinearPolicy_def, projectBeliefIdx_grid_of_injective hinj ℓ]

/-- One-step Endogenous Grid Method operator (Step 2 of Algorithm 1) mapping a
previous policy `cPrev : M.StateSpace → ℝ` to the updated piecewise-linear policy `c_t`. -/
noncomputable def egmStep (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) : M.StateSpace → ℝ :=
  piecewiseLinearPolicy M sg.two_le_G θGrid
    (egmEndogWealth M sg θGrid cPrev)
    (egmUpdatedConsumption M sg θGrid cPrev)

lemma egmStep_def (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) :
    egmStep M sg θGrid cPrev =
      piecewiseLinearPolicy M sg.two_le_G θGrid
        (egmEndogWealth M sg θGrid cPrev)
        (egmUpdatedConsumption M sg θGrid cPrev) := by rfl

/-- `t`-step Endogenous Grid Method iterate starting from initial policy `c₀`. -/
noncomputable def egmIter (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (c₀ : M.StateSpace → ℝ) (t : ℕ) : M.StateSpace → ℝ :=
  (egmStep M sg θGrid)^[t] c₀

@[simp]
lemma egmIter_zero (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (c₀ : M.StateSpace → ℝ) :
    egmIter M sg θGrid c₀ 0 = c₀ := by rfl

lemma egmIter_succ (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (c₀ : M.StateSpace → ℝ) (t : ℕ) :
    egmIter M sg θGrid c₀ (t + 1) = egmStep M sg θGrid (egmIter M sg θGrid c₀ t) :=
  Function.iterate_succ_apply' (egmStep M sg θGrid) t c₀

/-- All four structural properties of `𝒞(𝒮_w^t)` plus continuity and
monotonicity in wealth hold automatically for `egmStep M sg θGrid cPrev` whenever `g ↦ c̃_t` is
monotone (without any artificial clamping). -/
theorem egmStep_properties (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ)
    (hmono : ∀ z ℓ,
      Monotone (fun g : Fin sg.G ↦ egmUpdatedConsumption M sg θGrid cPrev g z ℓ)) :
    (∀ s : M.StateSpace,
      0 ≤ egmStep M sg θGrid cPrev s ∧ egmStep M sg θGrid cPrev s ≤ s.1.1) ∧
    (∀ (w : M.wealthDomain) (z : Z) (θ : StdSimplex ℝ (Fin N)),
      w.1 ≤ egmEndogWealth M sg θGrid cPrev ⟨0, sg.G_pos⟩ z (projectBeliefIdx θGrid θ) →
        egmStep M sg θGrid cPrev (w, z, θ) = w.1) ∧
    (∀ (z : Z) (θ : StdSimplex ℝ (Fin N)),
      Continuous (fun w : M.wealthDomain ↦ egmStep M sg θGrid cPrev (w, z, θ))) ∧
    (∀ (z : Z) (θ : StdSimplex ℝ (Fin N)),
      Monotone (fun w : M.wealthDomain ↦ egmStep M sg θGrid cPrev (w, z, θ))) := by
  have hstrict : ∀ z ℓ, StrictMono (fun g ↦ egmEndogWealth M sg θGrid cPrev g z ℓ) :=
    fun z ℓ ↦ egmEndogWealth_strictMono_of_monotone M sg θGrid cPrev (hmono z ℓ)
  have h0 : ∀ z ℓ, egmUpdatedConsumption M sg θGrid cPrev ⟨0, sg.G_pos⟩ z ℓ =
      egmEndogWealth M sg θGrid cPrev ⟨0, sg.G_pos⟩ z ℓ :=
    fun z ℓ ↦ (egmEndogWealth_zero M sg θGrid cPrev z ℓ).symm
  refine ⟨fun s ↦ ?_, fun w z θ hw ↦ ?_, fun z θ ↦ ?_, fun z θ w₁ w₂ hw ↦ ?_⟩
  · rw [egmStep_def, piecewiseLinearPolicy_def]
    let ℓ := projectBeliefIdx θGrid s.2.2
    refine piecewiseLinearOnGrid_bounds sg.two_le_G (hstrict s.2.1 ℓ) (hmono s.2.1 ℓ)
      (egmUpdatedConsumption_nonneg M sg θGrid cPrev _ s.2.1 ℓ) (h0 s.2.1 ℓ)
      (fun g hg ↦ ?_) (M.nonneg_of_mem_wealthDomain s.1.2)
    rw [egmEndogWealth_def, egmEndogWealth_def]
    have hs_lt : sg.pts ⟨g, by omega⟩ < sg.pts ⟨g + 1, hg⟩ :=
      sg.strictMono_pts (by simp [Fin.lt_def])
    linarith
  · rw [egmStep_def, piecewiseLinearPolicy_def]
    exact piecewiseLinearOnGrid_of_le_first sg.two_le_G _ _ hw
  · simp_rw [egmStep_def, piecewiseLinearPolicy_def]
    let ℓ := projectBeliefIdx θGrid θ
    exact (continuous_piecewiseLinearOnGrid sg.two_le_G (hstrict z ℓ) (h0 z ℓ)).comp
      continuous_subtype_val
  · dsimp only
    rw [egmStep_def, piecewiseLinearPolicy_def, piecewiseLinearPolicy_def]
    let ℓ := projectBeliefIdx θGrid θ
    exact monotone_piecewiseLinearOnGrid sg.two_le_G (hstrict z ℓ) (hmono z ℓ) (h0 z ℓ) hw

/-- Maximum absolute policy update discrepancy across the endogenous wealth grid `(g, z, ℓ)`
in Step 3 of Algorithm 1. -/
noncomputable def egmGridMaxDiff (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (cPrev : M.StateSpace → ℝ) : ℝ :=
  let cNext := egmStep M sg θGrid cPrev
  Finset.univ.sup'
    (@Finset.univ_nonempty (Fin sg.G × Z × Fin L) _
      ⟨(⟨0, sg.G_pos⟩, Classical.arbitrary Z, 0)⟩)
    fun p : Fin sg.G × Z × Fin L ↦
      let w := egmEndogWealth M sg θGrid cPrev p.1 p.2.1 p.2.2
      |M.evalPolicyAt cNext w p.2.1 (θGrid p.2.2) - M.evalPolicyAt cPrev w p.2.1 (θGrid p.2.2)|

/-- Convergence stopping criterion of Algorithm 1 (Step 3) at tolerance `ϖ > 0`:
`max_{g, z, ℓ} |c_t(w^t_{g, ℓ}(z), z, θ_ℓ) - c_{t-1}(w^t_{g, ℓ}(z), z, θ_ℓ)| < ϖ`. -/
def EgmConverged (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (ϖ : ℝ) (cPrev : M.StateSpace → ℝ) : Prop :=
  0 < ϖ ∧ egmGridMaxDiff M sg θGrid cPrev < ϖ

lemma egmConverged_iff (M : SavingsModel Z N E) (sg : SavingsGrid)
    {L : ℕ} [NeZero L] (θGrid : Fin L → StdSimplex ℝ (Fin N))
    (ϖ : ℝ) (cPrev : M.StateSpace → ℝ) :
    EgmConverged M sg θGrid ϖ cPrev ↔
      0 < ϖ ∧
      ∀ (g : Fin sg.G) (z : Z) (ℓ : Fin L),
        let w := egmEndogWealth M sg θGrid cPrev g z ℓ
        |M.evalPolicyAt (egmStep M sg θGrid cPrev) w z (θGrid ℓ) -
          M.evalPolicyAt cPrev w z (θGrid ℓ)| < ϖ := by
  have : Nonempty (Fin sg.G) := ⟨⟨0, sg.G_pos⟩⟩
  unfold EgmConverged egmGridMaxDiff
  rw [and_congr_right_iff]
  intro _
  rw [Finset.sup'_lt_iff]
  simp only [Finset.mem_univ, forall_true_left, Prod.forall]

end EGM

/-! ## Section 4.2: Calibrated Two-Regime Bayesian Economy -/

section CalibratedEconomy

/-- Exogenous macroeconomic regime (Section 4.2, Footnote 3): `recession` (`z_1 = 1`) and
`expansion` (`z_0 = 0`), ordered by `recession ≤ expansion`. -/
inductive MacroRegime : Type
  | recession
  | expansion
  deriving DecidableEq

instance : Inhabited MacroRegime := ⟨.expansion⟩

/-- Maps `MacroRegime` to `Bool` (`recession ↦ false`, `expansion ↦ true`). -/
@[expose] def MacroRegime.toBool : MacroRegime → Bool
  | .recession => false
  | .expansion => true

/-- Inverse map `Bool → MacroRegime` (`false ↦ recession`, `true ↦ expansion`). -/
@[expose] def MacroRegime.ofBool : Bool → MacroRegime
  | false => .recession
  | true => .expansion

/-- Equivalence `MacroRegime ≃ Bool` ordering `recession` before `expansion`. -/
@[expose] def MacroRegime.equivBool : MacroRegime ≃ Bool where
  toFun := MacroRegime.toBool
  invFun := MacroRegime.ofBool
  left_inv x := by cases x <;> rfl
  right_inv b := by cases b <;> rfl

instance : Fintype MacroRegime := Fintype.ofEquiv Bool MacroRegime.equivBool.symm
instance : LinearOrder MacroRegime :=
  LinearOrder.lift' MacroRegime.toBool fun a b h ↦ by cases a <;> cases b <;> first | rfl | cases h
instance : TopologicalSpace MacroRegime := ⊥
instance : DiscreteTopology MacroRegime := ⟨rfl⟩
instance : MeasurableSpace MacroRegime := ⊤
instance : MeasurableSingletonClass MacroRegime := ⟨fun _ ↦ trivial⟩

lemma macroRegime_recession_lt_expansion : MacroRegime.recession < MacroRegime.expansion := by
  decide

private lemma macroRegime_le_iff {a b : MacroRegime} : a ≤ b ↔ a = .recession ∨ a = b := by
  cases a <;> cases b <;> decide

private lemma monotone_macroRegime_iff (h : MacroRegime → ℝ) :
    Monotone h ↔ h .recession ≤ h .expansion := by
  refine ⟨fun hm ↦ hm macroRegime_recession_lt_expansion.le, fun hle a b hab ↦ ?_⟩
  cases a <;> cases b <;> first | exact le_rfl | exact hle |
    exact absurd hab (not_le_of_gt macroRegime_recession_lt_expansion)

/-- Less-persistent candidate Markov transition matrix `P_1`. -/
@[expose] noncomputable def calibratedP1 : Matrix MacroRegime MacroRegime ℝ :=
  Matrix.of fun z z' ↦ match z, z' with
    | .expansion, .expansion => 8 / 10 | .expansion, .recession => 2 / 10
    | .recession, .expansion => 3 / 10 | .recession, .recession => 7 / 10

/-- NBER-estimated benchmark Markov transition matrix `P_2`. -/
@[expose] noncomputable def calibratedP2 : Matrix MacroRegime MacroRegime ℝ :=
  Matrix.of fun z z' ↦ match z, z' with
    | .expansion, .expansion => 9855 / 10000 | .expansion, .recession => 145 / 10000
    | .recession, .expansion => 968 / 10000  | .recession, .recession => 9032 / 10000

/-- Candidate transition family `𝒫 = {P_1, P_2}`. -/
@[expose] noncomputable def calibratedP : Fin 2 → Matrix MacroRegime MacroRegime ℝ
  | ⟨0, _⟩ => calibratedP1
  | ⟨1, _⟩ => calibratedP2

/-- Dominating transition matrix `P*`. -/
@[expose] noncomputable def calibratedPStar : Matrix MacroRegime MacroRegime ℝ :=
  Matrix.of fun z z' ↦ match z, z' with
    | .expansion, .expansion => 9855 / 10000 | .expansion, .recession => 145 / 10000
    | .recession, .expansion => 3 / 10       | .recession, .recession => 7 / 10

private lemma sum_macroRegime (f : MacroRegime → ℝ) :
    (∑ z : MacroRegime, f z) = f .recession + f .expansion := by
  rw [Fintype.sum_equiv MacroRegime.equivBool f (fun b ↦ f (.ofBool b))
    (fun x ↦ by cases x <;> rfl), Fintype.sum_bool, add_comm]
  rfl

/-- `calibratedP1` is row-stochastic. -/
theorem isStochasticMatrix_calibratedP1 : ProbabilityTheory.IsStochasticMatrix calibratedP1 := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  exact ⟨fun z z' ↦ by cases z <;> cases z' <;> simp [calibratedP1] <;> norm_num,
    fun z ↦ by cases z <;> simp [calibratedP1, sum_macroRegime] <;> norm_num⟩

/-- `calibratedP2` is row-stochastic. -/
theorem isStochasticMatrix_calibratedP2 : ProbabilityTheory.IsStochasticMatrix calibratedP2 := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  exact ⟨fun z z' ↦ by cases z <;> cases z' <;> simp [calibratedP2] <;> norm_num,
    fun z ↦ by cases z <;> simp [calibratedP2, sum_macroRegime] <;> norm_num⟩

/-- `calibratedPStar` is row-stochastic. -/
theorem isStochasticMatrix_calibratedPStar :
    ProbabilityTheory.IsStochasticMatrix calibratedPStar := by
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  exact ⟨fun z z' ↦ by cases z <;> cases z' <;> simp [calibratedPStar] <;> norm_num,
    fun z ↦ by cases z <;> simp [calibratedPStar, sum_macroRegime] <;> norm_num⟩

/-- `calibratedPStar` is irreducible (all entries are strictly positive). -/
theorem isIrreducible_calibratedPStar : calibratedPStar.IsIrreducible :=
  (Matrix.isIrreducible_iff_exists_pow_pos isStochasticMatrix_calibratedPStar.nonneg).mpr
    fun z z' ↦ ⟨1, one_pos, by rw [pow_one]; cases z <;> cases z' <;> simp [calibratedPStar]⟩

/-- `calibratedPStar` is a monotone transition matrix under `recession ≤ expansion`. -/
theorem isMonotoneMatrix_calibratedPStar : IsMonotoneMatrix calibratedPStar := fun _ hh ↦ by
  rw [monotone_macroRegime_iff] at hh ⊢
  simp only [Matrix.mulVec, dotProduct, sum_macroRegime, calibratedPStar, Matrix.of_apply]; linarith

/-- `calibratedP1` is dominated by `calibratedPStar` in first-order stochastic dominance. -/
theorem fosd_calibratedP1_calibratedPStar : FOSD calibratedP1 calibratedPStar := fun _ hh z ↦ by
  rw [monotone_macroRegime_iff] at hh
  cases z <;> simp only [Matrix.mulVec, dotProduct, sum_macroRegime, calibratedP1,
    calibratedPStar, Matrix.of_apply] <;> linarith

/-- `calibratedP2` is dominated by `calibratedPStar` in first-order stochastic dominance. -/
theorem fosd_calibratedP2_calibratedPStar : FOSD calibratedP2 calibratedPStar := fun _ hh z ↦ by
  rw [monotone_macroRegime_iff] at hh
  cases z <;> simp only [Matrix.mulVec, dotProduct, sum_macroRegime, calibratedP2,
    calibratedPStar, Matrix.of_apply] <;> linarith

/-- The dominating matrix `calibratedPStar` is strictly distinct from both `P_1` and `P_2`,
illustrating why `SavingsModel.UniformSpectralAssump` permits `P* ∉ {P_1, P_2}`. -/
theorem calibratedPStar_not_mem_candidates : ∀ i : Fin 2, calibratedP i ≠ calibratedPStar := by
  intro i heq; fin_cases i
  · have h := congrFun (congrFun heq .expansion) .expansion
    simp [calibratedP, calibratedP1, calibratedPStar] at h; norm_num at h
  · have h := congrFun (congrFun heq .recession) .expansion
    simp [calibratedP, calibratedP2, calibratedPStar] at h; norm_num at h

/-- Continuous-shock gross portfolio return formula from Section 4.2:
`R(z, ε^R) = α R_f exp(μ(z) + σ(z) ε^R) + (1 - α) R_f`, with `α = 0.4`, `log R_f = 3.084e-4`,
`(μ(exp), μ(rec)) = (7.139e-3, -1.735e-3)`, and `(σ(exp), σ(rec)) = (0.0391, 0.0577)`. -/
noncomputable def calibratedPortfolioReturn (z : MacroRegime) (εR : ℝ) : ℝ :=
  (4 / 10 : ℝ) * Real.exp (3084 / 10000000) * Real.exp ((match z with
    | .expansion => 7139 / 1000000 | .recession => -1735 / 1000000) +
    (match z with | .expansion => 391 / 10000 | .recession => 577 / 10000) * εR) +
    (1 - 4 / 10) * Real.exp (3084 / 10000000)

/-- Section 4.2 discrepancy witness: because `σ(recession) = 0.0577 > 0.0391 = σ(expansion)`,
for large positive return shocks (e.g. `ε^R = 1`), realized gross portfolio return in recession
strictly exceeds that in expansion, violating pointwise `z ↦ R(z, ε)` monotonicity at `ε^R = 1`
even though expected discounted returns are monotone in `z`. -/
theorem calibratedPortfolioReturn_recession_gt_expansion_at_one :
    calibratedPortfolioReturn .expansion 1 < calibratedPortfolioReturn .recession 1 := by
  simp only [calibratedPortfolioReturn]
  have hexp_lt : Real.exp (7139 / 1000000 + 391 / 10000 * 1) <
      Real.exp (-1735 / 1000000 + 577 / 10000 * 1) := Real.exp_lt_exp.mpr (by norm_num)
  have hrf_pos : 0 < Real.exp (3084 / 10000000) := Real.exp_pos _
  nlinarith

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have hle : 1 - x ≤ (Real.exp x)⁻¹ := by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-x)]
  simpa [one_div] using (inv_anti₀ (sub_pos.mpr hx) hle).trans_eq' (inv_inv _).symm

private lemma exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  simpa [sub_neg_eq_add] using exp_le_inv_one_sub (x := -x) (by linarith)

private lemma uniformSpectralAssump_calibratedPStar {E : Type*} [MeasurableSpace E]
    (M : SavingsModel MacroRegime 2 E) (hP : M.P = calibratedP)
    (hpos : ∀ α z, 0 < M.diagEntry α z) (hlt : ∀ α z, M.diagEntry α z < 1) :
    M.UniformSpectralAssump := by
  refine ⟨calibratedPStar, isStochasticMatrix_calibratedPStar, isIrreducible_calibratedPStar,
    isMonotoneMatrix_calibratedPStar, fun i ↦ ?_, fun α ↦ ?_⟩
  · rw [hP]; fin_cases i
    exacts [fosd_calibratedP1_calibratedPStar, fosd_calibratedP2_calibratedPStar]
  · have hpos_diag := hpos α
    have hA_irr : (calibratedPStar * M.diagMat α).IsIrreducible := by
      have hnn : ∀ z z', 0 ≤ (calibratedPStar * M.diagMat α) z z' := fun z z' ↦ by
        rw [Matrix.mul_apply]; refine Finset.sum_nonneg fun k _ ↦
          mul_nonneg (isStochasticMatrix_calibratedPStar.nonneg z k) ?_
        by_cases hk : k = z'
        · subst hk; rw [SavingsModel.diagMat_apply_self]; exact (hpos_diag k).le
        · rw [SavingsModel.diagMat_apply_ne _ _ hk]
      refine (Matrix.isIrreducible_iff_exists_pow_pos hnn).mpr fun z z' ↦ ⟨1, one_pos, ?_⟩
      rw [pow_one, Matrix.mul_apply, sum_macroRegime]
      cases z'
      · rw [SavingsModel.diagMat_apply_self,
          SavingsModel.diagMat_apply_ne _ _ (by decide : MacroRegime.expansion ≠ .recession),
          mul_zero, add_zero]
        exact mul_pos (by cases z <;> simp [calibratedPStar]) (hpos_diag .recession)
      · rw [SavingsModel.diagMat_apply_ne _ _ (by decide : MacroRegime.recession ≠ .expansion),
          mul_zero, zero_add, SavingsModel.diagMat_apply_self]
        exact mul_pos (by cases z <;> simp [calibratedPStar]) (hpos_diag .expansion)
    have hrow_lt : ∀ z : MacroRegime,
        ((calibratedPStar * M.diagMat α) *ᵥ (fun _ ↦ (1 : ℝ))) z < 1 := fun z ↦ by
      rw [← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, sum_macroRegime, mul_one,
        SavingsModel.diagMat_apply_self,
        SavingsModel.diagMat_apply_ne _ _ (by decide : MacroRegime.recession ≠ .expansion),
        SavingsModel.diagMat_apply_ne _ _ (by decide : MacroRegime.expansion ≠ .recession),
        add_zero, zero_add]
      have hr := hlt α .recession; have he := hlt α .expansion
      cases z <;> simp only [calibratedPStar, Matrix.of_apply] <;> nlinarith
    have hperron_lt : (calibratedPStar * M.diagMat α).perronRoot < 1 := by
      rcases hA_irr.exists_normalized_perron_eigenvectors with ⟨r, _, rfl, _, w, _, hw, _, hAw, _⟩
      have hdot : (calibratedPStar * M.diagMat α).perronRoot * (∑ z : MacroRegime, w z) =
          ∑ z : MacroRegime, w z *
            ((calibratedPStar * M.diagMat α) *ᵥ (fun _ ↦ (1 : ℝ))) z := by
        calc _ = ∑ z : MacroRegime, ((calibratedPStar * M.diagMat α)ᵀ *ᵥ w) z := by
                rw [hAw, Finset.mul_sum]; simp [Pi.smul_apply, smul_eq_mul]
          _ = _ := by
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hlt_sum : ∑ z : MacroRegime, w z *
          ((calibratedPStar * M.diagMat α) *ᵥ (fun _ ↦ (1 : ℝ))) z <
          ∑ z : MacroRegime, w z :=
        Finset.sum_lt_sum (fun z _ ↦ mul_le_of_le_one_right (hw z).le (hrow_lt z).le)
          ⟨.expansion, Finset.mem_univ _, mul_lt_of_lt_one_right (hw .expansion) (hrow_lt _)⟩
      nlinarith [Finset.sum_pos (fun z _ ↦ hw z) Finset.univ_nonempty]
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot]
    exact ENNReal.ofReal_lt_one.mpr hperron_lt

private noncomputable def calibratedSigmaYSq : NNReal := ⟨5395 / 10000, by norm_num⟩

private noncomputable def calibratedMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 calibratedSigmaYSq)

private lemma isProbabilityMeasure_calibratedMeasure : IsProbabilityMeasure calibratedMeasure := by
  dsimp only [calibratedMeasure]; infer_instance

/-- Exact Section 4.2 calibrated two-regime Bayesian learning `SavingsModel MacroRegime 2 (ℝ × ℝ)`
(`N = 2` candidate matrices `calibratedP`, CRRA `γ = 2`, `β = exp(-5/1200)`, continuous return
shock `ε^R ~ N(0, 1)`, lognormal income `ε^Y ~ LN(0, 0.5395)` with `(1.8539, 0.0165)`). -/
noncomputable def calibratedContinuousBayesianModel : SavingsModel MacroRegime 2 (ℝ × ℝ) where
  P := calibratedP
  stochastic_P i := by
    fin_cases i; exacts [isStochasticMatrix_calibratedP1, isStochasticMatrix_calibratedP2]
  π := calibratedMeasure
  prob_π := isProbabilityMeasure_calibratedMeasure
  u := crraUtility 2 zero_lt_two
  β _ _ := Real.exp (-5 / 1200)
  R z ε := calibratedPortfolioReturn z ε.1
  Y z ε := (if z = .expansion then 18539 / 10000 else 165 / 10000) * Real.exp ε.2
  measurable_β _ := measurable_const
  measurable_R _ := by unfold calibratedPortfolioReturn; fun_prop
  measurable_Y _ := by fun_prop
  nonneg_β _ _ := (Real.exp_pos _).le
  nonneg_R z ε := by unfold calibratedPortfolioReturn; positivity
  nonneg_Y z ε := by split_ifs <;> positivity

lemma calibratedContinuousBayesianModel_P :
    calibratedContinuousBayesianModel.P = calibratedP := by rfl

lemma calibratedContinuousBayesianModel_u :
    calibratedContinuousBayesianModel.u = crraUtility 2 zero_lt_two := by rfl

private lemma integral_exp_mul_gaussianReal (μ : ℝ) (v : NNReal) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(gaussianReal μ v) = Real.exp (μ * t + v * t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) t

private lemma calibratedPortfolioReturn_eq (z : MacroRegime) (x : ℝ) :
    calibratedPortfolioReturn z x =
      (4 / 10 : ℝ) * Real.exp (3084 / 10000000) *
        Real.exp (match z with | .expansion => 7139 / 1000000 | .recession => -1735 / 1000000) *
        Real.exp ((match z with | .expansion => 391 / 10000 | .recession => 577 / 10000) * x) +
      (1 - 4 / 10) * Real.exp (3084 / 10000000) := by
  unfold calibratedPortfolioReturn; rw [Real.exp_add]; ring

private lemma integrable_calibratedR_gaussian (z : MacroRegime) :
    Integrable (calibratedPortfolioReturn z) (gaussianReal 0 1) := by
  rw [show calibratedPortfolioReturn z = _ from funext (calibratedPortfolioReturn_eq z)]
  exact ((integrable_exp_mul_gaussianReal _).const_mul _).add (integrable_const _)

private lemma calibratedContinuousBayesianModel_diagEntry_one (z : MacroRegime) :
    calibratedContinuousBayesianModel.diagEntry 1 z = Real.exp (-5 / 1200) *
      ((4 / 10 : ℝ) * Real.exp (3084 / 10000000) *
        Real.exp ((match z with | .expansion => 7139 / 1000000 | .recession => -1735 / 1000000) +
          (match z with | .expansion => 391 / 10000 | .recession => 577 / 10000) ^ 2 / 2) +
        (1 - 4 / 10) * Real.exp (3084 / 10000000)) := by
  rw [SavingsModel.diagEntry_one]
  change (∫ ε : ℝ × ℝ, Real.exp (-5 / 1200) * calibratedPortfolioReturn z ε.1
    ∂((gaussianReal 0 1).prod (gaussianReal 0 calibratedSigmaYSq))) = _
  rw [integral_const_mul, integral_fun_fst]
  simp_rw [calibratedPortfolioReturn_eq z]
  rw [integral_add ((integrable_exp_mul_gaussianReal _).const_mul _) (integrable_const _),
    integral_const_mul, integral_exp_mul_gaussianReal 0 1, integral_const]
  have hp1 : (gaussianReal (0 : ℝ) 1).real Set.univ = 1 := by simp
  have hp2 : (gaussianReal (0 : ℝ) calibratedSigmaYSq).real Set.univ = 1 := by simp
  simp only [hp1, hp2, smul_eq_mul, one_mul, NNReal.coe_one, zero_mul, zero_add]
  cases z <;> simp only [mul_assoc, ← Real.exp_add, add_assoc]

/-- Expected discounted returns `D_α(z)` are monotone on `calibratedContinuousBayesianModel`
even though pointwise `mono_R` fails at `ε^R = 1`. -/
theorem calibratedContinuousBayesianModel_diagEntry_mono (α : Fin 2) :
    Monotone (calibratedContinuousBayesianModel.diagEntry α) := by
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl
  · rw [show calibratedContinuousBayesianModel.diagEntry 0 = fun _ ↦ Real.exp (-5 / 1200) from
      funext fun z ↦ by
        rw [SavingsModel.diagEntry_zero]
        change ∫ _ : ℝ × ℝ, Real.exp (-5 / 1200) ∂calibratedMeasure = _
        have _ := isProbabilityMeasure_calibratedMeasure; simp]
    exact monotone_const
  · rw [monotone_macroRegime_iff, calibratedContinuousBayesianModel_diagEntry_one .recession,
      calibratedContinuousBayesianModel_diagEntry_one .expansion]
    have hexp : Real.exp (-1735 / 1000000 + (577 / 10000 : ℝ) ^ 2 / 2) ≤
        Real.exp (7139 / 1000000 + (391 / 10000 : ℝ) ^ 2 / 2) := Real.exp_le_exp.mpr (by norm_num)
    have hc : 0 ≤ Real.exp (-5 / 1200) * ((4 / 10 : ℝ) * Real.exp (3084 / 10000000)) := by
      positivity
    nlinarith

/-- `calibratedContinuousBayesianModel` satisfies `SavingsModel.ExpectedMonotoneAssump`. -/
theorem calibratedContinuousBayesianModel_expectedMonotoneAssump :
    calibratedContinuousBayesianModel.ExpectedMonotoneAssump := by
  let _ := calibratedContinuousBayesianModel.prob_π
  let _ := isProbabilityMeasure_calibratedMeasure
  let ν₁ := gaussianReal (0 : ℝ) 1; let ν₂ := gaussianReal (0 : ℝ) calibratedSigmaYSq
  let y : MacroRegime → ℝ := fun z ↦ if z = .expansion then 18539 / 10000 else 165 / 10000
  have hy_pos : ∀ z, 0 < y z := fun z ↦ by cases z <;> norm_num [y]
  have hY_pos : ∀ z (ε : ℝ × ℝ), 0 < calibratedContinuousBayesianModel.Y z ε := fun z ε ↦ by
    dsimp only [calibratedContinuousBayesianModel]; exact mul_pos (hy_pos z) (Real.exp_pos ε.2)
  have hmarg_eq (z : MacroRegime) (ε : ℝ × ℝ) :
      calibratedContinuousBayesianModel.u.marginal (calibratedContinuousBayesianModel.Y z ε) =
        ENNReal.ofReal ((y z) ^ (-2 : ℝ) * Real.exp ((-2 : ℝ) * ε.2)) := by
    rw [calibratedContinuousBayesianModel_u,
      (crraUtility 2 zero_lt_two).marginal_of_pos (hY_pos z ε),
      crraUtility_deriv zero_lt_two (hY_pos z ε)]
    congr 1; dsimp only [calibratedContinuousBayesianModel]
    rw [Real.mul_rpow (hy_pos z).le (Real.exp_pos ε.2).le, ← Real.exp_mul]; ring_nf
  have hmarg_int (z : MacroRegime) :
      Integrable (fun x : ℝ ↦ (y z) ^ (-2 : ℝ) * Real.exp ((-2 : ℝ) * x)) ν₂ :=
    (integrable_exp_mul_gaussianReal (-2)).const_mul _
  refine ⟨fun _ _ ↦ Real.exp_pos _, fun z ε ↦ ?_,
    calibratedContinuousBayesianModel_diagEntry_mono, fun _ ↦ integrable_const _,
    fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · unfold calibratedContinuousBayesianModel calibratedPortfolioReturn; positivity
  · exact ((integrable_calibratedR_gaussian z).comp_fst ν₂).const_mul _
  · exact (((integrable_exp_mul_gaussianReal (μ := 0) (v := calibratedSigmaYSq) 1).const_mul (y z)
      |>.comp_snd ν₁).const_mul (Real.exp (-5 / 1200))).congr'
      (by unfold calibratedContinuousBayesianModel; fun_prop)
      (ae_of_all _ fun ε ↦ by simp only [calibratedContinuousBayesianModel, one_mul]; ring)
  · have hint : Integrable (fun ε : ℝ × ℝ ↦
        Real.exp (-5 / 1200) * ((y z) ^ (-2 : ℝ) * Real.exp ((-2 : ℝ) * ε.2)))
        calibratedMeasure := ((hmarg_int z).comp_snd ν₁).const_mul _
    change (∫⁻ ε : ℝ × ℝ, ENNReal.ofReal (Real.exp (-5 / 1200)) *
      calibratedContinuousBayesianModel.u.marginal (calibratedContinuousBayesianModel.Y z ε)
      ∂calibratedMeasure) < ⊤
    rw [lintegral_congr fun ε ↦ by rw [hmarg_eq z ε, ← ENNReal.ofReal_mul (Real.exp_pos _).le],
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  · have hint : Integrable (fun ε : ℝ × ℝ ↦
        (Real.exp (-5 / 1200) * calibratedPortfolioReturn z ε.1) *
          ((y z) ^ (-2 : ℝ) * Real.exp ((-2 : ℝ) * ε.2))) calibratedMeasure :=
      ((integrable_calibratedR_gaussian z).const_mul _).mul_prod (hmarg_int z)
    change (∫⁻ ε : ℝ × ℝ, ENNReal.ofReal (Real.exp (-5 / 1200) * calibratedPortfolioReturn z ε.1) *
      calibratedContinuousBayesianModel.u.marginal (calibratedContinuousBayesianModel.Y z ε)
      ∂calibratedMeasure) < ⊤
    rw [lintegral_congr fun ε ↦ by
        rw [hmarg_eq z ε, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
          (by unfold calibratedPortfolioReturn; positivity))],
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ε ↦ mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (by unfold calibratedPortfolioReturn; positivity))
        (by positivity))]
    exact ENNReal.ofReal_lt_top

/-- Exact continuous `calibratedContinuousBayesianModel` fails `FiniteExpectationAssump` at
`ε^R = 1`. -/
theorem calibratedContinuousBayesianModel_not_finiteExpectationAssump :
    ¬ calibratedContinuousBayesianModel.FiniteExpectationAssump := fun hfin ↦
  (not_lt_of_ge (hfin.mono_R (1, 0) macroRegime_recession_lt_expansion.le))
    calibratedPortfolioReturn_recession_gt_expansion_at_one

/-- `calibratedContinuousBayesianModel` satisfies `SavingsModel.UniformSpectralAssump`. -/
theorem calibratedContinuousBayesianModel_uniformSpectralAssump :
    calibratedContinuousBayesianModel.UniformSpectralAssump := by
  refine uniformSpectralAssump_calibratedPStar calibratedContinuousBayesianModel
    calibratedContinuousBayesianModel_P
    (calibratedContinuousBayesianModel_expectedMonotoneAssump.diagEntry_pos) fun α z ↦ ?_
  have hβ_ub := exp_neg_le_inv_one_add (x := (5 / 1200 : ℝ)) (by norm_num)
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl
  · rw [SavingsModel.diagEntry_zero]
    change (∫ _ : ℝ × ℝ, Real.exp (-5 / 1200) ∂calibratedMeasure) < 1
    have _ := isProbabilityMeasure_calibratedMeasure; simp; linarith
  · rw [calibratedContinuousBayesianModel_diagEntry_one]
    have hrf_ub := exp_le_inv_one_sub (by norm_num : (3084 / 10000000 : ℝ) < 1)
    have h4rf := mul_le_mul_of_nonneg_left hrf_ub (by norm_num : (0 : ℝ) ≤ 4 / 10)
    have hstep (x : ℝ) (hx : x ≤ 7903405 / 1000000000) :
        Real.exp (-5 / 1200) * ((4 / 10 : ℝ) * Real.exp (3084 / 10000000) * Real.exp x +
          (1 - 4 / 10) * Real.exp (3084 / 10000000)) < 1 := by
      have hm := mul_le_mul h4rf ((exp_le_inv_one_sub (by linarith)).trans
        (one_div_le_one_div_of_le (by norm_num) (by linarith : 1 - 7903405 / 1000000000 ≤ 1 - x)))
        (Real.exp_pos _).le (by norm_num)
      have hR_ub : (4 / 10 : ℝ) * Real.exp (3084 / 10000000) * Real.exp x +
          (1 - 4 / 10) * Real.exp (3084 / 10000000) ≤ 10035 / 10000 := by linarith
      linarith [mul_le_mul (by linarith : Real.exp (-5 / 1200) ≤ 1200 / 1205) hR_ub
        (by positivity) (by norm_num)]
    cases z <;> exact hstep _ (by norm_num)

private noncomputable def calibratedMeasureBool : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac false) + ((1 / 2 : ℝ≥0∞) • Measure.dirac true)

private lemma isProbabilityMeasure_calibratedMeasureBool :
    IsProbabilityMeasure calibratedMeasureBool :=
  ⟨by simp [calibratedMeasureBool, ENNReal.inv_two_add_inv_two]⟩

/-- Discrete two-point calibrated two-regime Bayesian learning `SavingsModel MacroRegime 2 Bool`
(`ε^R = ±1/3`, `ε^Y ∈ {1/2, 2}`), satisfying literal `FiniteExpectationAssump`. -/
noncomputable def calibratedBayesianModel : SavingsModel MacroRegime 2 Bool where
  P := calibratedP
  stochastic_P i := by
    fin_cases i; exacts [isStochasticMatrix_calibratedP1, isStochasticMatrix_calibratedP2]
  π := calibratedMeasureBool
  prob_π := isProbabilityMeasure_calibratedMeasureBool
  u := crraUtility 2 zero_lt_two
  β _ _ := Real.exp (-5 / 1200)
  R z b := calibratedPortfolioReturn z (if b then 1 / 3 else -1 / 3)
  Y z b := (if z = .expansion then 18539 / 10000 else 165 / 10000) * (if b then 2 else 1 / 2)
  measurable_β _ := Measurable.of_discrete
  measurable_R _ := Measurable.of_discrete
  measurable_Y _ := Measurable.of_discrete
  nonneg_β _ _ := (Real.exp_pos _).le
  nonneg_R z b := by unfold calibratedPortfolioReturn; positivity
  nonneg_Y z b := by split_ifs <;> norm_num

lemma calibratedBayesianModel_P : calibratedBayesianModel.P = calibratedP := by rfl
lemma calibratedBayesianModel_u : calibratedBayesianModel.u = crraUtility 2 zero_lt_two := by rfl

/-- `calibratedBayesianModel` satisfies `SavingsModel.FiniteExpectationAssump`. -/
theorem calibratedBayesianModel_finiteExpectationAssump :
    calibratedBayesianModel.FiniteExpectationAssump := by
  let _ := calibratedBayesianModel.prob_π
  have hfin_prod (f : Bool → ℝ) (z : MacroRegime) :
      (∫⁻ b, ENNReal.ofReal (f b) * calibratedBayesianModel.u.marginal
        (calibratedBayesianModel.Y z b) ∂calibratedMeasureBool) < ⊤ := by
    rw [calibratedMeasureBool, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' false Measurable.of_discrete,
      lintegral_dirac' true Measurable.of_discrete, smul_eq_mul, smul_eq_mul]
    have hterm (b : Bool) : ENNReal.ofReal (f b) * calibratedBayesianModel.u.marginal
        (calibratedBayesianModel.Y z b) < ⊤ := by
      rw [calibratedBayesianModel.u.marginal_of_pos (by
        dsimp only [calibratedBayesianModel]; cases z <;> cases b <;> norm_num)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) (hterm false),
       ENNReal.mul_lt_top (by norm_num) (hterm true)⟩
  refine ⟨fun _ _ ↦ Real.exp_pos _, fun z b ↦ ?_, fun _ _ _ _ ↦ le_rfl, fun b z₁ z₂ hz ↦ ?_,
    fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite,
    fun z ↦ hfin_prod (calibratedBayesianModel.β z) z,
    fun z ↦ hfin_prod (fun b ↦ calibratedBayesianModel.β z b * calibratedBayesianModel.R z b) z⟩
  · dsimp only [calibratedBayesianModel]; unfold calibratedPortfolioReturn; positivity
  · rcases macroRegime_le_iff.mp hz with rfl | rfl
    · cases z₂; · exact le_rfl
      · dsimp only [calibratedBayesianModel]; unfold calibratedPortfolioReturn
        have hexp := Real.exp_le_exp.mpr (by cases b <;> norm_num :
          (-1735 / 1000000 + 577 / 10000 * (if b then (1 / 3 : ℝ) else -1 / 3)) ≤
          7139 / 1000000 + 391 / 10000 * (if b then 1 / 3 else -1 / 3))
        have hrf_pos : 0 < Real.exp (3084 / 10000000) := Real.exp_pos _; nlinarith
    · exact le_rfl

/-- `calibratedBayesianModel` satisfies `SavingsModel.UniformSpectralAssump`. -/
theorem calibratedBayesianModel_uniformSpectralAssump :
    calibratedBayesianModel.UniformSpectralAssump := by
  refine uniformSpectralAssump_calibratedPStar calibratedBayesianModel calibratedBayesianModel_P
    (calibratedBayesianModel_finiteExpectationAssump.diagEntry_pos) fun α z ↦ ?_
  have hbool (f : Bool → ℝ) :
      ∫ b, f b ∂calibratedMeasureBool = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
    have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    rw [calibratedMeasureBool, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure,
      integral_dirac' f false Measurable.of_discrete.stronglyMeasurable,
      integral_dirac' f true Measurable.of_discrete.stronglyMeasurable]
    norm_num [smul_eq_mul]
  have hβ_ub := exp_neg_le_inv_one_add (x := (5 / 1200 : ℝ)) (by norm_num)
  rcases (by omega : α = 0 ∨ α = 1) with rfl | rfl
  · rw [SavingsModel.diagEntry_zero]
    change (∫ _ : Bool, Real.exp (-5 / 1200) ∂calibratedMeasureBool) < 1; rw [hbool]; linarith
  · rw [SavingsModel.diagEntry_one]
    change (∫ b, Real.exp (-5 / 1200) * calibratedBayesianModel.R z b ∂calibratedMeasureBool) < 1
    rw [hbool]
    have hrf_ub := exp_le_inv_one_sub (by norm_num : (3084 / 10000000 : ℝ) < 1)
    have h4rf := mul_le_mul_of_nonneg_left hrf_ub (by norm_num : (0 : ℝ) ≤ 4 / 10)
    have hR_le (x : ℝ) (hx : x < 1) :
        (4 / 10 : ℝ) * Real.exp (3084 / 10000000) * Real.exp x +
          (1 - 4 / 10) * Real.exp (3084 / 10000000) ≤
          (4 / 10) * (1 / (1 - 3084 / 10000000)) * (1 / (1 - x)) +
            (6 / 10) * (1 / (1 - 3084 / 10000000)) := by
      have hm := mul_le_mul h4rf (exp_le_inv_one_sub hx) (Real.exp_pos _).le (by norm_num); linarith
    have havg : (1 / 2 : ℝ) * calibratedBayesianModel.R z false +
        (1 / 2 : ℝ) * calibratedBayesianModel.R z true ≤ 1004 / 1000 := by
      dsimp only [calibratedBayesianModel, calibratedPortfolioReturn]
      cases z <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · linarith [hR_le (-1735 / 1000000 + 577 / 10000 * -(1 / 3 : ℝ)) (by norm_num),
          hR_le (-1735 / 1000000 + 577 / 10000 * (1 / 3 : ℝ)) (by norm_num)]
      · linarith [hR_le (7139 / 1000000 + 391 / 10000 * -(1 / 3 : ℝ)) (by norm_num),
          hR_le (7139 / 1000000 + 391 / 10000 * (1 / 3 : ℝ)) (by norm_num)]
    have hprod := mul_le_mul (by linarith : Real.exp (-5 / 1200) ≤ 1200 / 1205) havg (by
      have := calibratedBayesianModel.nonneg_R z false
      have := calibratedBayesianModel.nonneg_R z true; linarith) (by norm_num)
    linarith

end CalibratedEconomy
end Papers.arxiv_2603_08663
end
